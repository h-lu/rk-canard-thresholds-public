module
public import RKPilot.GeneralTableau.BridgeDetuningCentered
public import Mathlib.Algebra.BigOperators.Intervals

/-! Finite inward transport with the mesh and normal loss of the selected RK cells. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Finset
noncomputable section

/-- Transport from vertex `a` to vertex `b`, with the source indexed first.
The forcing on edge `i` crosses edges `i+1,…,b-1`. -/
def transported (m f : ℕ → ℝ) (seed : ℝ) (a b : ℕ) : ℝ :=
  seed * (∏ j ∈ Ico a b, m j) +
    ∑ i ∈ Ico a b, f i * ∏ j ∈ Ico (i+1) b, m j

@[simp] theorem transported_self (m f : ℕ → ℝ) (v : ℝ) (a : ℕ) :
    transported m f v a a = v := by simp [transported]

theorem transported_succ (m f : ℕ → ℝ) (v : ℝ) {a b : ℕ} (hab : a ≤ b) :
    transported m f v a (b+1) = transported m f v a b * m b + f b := by
  unfold transported
  rw [prod_Ico_succ_top hab, sum_Ico_succ_top hab]
  simp only [Ico_self, prod_empty, mul_one, add_mul, sum_mul]
  have tail : ∀ i ∈ Ico a b, (f i * ∏ j ∈ Ico (i+1) (b+1), m j) =
      (f i * ∏ j ∈ Ico (i+1) b, m j) * m b := by
    intro i hi
    rw [prod_Ico_succ_top (mem_Ico.mp hi).2, mul_assoc]
  rw [sum_congr rfl tail]
  ring

theorem abs_le_transported {v m f : ℕ → ℝ} {s : ℝ} {a b : ℕ} (ab : a ≤ b)
    (start : |v a| ≤ s) (law : ∀ i, a ≤ i → i < b → |v (i+1)-m i*v i| ≤ f i) :
    |v b| ≤ transported (fun i => |m i|) f s a b := by
  induction b, ab using Nat.le_induction with
  | base => simpa using start
  | succ b ab ih =>
    rw [transported_succ _ _ _ ab]
    have tri := abs_sub_le (v (b+1)) (m b*v b) 0
    rw [sub_zero,sub_zero,abs_mul] at tri
    have prev := ih (fun i ai ib => law i ai (by omega))
    linarith only [tri, law b ab (by omega), mul_le_mul_of_nonneg_left prev (abs_nonneg (m b))]

private def allowance (z : ℝ) := 16 + 32 * max (1-z) 0

/-- At outer sources the normal gap pays for `H*z` and `H`. At inner
sources the allowance increases by at least `4*H` per inward step. -/
private theorem allowance_step {H z t m : ℝ} (hp : 0 ≤ H) (zp : 0 ≤ z)
    (drop : H/8 ≤ z-t) (damp : m ≤ 1-H*z/4+H/64) :
    allowance z * m + H*(1+z) ≤ allowance t := by
  have tz : t ≤ z := by linarith
  have base : 16 ≤ allowance z := by
    dsimp [allowance]; linarith only [le_max_right (1-z) 0]
  have mono : allowance z ≤ allowance t := by unfold allowance; gcongr
  by_cases outer : 1 ≤ z
  · rw [show allowance z = 16 by simp [allowance, max_eq_right (by linarith : 1-z ≤ 0)]] at *
    exact le_trans (by nlinarith only [hp,damp,mul_le_mul_of_nonneg_left outer hp] :
      16*m + H*(1+z) ≤ 16) mono
  · have upper : allowance z ≤ 48 := by
      unfold allowance
      rw [max_eq_left (by linarith : 0 ≤ 1-z)]
      linarith
    have delta : allowance t - allowance z = 32*(z-t) := by
      unfold allowance
      rw [max_eq_left (by linarith : 0 ≤ 1-t), max_eq_left (by linarith : 0 ≤ 1-z)]
      ring
    have weak : m ≤ 1+H/64 := by nlinarith only [damp,mul_nonneg hp zp]
    nlinarith only [mul_le_mul_of_nonneg_left weak (by linarith : 0 ≤ allowance z),
      mul_le_mul_of_nonneg_left upper hp, mul_le_mul_of_nonneg_left (le_of_not_ge outer) hp,
      drop,delta,hp]

/-- A simultaneous bound for every segment product and its positive forcing
sum, valid down to a final inner coordinate of −3. The
constant is independent of the initial abscissa, the length and the step. -/
theorem transport_mass {z m : ℕ → ℝ} {H : ℝ} {a b : ℕ} (ab : a ≤ b)
    (hp : 0 ≤ H) (floor : -(3:ℝ) ≤ z b)
    (cell : ∀ i, a ≤ i → i < b → 0 ≤ z i ∧ H/8 ≤ z i-z (i+1) ∧
      |m i| ≤ 1-H*z i/4+H/64) :
    transported (fun i => |m i|) (fun i => H*(1+z i)) 16 a b ≤ 144 := by
  have bound (j : ℕ) (aj : a ≤ j) (jb : j ≤ b) :
      transported (fun i => |m i|) (fun i => H*(1+z i)) 16 a j ≤ allowance (z j) := by
    induction j, aj using Nat.le_induction with
    | base =>
      rw [transported_self]
      unfold allowance
      linarith only [le_max_right (1-z a) 0]
    | succ j aj ih =>
      obtain ⟨pos,drop,damp⟩ := cell j aj (by omega)
      rw [transported_succ _ _ _ aj]
      exact (add_le_add (mul_le_mul_of_nonneg_right (ih (by omega)) (abs_nonneg _)) le_rfl).trans
        (allowance_step hp pos drop damp)
  apply (bound b ab le_rfl).trans
  unfold allowance
  have cap : max (1-z b) 0 ≤ 4 := max_le (by linarith) (by norm_num)
  linarith

/-- Multiply the source and each inhomogeneous term by the same scale.
The estimate needs only the finite product sum for the supplied multiplier. -/
theorem bound_of_transport_mass {m v f : ℕ → ℝ} {s : ℝ} {b : ℕ}
    (sp : 0 ≤ s) (mass : transported (fun i => |m i|) f 16 0 b ≤ 144)
    (seed : |v 0| ≤ 16*s) (step : ∀ i < b, |v (i+1)-m i*v i| ≤ s*f i) : |v b| ≤ 144*s := by
  have green := abs_le_transported (Nat.zero_le b) seed (fun i _ hi => step i hi)
  refine green.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right mass sp))
  unfold transported
  rw [add_mul, sum_mul]
  congr 1
  · ring
  · apply sum_congr rfl
    intros; ring

/-- Sum the absolute edge errors after transport through all later edges.
This applies to any retained segment, including an empty one. -/
theorem forcing_sum_of_mass {m f e : ℕ → ℝ} {a b : ℕ} {s : ℝ} (sp : 0 ≤ s)
    (mass : transported (fun k => |m k|) f 16 a b ≤ 144)
    (step : ∀ k ∈ Ico a b, |e k| ≤ s*f k) :
    transported (fun k => |m k|) (fun k => |e k|) 0 a b ≤ 144*s := by
  unfold transported at mass ⊢
  rw [zero_mul,zero_add]
  calc
    _ ≤ ∑ i ∈ Ico a b, s*(f i*∏ k ∈ Ico (i+1) b, |m k|) := by
      apply sum_le_sum
      intro i hi
      exact (mul_le_mul_of_nonneg_right (step i hi) (prod_nonneg fun _ _ => abs_nonneg _)).trans_eq (mul_assoc ..)
    _ = s*(∑ i ∈ Ico a b, f i*∏ k ∈ Ico (i+1) b, |m k|) := (mul_sum ..).symm
    _ ≤ s*144 := mul_le_mul_of_nonneg_left
      (by linarith only [mass,show 0 ≤ ∏ k ∈ Ico a b, |m k| from prod_nonneg fun _ _ => abs_nonneg _]) sp
    _ = _ := mul_comm ..

/-- The scaled error bound uses the very same multipliers as the mass
estimate. In particular a forcing of size `r H (1+z)` is summable. -/
theorem transport_bound {z m v : ℕ → ℝ} {H r K : ℝ} {b : ℕ}
    (hp : 0 ≤ H) (kp : 0 ≤ K*r) (floor : -(3:ℝ) ≤ z b) (seed : |v 0| ≤ 16*(K*r))
    (cell : ∀ i < b, 0 ≤ z i ∧ H/8 ≤ z i-z (i+1) ∧ |m i| ≤ 1-H*z i/4+H/64 ∧
      |v (i+1)-m i*v i| ≤ K*r*(H*(1+z i))) :
    |v b| ≤ 144*(K*r) := by
  have mass := transport_mass (a := 0) (m := m) (Nat.zero_le b) hp floor
    (fun i _ hi => ⟨(cell i hi).1,(cell i hi).2.1,(cell i hi).2.2.1⟩)
  exact bound_of_transport_mass kp mass seed (fun i hi => (cell i hi).2.2.2)

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
