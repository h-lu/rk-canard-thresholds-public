module
public import RKPilot.Finite.PackSound

/-! Majorization by absolute coefficient sums. The weights control signed digit sizes and will also bound the discarded high-grade residual. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

/-- Reciprocal radii. The spatial variable is allowed to move under a step. -/
def weight (n : ℕ) (u : Slot) : ℕ :=
  1600^u.1.1*16^u.1.2.1*16^u.1.2.2.1*2048^u.1.2.2.2.1*256^u.1.2.2.2.2*n^u.2.1*12^u.2.2
def radius (n : ℕ) (u : Slot) : ℝ := (weight n u : ℝ)⁻¹
def size (n : ℕ) (p : Form) := p.coeff.sum fun u a => |(a:ℝ)| * radius n u
variable {m n : ℕ} {p q : Form} {a b : ℝ}

theorem weight_pos (h : 0 < n) (u : Slot) : 0 < weight n u := by unfold weight; positivity
theorem radius_nn (n : ℕ) (u : Slot) : 0 ≤ radius n u := by unfold radius; positivity
theorem weight_add (n : ℕ) (u v : Slot) : weight n (u+v) = weight n u*weight n v := by
  simp only [weight,Prod.fst_add,Prod.snd_add,pow_add]; ring
theorem radius_add (n : ℕ) (u v : Slot) : radius n (u+v) = radius n u*radius n v := by
  rw [radius,weight_add,Nat.cast_mul,mul_inv]; rfl

theorem weight_bound (g : n ≤ 40) (u : Slot) :
    weight n u ≤ 40^level u*12^u.2.2 := by
  unfold level cost weight
  rw [pow_add,pow_add,pow_add,pow_mul,pow_mul,pow_mul,pow_add,pow_add,← mul_assoc,← mul_assoc]
  gcongr <;> norm_num

theorem size_nonneg (n : ℕ) (p : Form) : 0 ≤ size n p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (radius_nn _ _)
theorem size_sum_on (s : Finset Slot) (e : p.coeff.support ⊆ s) :
    size n p = ∑ u ∈ s, |(p.coeff u : ℝ)| * radius n u :=
  p.coeff.sum_of_support_subset e _ (by simp)
@[simp] theorem size_zero (n : ℕ) : size n 0 = 0 := by simp [size]
@[simp] theorem size_single (n : ℕ) (u : Slot) (z : ℤ) :
    size n (single u z) = |(z:ℝ)| * radius n u := by
  rw [size,coeff_single,Finsupp.sum_single_index (by simp)]

theorem size_add (n : ℕ) (p q : Form) : size n (p+q) ≤ size n p+size n q := by
  let s := p.coeff.support ∪ q.coeff.support
  rw [size_sum_on s (by rw [coeff_add]; exact Finsupp.support_add),
    size_sum_on s Finset.subset_union_left,size_sum_on s Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [coeff_add,Finsupp.add_apply,Int.cast_add,← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le ..) (radius_nn _ _)
@[simp] theorem size_neg (n : ℕ) (p : Form) : size n (-p) = size n p := by
  simp [size,Finsupp.sum]
theorem size_sub (n : ℕ) (p q : Form) : size n (p-q) ≤ size n p+size n q := by
  simpa only [sub_eq_add_neg,size_neg] using size_add n p (-q)

theorem size_sum {ι : Type} (n : ℕ) (s : Finset ι) (f : ι → Form) :
    size n (∑ i ∈ s, f i) ≤ ∑ i ∈ s, size n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi h =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (size_add _ _ _).trans (by gcongr)

theorem size_mul (n : ℕ) (p q : Form) : size n (p*q) ≤ size n p*size n q := by
  rw [mul_def]
  unfold Finsupp.sum
  refine (size_sum _ _ _).trans ?_
  conv_rhs => unfold size Finsupp.sum; rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => (size_sum _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [size_single,radius_add,Int.cast_mul,abs_mul,mul_mul_mul_comm]

theorem size_one (n : ℕ) : size n 1 = 1 := by
  change size n (single 0 1) = _
  simp [radius,weight]
theorem size_num (n k : ℕ) : size n (k:Form) = k := by
  have e : (k:Form) = single 0 (k:ℤ) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,Nat.cast_succ,single_add,ih]; rfl
  rw [e,size_single]; simp [radius,weight]

theorem weight_mono (h : n ≤ m) (u : Slot) : weight n u ≤ weight m u := by
  unfold weight; gcongr
theorem size_mono (e : 0 < n) (h : n ≤ m) (p : Form) : size m p ≤ size n p := by
  have r (u : Slot) := weight_pos e u
  apply Finset.sum_le_sum
  intro i hi
  dsimp only [radius]
  gcongr
  · exact_mod_cast r i
  exact weight_mono h _

theorem small_of_size (w : Width p 1) (s : size 5 p ≤ 10^5) : Small p := by
  intro u hu i
  have h : |(p.coeff u:ℝ)| * radius 5 u ≤ size 5 p :=
    Finset.single_le_sum (f := fun v => |(p.coeff v:ℝ)| * radius 5 v)
      (fun _ _ => mul_nonneg (abs_nonneg _) (radius_nn _ _)) hu
  rw [radius,← div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast weight_pos (by decide : 0 < 5) u)] at h
  have j := w u hu
  have e : weight 5 u ≤ 40^24*12^25 := (weight_bound (by decide) u).trans
    (by gcongr <;> omega)
  have z := h.trans (mul_le_mul s (show (weight 5 u:ℝ) ≤ (40:ℝ)^24*12^25 by exact_mod_cast e)
    (by positivity) (by positivity))
  have l : |(p.coeff u:ℝ)| < (radix:ℝ) := z.trans_lt (by norm_num [radix])
  rw [← Int.cast_abs,← Int.natCast_natAbs] at l
  exact_mod_cast l

end Pack

end
end RKPilot.Physical.Finite
