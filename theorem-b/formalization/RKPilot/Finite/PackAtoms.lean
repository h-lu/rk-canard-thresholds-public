module
public import RKPilot.Finite.PackCode

/-! Elementary shifts and scales of the finite residue check. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

variable {p q : Form} {v w : Code}

theorem key_sub_zero (i : Key) : i-0 = i := by ext <;> simp

theorem move_coeff (p : Row) (i k : Key) (r : ℤ) :
    ((single k r)*p).coeff i = if k ≤ i then r*p.coeff (i-k) else 0 := by
  rw [convolution,← List.sum_toFinset _ (below_ok i)]
  simp only [coeff_single,Finsupp.single_apply,ite_mul,zero_mul,Finset.sum_ite_eq,
    List.mem_toFinset,below_mem]

namespace Fits
theorem atom (j : Slot) (r : ℕ) :
    Fits (single j (r:ℤ)) (Code.atom j.1 (r*radix^digit j)) := by
  intro i
  rw [compress_single]
  simp only [coeff_single,Finsupp.single_apply,Code.atom]
  split <;> simp

theorem shift {a : ℕ} {j : Key} (e : compress p = single j (a:ℤ))
    (b : Fits q w) : Fits (p*q) (Code.shift j a w) := by
  intro i
  rw [map_mul,e,move_coeff,Code.shift]
  split
  · rename_i h
    have l := (b (i-j)).of_dvd (Int.natCast_dvd_natCast.mpr (modulus_div (cost_sub h)))
    rw [Int.natCast_mod,Nat.cast_mul]
    exact ((Int.ModEq.refl _).mul l).trans (Int.mod_modEq _ _).symm
  simp

theorem scale {a : ℕ} (e : compress p = single 0 (a:ℤ))
    (b : Fits q w) : Fits (p*q) (Code.scale a w) := by
  intro i
  have h := shift e b i
  have l : (0:Key) ≤ i := ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  simpa only [Code.shift,Code.scale,l,ite_true,key_sub_zero] using h

theorem number (k : ℕ) : Fits (k:Form) (Code.atom 0 k) := by
  have h : single (0:Slot) (k:ℤ) = (k:Form) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,single_add,ih,Nat.cast_succ]
      rfl
  simpa only [h,digit_zero,pow_zero,mul_one,Prod.fst_zero] using atom 0 k

theorem scale_nat (k : ℕ) (b : Fits q w) : Fits ((k:Form)*q) (Code.scale k w) := by
  apply scale _ b
  rw [map_natCast]
  induction k with
  | zero => simp
  | succ k h =>
    rw [Nat.cast_succ,Nat.cast_succ,single_add,← h]; rfl

theorem shift_at (u : Slot) (b : Fits q w) :
    Fits (single u 1*q) (Code.shift u.1 (radix^digit u) w) :=
  shift (by simp) b

theorem scale_at (i j : ℕ) (b : Fits q w) :
    Fits (single (0,i,j) 1*q) (Code.scale (radix^(26*i+j)) w) :=
  scale (by simp [digit]) b

theorem same (e : Fits p v) (g : ∀ i ∈ keys, v i % modulus i = w i % modulus i) :
    Fits p w := by
  intro i
  refine (e i).trans ?_
  by_cases h : cost i < 25
  · have l := g i (keys_mem.mpr h)
    exact (residue _ _).trans (l.symm ▸ (residue (modulus i) (w i)).symm)
  have z : modulus i = 1 := by simp [modulus,length,Nat.sub_eq_zero_of_le (le_of_not_gt h)]
  rw [z,Int.natCast_one,Int.modEq_iff_dvd]
  exact one_dvd _

end Fits

end Pack

end
end RKPilot.Physical.Finite
