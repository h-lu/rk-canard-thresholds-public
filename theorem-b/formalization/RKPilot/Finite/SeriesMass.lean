module
public import RKPilot.Finite.SeriesFixed

/-! Weighted absolute coefficient sums on a bidisk, including the projection and strip operators. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

structure Disk where
  x : ℝ
  s : ℝ
  hx : 0 < x
  hs : 0 < s

namespace Disk
variable {K : Type} [NormedCommRing K] {p q : Poly K} {n m : ℕ}
variable (d : Disk)

def cost (i : Index) := d.x^i.1 * d.s^i.2
def mass (p : Poly K) := p.coeff.sum fun i a => ‖a‖ * d.cost i

theorem positive (i : Index) : 0 < d.cost i :=
  mul_pos (pow_pos d.hx _) (pow_pos d.hs _)

theorem cost_add (i j : Index) : d.cost (i+j) = d.cost i*d.cost j := by
  simp only [cost,Prod.fst_add,Prod.snd_add,pow_add]; ring

@[simp] theorem cost_zero : d.cost 0 = 1 := by simp [cost]
@[simp] theorem cost_x : d.cost (1,0) = d.x := by simp [cost]
@[simp] theorem cost_s : d.cost (0,1) = d.s := by simp [cost]

@[simp] theorem mass_zero : d.mass (0 : Poly K) = 0 := by simp [mass]
@[simp] theorem mass_single (i : Index) (a : K) :
    d.mass (single i a) = ‖a‖*d.cost i := by
  unfold mass
  rw [coeff_single,Finsupp.sum_single_index (by simp)]

@[simp] theorem mass_C (r : K) : d.mass (C r) = ‖r‖ := by simp [C]
@[simp] theorem mass_X [NormOneClass K] : d.mass (X : Poly K) = d.x := by simp [X]
@[simp] theorem mass_S [NormOneClass K] : d.mass (S : Poly K) = d.s := by simp [S]
@[simp] theorem mass_one [NormOneClass K] : d.mass (1 : Poly K) = 1 := by rw [← C_one,mass_C,norm_one]

theorem nn (p : Poly K) : 0 ≤ d.mass p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (d.positive i).le

theorem on_support (a : Finset Index) (e : p.coeff.support ⊆ a) :
    d.mass p = ∑ i ∈ a, ‖p.coeff i‖*d.cost i :=
  Finsupp.sum_of_support_subset _ e _ (by simp)

theorem mono (h : ∀ i, ‖p.coeff i‖ ≤ ‖q.coeff i‖) : d.mass p ≤ d.mass q := by
  let a := p.coeff.support ∪ q.coeff.support
  rw [d.on_support a Finset.subset_union_left,d.on_support a Finset.subset_union_right]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (d.positive i).le

theorem mass_add (p q : Poly K) : d.mass (p+q) ≤ d.mass p+d.mass q := by
  let a := p.coeff.support ∪ q.coeff.support
  rw [d.on_support a (by rw [coeff_add]; exact Finsupp.support_add),
    d.on_support a Finset.subset_union_left,d.on_support a Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← add_mul,coeff_add,Finsupp.add_apply]
  exact mul_le_mul_of_nonneg_right (norm_add_le ..) (d.positive i).le

@[simp] theorem mass_neg (p : Poly K) : d.mass (-p) = d.mass p := by
  simp [mass,Finsupp.sum]

theorem mass_sub (p q : Poly K) : d.mass (p-q) ≤ d.mass p+d.mass q := by
  simpa only [sub_eq_add_neg,mass_neg] using d.mass_add p (-q)

theorem mass_sum {ι : Type} (a : Finset ι) (f : ι → Poly K) :
    d.mass (∑ i ∈ a, f i) ≤ ∑ i ∈ a, d.mass (f i) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i a hi h =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (d.mass_add _ _).trans (by gcongr)

theorem mass_mul (p q : Poly K) : d.mass (p*q) ≤ d.mass p*d.mass q := by
  rw [mul_def]
  unfold Finsupp.sum
  refine (d.mass_sum _ _).trans ?_
  conv_rhs => unfold mass Finsupp.sum; rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => (d.mass_sum _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [d.mass_single,d.cost_add,mul_mul_mul_comm (‖p.coeff i‖)]
  exact mul_le_mul_of_nonneg_right (norm_mul_le ..) (mul_nonneg (d.positive i).le (d.positive j).le)

theorem mass_pow [NormOneClass K] (p : Poly K) (n : ℕ) : d.mass (p^n) ≤ d.mass p^n := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [pow_succ,pow_succ]
    exact (d.mass_mul _ _).trans (mul_le_mul_of_nonneg_right h (d.nn _))

theorem mass_trim (n : ℕ) (p : Poly K) : d.mass (trim n p) ≤ d.mass p := by
  apply d.mono; intro i; rw [trim_coeff]; split <;> simp
theorem mass_axis (p : Poly K) : d.mass (axis p) ≤ d.mass p := by
  apply d.mono; intro i; rw [axis_coeff]; split <;> simp

theorem mass_tail (p : Poly K) : d.mass (tail p) ≤ d.mass p/d.x := by
  unfold tail
  rw [le_div_iff₀ d.hx]
  refine (mul_le_mul_of_nonneg_right (d.mass_sum _ _) d.hx.le).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  dsimp only
  split
  · rw [mass_zero,zero_mul]
    exact mul_nonneg (norm_nonneg _) (d.positive _).le
  rename_i h
  have e : d.cost i = d.cost (i.1-1,i.2)*d.x := by
    rw [← d.cost_x,← cost_add,show (i.1-1,i.2)+(1,0) = i by ext <;> simp; omega]
  rw [mass_single,mul_assoc,e]

theorem mass_inv [NormOneClass K] (p : Poly K) (n : ℕ) (h : d.mass p < 1) :
    d.mass (inv n p) ≤ 1/(1-d.mass p) := by
  refine (d.mass_sum _ _).trans ((Finset.sum_le_sum fun i _ => d.mass_pow p i).trans ?_)
  rw [le_div_iff₀ (sub_pos.mpr h)]
  linarith only [geom_sum_mul (d.mass p) n,pow_nonneg (d.nn p) n]

end Disk

end Series

end
end RKPilot.Physical.Finite
