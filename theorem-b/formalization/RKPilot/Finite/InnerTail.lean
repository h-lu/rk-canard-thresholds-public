module
public import RKPilot.Finite.InnerDivisor

/-! The divided difference of the error has a uniformly small high spatial tail on the smaller disk. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

variable {a : Knobs} {p q : P} {v w : Vector ℂ} {i : Stage} {r : ℝ}

namespace Tiny
variable {d : P} (u : Tiny d)
include u

theorem far (i : Series.Index) (h : 40 ≤ i.1) (j : i.1 ≤ 1200) :
    mass (block d i) ≤ (1/10^42)*disk.cost i := by
  have e : 2*(1-1200*small.mass d/small.x) ≥ 1 := by
    rw [show small.x = 1/160 from rfl]
    have := u.shift
    unfold mass at this
    linarith
  refine (small.mass_block i (a := 1200) (by exact_mod_cast j) (by norm_num) e).trans ?_
  have l : small.cost i ≤ (1/16:ℝ)^40*disk.cost i := by
    have j := small.hs
    have k := disk.hx
    rw [Disk.cost,show small.x = (1/16)*disk.x by norm_num [small,disk],
      mul_pow,mul_assoc,Disk.cost]
    exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
      (by gcongr; norm_num [small,disk]) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left l (by norm_num [small])).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num [small]) (disk.positive i).le

theorem sum_tail (l : Low depth p) (h : Short 24 q) :
    mass (diff (p-q) d) ≤ 6528*mass (p-q)+(1/10^42)*disk.mass p := by
  let s := (p-q).coeff.support ∪ p.coeff.support
  have f : diff (p-q) d = ∑ i ∈ s, C ((p-q).coeff i)*block d i :=
    Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (by simp)
  rw [f]
  refine (small.mass_sum _ _).trans ?_
  rw [mass,small.on_support s Finset.subset_union_left,disk.on_support s Finset.subset_union_right,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases y : i.1 ≤ 40
  · exact (small.mul (small.mass_C _).le (u.block40 i y)).trans
      ((le_of_eq (by ring : ‖(p-q).coeff i‖ * (6528*small.cost i) =
        6528*(‖(p-q).coeff i‖ * small.cost i))).trans (le_add_of_nonneg_right
          (mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (disk.positive _).le))))
  have z : q.coeff i = 0 := Finsupp.notMem_support_iff.mp (fun b => by have := h i b; omega)
  rw [coeff_sub,Finsupp.sub_apply,z,sub_zero]
  by_cases w : i.1 ≤ 1200
  · exact (small.mul (small.mass_C _).le (u.far i (by omega) w)).trans
      ((le_of_eq (by ring : ‖p.coeff i‖ * (1/10^42*disk.cost i) =
        1/10^42*(‖p.coeff i‖ * disk.cost i))).trans (le_add_of_nonneg_left
          (mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (small.positive _).le))))
  simp [l i (by unfold depth grade; omega)]

end Tiny

end Inner

end
end RKPilot.Physical.Finite
