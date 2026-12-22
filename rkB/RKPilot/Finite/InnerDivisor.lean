module
public import RKPilot.Finite.InnerEstimates

/-! Second divided differences of the low polynomial, bounded directly by two finite geometric sums. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

variable {a : Knobs} {p q : P} {v w : Vector ℂ} {i : Stage} {r : ℝ}

variable {d e : P}
structure Tiny (d : P) : Prop where
  shift : mass d ≤ 17/10^7

namespace Tiny
variable (u : Tiny d) (z : Tiny e)
include u
theorem inflated (k : ℕ) (h : k ≤ 40) :
    mass ((X+d)^k) ≤ (102/100)*small.x^k := by
  have l := small.nn d
  refine (small.power (small.add small.mass_X.le (le_refl (mass d))) k).trans ?_
  have v : 1 ≤ 102/100*(1-(k:ℝ)*mass d/small.x) := by
    have g : (k:ℝ)*mass d ≤ 40*(17/10^7) :=
      mul_le_mul (by exact_mod_cast h) u.shift l (by norm_num)
    rw [show small.x = 1/160 from rfl]
    linarith only [g]
  have := small.hx
  calc
    _ ≤ (102/100*(1-(k:ℝ)*mass d/small.x))*(small.x+mass d)^k :=
      le_mul_of_one_le_left (pow_nonneg (add_nonneg this.le l) _) v
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Disk.inflated this l k) (by norm_num)

theorem block40 (i : Series.Index) (h : i.1 ≤ 40) :
    mass (block d i) ≤ 6528*small.cost i := by
  have e : (102/100)*(1-40*small.mass d/small.x) ≥ 1 := by
    rw [show small.x = 1/160 from rfl]
    have := u.shift
    unfold mass at this
    linarith
  exact (small.mass_block i (a := 40) (by exact_mod_cast h)
    (by norm_num : (0:ℝ) < 102/100) e).trans (by norm_num [small])

theorem low_diff (h : Short 24 p) (l : mass p ≤ 55/1000) :
    mass (diff p d) ≤ 216 := by
  have e : (102/100)*(1-24*small.mass d/small.x) ≥ 1 := by
    rw [show small.x = 1/160 from rfl]
    have := u.shift
    unfold mass at this
    linarith
  exact (small.mass_diff (p := p) (a := 24) (fun i hi => by exact_mod_cast h i hi)
    (by norm_num) e).trans ((mul_le_mul_of_nonneg_left l
      (by norm_num [small])).trans (by norm_num [small]))

include z
theorem powers (k : ℕ) (h : k ≤ 24) :
    mass ((X+d)^k-(X+e)^k) ≤ 26*160*small.x^k*mass (d-e) := by
  rw [← geom_sum₂_mul,add_sub_add_left_eq_sub]
  refine small.mul ?_ le_rfl
  refine (small.mass_sum _ _).trans ?_
  have t := small.hx
  calc
    _ ≤ ∑ _j ∈ Finset.range k, (102/100)^2*160*small.x^k := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_range] at hj
      refine (small.mul (u.inflated j (by omega)) (z.inflated (k-1-j) (by omega))).trans ?_
      rw [mul_mul_mul_comm,← pow_add,← sq,show j+(k-1-j) = k-1 by omega,
        show small.x^k = small.x^(k-1)*small.x from by rw [← pow_succ,Nat.sub_add_cancel
          (by omega)]]
      norm_num [small]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc]
      have j : (k:ℝ) ≤ 24 := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem blocks (i : Series.Index) (l : i.1 ≤ 24) :
    mass (block d i-block e i) ≤ 16*10^6*mass (d-e)*small.cost i := by
  rw [block,block,← mul_sub,← Finset.sum_sub_distrib]
  have v := small.nn (d-e)
  have t := small.hx
  have s' := small.hs
  have h : small.mass (∑ j ∈ Finset.range i.1,
      ((X+d)^j*X^(i.1-1-j)-(X+e)^j*X^(i.1-1-j))) ≤
      16*10^6*mass (d-e)*small.x^i.1 := by
    refine (small.mass_sum _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range i.1, 26*160*160*mass (d-e)*small.x^i.1 := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_range] at hj
        rw [← sub_mul]
        refine (small.mul (u.powers z j (by omega)) (small.power small.mass_X.le _)).trans ?_
        rw [mul_right_comm _ (mass _),mul_assoc _ (small.x^j),← pow_add,
          show j+(i.1-1-j) = i.1-1 by omega,
          show small.x^i.1 = small.x^(i.1-1)*small.x from by
            rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
        rw [show small.x = 1/160 from rfl]
        exact le_of_eq (by ring)
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,← mul_assoc]
        have j : (i.1:ℝ) ≤ 24 := by exact_mod_cast l
        have : 0 ≤ mass (d-e) := v
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) this)
          (by positivity)
  exact (small.mul (small.power small.mass_S.le _) h).trans
    (by unfold Disk.cost; exact le_of_eq (by ring))

theorem change (l : Short 24 p) (h : mass p ≤ 55/1000) :
    mass (diff p d-diff p e) ≤ 880000*mass (d-e) := by
  unfold diff Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  refine (small.mass_sum _ _).trans ?_
  calc
    _ ≤ 16*10^6*mass (d-e)*mass p := by
      conv_rhs => arg 2; unfold mass Disk.mass Finsupp.sum
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      rw [← mul_sub]
      exact (small.mul (small.mass_C _).le (u.blocks z i (l i hi))).trans
        (le_of_eq (by ring))
    _ ≤ _ := (mul_le_mul_of_nonneg_left h
      (mul_nonneg (by norm_num) (show 0 ≤ mass (d-e) from small.nn _))).trans (by linarith)

end Tiny

end Inner

end
end RKPilot.Physical.Finite
