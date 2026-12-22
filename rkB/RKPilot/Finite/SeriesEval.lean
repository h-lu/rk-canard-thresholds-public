module
public import RKPilot.Finite.SeriesEnvelope
public import RKPilot.Finite.SeriesNaturality

/-! Evaluation, the exact divided-difference identity, and a uniform smallness estimate for a discarded polynomial. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra
variable {K L : Type} [CommRing K] [CommRing L] {p q u v : Poly K} {n m : ℕ}

def valueMon (x s : K) : Multiplicative Index →* K where
  toFun i := x^i.toAdd.1 * s^i.toAdd.2
  map_one' := by simp
  map_mul' := by
    intro i j
    change x^(i.toAdd.1+j.toAdd.1)*s^(i.toAdd.2+j.toAdd.2) = _
    rw [pow_add,pow_add]; ring

def atPoint (x s : K) : Poly K →+* K :=
  (AddMonoidAlgebra.lift K K Index (valueMon x s)).toRingHom

@[simp] theorem at_single (x s : K) (i : Index) (a : K) :
    atPoint x s (single i a) = a*(x^i.1*s^i.2) := by
  simp [atPoint,lift_single,valueMon]

theorem at_sum (x s : K) (p : Poly K) : atPoint x s p =
    ∑ i ∈ p.coeff.support, p.coeff i * (x^i.1 * s^i.2) := by
  conv_lhs => rw [← combine p]
  simp

@[simp] theorem at_X (x s : K) : atPoint x s X = x := by simp [X]
@[simp] theorem at_S (x s : K) : atPoint x s S = s := by simp [S]
@[simp] theorem at_C (x s a : K) : atPoint x s (C a) = a := by simp [C]

theorem at_lift (f : K →+* L) (x s : K) (p : Poly K) :
    atPoint (f x) (f s) (lift f p) = f (atPoint x s p) := by
  induction p using induction_linear with
  | zero => simp
  | add p q a b => simp [a,b]
  | single i r => simp [lift]

theorem at_axis (p : Poly K) (x s : K) : atPoint x s (axis p) = atPoint 0 s p := by
  induction p using induction_linear with
  | zero => simp
  | add p q a b => simp [axis_add,a,b]
  | single i r =>
    rw [axis_single]
    split
    · rename_i h; simp [h]
    rename_i h; simp [zero_pow h]

theorem at_difference (p d : Poly K) (x s : K) :
    atPoint (x+atPoint x s d) s p - atPoint x s p =
      atPoint x s (diff p d)*atPoint x s d := by
  induction p using induction_linear with
  | zero => simp [diff]
  | add p q a b => rw [diff_add,map_add,map_add,map_add,add_mul,← a,← b]; ring
  | single i c =>
    simp only [at_single,diff_single,block,map_mul,map_sum,map_pow,map_add,at_X,at_S,at_C]
    have h := geom_sum₂_mul (x+atPoint x s d) x i.1
    rw [add_sub_cancel_left] at h
    rw [mul_assoc c (s^i.2*_ : K),mul_assoc (s^i.2),h]
    ring

namespace Disk
variable {R : Type} [NormedCommRing R] [NormOneClass R] {x s : R} {d : Disk} {t : ℝ}

theorem eval_estimate {p : Poly R} (_a : 0 ≤ t)
    (e : ∀ i ∈ p.coeff.support, ‖x‖^i.1*‖s‖^i.2 ≤ t*d.cost i) :
    ‖atPoint x s p‖ ≤ t*d.mass p := by
  rw [at_sum]
  refine (norm_sum_le _ _).trans ?_
  unfold mass Finsupp.sum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  refine (norm_mul_le ..).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_mul_le ..).trans ((mul_le_mul (norm_pow_le _ _) (norm_pow_le _ _)
    (norm_nonneg _) (by positivity)).trans (e i hi))

theorem eval_le (p : Poly R) (h : ‖x‖ ≤ d.x) (b : ‖s‖ ≤ d.s) :
    ‖atPoint x s p‖ ≤ d.mass p := by
  rw [← one_mul (d.mass p)]
  apply eval_estimate (by norm_num)
  intro i _
  rw [one_mul,cost]
  have := d.hx
  gcongr

theorem discard {p : Poly R} (en : High n p) (h : ‖x‖ ≤ t^10*d.x) (b : ‖s‖ ≤ t^21*d.s)
    (v : t ∈ Icc (0:ℝ) 1) : ‖atPoint x s p‖ ≤ t^n*d.mass p := by
  apply eval_estimate (pow_nonneg v.1 _)
  intro i hi
  have y := high_iff.mp en i hi
  have r := d.hx
  have a := v.1
  calc
    _ ≤ (t^10*d.x)^i.1*(t^21*d.s)^i.2 := by gcongr
    _ = t^(grade i)*d.cost i := by simp only [mul_pow,grade,cost,pow_add,pow_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one a v.2 y) (d.positive i).le

end Disk

end Series

end
end RKPilot.Physical.Finite
