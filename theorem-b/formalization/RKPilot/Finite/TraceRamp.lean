module
public import RKPilot.Finite.TraceDecay

/-! Positive mass of the original switch on the interior comparison interval. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Transfer
open Higher
variable {w : Wing} {η p x a b : ℝ}

theorem ramp_d (x : ℝ) : HasDerivAt rampUp (deriv rampUp x) x :=
  (ramp_smooth.differentiable (by norm_num) x).hasDerivAt

theorem ramp_pos (x : ℝ) : 0 ≤ deriv rampUp x := by
  have c : ContDiff ℝ 2 opening := by rw [opening_eq]; exact Real.smoothTransition.contDiff
  have d := (c.differentiable (by norm_num) ((x-riseStart)/(crest-riseStart))).hasDerivAt
  have r := d.comp x (((hasDerivAt_id' x).sub_const riseStart).div_const (crest-riseStart))
  have a : rampUp = opening ∘ (fun x : ℝ => (x-riseStart)/(crest-riseStart)) := by
    rw [opening_eq]
    rfl
  rw [a,r.deriv]
  exact mul_nonneg (Circle.opening_slope _).1 (by norm_num [crest,riseStart])

theorem ramp_off (h : crest ≤ x) : deriv rampUp x = 0 := by
  apply IsLocalMax.deriv_eq_zero
  exact Eventually.of_forall (fun y => by
    change rampUp y ≤ rampUp x
    rw [ramp_one h]
    exact Real.smoothTransition.le_one _)

theorem ramp_mass : 1/10^10 ≤ rampUp partR - rampUp partL := by
  have e1 : (1:ℝ)/10^8 ≤ Real.exp (-15) := by
    have a : -((23:ℕ)*Real.log 2) ≤ -15 := by norm_num; linarith only [Real.log_two_gt_d9]
    refine le_trans ?_ (Real.exp_le_exp.mpr a)
    rw [exp_pow 23]
    norm_num
  have e2 : Real.exp (-30) ≤ (1:ℝ)/10^12 := by
    have a : -(30:ℝ) ≤ -((42:ℕ)*Real.log 2) := by norm_num; linarith only [Real.log_two_lt_d9]
    refine (Real.exp_le_exp.mpr a).trans ?_
    rw [exp_pow 42]
    norm_num
  have e3 : Real.exp (-(15/14)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have e4 : 1/16 ≤ Real.exp (-(30/29)) := by
    have a : -((4:ℕ)*Real.log 2) ≤ -(30/29) := by norm_num; linarith only [Real.log_two_gt_d9]
    refine le_trans ?_ (Real.exp_le_exp.mpr a)
    rw [exp_pow 4]
    norm_num
  have l : rampUp partL ≤ 1-1/10^9 := by
    unfold rampUp
    rw [← opening_eq]
    norm_num [opening,partL,riseStart,crest]
    rw [div_le_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))]
    linarith only [e1,e3]
  have r : 1-1/10^10 ≤ rampUp partR := by
    unfold rampUp
    rw [← opening_eq]
    norm_num [opening,partR,riseStart,crest]
    rw [le_div_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))]
    linarith only [e2,e4]
  linarith only [l,r]

end Transfer

end Trace

end
end RKPilot.Physical.Finite
