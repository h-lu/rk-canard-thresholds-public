module
public import RKPilot.Finite.MotionRaw

/-! Derivative bounds for the flat transition, including both endpoints. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff

open Polynomial
variable {x y : ℝ}

theorem glue_first (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹^2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

theorem glue_second (x : ℝ) :
    HasDerivAt (deriv expNegInvGlue)
      ((x⁻¹^4-2*x⁻¹^3)*expNegInvGlue x) x := by
  have v := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (X^2) x
  simp only [eval_mul,eval_pow,eval_X,eval_sub,derivative_X_pow,Nat.cast_ofNat,eval_C] at v
  have m := funext fun x => (glue_first x).deriv
  rw [m]
  exact v.congr_deriv (by ring)

theorem glue_pow (x : ℝ) (n : ℕ) (hn : 0 < n) :
    |x⁻¹^n*expNegInvGlue x| ≤ (n:ℝ)^n := by
  rcases le_or_gt x 0 with h|h
  · rw [expNegInvGlue.zero_of_nonpos h,mul_zero,abs_zero]; positivity
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have e : x⁻¹ ≤ n*Real.exp (x⁻¹/n) := by
    have j := Real.add_one_le_exp (x⁻¹/n)
    rw [← div_le_iff₀' p]; linarith only [j]
  have k := pow_le_pow_left₀ (inv_pos.mpr h).le e n
  rw [mul_pow,← Real.exp_nat_mul,mul_div_cancel₀ _ p.ne'] at k
  rw [expNegInvGlue,ite_eq_right h.not_ge,Real.exp_neg,abs_of_pos (by positivity),
    ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  exact k

theorem glue_curve {j : ℝ → ℝ} {A B C : ℝ} (h : Bound j A B C) :
    Bound (fun t => expNegInvGlue (j t)) 1 (4*B) (310*B^2+4*C) := by
  have i (x : ℝ) : |deriv expNegInvGlue x| ≤ 4 := by
    rw [(glue_first x).deriv]
    exact (glue_pow x 2 (by decide)).trans (by norm_num)
  have l (x : ℝ) : |deriv (deriv expNegInvGlue) x| ≤ 310 := by
    rw [(glue_second x).deriv,sub_mul,mul_assoc 2]
    refine (abs_sub ..).trans ?_
    rw [abs_mul 2,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have a := glue_pow x 4 (by decide)
    have b := glue_pow x 3 (by decide)
    exact (add_le_add a (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2))).trans (by norm_num)
  have s : ContDiff ℝ 2 expNegInvGlue := expNegInvGlue.contDiff
  have a := h.jet
  have m := ((glue_second (j 0)).comp 0 a.first).mul a.second
  have d := (glue_first (j 0)).comp 0 a.first
  have e : deriv (fun t => expNegInvGlue (j t)) =ᶠ[𝓝 0] (fun t => deriv expNegInvGlue (j t)*deriv j t) := by
    filter_upwards [h.smooth.eventually (by decide)] with t ht
    exact (((s.differentiable (by decide)) _).hasDerivAt.comp t
      (ht.differentiableAt (by decide)).hasDerivAt).deriv
  have v := m.congr_of_eventuallyEq e
  refine ⟨s.contDiffAt.comp _ h.smooth,?_,?_,?_⟩
  · rw [Real.norm_eq_abs,abs_of_nonneg (expNegInvGlue.nonneg _)]
    unfold expNegInvGlue
    split
    · norm_num
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (by linarith)))
  · change ‖deriv (expNegInvGlue ∘ j) 0‖ ≤ _
    rw [d.deriv,Real.norm_eq_abs,abs_mul]
    have g := i (j 0)
    rw [(glue_first _).deriv] at g
    exact mul_le_mul g h.first (abs_nonneg _) (by norm_num)
  have f := l (j 0)
  rw [(glue_second _).deriv] at f
  rw [v.deriv,Real.norm_eq_abs]
  refine (abs_add_le ..).trans ?_
  simp only [Function.comp_apply,abs_mul] at *
  rw [sq,← mul_assoc]
  exact add_le_add (mul_le_mul (mul_le_mul f h.first (abs_nonneg _) (by norm_num)) h.first
    (abs_nonneg _) (by have := h.pos.2.1; positivity))
    (mul_le_mul (i _) h.second (abs_nonneg _) (by norm_num))

theorem glue_lower (h : 1/2 ≤ x) : 1/10 ≤ expNegInvGlue x := by
  have p : 0 < x := by linarith
  rw [expNegInvGlue,ite_eq_right p.not_ge,Real.exp_neg,one_div,inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
  have a : x⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ p]; linarith
  refine (Real.exp_le_exp.mpr a).trans ?_
  rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
  have l : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  exact (mul_le_mul l l (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

end Motion

end
end RKPilot.Physical.Finite
