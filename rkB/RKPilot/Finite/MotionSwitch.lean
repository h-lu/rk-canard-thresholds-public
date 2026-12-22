module
public import RKPilot.Finite.MotionOpening

/-! Bounds for the actual clipped step switch and the completion switch on affine arguments. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
open Circle
variable {w : Wing} {x y z : ℝ}

variable {j : ℝ → ℝ} {A d : ℝ}

theorem glue_both (x : ℝ) :
    |(expNegInvGlue x+expNegInvGlue (1-x))⁻¹| ≤ 10 := by
  have p := Real.smoothTransition.pos_denom x
  rw [abs_of_pos (inv_pos.mpr p),inv_le_iff_one_le_mul₀ p]
  rcases le_total (1/2) x with h|h
  · linarith only [glue_lower h, expNegInvGlue.nonneg (1-x)]
  linarith only [glue_lower (show 1/2 ≤ 1-x by linarith),expNegInvGlue.nonneg x]

theorem transition (h : Bound j A (10^9) 0) :
    Bound (fun t => Real.smoothTransition (j t)) 1 (10^12) (10^25) := by
  have i := glue_curve h
  have q := glue_curve ((Bound.real 1 (a := 1) (by norm_num)).sub h)
  have v := (i.add q).inv (Real.smoothTransition.pos_denom (j 0)).ne' (glue_both _)
  have e : ‖Real.smoothTransition (j 0)‖ ≤ 1 :=
    (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _)
  simp only [Real.smoothTransition,div_eq_mul_inv] at e ⊢
  exact ((i.mul v).revalue e).widen le_rfl (by norm_num) (by norm_num)

theorem smooth_factor (x : ℝ) (h : |d| ≤ 10^9) :
    Bound (fun t => opening (x+t*d)) 1 (10^12) (10^25) := by
  rw [opening_eq]
  exact transition ((Jet.line x d).bound (a := ‖x‖) le_rfl h norm_zero.le)

theorem envelope_bound {a b c e : ℝ} (h₁ : 1/100 ≤ b-a) (h₂ : 1/100 ≤ e-c) (x : ℝ)
    (h : |d| ≤ 10^7) :
    Bound (fun t => envelope a b c e (x+t*d)) 1 (2*10^12) (10^26) := by
  have f := smooth_factor ((x-a)/(b-a)) (d := d/(b-a)) (by
    have m : 0 < b-a := by linarith
    rw [abs_div,abs_of_pos m,div_le_iff₀ m]; linarith)
  have g := smooth_factor ((e-x)/(e-c)) (d := -d/(e-c)) (by
    have m : 0 < e-c := by linarith
    rw [abs_div,abs_neg,abs_of_pos m,div_le_iff₀ m]; linarith)
  have p : (fun t => envelope a b c e (x+t*d)) = (fun t =>
      opening ((x-a)/(b-a)+t*(d/(b-a)))*opening ((e-x)/(e-c)+t*(-d/(e-c)))) := by
    funext t; unfold envelope
    congr 2 <;> ring
  rw [p]
  exact (f.mul g).widen (by norm_num) (by norm_num) (by norm_num)

theorem switch_bound (x : ℝ) (h : |d| ≤ 10^7) :
    Bound (fun t => weight (x+t*d)) 1 (2*10^12) (10^26) := by
  have e := envelope_bound (a := -63/100) (b := -57/100) (c := -8/100) (e := -6/100)
    (by norm_num) (by norm_num) x h
  norm_num [weight,envelope,opening_eq] at e ⊢
  exact e

theorem gate_bound (x : ℝ) (h : |d| ≤ 1) :
    Bound (fun t => gate (x+t*d)) 1 200 (10^26) := by
  have i : Bound (fun t => gate (x+t*d)) 1 (2*10^12) (10^26) :=
    envelope_bound (by norm_num) (by norm_num) x (h.trans (by norm_num))
  refine ⟨i.smooth,i.value,deriv_bound i.jet.first ?_,i.second⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have p : 0 < t := ht
  rw [zero_mul,add_zero]
  have e := gate_diff (x+t*d) x
  rw [add_sub_cancel_left,abs_mul,abs_of_pos p] at e
  linarith only [p,e,mul_le_mul_of_nonneg_left h p.le]

theorem Bound.congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a b c : ℝ} (h : Bound f a b c) (e : g =ᶠ[𝓝 0] f) :
    Bound g a b c := (h.jet.congr e).bound h.value h.first h.second

end Motion

end
end RKPilot.Physical.Finite
