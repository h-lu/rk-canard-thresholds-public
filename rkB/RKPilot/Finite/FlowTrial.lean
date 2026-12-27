module
public import RKPilot.Finite.LastSensitivity

/-! A first-order regular comparison curve on the last spatial arc. No asymptotic remainder is used in the endpoint test. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

open RKPilot.Enclosure LeanCert.Core

def leadingD (U : ℝ) := -(9/40)*(1+b/U^2)
def correction (U : ℝ) := 81/25600 * prey U * (45*U^2+26*U+4)/U^3
def correctionD (U : ℝ) := -(243/128000)*(75*U^4+43*U^2+28*U+4)/U^4
def trial (η U : ℝ) := leading U + η * correction U
def trialD (η U : ℝ) := leadingD U + η * correctionD U

variable {U x η p z : ℝ} {w : Wing}

theorem prey_deriv (U : ℝ) : HasDerivAt prey (2*(u-U)) U := by
  have hd := ((hasDerivAt_id' U).sub_const u).pow 2
  rw [show prey = fun U => 9/25 - (U-u)^2 by funext s; exact prey_eq s]
  convert hd.const_sub (9/25) using 1
  ring

theorem leading_deriv (hu : 0 < U) : HasDerivAt leading (leadingD U) U := by
  unfold leading
  convert ((prey_deriv U).const_mul (9/40)).fun_div (hasDerivAt_id' U) hu.ne' using 1
  unfold leadingD prey u b
  field_simp
  ring

theorem correction_deriv (hu : 0 < U) : HasDerivAt correction (correctionD U) U := by
  have h := hasDerivAt_id' U
  have hd := (((h.pow 2).const_mul 45).add (h.const_mul 26)).add_const 4
  have hn := ((prey_deriv U).const_mul (81/25600)).mul hd
  unfold correction
  convert hn.fun_div (h.pow 3) (pow_ne_zero _ hu.ne') using 1
  simp only [Pi.pow_apply,Pi.add_apply,Pi.mul_apply]
  unfold correctionD prey b u
  field_simp
  ring

theorem trial_deriv (η : ℝ) (hu : 0 < U) : HasDerivAt (trial η) (trialD η U) U :=
  (leading_deriv hu).add ((correction_deriv hu).const_mul η)

theorem source_deriv (w : Wing) (x : ℝ) : HasDerivAt (sourceU w) (-(w.sign*width)) x := by
  unfold sourceU
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (w.sign*width)).const_sub u

theorem trial_phase (w : Wing) (η : ℝ) (hx : x ∈ lastArc) :
    HasDerivAt (fun s => trial η (sourceU w s))
      (trialD η (sourceU w x) * (-(w.sign*width))) x :=
  (trial_deriv η (last_pos w hx)).comp x (source_deriv w x)

/-- The factor (U-u) in the first residual is exactly divisible.
In particular, the same identity is valid at the fold. -/
theorem cancel_first (w : Wing) (hx : x ∈ lastArc) :
    2 * distU x * correction (sourceU w x) =
      w.sign * pCenter * prey (sourceU w x) +
      ((9/20)*distU x / sourceU w x + w.sign * leadingD (sourceU w x)) *
        leading (sourceU w x) := by
  have hu := last_pos w hx
  have hh : distU x = w.sign * (sourceU w x-u) := by
    rw [source_eq,add_sub_cancel_left,← mul_assoc,sign_sq,one_mul]
  rw [hh]
  unfold correction leading leadingD
  field_simp
  unfold u b
  ring

def normalTerm (w : Wing) (η p x : ℝ) :=
  tilt w η p x + w.sign * trialD η (sourceU w x)
def trialError (w : Wing) (η p x : ℝ) :=
  η * (normalTerm w η p x * correction (sourceU w x) +
    w.sign * (p + correctionD (sourceU w x)) * leading (sourceU w x))
def trialResidual (w : Wing) (η p x : ℝ) :=
  w.sign * (p-pCenter) * prey (sourceU w x) + trialError w η p x

theorem raw_trial (w : Wing) (he : η ∈ slowBox) (p : ℝ) (hx : x ∈ lastArc)
    (hz : z ∈ lastBand) :
    rawRate w η p x z - trialD η (sourceU w x) * (-(w.sign*width)) =
      width / z * ((normalTerm w η p x - 2*distU x/η) *
        (z - trial η (sourceU w x)) + trialResidual w η p x) := by
  have ep := slow_pos he
  have zp := last_height hz
  rw [rawRate,recenter]
  have ce := cancel_first w hx
  apply mul_right_cancel₀ (mul_pos ep zp).ne'
  rw [sub_mul,div_mul_cancel₀ _ (mul_pos ep zp).ne',mul_comm η z,
    ← mul_assoc (width / z * _) z, mul_right_comm (width / z) _ z,div_mul_cancel₀ _ zp.ne']
  rw [mul_assoc width _ η,add_mul _ (trialResidual ..) η,
    mul_right_comm (normalTerm .. - _) _ η,sub_mul (normalTerm ..),div_mul_cancel₀ _ ep.ne']
  unfold trialResidual trialError normalTerm trial trialD tilt
  linear_combination (norm := ring) -width * η * ce

theorem trial_boxes (w : Wing) (hx : x ∈ lastArc) :
    leadingD (sourceU w x) ∈ box (-1) 0 ∧
    correction (sourceU w x) ∈ box 0 1 ∧
    correctionD (sourceU w x) ∈ box (-6) 0 := by
  have hu := last_source w hx
  have hf := last_prey w hx
  unfold leadingD correction correctionD b
  simp only [show ∀ t : ℝ, t^4 = t*t*t*t by intro;ring,
    show ∀ t : ℝ, t^3 = t*t*t by intro;ring,sq]
  exact ⟨by flow_bound,by flow_bound,by flow_bound⟩

theorem trial_range (w : Wing) (he : η ∈ slowBox) (hx : x ∈ lastArc) :
    trial η (sourceU w x) ∈ Icc (16/100) (25/100) := by
  have hh := last_leading w hx
  have hc := (trial_boxes w hx).2.1
  have ee := slow_rat he
  have t : trial η (sourceU w x) ∈ box (16/100) (25/100) := by unfold trial; flow_bound
  norm_num [box,IntervalRat.mem_def] at t
  norm_num
  exact t

theorem normal_range (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hx : x ∈ lastArc) :
    normalTerm w η p x ∈ box (-2) 2 := by
  have h := last_tilt w he hp hx
  obtain ⟨hd,_,hc⟩ := trial_boxes w hx
  have hw := sign_mem w
  have ee := slow_rat he
  unfold normalTerm trialD
  flow_bound

theorem trial_error (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hx : x ∈ lastArc) :
    |trialError w η p x| ≤ 1/20000 := by
  have hn := normal_range w he hp hx
  have hl := last_leading w hx
  obtain ⟨_,hc,hd⟩ := trial_boxes w hx
  have hw := sign_mem w
  have ee := slow_rat he
  have pp := p_rat hp
  have h : trialError w η p x ∈ box (-1/20000) (1/20000) := by
    unfold trialError
    flow_bound
  rw [abs_le]
  norm_num [box,IntervalRat.mem_def] at h ⊢
  exact h

end
end RKPilot.Physical.Finite
