module
public import RKPilot.GeneralTableau.FlowGlobalResponseError
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The limiting Gaussian integral, its uniform tail, and the
integrability of the global error just obtained from the actual field. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric MeasureTheory Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open scoped Topology ContDiff
noncomputable section

def slopeCoefficient {ρ : Radii} (J : Data ρ) :=
  (J.1 3+2)*Real.sqrt (Real.pi/2)

def modelDensity (D z : ℝ) := modelKernel z*(2+4*D*z^2)

def errorDensity (U : Uniform) (K C Kf Df a z : ℝ) :=
  gaussianEnvelope U Kf z * integrandBudget U K C Kf Df a (1+z)

theorem polynomial_gaussian_integrable {b : ℝ} (bp : 0 < b) (p : Polynomial ℝ) :
    IntegrableOn (fun z : ℝ => Real.exp (-b*z^2)*p.eval z) (Ioi 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show (fun z : ℝ => Real.exp (-b*z^2)*(p+q).eval z) =
        (fun z => Real.exp (-b*z^2)*p.eval z)+(fun z => Real.exp (-b*z^2)*q.eval z) by
      funext z; simp only [Polynomial.eval_add,mul_add,Pi.add_apply]]
    exact hp.add hq
  | monomial n c =>
    have h := integrableOn_rpow_mul_exp_neg_mul_sq bp
      (s := (n:ℝ)) (by linarith only [Nat.cast_nonneg (α := ℝ) n])
    simp only [Real.rpow_natCast] at h
    unfold IntegrableOn
    simpa only [Polynomial.eval_monomial,mul_assoc,mul_left_comm,mul_comm] using h.const_mul c

/-- The entire error bound is a fixed polynomial times the inherited
Gaussian envelope, even outside the local weighted Taylor box. -/
theorem error_density_integrable (U : Uniform) (K C Kf Df a : ℝ) :
    IntegrableOn (errorDensity U K C Kf Df a) (Ioi 0) := by
  let t : Polynomial ℝ := 1+Polynomial.X
  let q := Polynomial.C (2*(1+K))*t^2+Polynomial.C (tubeBudget U)+
    Polynomial.C (detuningWidth U)+t+1
  let M := Polynomial.C 103*(Polynomial.C K*q^3+Polynomial.C C*t+1)
  let A := (8*M+64*M*(1+M+t)+160*M*t)+(24*M+64*M*(M*t+M+t)+160*M*M*t^2)+1
  let p := A*(1+t*(2+Polynomial.C (4*K)*t^2))+
    Polynomial.C (forcingBudget U Kf Df+2+4*K)*t^2*q*Polynomial.C (1/a)
  have eval (z : ℝ) : p.eval z = integrandBudget U K C Kf Df a (1+z) := by
    simp [p,A,M,q,t,integrandBudget,windowCoefficientBudget,responseCoreBudget,windowJetBudget,coreError,coreScale]
    ring
  have int := (polynomial_gaussian_integrable (b := 1/144) (by norm_num) p).const_mul
    (Real.exp (responseLoss U Kf*U.δ/2))
  have e : errorDensity U K C Kf Df a = fun z =>
      Real.exp (responseLoss U Kf*U.δ/2)*(Real.exp (-(1/144:ℝ)*z^2)*p.eval z) := by
    funext z
    rw [eval]
    unfold errorDensity gaussianEnvelope
    rw [show -(1/144:ℝ)*z^2 = -z^2/144 by ring]
    ring
  rw [e]
  exact int

theorem error_density_nonneg {U : Uniform} {K C Kf Df a z : ℝ}
    (kp : 0 ≤ K) (cp : 0 ≤ C) (lp : 0 ≤ Kf) (dp : 0 ≤ Df) (ap : 0 < a) (zp : 0 ≤ z) :
    0 ≤ errorDensity U K C Kf Df a z :=
  mul_nonneg (gaussianEnvelope_pos ..).le (integrandBudget_nonneg U kp cp lp dp ap (by linarith))

theorem model_density_integrable (D : ℝ) :
    IntegrableOn (modelDensity D) (Ioi 0) := by
  have h := polynomial_gaussian_integrable (b := 2) (by norm_num)
    (2+Polynomial.C (4*D)*Polynomial.X^2)
  change IntegrableOn (fun z => Real.exp (-2*z^2)*(2+4*D*z^2)) (Ioi 0)
  simpa [neg_mul] using h

theorem half_gaussian_second_moment :
    (∫ z in Ioi (0:ℝ), z^2*Real.exp (-2*z^2)) =
      (1/4:ℝ)*∫ z in Ioi (0:ℝ), Real.exp (-2*z^2) := by
  have zeroMoment := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 0) (b := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have secondMoment := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := 2)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [Real.rpow_zero,one_mul,Real.rpow_two,zero_add] at zeroMoment
  simp only [Real.rpow_two] at secondMoment
  rw [secondMoment,zeroMoment,show -((2:ℝ)+1)/2 = -1/2 + (-1) by ring,
    Real.rpow_add (by norm_num : 0 < (2:ℝ)),Real.rpow_neg_one,
    show ((2:ℝ)+1)/2 = 1/2 + 1 by ring,Real.Gamma_add_one (by norm_num)]
  ring

/-- The actual variation uses both signed half-Gaussians. The constant
moment gives 2 and the second moment gives D in the final coefficient. -/
theorem full_model_integral (D : ℝ) :
    2*(∫ z in Ioi (0:ℝ), modelDensity D z) = (D+2)*Real.sqrt (Real.pi/2) := by
  have h0 := (integrable_exp_neg_mul_sq (by norm_num : 0 < (2:ℝ))).integrableOn (s := Ioi 0)
  have h2 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 2) (s := 2) (by norm_num) (by norm_num)
  simp only [Real.rpow_two] at h2
  unfold modelDensity modelKernel
  simp_rw [show ∀ z : ℝ, Real.exp (-2*z^2)*(2+4*D*z^2) =
    2*Real.exp (-2*z^2)+(4*D)*(z^2*Real.exp (-2*z^2)) by intro z; ring]
  rw [integral_add (h0.const_mul 2) (h2.const_mul (4*D)),integral_const_mul,integral_const_mul,
    half_gaussian_second_moment,integral_gaussian_Ioi]
  ring

/-- Bounded first moment of the limiting density, used to retain a
linear-in-r estimate rather than just an unspecified o(1) tail. -/
def modelTailMoment (K z : ℝ) := modelKernel z*(z*(2+4*K*z^2))

def modelTailBudget (K : ℝ) := ∫ z in Ioi (0:ℝ), modelTailMoment K z

theorem model_tail_moment_integrable (K : ℝ) :
    IntegrableOn (modelTailMoment K) (Ioi 0) := by
  have h := polynomial_gaussian_integrable (b := 2) (by norm_num)
    (Polynomial.X*(2+Polynomial.C (4*K)*Polynomial.X^2))
  change IntegrableOn (fun z => Real.exp (-2*z^2)*(z*(2+4*K*z^2))) (Ioi 0)
  simpa [neg_mul] using h

theorem model_tail_moment_nonneg {K z : ℝ} (kp : 0 ≤ K) (zp : 0 ≤ z) :
    0 ≤ modelTailMoment K z := by unfold modelTailMoment modelKernel; positivity

theorem modelTailBudget_nonneg {K : ℝ} (kp : 0 ≤ K) : 0 ≤ modelTailBudget K :=
  setIntegral_nonneg measurableSet_Ioi (fun _ hz => model_tail_moment_nonneg kp hz.le)

theorem model_tail_error {D K Z : ℝ} (hD : |D| ≤ K) (Zp : 0 < Z) :
    |2*(∫ z in 0..Z, modelDensity D z)-(D+2)*Real.sqrt (Real.pi/2)| ≤
      2*modelTailBudget K/Z := by
  let m := modelTailMoment K
  have kp := (abs_nonneg _).trans hD
  have hi := model_density_integrable D
  have tail := intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi Zp.le))
  have bound (z : ℝ) (hz : z ∈ Ioi Z) : ‖modelDensity D z‖ ≤ (1/Z)*m z := by
    have zp : 0 ≤ z := Zp.le.trans hz.le
    have base : |2+4*D*z^2| ≤ 2+4*K*z^2 := by
      apply (abs_add_le ..).trans
      rw [show |(2:ℝ)| = 2 by norm_num,abs_mul,abs_mul,show |(4:ℝ)| = 4 by norm_num,
        abs_of_nonneg (sq_nonneg z)]
      nlinarith only [mul_le_mul_of_nonneg_right hD (sq_nonneg z)]
    have m0 : 0 ≤ 2+4*K*z^2 := by positivity
    have e : |2+4*D*z^2| ≤ z/Z*(2+4*K*z^2) :=
      base.trans (le_mul_of_one_le_left m0 ((le_div_iff₀ Zp).mpr (by linarith only [hz.le])))
    rw [Real.norm_eq_abs,modelDensity,abs_mul,abs_of_pos (show 0 < modelKernel z from Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left e (show 0 ≤ modelKernel z from (Real.exp_pos _).le)).trans_eq
      (by unfold m modelTailMoment; ring)
  have mi := model_tail_moment_integrable K
  have hb : IntegrableOn (fun z => (1/Z)*m z) (Ioi Z) :=
    (mi.mono_set (Ioi_subset_Ioi Zp.le)).const_mul _
  have e := MeasureTheory.norm_integral_le_of_norm_le hb
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall bound))
  rw [Real.norm_eq_abs,integral_const_mul] at e
  have comp : (∫ z in Ioi Z, m z) ≤ modelTailBudget K :=
    setIntegral_mono_set mi
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun _ hz => model_tail_moment_nonneg kp hz.le))
      (Eventually.of_forall fun z hz => (Ioi_subset_Ioi Zp.le) hz)
  have cap := e.trans (mul_le_mul_of_nonneg_left comp (one_div_pos.mpr Zp).le)
  rw [← full_model_integral D]
  rw [← tail,show 2*(∫ z in 0..Z, modelDensity D z)-
      2*((∫ z in 0..Z, modelDensity D z)+(∫ z in Ioi Z, modelDensity D z)) =
      -2*(∫ z in Ioi Z, modelDensity D z) by ring,abs_mul,show |(-2:ℝ)| = 2 by norm_num]
  exact (mul_le_mul_of_nonneg_left cap (by norm_num)).trans_eq (by ring)

/-- Integrate a pointwise error bound against one integrable positive
dominator on the whole half-line. The target interval is finite; no
global limit or measurability in r of the chosen graphs is needed. -/
theorem integrate_error_to_halfline {f g P : ℝ → ℝ} {r Z : ℝ}
    (rp : 0 ≤ r) (Zp : 0 ≤ Z)
    (fc : ContinuousOn f (Icc 0 Z)) (gc : ContinuousOn g (Icc 0 Z))
    (Pint : IntegrableOn P (Ioi 0)) (Pn : ∀ z ≥ 0, 0 ≤ P z)
    (error : ∀ z ∈ Icc 0 Z, |f z-g z| ≤ r*P z) :
    |(∫ z in 0..Z, f z)-(∫ z in 0..Z, g z)| ≤ r*(∫ z in Ioi (0:ℝ), P z) := by
  have fi : IntervalIntegrable f volume 0 Z := (show ContinuousOn f (uIcc 0 Z) by rwa [uIcc_of_le Zp]).intervalIntegrable
  have gi : IntervalIntegrable g volume 0 Z := (show ContinuousOn g (uIcc 0 Z) by rwa [uIcc_of_le Zp]).intervalIntegrable
  have inc : Ioc 0 Z ⊆ Ioi (0:ℝ) := Ioc_subset_Ioi_self
  have hi : IntegrableOn (fun z => r*P z) (Ioc 0 Z) := (Pint.mono_set inc).const_mul r
  have ae : ∀ᵐ z ∂volume.restrict (Ioc 0 Z), ‖f z-g z‖ ≤ r*P z :=
    (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun z hz => by
      simpa only [Real.norm_eq_abs] using error z ⟨hz.1.le,hz.2⟩)
  have est := MeasureTheory.norm_integral_le_of_norm_le hi ae
  rw [Real.norm_eq_abs,integral_const_mul] at est
  have comp := setIntegral_mono_set Pint
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz => Pn z hz.le))
    (Eventually.of_forall fun z hz => inc hz)
  rw [← intervalIntegral.integral_sub fi gi,intervalIntegral.integral_of_le Zp]
  exact est.trans (mul_le_mul_of_nonneg_left comp rp)

end
end RKPilot.SmallStep.CompactFold.FlowLimit
