module
public import RKPilot.GeneralTableau.FlowValueGlobal

/-! Integrate the leading value polynomial, not just its detuning
derivative. The fourth Gaussian moment is needed when the leading
parabola is subtracted without any critical-curve straightening. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric MeasureTheory Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open scoped Topology ContDiff
noncomputable section

theorem value_error_density_integrable (U : Uniform) (d K C M a : ℝ) :
    IntegrableOn (valueErrorDensity U d K C M a) (Ioi 0) := by
  let t : Polynomial ℝ := 1+Polynomial.X
  let Q := Polynomial.C (2*(1+K))*t^2+Polynomial.C (tubeBudget U)+
    Polynomial.C (detuningWidth U)+t+1
  let V := Polynomial.C 103*(Polynomial.C K*Q^3+Polynomial.C C*t+1)
  let q := Q+V+t^2+1
  let P := Polynomial.C (detuningWidth U)+Polynomial.C M*(2*t^2+2)+
    2*t^2*Polynomial.C M*(2*t^2+2+Polynomial.C (detuningWidth U))
  let A := 16*V*(2*t*V+P)+8*((Polynomial.C M+2*Polynomial.C M*t^2)*V+
    Polynomial.C M*q^3+2*t*Polynomial.C M*q^4)
  let B := Polynomial.C (8*valueSlowBudget U d M)+2*t+4*t*(Polynomial.C d+t^2+1)+2*P
  let p := A+B*(q*Polynomial.C (1/a))^4
  have eq (z : ℝ) : p.eval z = valueGlobalBudget U d K C M a (1+z) := by
    simp [p,A,B,P,q,V,Q,t,valueGlobalBudget,valueLocalBudget,valueCoarseBudget,
      valueModelBudget,valueScale,windowJetBudget,coreError,coreScale,div_eq_mul_inv]
  change IntegrableOn (fun z => Real.exp (-2*z^2)*valueGlobalBudget U d K C M a (1+z)) (Ioi 0)
  simp_rw [← eq]
  exact polynomial_gaussian_integrable (b := 2) (by norm_num) p

def valueDensity {ρ : Radii} (J : Data ρ) (L z : ℝ) :=
  modelKernel z*valuePolynomial J L z

theorem value_density_integrable {ρ : Radii} (J : Data ρ) (L : ℝ) :
    IntegrableOn (valueDensity J L) (Ioi 0) := by
  let X : Polynomial ℝ := Polynomial.X
  let q := X^2-Polynomial.C (1/2:ℝ)
  let p := Polynomial.C (-L)+Polynomial.C (J.1 4)*X^2+Polynomial.C (J.1 5)*q+
    Polynomial.C (J.1 6)-2*X^2*(Polynomial.C (J.1 0)*X^2+Polynomial.C (J.1 1)*q+
      Polynomial.C (J.1 2)+Polynomial.C (J.1 3*L))
  have e (z : ℝ) : p.eval z = valuePolynomial J L z := by simp [p,X,q,valuePolynomial,foldParabola]
  unfold valueDensity modelKernel
  simp_rw [← e]
  exact polynomial_gaussian_integrable (b := 2) (by norm_num) p

theorem model_value_density_integrable {ρ : Radii} (J : Data ρ) (w : Wing) (L : ℝ) :
    IntegrableOn (fun z => modelKernel z*modelValueForcing J w L z) (Ioi 0) := by
  have e : (fun z => modelKernel z*modelValueForcing J w L z) =
      (fun z => (2*outward w)*valueDensity J L z) := by
    funext z
    unfold valueDensity modelValueForcing
    ring
  rw [e]
  exact (value_density_integrable J L).const_mul _

private theorem rpow_four (x : ℝ) : x^(4:ℝ) = x^(4:ℕ) := by
  simpa only [Nat.cast_ofNat] using Real.rpow_natCast x 4

theorem half_gaussian_fourth_moment :
    (∫ z in Ioi (0:ℝ), z^4*Real.exp (-2*z^2)) =
      (3/16:ℝ)*∫ z in Ioi (0:ℝ), Real.exp (-2*z^2) := by
  have m2 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have m4 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 4) (b := 2)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [Real.rpow_two] at m2 m4
  simp_rw [rpow_four] at m4
  have eq : (∫ z in Ioi (0:ℝ), z^4*Real.exp (-2*z^2)) =
      (3/4:ℝ)*∫ z in Ioi (0:ℝ), z^2*Real.exp (-2*z^2) := by
    rw [m4,m2,show -((4:ℝ)+1)/2 = -((2:ℝ)+1)/2 + (-1) by ring,
      Real.rpow_add (by norm_num : 0 < (2:ℝ)),Real.rpow_neg_one,
      show ((4:ℝ)+1)/2 = ((2:ℝ)+1)/2 + 1 by ring, Real.Gamma_add_one (by norm_num)]
    ring
  rw [eq,half_gaussian_second_moment]
  ring

/-- The original center is obtained by integrating the entire leading
value polynomial of the original field, including the fast denominator
contribution. The factor -4 is the signed repelling-minus-attracting
two-wing value integral. -/
theorem full_model_value_integral {ρ : Radii} (J : Data ρ) (L : ℝ)
    (hD : J.1 3+2 ≠ 0) :
    -4*(∫ z in Ioi (0:ℝ), valueDensity J L z) = slopeCoefficient J*(L-center J) := by
  let a₀ := -L-J.1 5/2+J.1 6
  let a₂ := J.1 4+J.1 5+J.1 1-2*J.1 2-2*J.1 3*L
  let a₄ := -2*(J.1 0+J.1 1)
  have h0 := (integrable_exp_neg_mul_sq (by norm_num : 0 < (2:ℝ))).integrableOn (s := Ioi 0)
  have h2 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 2) (s := 2) (by norm_num) (by norm_num)
  have h4 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 2) (s := 4) (by norm_num) (by norm_num)
  simp only [Real.rpow_two] at h2
  simp_rw [rpow_four] at h4
  have eq : valueDensity J L = fun z =>
      (a₀*Real.exp (-2*z^2)+a₂*(z^2*Real.exp (-2*z^2)))+a₄*(z^4*Real.exp (-2*z^2)) := by
    funext z
    unfold valueDensity valuePolynomial foldParabola modelKernel a₀ a₂ a₄
    ring
  have i02 := integral_add (h0.const_mul a₀) (h2.const_mul a₂)
  have i024 := integral_add ((h0.const_mul a₀).add (h2.const_mul a₂)) (h4.const_mul a₄)
  simp only [Pi.add_apply] at i024
  rw [eq,i024,i02,integral_const_mul,integral_const_mul,integral_const_mul,
    half_gaussian_fourth_moment,half_gaussian_second_moment,integral_gaussian_Ioi]
  unfold slopeCoefficient center a₀ a₂ a₄
  field_simp [hD]
  ring

theorem half_model_value_integral {ρ : Radii} (J : Data ρ) (w : Wing) (L : ℝ)
    (hD : J.1 3+2 ≠ 0) :
    -(∫ z in Ioi (0:ℝ), modelKernel z*modelValueForcing J w L z) =
      outward w*(slopeCoefficient J*(L-center J)/2) := by
  have e : (fun z => modelKernel z*modelValueForcing J w L z) =
      (fun z => (2*outward w)*valueDensity J L z) := by
    funext z
    unfold valueDensity modelValueForcing
    ring
  rw [e,integral_const_mul]
  have b := congrArg (fun s => outward w*s) (full_model_value_integral J L hD)
  linarith only [b]

def valueTailMoment (U : Uniform) (M z : ℝ) :=
  modelKernel z*(2*z*valueModelBudget U M z)

def valueTailBudget (U : Uniform) (M : ℝ) := ∫ z in Ioi (0:ℝ), valueTailMoment U M z

theorem value_tail_moment_integrable (U : Uniform) (M : ℝ) :
    IntegrableOn (valueTailMoment U M) (Ioi 0) := by
  let X : Polynomial ℝ := Polynomial.X
  let p := 2*X*(Polynomial.C (detuningWidth U)+Polynomial.C M*(2*X^2+2)+
    2*X^2*Polynomial.C M*(2*X^2+2+Polynomial.C (detuningWidth U)))
  have e (z : ℝ) : p.eval z = 2*z*valueModelBudget U M z := by
    simp only [p,X,valueModelBudget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_ofNat]
  unfold valueTailMoment modelKernel
  simp_rw [← e]
  exact polynomial_gaussian_integrable (b := 2) (by norm_num) p

theorem value_tail_moment_nonneg {U : Uniform} {M z : ℝ} (mp : 0 ≤ M) (zp : 0 ≤ z) :
    0 ≤ valueTailMoment U M z := by
  unfold valueTailMoment
  have := valueModelBudget_nonneg U mp zp
  exact mul_nonneg (Real.exp_pos _).le (by positivity)

theorem valueTailBudget_nonneg {U : Uniform} {M : ℝ} (mp : 0 ≤ M) :
    0 ≤ valueTailBudget U M :=
  setIntegral_nonneg measurableSet_Ioi (fun _ hz => value_tail_moment_nonneg mp hz.le)

/-- Keep the omitted half-line tail as a true uniform first-moment
bound, rather than assume that the finite terminal point is infinity. -/
theorem model_value_tail_error {ρ : Radii} {J : Data ρ} {U : Uniform} {w : Wing}
    {M L Z : ℝ} (mp : 0 ≤ M) (coeff : ∀ i, |J.1 i| ≤ M)
    (hD : J.1 3+2 ≠ 0) (hl : L ∈ Icc U.Llo U.Lhi) (Zp : 0 < Z) :
    |-(∫ z in 0..Z, modelKernel z*modelValueForcing J w L z)-
      outward w*(slopeCoefficient J*(L-center J)/2)| ≤ valueTailBudget U M/Z := by
  let f := fun z => modelKernel z*modelValueForcing J w L z
  let m := valueTailMoment U M
  have hi := model_value_density_integrable J w L
  have tail := intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi Zp.le))
  have bound (z : ℝ) (hz : z ∈ Ioi Z) : ‖f z‖ ≤ (1/Z)*m z := by
    have zp := Zp.le.trans hz.le
    have b := model_value_forcing_bound mp coeff w hl (show z ∈ Icc 0 z from ⟨zp,le_rfl⟩)
    have e : |modelValueForcing J w L z| ≤ z/Z*(2*valueModelBudget U M z) :=
      b.trans (le_mul_of_one_le_left (by have := valueModelBudget_nonneg U mp zp; positivity)
        ((le_div_iff₀ Zp).mpr (by linarith only [hz.le])))
    rw [Real.norm_eq_abs]
    unfold f
    rw [abs_mul,abs_of_pos (show 0 < modelKernel z from Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left e (show 0 ≤ modelKernel z from (Real.exp_pos _).le)).trans_eq
      (by unfold m valueTailMoment; ring)
  have mi := value_tail_moment_integrable U M
  have hb : IntegrableOn (fun z => (1/Z)*m z) (Ioi Z) :=
    (mi.mono_set (Ioi_subset_Ioi Zp.le)).const_mul _
  have e := MeasureTheory.norm_integral_le_of_norm_le hb
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall bound))
  rw [Real.norm_eq_abs,integral_const_mul] at e
  have comp : (∫ z in Ioi Z, m z) ≤ valueTailBudget U M :=
    setIntegral_mono_set mi
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun _ hz => value_tail_moment_nonneg mp hz.le))
      (Eventually.of_forall fun z hz => (Ioi_subset_Ioi Zp.le) hz)
  have cap := e.trans (mul_le_mul_of_nonneg_left comp (one_div_pos.mpr Zp).le)
  change |-(∫ z in 0..Z, f z)-_| ≤ _
  rw [← half_model_value_integral J w L hD]
  change |-(∫ z in 0..Z, f z)- -(∫ z in Ioi 0, f z)| ≤ _
  rw [← tail,show -(∫ z in 0..Z, f z)- -((∫ z in 0..Z, f z)+(∫ z in Ioi Z, f z)) =
    (∫ z in Ioi Z, f z) by ring]
  exact cap.trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.FlowLimit
