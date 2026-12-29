module
public import RKPilot.GeneralTableau.FlowGaussianMoments

/-! Assemble the true two-wing derivative: actual weighted-integrand
error, true terminal column, and both limiting Gaussian moments. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric MeasureTheory Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open scoped Topology ContDiff
noncomputable section

def terminalSlopeBudget (U : Uniform) (Kf B growth : ℝ) :=
  576*Real.exp (responseLoss U Kf*U.δ/2)*(B+growth)/U.δ

def slopeErrorBudget (U : Uniform) (K C Kf Df a B growth : ℝ) :=
  1+2*(∫ z in Ioi (0:ℝ), errorDensity U K C Kf Df a z)+
    terminalSlopeBudget U Kf B growth+4*modelTailBudget K/U.δ

theorem slopeErrorBudget_pos {U : Uniform} {K C Kf Df a B growth : ℝ}
    (valid : U.valid) (kp : 0 ≤ K) (cp : 0 ≤ C) (lp : 0 ≤ Kf) (dp : 0 ≤ Df)
    (ap : 0 < a) (bp : 0 ≤ B) (gp : 0 ≤ growth) :
    0 < slopeErrorBudget U K C Kf Df a B growth := by
  have i : 0 ≤ ∫ z in Ioi (0:ℝ), errorDensity U K C Kf Df a z :=
    setIntegral_nonneg measurableSet_Ioi (fun _ hz => error_density_nonneg kp cp lp dp ap hz.le)
  have tail := modelTailBudget_nonneg kp
  have δp := valid.1
  unfold slopeErrorBudget terminalSlopeBudget
  positivity

/-- The actual inner-collar-face response error has at most linear
size in the normalized derivative. We use a crude algebraic bound of
the existing much sharper Gaussian envelope. -/
theorem collar_terminal_linear_bound {U : Uniform} {r Kf B growth : ℝ}
    (valid : U.valid) (rp : 0 < r) (Z1 : 1 ≤ U.δ/(2*r))
    (bp : 0 ≤ B) (gp : 0 ≤ growth) :
    let Z := U.δ/(2*r)
    2*gaussianEnvelope U Kf Z*(B+growth*Z) ≤ terminalSlopeBudget U Kf B growth*r := by
  let Z := U.δ/(2*r)
  let E := Real.exp (responseLoss U Kf*U.δ/2)
  have zp : 0 < Z := zero_lt_one.trans_le Z1
  have δp := valid.1
  have ep : 0 < E := Real.exp_pos _
  have dec : Real.exp (-Z^2/144) ≤ 144/Z^2 := by
    have lo : Z^2/144 ≤ Real.exp (Z^2/144) := by linarith only [Real.add_one_le_exp (Z^2/144)]
    have q := one_div_le_one_div_of_le (show 0 < Z^2/144 by positivity) lo
    rw [show -Z^2/144 = -(Z^2/144) by ring,Real.exp_neg]
    convert q using 1 <;> field_simp [zp.ne']
  have line : B+growth*Z ≤ (B+growth)*Z := by nlinarith only [mul_le_mul_of_nonneg_left Z1 bp]
  change 2*(E*Real.exp (-Z^2/144))*(B+growth*Z) ≤ _
  calc
    _ ≤ 2*(E*(144/Z^2))*((B+growth)*Z) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left dec ep.le) (by norm_num))
        line (by positivity) (by positivity)
    _ = terminalSlopeBudget U Kf B growth*r := by
      unfold Z E terminalSlopeBudget
      field_simp [rp.ne',δp.ne']
      ring

variable {ρ : Radii} {n : ℕ} {J : Data ρ} {φ : ℝ → ℝ} {T : Table n} {U : Uniform}
  {d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df : ℝ} {Y : Wing → Plane → ℝ}

theorem actual_integral_gap_error
    (pair : ContinuousMatchingPair T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df Y)
    (valid : U.valid) (rp : 0 < r)
    {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) {P : ℝ → ℝ}
    (Pint : IntegrableOn P (Ioi 0)) (Pn : ∀ z ≥ 0, 0 ≤ P z)
    (err : ∀ w, ∀ z ∈ Icc 0 (U.δ/(2*r)),
      |wingKernel J w r (Y w) L z*responseForcing J w r (Y w) (z,L)-
        modelKernel z*modelForcing J w z| ≤ r*P z) :
    let Z := U.δ/(2*r)
    |responseIntegralGap J r Y L Z-2*(∫ z in 0..Z, modelDensity (J.1 3) z)| ≤
      2*r*(∫ z in Ioi (0:ℝ), P z) := by
  let Z := U.δ/(2*r)
  let f := fun w z => wingKernel J w r (Y w) L z*responseForcing J w r (Y w) (z,L)
  let g := fun w z => modelKernel z*modelForcing J w z
  let I := fun w => ∫ z in 0..Z, f w z
  let M := ∫ z in 0..Z, modelDensity (J.1 3) z
  have zp : 0 ≤ Z := (div_pos valid.1 (by positivity)).le
  have gc (w : Wing) : Continuous (g w) := by unfold g modelKernel modelForcing; fun_prop
  have compare (w : Wing) := integrate_error_to_halfline rp.le zp
    (wing_weighted_integrand_continuous (pair.variation w) valid rp hl) (gc w).continuousOn Pint Pn (err w)
  have rep : (∫ z in 0..Z, g .repelling z) = -M := by
    have e : g .repelling = fun z => -modelDensity (J.1 3) z := by
      funext z
      simp [g,modelForcing,modelDensity,outward]
    rw [e,intervalIntegral.integral_neg]
  have att : (∫ z in 0..Z, g .attracting z) = M := by
    have e : g .attracting = modelDensity (J.1 3) := by
      funext z
      simp [g,modelForcing,modelDensity,outward]
      ring
    rw [e]
  have erRep := compare .repelling
  have erAtt := compare .attracting
  change |I .repelling-(∫ z in 0..Z, g .repelling z)| ≤ _ at erRep
  change |I .attracting-(∫ z in 0..Z, g .attracting z)| ≤ _ at erAtt
  rw [rep,sub_neg_eq_add] at erRep
  rw [att] at erAtt
  change |-I .repelling+I .attracting-2*M| ≤ _
  rw [show -I .repelling+I .attracting-2*M =
    (I .attracting-M)-(I .repelling+M) by ring]
  exact (abs_sub ..).trans (by nlinarith only [erRep,erAtt])

set_option maxHeartbeats 1200000 in
/-- Quantitative asymptotic of the normalized physical matching
derivative on the actual selected continuous pair. Both the normalized
field and the ordered repelling-minus-attracting split are unchanged. -/
theorem actual_transverse_slope_error {Ω : Radii} {G : Set (Data ρ)} {a b Kbox K : ℝ}
    (box : FieldBox Ω ρ G b Kbox (1/128)) (hj : J ∈ G)
    (valid : U.valid) (region : U.stageRegion = ball 0 d) (da : d ≤ b)
    (crit : critical J U φ) (ap : 0 < a) (a1 : a ≤ 1) (k1 : 1 ≤ K) (cp : 0 ≤ C)
    (lp : 0 ≤ Kf) (dp : 0 ≤ Df) (bp : 0 ≤ B)
    (gp : 0 ≤ responseGrowth U Bₗₗ Bₘ Bᵥ KΓ)
    (hD : |J.1 3| ≤ K)
    (field : ∀ s ∈ Ioo 0 a, ∀ p, weightedState s p → WeightedFieldBounds J p s K)
    (pair : ContinuousMatchingPair T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df Y)
    (rp : 0 < r) (r1 : r ≤ 1) (Z1 : 1 ≤ U.δ/(2*r)) :
    ∀ L ∈ Icc U.Llo U.Lhi,
      |normalizedSplitSlope U r Y L-slopeCoefficient J| ≤
        slopeErrorBudget U K C Kf Df a B (responseGrowth U Bₗₗ Bₘ Bᵥ KΓ)*r := by
  let Z := U.δ/(2*r)
  let growth := responseGrowth U Bₗₗ Bₘ Bᵥ KΓ
  let P := errorDensity U K C Kf Df a
  have kp := zero_le_one.trans k1
  have zp : 0 < Z := div_pos valid.1 (by positivity)
  have δp := valid.1
  intro L hl
  let I := responseIntegralGap J r Y L Z
  let M := 2*(∫ z in 0..Z, modelDensity (J.1 3) z)
  have e := actual_global_integrand_error box hj valid region da crit ap a1 k1 cp lp dp hD field pair rp r1 Z1
  have integralErr : |I-M| ≤ 2*r*(∫ z in Ioi (0:ℝ), P z) :=
    actual_integral_gap_error pair valid rp hl (error_density_integrable ..)
      (fun _ hz => error_density_nonneg kp cp lp dp ap hz) (fun w z hz => e w L hl z hz)
  have terminalErr : |normalizedSplitSlope U r Y L-I| ≤ terminalSlopeBudget U Kf B growth*r :=
    (pair.localized L hl Z ⟨zp.le,le_rfl⟩).trans (collar_terminal_linear_bound valid rp Z1 bp gp)
  have modelErr : |M-slopeCoefficient J| ≤ (4*modelTailBudget K/U.δ)*r :=
    (model_tail_error hD zp).trans_eq (by unfold Z; field_simp [δp.ne',rp.ne']; ring)
  have tri := abs_sub_le (normalizedSplitSlope U r Y L) I (slopeCoefficient J)
  apply tri.trans
  have i := abs_sub_le I M (slopeCoefficient J)
  change _ ≤ slopeErrorBudget U K C Kf Df a B growth*r
  unfold slopeErrorBudget
  change _ ≤ (1+2*(∫ z in Ioi (0:ℝ), P z)+terminalSlopeBudget U Kf B growth+4*modelTailBudget K/U.δ)*r
  nlinarith only [terminalErr,integralErr,modelErr,i,rp]

end
end RKPilot.SmallStep.CompactFold.FlowLimit
