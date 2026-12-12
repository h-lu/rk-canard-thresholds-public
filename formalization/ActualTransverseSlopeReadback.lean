module
public import RKPilot.GeneralTableau.FlowTransverseInterface
import all RKPilot.GeneralTableau.FlowWeightedField
import all RKPilot.GeneralTableau.FlowFastDivisor
import all RKPilot.GeneralTableau.FlowCoreJets
import all RKPilot.GeneralTableau.FlowCoefficientLimit
import all RKPilot.GeneralTableau.FlowKernelComparison
import all RKPilot.GeneralTableau.FlowGlobalResponseError
import all RKPilot.GeneralTableau.FlowGaussianMoments
import all RKPilot.GeneralTableau.FlowSlopeEstimate
import all RKPilot.GeneralTableau.FlowTransverseInterface
import all RKPilot.GeneralTableau.FlowMatchingInterface
import all RKPilot.GeneralTableau.FlowResponseBounds
import all RKPilot.GeneralTableau.FlowResponseLocalization
import all RKPilot.GeneralTableau.FlowResponseGreen
import all RKPilot.GeneralTableau.FlowDetuning
import all RKPilot.GeneralTableau.UniformInnerFlow
import all RKPilot.GeneralTableau.FlowWingJets
import all RKPilot.GeneralTableau.ActualFlowLimit
import all ActualContinuousFlowReadback
import Lean.Util.CollectAxioms

/-! Inspect the actual coefficients, original-field selected heights,
both signs, physical differentiation, radius quantifiers and uniform
positive lower bound. The frozen headline remains a Prop specification. -/
@[expose] public section
namespace ActualTransverseSlopeReadback
open Set Filter Metric RKPilot RKPilot.SmallStep RKPilot.SmallStep.CompactFold
open Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ : Radii} {J : Data ρ} {φ : ℝ → ℝ} {T : Table n} {U : Uniform}
  {d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df a K E c : ℝ} {Y : Wing → Plane → ℝ}

/-- A fixed cutoff and positive accuracy prescribe a radius before
any data, trajectory or detuning is read. Both the jet errors and the
actual coefficient errors then tend uniformly to zero. -/
theorem fixed_core_accuracy_radius {R t ε : ℝ} (valid : U.valid) (Rp : 0 < R)
    (ap : 0 < a) (kp : 0 ≤ K) (cp : 0 ≤ C) (t1 : 1 ≤ t) (ep : 0 < ε) :
    ∃ Rε ∈ Ioc 0 R, ∀ r ∈ Ioc 0 Rε,
      t ≤ U.δ/(2*r) ∧ coreScale U K t*r < a ∧
      windowJetBudget U K C t*r < ε ∧ windowCoefficientBudget U K C t*r < ε := by
  obtain ⟨Rₜ,rt,admit⟩ := fixed_core_radius valid Rp ap kp t1
  let W := max (windowJetBudget U K C t) (windowCoefficientBudget U K C t)
  have wp : 0 < W := (windowCoefficientBudget_pos U kp cp (zero_le_one.trans t1)).trans_le (le_max_right ..)
  let Rε := min Rₜ (ε/(2*W))
  have erp : 0 < Rε := lt_min rt.1 (div_pos ep (by positivity))
  refine ⟨Rε,⟨erp,(min_le_left ..).trans rt.2⟩,?_⟩
  intro r hr
  have c := admit r ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  have e := (le_div_iff₀ (by positivity : 0 < 2*W)).mp (hr.2.trans (min_le_right ..))
  have w : W*r < ε := by nlinarith only [e,ep]
  exact ⟨c.1,c.2,
    (mul_le_mul_of_nonneg_right (le_max_left ..) hr.1.le).trans_lt w,
    (mul_le_mul_of_nonneg_right (le_max_right ..) hr.1.le).trans_lt w⟩

/-- Explicit signed readback of the uniform compact-window limit.
The two coefficients on the left are the original f,g columns
evaluated along the actual selected continuous trajectories. -/
theorem actual_normalized_coefficient_limit
    (pair : TransverseMatchingPair T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df a K E c Y)
    {t ε : ℝ} (t1 : 1 ≤ t) (cap : t ≤ U.δ/(2*r)) (small : coreScale U K t*r < a)
    (accuracy : windowCoefficientBudget U K C t*r < ε) :
    ∀ w, ∀ L ∈ Icc U.Llo U.Lhi, ∀ z ∈ Icc 0 t,
      |responseRate J w r (Y w) (z,L)-4*z| < ε ∧
      |responseForcing J w r (Y w) (z,L)+outward w*(2+4*J.1 3*z^2)| < ε := by
  intro w L hl z hz
  obtain ⟨_,α,β⟩ := pair.core t t1 cap small w L hl z hz
  refine ⟨α.trans_lt accuracy,?_⟩
  have e := β.trans_lt accuracy
  simpa only [modelForcing,neg_mul,sub_neg_eq_add] using e

/-- In the literal physical splitting convention of StatementA, the
leading derivative is r times (D+2)sqrt(pi/2), not its negative or a
doubled half-line coefficient. -/
theorem original_physical_slope_readback
    (pair : TransverseMatchingPair T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df a K E c Y) :
    ∀ L ∈ Ioo U.Llo U.Lhi,
      let Δ := split (innerFlowReading r Y) r
      |deriv Δ (r^2*L)-r*(J.1 3+2)*Real.sqrt (Real.pi/2)| ≤ E*r^2 ∧
        c*r ≤ deriv Δ (r^2*L) := by
  intro L hl
  have e := pair.interior L hl
  simpa only [slopeCoefficient,mul_assoc] using e

/-- Strict increase on the closed physical detuning interval follows
from the actual within-domain variation and the interior lower bound.
This states uniqueness if a root exists, not existence of a root. -/
theorem physical_split_strictMono
    (pair : TransverseMatchingPair T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df a K E c Y)
    (rp : 0 < r) (cp : 0 < c) :
    StrictMonoOn (split (innerFlowReading r Y) r) (Icc (r^2*U.Llo) (r^2*U.Lhi)) := by
  have cancel (μ : ℝ) : r^2*(μ/r^2) = μ := by field_simp [rp.ne']
  have positive := sq_pos_of_pos rp
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
  · intro μ hμ
    have loc : μ/r^2 ∈ Icc U.Llo U.Lhi :=
      ⟨(le_div_iff₀ positive).mpr (by linarith only [hμ.1]),
        (div_le_iff₀ positive).mpr (by linarith only [hμ.2])⟩
    have e := pair.actual.slope (μ/r^2) loc
    rw [cancel] at e
    exact e.continuousWithinAt
  · intro μ hμ
    rw [interior_Icc] at hμ
    have loc : μ/r^2 ∈ Ioo U.Llo U.Lhi :=
      ⟨(lt_div_iff₀ positive).mpr (by linarith only [hμ.1]),
        (div_lt_iff₀ positive).mpr (by linarith only [hμ.2])⟩
    have e := (pair.interior (μ/r^2) loc).2
    rw [cancel] at e
    exact (mul_pos cp rp).trans_le e

#check uniform_actual_transverse_flow_slope
#check TransverseMatchingPair.actual
#check TransverseMatchingPair.core
#check TransverseMatchingPair.normalized
#check TransverseMatchingPair.physical
#check TransverseMatchingPair.interior
#check actual_compact_core_jets
#check CoreJets.fast
#check CoreJets.height
#check CoreJets.slow
#check CoreJets.fastY
#check CoreJets.fastL
#check CoreJets.slowL
#check actual_response_coefficient_errors
#check uniform_weighted_field
#check weighted_remainder_bound
#check weighted_remainder_column
#check divisor_from_actual_tangency
#check actual_global_integrand_error
#check full_model_integral
#check actual_transverse_slope_error
#check fixed_core_accuracy_radius
#check actual_normalized_coefficient_limit
#check original_physical_slope_readback
#check physical_split_strictMono

-- Public statements alone cannot hide a change of actual field or normalization.
#print remainder
#print physicalRates
#print flowState
#print dividedFast
#print heightRateColumn
#print lambdaRateColumn
#print responseRate
#print responseForcing
#print wingKernel
#print modelForcing
#print slopeCoefficient
#print split
#print innerFlowReading
#print normalizedSplitSlope

#print axioms uniform_weighted_field
#print axioms weighted_remainder_bound
#print axioms weighted_remainder_column
#print axioms actual_compact_core_jets
#print axioms divisor_from_actual_tangency
#print axioms actual_response_coefficient_errors
#print axioms actual_global_integrand_error
#print axioms error_density_integrable
#print axioms full_model_integral
#print axioms actual_transverse_slope_error
#print axioms uniform_actual_transverse_flow_slope
#print axioms fixed_core_accuracy_radius
#print axioms actual_normalized_coefficient_limit
#print axioms original_physical_slope_readback
#print axioms physical_split_strictMono

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #[`RKPilot.GeneralTableau.FlowWeightedField, `RKPilot.GeneralTableau.FlowFastDivisor,
    `RKPilot.GeneralTableau.FlowCoreJets, `RKPilot.GeneralTableau.FlowCoefficientLimit,
    `RKPilot.GeneralTableau.FlowKernelComparison, `RKPilot.GeneralTableau.FlowGlobalResponseError,
    `RKPilot.GeneralTableau.FlowGaussianMoments, `RKPilot.GeneralTableau.FlowSlopeEstimate,
    `RKPilot.GeneralTableau.FlowTransverseInterface]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut constants := 0
  for (name, info) in env.constants.toList do
    let owned := match env.getModuleIdxFor? name with
      | some i => modules.contains env.header.moduleNames[i.toNat]!
      | none => (`ActualTransverseSlopeReadback : Name).isPrefixOf name ||
        (`_private.ActualTransverseSlopeReadback : Name).isPrefixOf name
    unless owned do continue
    if info.isAxiom then throwError "New axiom {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
    constants := constants+1
    if info matches .thmInfo _ then count := count+1
  let required := [``uniform_weighted_field, ``uniform_data_norm, ``weighted_remainder_bound,
    ``weighted_remainder_column, ``actual_columns, ``real_remainder_derivative,
    ``actual_compact_core_jets, ``critical_height_parabolic, ``divisor_from_actual_tangency,
    ``actual_response_coefficient_errors, ``normalized_response_algebra,
    ``actual_global_integrand_error, ``weighted_core_integrand_error, ``gaussian_kernel_error,
    ``exp_endpoint_difference, ``error_density_integrable, ``polynomial_gaussian_integrable,
    ``integrate_error_to_halfline, ``actual_integral_gap_error, ``full_model_integral,
    ``half_gaussian_second_moment, ``model_tail_error, ``collar_terminal_linear_bound,
    ``fixed_core_radius, ``physical_error_of_normalized, ``actual_transverse_slope_error,
    ``uniform_actual_flow_response, ``uniform_inner_flow_pair, ``actual_flow_variation,
    ``limit_of_glued_wing, ``tangent_limit, ``glued_divided_secants, ``limit_divided_secants,
    ``actual_response_bounds, ``localized_section_slope, ``actual_kernel_envelope,
    ``actual_weighted_forcing_bound, ``two_wing_response, ``flow_split_derivative]
  let mut pending := [``uniform_actual_transverse_flow_slope]
  let mut seen : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    if let some i := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[i.toNat]!
      unless (`RKPilot : Name).isPrefixOf mod || mod == `ActualGluedWingReadback ||
        mod == `ActualContinuousFlowReadback do continue
    if let some info := env.find? name then pending := info.getUsedConstantsAsSet.toList ++ pending
  let missing := required.filter (!seen.contains ·)
  unless missing.isEmpty do throwError "Missing actual-field proof dependencies {missing}"
  logInfo m!"Audited {count} new theorem declarations, {constants} new constants, and {required.length} essential dependencies of the original-class transverse slope."

end
end ActualTransverseSlopeReadback
