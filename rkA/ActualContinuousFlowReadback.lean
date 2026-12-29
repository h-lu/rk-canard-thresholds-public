module
public import RKPilot.GeneralTableau.FlowMatchingInterface
import all RKPilot.GeneralTableau.FlowJetCompactness
import all RKPilot.GeneralTableau.FlowStepLimit
import all RKPilot.GeneralTableau.FlowGluedReading
import all RKPilot.GeneralTableau.ActualFlowLimit
import all RKPilot.GeneralTableau.FlowWingJets
import all RKPilot.GeneralTableau.UniformInnerFlow
import all RKPilot.GeneralTableau.FlowMixedDerivative
import all RKPilot.GeneralTableau.FlowDetuning
import all RKPilot.GeneralTableau.FlowResponseGreen
import all RKPilot.GeneralTableau.FlowResponseBounds
import all RKPilot.GeneralTableau.FlowResponseLocalization
import all RKPilot.GeneralTableau.FlowFlight
import all RKPilot.GeneralTableau.FlowMatchingInterface
import all RKPilot.GeneralTableau.BridgeGlueMesh
import all RKPilot.GeneralTableau.ActualGluedWing
import all RKPilot.GeneralTableau.ActualCenteredHessian
import all ActualGluedWingReadback
import Lean.Util.CollectAxioms

/-! Physical readback of the exact two-wing matching slope and its
Gaussian-localized integral law. The admitted interval is explicitly
the inner part of the paper's bridge, ending at δ/2 on either collar. -/
@[expose] public section
namespace ActualContinuousFlowReadback
open Set Filter Metric RKPilot RKPilot.SmallStep RKPilot.SmallStep.CompactFold
open Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ : Radii} {J : Data ρ} {φ : ℝ → ℝ} {T : Table n} {U : Uniform}
  {d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df : ℝ} {Y : Wing → Plane → ℝ}

/-- Away from the detuning faces this is the ordinary physical derivative,
as in StatementA.simple. No root is supposed to exist here. -/
theorem interior_physical_slope
    (_pair : ContinuousMatchingPair T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df Y)
    (rp : 0 < r) {L : ℝ} (hl : L ∈ Ioo U.Llo U.Lhi) :
    deriv (split (innerFlowReading r Y) r) (r^2*L) = r*normalizedSplitSlope U r Y L := by
  have ne : Icc (r^2*U.Llo) (r^2*U.Lhi) ∈ 𝓝 (r^2*L) :=
    Icc_mem_nhds (mul_lt_mul_of_pos_left hl.1 (sq_pos_of_pos rp))
      (mul_lt_mul_of_pos_left hl.2 (sq_pos_of_pos rp))
  unfold normalizedSplitSlope
  rw [derivWithin_of_mem_nhds ne]
  field_simp [rp.ne']

/-- Bounds on the derivative of the actual split in physical λ, read
as a function of L. They do not assert a second derivative on the
continuous graph obtained by compactness. -/
theorem matching_column_lip
    (pair : ContinuousMatchingPair T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df Y)
    (valid : U.valid) (rp : 0 < r) :
    (∀ L ∈ Icc U.Llo U.Lhi, |normalizedSplitSlope U r Y L| ≤ 2*B) ∧
      ∀ l ∈ Icc U.Llo U.Lhi, ∀ L ∈ Icc U.Llo U.Lhi,
        |normalizedSplitSlope U r Y L-normalizedSplitSlope U r Y l| ≤ 2*Bₗₗ*|L-l| := by
  let d := fun w L => fderivWithin ℝ (Y w) (innerDomain U r) (0,L) (0,1)
  have eq (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) : normalizedSplitSlope U r Y L =
      (d Wing.repelling L-d Wing.attracting L)/r^3 := by
    have inside : r^2*L ∈ Icc (r^2*U.Llo) (r^2*U.Lhi) :=
      ⟨mul_le_mul_of_nonneg_left hl.1 (sq_nonneg r),mul_le_mul_of_nonneg_left hl.2 (sq_nonneg r)⟩
    unfold normalizedSplitSlope
    rw [(pair.slope L hl).derivWithin (uniqueDiffOn_Icc (mul_lt_mul_of_pos_left valid.2.1 (sq_pos_of_pos rp)) _ inside),
      mul_div_cancel_left₀ _ rp.ne']
    unfold d responseColumn
    ring
  constructor
  · intro L hl
    rw [eq L hl,abs_div,abs_of_pos (pow_pos rp 3),div_le_iff₀ (pow_pos rp 3)]
    exact (abs_sub ..).trans (by nlinarith only [(pair.selected.wings .repelling).section_bound L hl,
      (pair.selected.wings .attracting).section_bound L hl])
  · intro l hl L hL
    rw [eq L hL,eq l hl,← sub_div,abs_div,abs_of_pos (pow_pos rp 3),div_le_iff₀ (pow_pos rp 3)]
    have same : d .repelling L-d .attracting L-(d .repelling l-d .attracting l) =
        (d .repelling L-d .repelling l)-(d .attracting L-d .attracting l) := by ring
    rw [same]
    exact (abs_sub ..).trans (by nlinarith only [(pair.selected.wings .repelling).section_lip l hl L hL,
      (pair.selected.wings .attracting).section_lip l hl L hL])

/-- The terminal is the fixed physical inner collar face, so its
contribution in the normalized derivative has an explicit Gaussian
smallness at r→0. The formula also permits any shorter common cutoff. -/
theorem collar_face_slope_error
    (pair : ContinuousMatchingPair T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df Y)
    (valid : U.valid) (rp : 0 < r) {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) :
    |normalizedSplitSlope U r Y L-responseIntegralGap J r Y L (U.δ/(2*r))| ≤
      2*Real.exp (responseLoss U Kf*U.δ/2)*Real.exp (-U.δ^2/(576*r^2))*
        (B+responseGrowth U Bₗₗ Bₘ Bᵥ KΓ*(U.δ/(2*r))) := by
  have e := pair.localized L hl (U.δ/(2*r)) ⟨(div_pos valid.1 (by positivity)).le,le_rfl⟩
  unfold gaussianEnvelope at e
  have expArg : -(U.δ/(2*r))^2/144 = -U.δ^2/(576*r^2) := by field_simp [rp.ne']; ring
  rw [expArg] at e; exact e.trans_eq (by ring)

#check uniform_actual_flow_response
#check ContinuousMatchingPair.flight
#check ContinuousMatchingPair.slope
#check ContinuousMatchingPair.exact
#check ContinuousMatchingPair.localized
#check ContinuousMatchingPair.kernel
#check ContinuousMatchingPair.weighted_forcing
#check SelectedFlowLimit.construction
#check InnerFlowWing.tangent
#check FlowResponse.exact_variation
#check interior_physical_slope
#check matching_column_lip
#check collar_face_slope_error

#print axioms closed_rectangle_limit
#print axioms tangent_limit
#print axioms limit_of_glued_wing
#print axioms uniform_inner_flow_pair
#print axioms mixed_from_continuous_partial
#print axioms actual_flow_variation
#print axioms actual_inner_flight
#print axioms actual_response_bounds
#print axioms actual_section_response
#print axioms two_wing_response
#print axioms localized_section_slope
#print axioms uniform_actual_flow_response
#print axioms interior_physical_slope
#print axioms matching_column_lip
#print axioms collar_face_slope_error

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #[`RKPilot.GeneralTableau.FlowJetCompactness, `RKPilot.GeneralTableau.FlowStepLimit,
    `RKPilot.GeneralTableau.FlowGluedReading, `RKPilot.GeneralTableau.ActualFlowLimit,
    `RKPilot.GeneralTableau.FlowWingJets, `RKPilot.GeneralTableau.UniformInnerFlow,
    `RKPilot.GeneralTableau.FlowMixedDerivative, `RKPilot.GeneralTableau.FlowDetuning,
    `RKPilot.GeneralTableau.FlowResponseGreen, `RKPilot.GeneralTableau.FlowResponseBounds,
    `RKPilot.GeneralTableau.FlowResponseLocalization, `RKPilot.GeneralTableau.FlowFlight,
    `RKPilot.GeneralTableau.FlowMatchingInterface]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut constants := 0
  for (name, info) in env.constants.toList do
    let owned := match env.getModuleIdxFor? name with
      | some i => modules.contains env.header.moduleNames[i.toNat]!
      | none => (`ActualContinuousFlowReadback : Name).isPrefixOf name ||
        (`_private.ActualContinuousFlowReadback : Name).isPrefixOf name
    unless owned do continue
    if info.isAxiom then throwError "New axiom {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
    constants := constants+1
    if info matches .thmInfo _ then count := count+1
  let required := [``uniform_inner_flow_pair, ``limit_of_glued_wing, ``closed_rectangle_limit,
    ``quadratic_remainder, ``restrict_hessian, ``tangent_limit, ``step_tangent_error,
    ``innerHeight_regular, ``centeredHeight_hessian, ``outward_edge, ``continued_endpoint_error,
    ``uniform_actual_glued_wings, ``uniform_actual_centered_hessian,
    ``ActualGluedWingReadback.paper_stopped_chain, ``ActualGluedWingReadback.PaperStoppedChain.unique,
    ``retained_mesh, ``glued_divided_secants, ``arc_stack_secant, ``flow_column_growth,
    ``reference_column_lip, ``actual_flow_variation, ``mixed_from_continuous_partial,
    ``physical_rates_regular, ``actual_inner_flight, ``actual_response_bounds, ``actual_slow_bands,
    ``actual_flow_slow_tube, ``normal_response_lower, ``normal_forcing_bound,
    ``referenceSlope_zero, ``InnerReference.on_selected,
    ``actual_section_response, ``inward_response, ``two_wing_response, ``flow_split_derivative,
    ``localized_section_slope, ``actual_kernel_envelope, ``gaussian_integrated_rate,
    ``actual_weighted_forcing_bound]
  let mut pending := [``uniform_actual_flow_response]
  let mut seen : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    if let some i := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[i.toNat]!
      unless (`RKPilot : Name).isPrefixOf mod || mod == `ActualGluedWingReadback do continue
    if let some info := env.find? name then pending := info.getUsedConstantsAsSet.toList ++ pending
  let missing := required.filter (!seen.contains ·)
  unless missing.isEmpty do throwError "Missing proof dependencies {missing}"
  logInfo m!"Audited {count} new theorem declarations, {constants} new constants, and {required.length} essential dependencies of the uniform actual flow response."

end
end ActualContinuousFlowReadback
