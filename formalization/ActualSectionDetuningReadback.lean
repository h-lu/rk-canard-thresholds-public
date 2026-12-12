module
public import RKPilot.GeneralTableau.ActualSectionDetuning
import all RKPilot.GeneralTableau.ActualSectionDetuning
import all RKPilot.GeneralTableau.BridgeDetuningStages
import all RKPilot.GeneralTableau.BridgeDetuningTarget
import all RKPilot.GeneralTableau.BridgeDetuningSeam
import all RKPilot.GeneralTableau.BridgeDetuningTransport
import all RKPilot.GeneralTableau.BridgeDetuningForcing
import all RKPilot.GeneralTableau.BridgeDetuningCentered
import all RKPilot.GeneralTableau.BridgeDetuningSelection
import all ActualDetuningReadback
import all RKPilot.GeneralTableau.ActualDetuning
import all RKPilot.GeneralTableau.ActualZeroSection
import all RKPilot.GeneralTableau.OverlapOrbit
import all RKPilot.GeneralTableau.ActualInnerTube
import all RKPilot.GeneralTableau.StageMap
import Lean.Util.CollectAxioms

@[expose] public section
namespace ActualSectionDetuningReadback
open Set RKPilot RKPilot.SmallStep RKPilot.SmallStep.CompactFold Physical
open CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection CollarDetuning BridgeDetuning
noncomputable section

/-- At the unique zero launch, read the parent's closed entrance jet and
both fixed-target derivatives of the physical section height. The height
and all jets use the selected graph for this wing on the entire interval. -/
theorem launch_and_section {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ K > (0:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ),
      U.valid ∧ U.stageRegion = Metric.ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      ∀ J ∈ G, ∀ w (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∃ S e a N y,
        let T := F.atParam θ
        let I := Icc U.Llo U.Lhi
        CollarChoice T J (φ J) U w d r h ℓ S e ∧ SectionFamily T J (φ J) U w d r h C S e a N y ∧
        ContDiffOn ℝ 2 y I ∧ ∀ L ∈ I, ∃! t, t ∈ Icc (3*U.δ/4) (a L) ∧
          (arcPoint T J (φ J) w d r h L S (N L+1) t).1 = 0 ∧
          let f := fun l => excess J (φ J) (r^2) l (arcPoint T J (φ J) w d r h l S 0 t)
          let q := ActualDetuningReadback.phaseImage T J (φ J) w d r h S (N L+1)
          let A := fderiv ℝ q (t,L)
          let v := A (1,0)
          let β := A (0,1)
          let u : Plane := (-β.1/v.1,1)
          let s := secondVariation q (t,L) u u
          (|f L| ≤ K*r^2 ∧ |derivWithin f I L| ≤ K*r^2 ∧ |derivWithin (derivWithin f I) I L| ≤ K*r^2) ∧
            derivWithin y I L = β.2-(v.2/v.1)*β.1 ∧ derivWithin (derivWithin y I) I L = s.2-(v.2/v.1)*s.1 := by
  obtain ⟨R,rp,H,hp,K,kp,C,cp,_,_,ℓ,lp,U,φ,d,dp,valid,region,crit,win,_,select⟩ :=
    uniform_actual_section_detuning hΩ hn F CW A₀ ℓ₀
  refine ⟨R,rp,H,hp,K,kp,C,cp,ℓ,lp,U,φ,d,dp,valid,region,crit,win,?_⟩
  intro J hJ w θ r hr h hh
  obtain ⟨S,e,a,N,y,c,f,_,smooth,_,jets⟩ := select J hJ w θ r hr h hh
  refine ⟨S,e,a,N,y,c,f,smooth,?_⟩
  intro L hl
  obtain ⟨t,⟨ht,hit⟩,uniq⟩ := (f.arc L hl).phase
  obtain ⟨entry,_,_,sectionJet⟩ := jets L hl t ht
  exact ⟨t,⟨ht,hit,ActualDetuningReadback.closed_launch_jet hr.1 valid hl entry,sectionJet hit⟩,
    fun v hv => uniq v ⟨hv.1,hv.2.1⟩⟩

set_option pp.deepTerms true in
#check @uniform_actual_section_detuning
#check @uniform_two_section_heights
#print axioms uniform_actual_section_detuning
#print axioms uniform_two_section_heights
#print axioms launch_column_step
#print axioms actual_fixed_target_step
#print axioms actual_centered_forcing
#print axioms launch_and_section

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #[`RKPilot.GeneralTableau.BridgeDetuningStages, `RKPilot.GeneralTableau.BridgeDetuningTarget,
    `RKPilot.GeneralTableau.BridgeDetuningSeam, `RKPilot.GeneralTableau.BridgeDetuningTransport,
    `RKPilot.GeneralTableau.BridgeDetuningForcing, `RKPilot.GeneralTableau.BridgeDetuningCentered,
    `RKPilot.GeneralTableau.BridgeDetuningSelection, `RKPilot.GeneralTableau.ActualSectionDetuning]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (name, info) in env.constants.toList do
    let own := match env.getModuleIdxFor? name with
      | some i => modules.contains env.header.moduleNames[i.toNat]!
      | none => (`ActualSectionDetuningReadback : Name).isPrefixOf name
    unless own do continue
    if info.isAxiom then throwError "Unexpected axiom {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
    if info matches .thmInfo _ then count := count + 1
  unless count == 87 do throwError "Expected 87 new theorem declarations, audited {count}"
  let checkPath (root : Name) (required : List Name) : CommandElabM Unit := do
    let mut todo := [root]
    let mut seen : NameSet := {}
    while let name :: rest := todo do
      todo := rest
      if seen.contains name then continue
      seen := seen.insert name
      if let some i := env.getModuleIdxFor? name then
        let mod := env.header.moduleNames[i.toNat]!
        unless (`RKPilot : Name).isPrefixOf mod || #[`ActualDetuningReadback, `InvariantGraphC2, `InvariantGraphHessian].contains mod do continue
      if let some info := env.find? name then
        todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do throwError "{root} is missing {name}"
    logInfo m!"{root} uses {String.intercalate ", " (required.map toString)}"
  checkPath ``uniform_actual_section_detuning [``uniform_actual_inner_tube, ``interior_curvature, ``jet_from_curvature,
    ``section_of_interval, ``parameter_stage_germ, ``retained_step, ``actual_centered_forcing,
    ``seam_target_jet, ``selected_section_germ, ``seam_germ, ``section_derivatives, ``SectionArc.phase, ``SectionArc.sectionValue]
  checkPath ``selected_section_germ [``target_chart, ``image_regular, ``projection_positive,
    ``predecessor_inward, ``seam_germ, ``SectionArc.cover]
  checkPath ``retained_step [``image_succ, ``cell_smooth, ``SectionArc.edge, ``graph_step, ``fixed_target_step,
    ``hessian_of_graph, ``SecondVariation.comp, ``centered_transport]
  checkPath ``actual_centered_forcing [``raw_centered_forcing, ``reference_affine, ``exists_deriv_eq_slope,
    ``RawJets.transverse, ``RawJets.physical, ``InwardCell.physical]
  checkPath ``seam_target_jet [``seam_germ, ``TargetChart.on_image, ``SecondVariation.congr]
  checkPath ``launch_column_step [``point_succ]
  checkPath ``launch_and_section [``ActualDetuningReadback.closed_launch_jet, ``TargetChart.columns,
    ``TargetChart.hessian, ``uniqueDiffOn_Icc]
  checkPath ``uniform_two_section_heights [``uniform_actual_section_detuning, ``derivWithin_sub]
  logInfo m!"Audited {count} new theorem declarations. Checked actual stages, collar jets, fixed-target transport, forcing, endpoint seams and both physical section heights."
end
end ActualSectionDetuningReadback
