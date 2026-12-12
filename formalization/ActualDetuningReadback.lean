module
public import RKPilot.GeneralTableau.ActualDetuning
public import RKPilot.GeneralTableau.ActualZeroSection
import all RKPilot.GeneralTableau.ActualDetuning
import all RKPilot.GeneralTableau.CollarDetuningStages
import all RKPilot.GeneralTableau.ActualInnerTube
import all RKPilot.GeneralTableau.ActualTangent
import all RKPilot.GeneralTableau.ActualCollar
import all RKPilot.GeneralTableau.DividedStepSecond
import all RKPilot.GeneralTableau.CollarDetuningBounds
import all RKPilot.GeneralTableau.CollarDetuningTransport
import all RKPilot.GeneralTableau.ActualZeroSection
import all InvariantGraphC2
import all InvariantGraphHessian
import Lean.Util.CollectAxioms

@[expose] public section
namespace ActualDetuningReadback
open Set Filter RKPilot RKPilot.SmallStep RKPilot.SmallStep.CompactFold Physical
open CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection CollarDetuning
open scoped Topology
noncomputable section

variable {n N : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
  {d r h L C a u : ℝ} {S : Plane → ℝ}

/-- Read the two derivatives of the actual physical launch point using
Definition 3.3's derivatives within the closed detuning interval. -/
theorem closed_launch_jet (rp : 0 < r) (valid : U.valid) (hL : L ∈ Icc U.Llo U.Lhi)
    (jet : EntranceJet J φ S (outward w*u) L (r^2) C) :
    let I := Icc U.Llo U.Lhi
    let f := fun l => excess J φ (r^2) l (arcPoint T J φ w d r h l S 0 u)
    |f L| ≤ C*r^2 ∧ |derivWithin f I L| ≤ C*r^2 ∧ |derivWithin (derivWithin f I) I L| ≤ C*r^2 := by
  let I := Icc U.Llo U.Lhi
  let f := launchExcess J φ S (outward w*u)
  have eq : (fun l => excess J φ (r^2) l (arcPoint T J φ w d r h l S 0 u)) = f := by
    funext l
    have atLaunch := congrArg (fun q : ℝ → Plane => (q u).2)
      (launch_coordinates (T := T) (J := J) (φ := φ) (w := w) (d := d) (h := h) (L := l) (S := S) rp)
    change dividedHeight φ (r^2) (arcPoint T J φ w d r h l S 0 u) = S (base w l u) at atLaunch
    change dividedHeight φ (r^2) _ - collarGamma J φ (_,l) = _
    rw [atLaunch]
    rfl
  obtain ⟨reg,value,first,second⟩ := jet
  have diff : EqOn (derivWithin f I) (deriv f) I :=
    fun t ht => (reg.differentiable (by decide) t).derivWithin (uniqueDiffOn_Icc valid.2.1 t ht)
  dsimp only
  rw [show excess J φ (r^2) L (arcPoint T J φ w d r h L S 0 u) = f L from congrFun eq L,eq]
  change |f L| ≤ _ ∧ |derivWithin f I L| ≤ _ ∧ |derivWithin (derivWithin f I) I L| ≤ _
  rw [diff hL,derivWithin_congr diff (diff hL),
    ((reg.deriv' : ContDiff ℝ 1 (deriv f)).differentiable one_ne_zero L).derivWithin (uniqueDiffOn_Icc valid.2.1 L hL)]
  exact ⟨value,first,second⟩

/-- Physical outward abscissa and physical ordinate on the i-th actual
image, parametrized by launch distance and detuning. -/
def phaseImage (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (w : Wing) (d r h : ℝ)
    (S : Plane → ℝ) (i : ℕ) (b : Plane) : Plane :=
  let p := arcPoint T J φ w d r h b.2 S i b.1
  (radius w p,p.2)

/-- On a differentiable phase continuation in one last image that holds
the physical section at zero, subtract the phase contribution to the
detuning column. The parent supplies the strictly positive denominator. -/
theorem fixed_section_chain_rule (arc : SectionArc T J φ U w d r h L C S a N) {t : ℝ → ℝ}
    (atPhase : t L ∈ Icc (3*U.δ/4) a) (phaseDiff : DifferentiableAt ℝ t L)
    (reg : DifferentiableAt ℝ (phaseImage T J φ w d r h S (N+1)) (t L,L))
    (held : (fun l => (phaseImage T J φ w d r h S (N+1) (t l,l)).1) =ᶠ[𝓝 L] fun _ => 0) :
    let q := phaseImage T J φ w d r h S (N+1)
    let A := fderiv ℝ q (t L,L)
    let v := A (1,0)
    let b := A (0,1)
    0 < v.1 ∧ HasDerivAt (fun l => (q (t l,l)).2) (b.2-(v.2/v.1)*b.1) L := by
  let q := phaseImage T J φ w d r h S (N+1)
  let A := fderiv ℝ q (t L,L)
  let v := A (1,0)
  let b := A (0,1)
  let x := fun i s => (arcCoordinates T J φ w d r h L S i s).1
  obtain ⟨pos,_,range⟩ := arc.distortion N le_rfl (t L) atPhase
  change 0 < deriv (x N) (t L) at pos
  change deriv (x (N+1)) (t L)/deriv (x N) (t L) ∈ Icc (1/2:ℝ) (3/2) at range
  have col := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (t L)
    (reg.hasFDerivAt.comp_hasDerivAt (t L) ((hasDerivAt_id (t L)).prodMk (hasDerivAt_const (t L) L)))
  change HasDerivAt (x (N+1)) v.1 (t L) at col
  have vp : 0 < v.1 := by linarith only [(le_div_iff₀ pos).mp range.1,col.deriv,pos]
  have joint := reg.hasFDerivAt.comp_hasDerivAt (f := fun l => (t l,l)) L
    (phaseDiff.hasDerivAt.prodMk (hasDerivAt_id L))
  have dir : ((deriv t L,1) : Plane) = deriv t L • ((1,0) : Plane)+(0,1) := by ext <;> simp
  have move : A (deriv t L,1) = deriv t L • v+b := by rw [dir,map_add,map_smul]
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt L joint
  change HasDerivAt (fun l => (q (t l,l)).1) (A (deriv t L,1)).1 L at dx
  have zero : (A (deriv t L,1)).1 = 0 := dx.unique ((hasDerivAt_const L (0:ℝ)).congr_of_eventuallyEq held)
  rw [move] at zero
  change deriv t L*v.1+b.1 = 0 at zero
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt L joint
  change HasDerivAt (fun l => (q (t l,l)).2) (A (deriv t L,1)).2 L at dy
  rw [move] at dy
  refine ⟨vp,?_⟩
  convert dy using 1
  change b.2-(v.2/v.1)*b.1 = deriv t L*v.2+b.2
  field_simp [vp.ne']
  nlinarith only [congrArg (fun z => z*v.2) zero]

set_option pp.deepTerms true in
#check @uniform_actual_detuning_entrance

#print axioms uniform_actual_detuning_entrance
#print axioms fixed_target_second
#print axioms interior_curvature
#print axioms closed_launch_jet
#print axioms fixed_section_chain_rule

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #[`RKPilot.GeneralTableau.CollarDetuningTransport, `RKPilot.GeneralTableau.CollarDetuningBounds,
    `RKPilot.GeneralTableau.CollarDetuningStages, `RKPilot.GeneralTableau.ActualDetuning]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (name, info) in env.constants.toList do
    let own := match env.getModuleIdxFor? name with
      | some i => modules.contains env.header.moduleNames[i.toNat]!
      | none => (`ActualDetuningReadback : Name).isPrefixOf name
    unless own do continue
    if info.isAxiom then throwError "Unexpected axiom {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
    if info matches .thmInfo _ then count := count + 1
  unless count == 29 do throwError "Expected 29 new theorem declarations, audited {count}"
  let checkPath (root : Name) (required : List Name) : CommandElabM Unit := do
    let mut seen : NameSet := {}
    let mut todo := [root]
    while let name :: rest := todo do
      todo := rest
      if seen.contains name then continue
      seen := seen.insert name
      if let some i := env.getModuleIdxFor? name then
        let mod := env.header.moduleNames[i.toNat]!
        unless (`RKPilot : Name).isPrefixOf mod || #[`InvariantGraphC2, `InvariantGraphHessian].contains mod do continue
      if let some info := env.find? name then
        todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do throwError "{root} is missing {name}"
    logInfo m!"{root} uses {String.intercalate ", " (required.map toString)}"
  checkPath ``fixed_target_second [``invariantSecondJet_of_invariance, ``transverseSecondJet.graph_forcing,
    ``CollarDetuning.change_direction, ``GraphInverse.increment]
  checkPath ``interior_curvature [``fixed_target_second, ``CollarDetuning.displacement, ``ciSup_le]
  checkPath ``jet_from_curvature [``fixed_x_derivatives, ``exists_deriv_eq_slope, ``collarGamma]
  checkPath ``uniform_actual_detuning_entrance [``uniform_actual_inner_tube, ``uniform_actual_tangent_entrance,
    ``OverlapOrbit.entry_normal_balance, ``reference_jets, ``uniform_divided_transverse_second,
    ``SecondVariation.stage_output, ``selected_transverse, ``SecondVariation.congr, ``boxStages_path,
    ``interior_curvature, ``jet_from_curvature, ``coupledChart.uniform_graph_curvature,
    ``PaperLib.Dynamics.contDiffExtOn_compFixedPoint]
  checkPath ``closed_launch_jet [``launch_coordinates, ``uniqueDiffOn_Icc]
  checkPath ``fixed_section_chain_rule [``SectionArc.distortion]
  logInfo m!"Audited {count} new theorem declarations. Checked the selected collar, stage jets, fixed-target Hessian, detuning chord and closed physical launch."

end
end ActualDetuningReadback
