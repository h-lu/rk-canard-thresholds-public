module
public import RKPilot.GeneralTableau.ActualTransportBounds
import all RKPilot.GeneralTableau.ActualTransportBounds
import all RKPilot.GeneralTableau.BridgeCurvatureBound
import all RKPilot.GeneralTableau.BridgeSpatialCurvature
import all RKPilot.GeneralTableau.BridgeSpatialStages
import all RKPilot.GeneralTableau.BridgeTransportArc
import all RKPilot.GeneralTableau.BridgeTransportSelection
import all RKPilot.GeneralTableau.BridgeTransportEstimates
import all RKPilot.GeneralTableau.BridgeTransportColumns
import all RKPilot.GeneralTableau.BridgeReferenceSlope
import all RKPilot.GeneralTableau.BridgeTransportSum
import all ActualSectionDetuningReadback
import all ActualDetuningReadback
import Lean.Util.CollectAxioms

/-! Read the uniform transport on the actual zero phase and audit its dependencies.

Offline source replay from `formalization/` on the indicated parent with
these new sources present. The original replay helpers supply the pinned
archives, compiler flags, package paths and object manifests.

```sh
python3 -B - <<'PY'
import os, runpy, subprocess, tempfile
from pathlib import Path
s = runpy.run_path('check-actual-section-detuning.py')
base, graph, parent = s['base'], s['graph'], s['parent']
env = dict(os.environ, LEAN_NUM_THREADS='1', OMP_NUM_THREADS='1', GIT_OPTIONAL_LOCKS='0', LC_ALL='C')
head = '11092966d4d3847c08dae3a143042293f673f464'
assert s['git'](env, 'rev-parse', 'HEAD').decode().strip() == head
s['git'](env, 'diff', '--quiet', head, '--')
base.check_inputs(Path('../reference-a05'), base.REFERENCE)
base.check_inputs(Path.cwd(), base.PINS)
assert subprocess.check_output(['lean', '--githash'], text=True).strip() == graph.LEAN_REV
packages = graph.pinned_packages(env)
with tempfile.TemporaryDirectory() as tmp:
    build = Path(tmp)
    env['LEAN_PATH'] = os.pathsep.join(map(str, [build, *packages]))
    old, recent = s['source_order'](build, env)
    assert s['source_digest'](recent) == s['NEW_SOURCES']
    elab = parent.previous.earlier.actual.elaborate
    for name, (src, flags) in old.items():
        elab(name, src, build, env, flags)
    s['verify_objects'](build, old, s['PARENT_OBJECTS'])
    for name, src in recent.items():
        elab(name, src, build, env)
    s['verify_objects'](build, recent, s['NEW_OBJECTS'])
    names = ('BridgeTransportSum BridgeReferenceSlope BridgeSpatialStages BridgeTransportColumns '
             'BridgeTransportSelection BridgeTransportEstimates BridgeSpatialCurvature '
             'BridgeTransportArc BridgeCurvatureBound ActualTransportBounds').split()
    new = ['RKPilot.GeneralTableau.' + n for n in names] + ['ActualTransportBoundsReadback']
    print('New source manifest SHA-256', s['source_digest']({n: base.source(n) for n in new}), flush=True)
    for name in new:
        elab(name, base.source(name), build, env)
    for name in [*recent, *new]:
        graph.kernel(name, env)
    pieces, digest = parent.previous.closure(build, new)
    print('Verified', len(old) + len(recent), 'inherited and', len(new), 'new local modules.',
          'New object pieces', len(pieces), 'SHA-256', digest, flush=True)
PY
```
-/
@[expose] public section
namespace ActualTransportBoundsReadback
open Set Filter RKPilot RKPilot.SmallStep RKPilot.SmallStep.CompactFold Physical
open CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection CollarDetuning BridgeDetuning
open ActualDetuningReadback
open scoped Topology ContDiff
noncomputable section

/-- Exact scale of the remaining second detuning estimate, with within
derivatives also at the detuning faces. -/
theorem zero_second_scale {ρ : Radii} {J : Data ρ} {φ y : ℝ → ℝ} {r L M : ℝ} (I : Set ℝ)
    (rp : 0 < r) (zero : referenceSlope J φ 0 = 0) :
    let W := fun l => (y l-φ 0)/r^2-continuedReference J φ 0 l
    |derivWithin (derivWithin W I) I L| ≤ M*r ↔
      |derivWithin (derivWithin y I) I L| ≤ M*r^3 := by
  let W := fun l => (y l-φ 0)/r^2-continuedReference J φ 0 l
  have form : W = fun l => (y l-φ 0)/r^2-continuedReference J φ 0 0 := by
    funext l; simp only [W,continuedReference,zero,mul_zero,add_zero]
  have first : derivWithin W I = fun l => derivWithin y I l/r^2 := by
    funext l
    rw [form,derivWithin_sub_const,derivWithin_div_const,derivWithin_sub_const]
  change |derivWithin (derivWithin W I) I L| ≤ _ ↔ _
  rw [first,derivWithin_div_const,abs_div,abs_of_pos (sq_pos_of_pos rp),div_le_iff₀ (sq_pos_of_pos rp)]
  ring_nf

/-- Every detuning has a unique launch on the last actual arc over zero.
It supplies the first detuning bound and the exact normalization of the
second detuning bound for that same section function. -/
theorem uniform_fixed_zero_transport {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ),
      U.valid ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      ∀ J ∈ G, ∀ w (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∃ S e a N y,
        let T := F.atParam θ
        let I := Icc U.Llo U.Lhi
        let W₀ := fun l => (y l-φ J 0)/r^2-continuedReference J (φ J) 0 l
        CollarChoice T J (φ J) U w d r h ℓ S e ∧ SectionFamily T J (φ J) U w d r h C S e a N y ∧
        ContDiffOn ℝ 2 y I ∧ ∀ L ∈ I, ∃! t, t ∈ Icc (3*U.δ/4) (a L) ∧
          (arcPoint T J (φ J) w d r h L S (N L+1) t).1 = 0 ∧ |derivWithin y I L| ≤ B*r^3 ∧
          (∀ g : TargetChart (phaseImage T J (φ J) w d r h S (N L+1)) (t,L),
            |derivWithin (innerExcess J (φ J) w r g.height 0) I L| ≤ B*r) ∧
          ∀ M, |derivWithin (derivWithin W₀ I) I L| ≤ M*r ↔
            |derivWithin (derivWithin y I) I L| ≤ M*r^3 := by
  obtain ⟨R,rp,H,hp,B,bp,_,_,_,_,C,cp,ℓ,lp,U,φ,d,dp,valid,_,crit,win,_,sel⟩ :=
    uniform_actual_transport_bounds hΩ hn F CW A₀ ℓ₀
  refine ⟨R,rp,H,hp,B,bp,C,cp,ℓ,lp,U,φ,d,dp,valid,crit,win,?_⟩
  intro J hJ w θ r hr h hh
  obtain ⟨S,e,a,N,y,c,f,_,reg,_,est⟩ := sel J hJ w θ r hr h hh
  refine ⟨S,e,a,N,y,c,f,reg,?_⟩
  intro L hl
  obtain ⟨t,⟨hs,hit⟩,unique⟩ := (f.arc L hl).phase
  have rate := est L hl
  have zero := referenceSlope_zero hn hJ (fun i => by simpa using (hΩ i).1.trans (hΩ i).2) (crit J hJ).1
  refine ⟨t,⟨hs,hit,rate.1,?_,fun _ => zero_second_scale _ hr.1 zero⟩,
    fun s h => unique s ⟨h.1,h.2.1⟩⟩
  intro g
  have first := ((rate.2.2 t hs).2.2 (N L+1) le_rfl).2 g |>.1
  have atZero : (phaseImage (F.atParam θ) J (φ J) w d r h S (N L+1) (t,L)).1 = 0 := by
    change outward w*_ = 0
    rw [hit,mul_zero]
  rwa [atZero,zero_div] at first

#print axioms uniform_actual_transport_bounds
#print axioms retained_arc_transport
#print axioms retained_spatial_curvature
#print axioms uniform_fixed_zero_transport

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #[`RKPilot.GeneralTableau.BridgeTransportSum, `RKPilot.GeneralTableau.BridgeReferenceSlope,
    `RKPilot.GeneralTableau.BridgeTransportColumns, `RKPilot.GeneralTableau.BridgeTransportEstimates,
    `RKPilot.GeneralTableau.BridgeSpatialStages, `RKPilot.GeneralTableau.BridgeTransportSelection,
    `RKPilot.GeneralTableau.BridgeTransportArc, `RKPilot.GeneralTableau.BridgeSpatialCurvature,
    `RKPilot.GeneralTableau.BridgeCurvatureBound, `RKPilot.GeneralTableau.ActualTransportBounds]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (name, info) in env.constants.toList do
    let own := match env.getModuleIdxFor? name with
      | some i => modules.contains env.header.moduleNames[i.toNat]!
      | none => (`ActualTransportBoundsReadback : Name).isPrefixOf name
    unless own do continue
    if info.isAxiom then throwError "Unexpected axiom {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
    if info matches .thmInfo _ then count := count + 1
  let required := [``uniform_actual_inner_tube,``interior_curvature,``jet_from_curvature,
    ``actual_centered_forcing,``retained_step,``seam_target_jet,``section_derivatives,
    ``selected_section_germ,``SectionArc.phase,``referenceSlope_zero,``continuedReference_limit,
    ``retained_arc_transport,``inner_target_cover,``innerExcess_derivative,``centered_error,``two_inverse_bound,
    ``transport_mass,``bound_of_transport_mass,``forcing_sum_of_mass,``stage_radius_germ,``selected_spatial_second,
    ``spatial_curvature_step,``retained_spatial_curvature,``centered_spatial_estimate,``zero_second_scale]
  let mut todo := [``uniform_fixed_zero_transport]
  let mut seen : NameSet := {}
  while let name :: rest := todo do
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    if let some i := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[i.toNat]!
      unless (`RKPilot : Name).isPrefixOf mod || #[`ActualDetuningReadback,`InvariantGraphC2,`InvariantGraphHessian].contains mod do continue
    if let some info := env.find? name then
      todo := info.getUsedConstantsAsSet.toList ++ todo
  for name in required do
    unless seen.contains name do throwError "Missing dependency {name}"
  logInfo m!"Audited {count} new theorem declarations and {required.length} required dependencies of the fixed-zero result."

end
end ActualTransportBoundsReadback
