module
public import RKPilot.GeneralTableau.DotMatchedShiftedSection
public import RKPilot.GeneralTableau.AdmissionBridgeActualTransport
import all RKPilot.GeneralTableau.BridgeTransportColumns
import all RKPilot.GeneralTableau.InnerProjectionJet
import all RKPilot.GeneralTableau.ActualInnerTube

/-! Use only the section, the raw strip and the local base estimates
of AdmissionBridgeGerms. In particular no invariant graph equation
for the original exterior completion occurs in this seed. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning AdmissionJets ActualDetuningReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ}
  {U : Uniform} {w : Wing} {d r h A E M W C K Q B : ℝ}
  {S : Plane→ℝ} {e : Plane≃ₜ Plane} {a : ℝ→ℝ} {N : ℝ→ℕ} {y : ℝ→ℝ}

structure ShiftedSeed (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (d r h A E M C K Q B : ℝ) (S : Plane → ℝ) (e : Plane ≃ₜ Plane)
    (a : ℝ → ℝ) (N : ℝ → ℕ) (y : ℝ → ℝ) : Prop
    extends ShiftedSection T J φ U w d r h K C S e a N y where
  joint : boundedJointJet 7 B S
  reference : InnerReference.Bounds J φ U.δ M
  raw : RawJets T J φ U w d r h A E
  ambient : ∀ q : BaseInput, (bridgeInput w r q).1 ∈ chartRectangle U → |q.2| ≤ A+1 →
    BridgeAmbient T J φ w d r h Q 7 q

theorem ShiftedSeed.source_bounds (g : ShiftedSeed T J φ U w d r h A E M C K Q B S e a N y)
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (Mp : 0≤M) (cap : M*(1+W)+1≤A)
    (width : ∀ L∈Icc U.Llo U.Lhi, |L|≤W)
    {L t : ℝ} (hl : L∈Icc U.Llo U.Lhi) (ht : t∈Icc (3*U.δ/4) (a L)) {i : ℕ} (hi : i≤N L) :
    let p := point T J φ w d r h S i (t,L)
    OverlapOrbit.radius w p∈Ioc 0 (7*U.δ/8) ∧ |dividedHeight φ (r^2) p|≤A ∧
      |excess J φ (r^2) L p|≤min (1/64) (K*r) := by
  let p := fun j => point T J φ w d r h S j (t,L)
  obtain ⟨m,live,ret⟩ := g.retained L hl t ht
  have pos : 0<OverlapOrbit.radius w (p i) := (div_pos_iff_of_pos_right rp).mp (ret.positive i (hi.trans live))
  have ex : |excess J φ (r^2) L (p i)|≤min (1/64) (K*r) := ret.height i (hi.trans live)
  have upper (j : ℕ) (hj : j≤N L+1) : OverlapOrbit.radius w (p j)≤7*U.δ/8 := by
    induction j with
    | zero => exact (radius_base w L t).trans_le (ht.2.trans (g.launch L hl).2)
    | succ j ih =>
      have d := (ret.edge j (show j≤m by omega)).2.1
      change h*r/8≤OverlapOrbit.radius w (p j)/r-OverlapOrbit.radius w (p (j+1))/r at d
      have diff := (div_le_div_iff_of_pos_right rp).mp (show OverlapOrbit.radius w (p (j+1))/r≤OverlapOrbit.radius w (p j)/r by
        linarith only [d,mul_pos hp rp])
      exact diff.trans (ih (by omega))
  have upper' := upper i (by omega)
  have hx : |(p i).1|≤U.δ := (radius_abs w (p i) pos.le).trans_le (upper'.trans (by linarith only [valid.1]))
  have nx : (p i).1≠0 := by intro z; have eq := radius_abs w (p i) pos.le; rw [z,abs_zero] at eq; linarith
  have c := (g.reference.height (p i).1 L hx nx).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (width L hl)) Mp)
  have b := norm_le_norm_sub_add (dividedHeight φ (r^2) (p i)) (collarGamma J φ ((p i).1,L))
  change |dividedHeight φ (r^2) (p i)|≤|excess J φ (r^2) L (p i)|+|collarGamma J φ ((p i).1,L)| at b
  exact ⟨⟨pos,upper'⟩,by linarith only [b,c,ex.trans (min_le_left ..),cap],ex⟩

theorem ShiftedSeed.phase_ambient (g : ShiftedSeed T J φ U w d r h A E M C K Q B S e a N y)
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (Mp : 0≤M) (cap : M*(1+W)+1≤A)
    (width : ∀ L∈Icc U.Llo U.Lhi, |L|≤W)
    {L t : ℝ} (hl : L∈Icc U.Llo U.Lhi) (ht : t∈Icc (3*U.δ/4) (a L)) {i : ℕ} (hi : i≤N L) :
    BridgeAmbient T J φ w d r h Q 7 (phaseInput (scaledPhase T J φ w d r h S i) (t,L)) := by
  obtain ⟨loc,height,_⟩ := g.source_bounds valid rp hp Mp cap width hl ht hi
  apply g.ambient
  · rw [scaled_input_recovers rp]
    have x := (radius_abs w _ loc.1.le).trans_le (loc.2.trans (by linarith only [valid.1] : 7*U.δ/8≤5*U.δ/2))
    exact ⟨abs_le.mp x,⟨by linarith only [hl.1],by linarith only [hl.2]⟩⟩
  · exact height.trans (by linarith)

theorem ShiftedSeed.phase_high_regular
    (g : ShiftedSeed T J φ U w d r h A E M C K Q B S e a N y)
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (Mp : 0≤M) (cap : M*(1+W)+1≤A)
    (width : ∀ L∈Icc U.Llo U.Lhi, |L|≤W)
    {L t : ℝ} (hl : L∈Icc U.Llo U.Lhi) (ht : t∈Icc (3*U.δ/4) (a L)) :
    ∀ i≤N L+1, ContDiffAt ℝ 7 (scaledPhase T J φ w d r h S i) (t,L) := by
  let q := scaledPhase T J φ w d r h S
  intro i hi
  induction i with
  | zero =>
    rw [scaledPhase_zero rp]
    exact (contDiffAt_fst.div_const r).prodMk
      (g.joint.1.contDiffAt.comp (t,L) (show ContDiffAt ℝ 7 (fun b : Plane => base w b.2 b.1) (t,L) by
        unfold base; fun_prop))
  | succ i ih =>
    have r₀ := ih (by omega)
    have ambient := g.phase_ambient valid rp hp Mp cap width hl ht (show i≤N L by omega)
    have baseReg : ContDiffAt ℝ 7 (bridgeBase T J φ w d r h) (phaseInput (q i) (t,L)) := by
      have reg := ambient.base_increment.regular.of_le (by simp : (7:ℕ∞ω)≤ω)
      have eq : bridgeBase T J φ w d r h = fun p => (bridgeBase T J φ w d r h p-p.1)+p.1 := by
        funext p; abel
      rw [eq]
      exact reg.add contDiffAt_fst
    have inpReg : ContDiffAt ℝ 7 (phaseInput (q i)) (t,L) :=
      (r₀.fst.prodMk contDiffAt_snd).prodMk r₀.snd
    have eq : q (i+1) = fun b => ((bridgeBase T J φ w d r h (phaseInput (q i) b)).1,
        bridgeNormal T J φ w d r h (phaseInput (q i) b)) := by
      funext b
      have x := scaled_phase_step (T := T) (J := J) (φ := φ) (w := w)
        (d := d) (h := h) (S := S) rp i b
      exact Prod.ext (congrArg Prod.fst x.1).symm x.2.symm
    change ContDiffAt ℝ 7 (q (i+1)) (t,L)
    rw [eq]
    exact ((baseReg.comp (t,L) inpReg).fst).prodMk
      ((ambient.normal_regular.of_le (by simp : (7:ℕ∞ω)≤ω)).comp (t,L) inpReg)

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
