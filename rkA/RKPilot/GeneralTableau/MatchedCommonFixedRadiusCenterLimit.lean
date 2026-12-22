module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusCompatibilityRetained

/-! R39. Global closed-detuning readback of the actual same-selection
one-wing limit. The center is the original glued graph function, not
a separately chosen local section. The continuous coefficient is
exactly the R38 stopped anchor. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot.Sharp ParallelWeightedTransport
open A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

/-- Restrict an actual R36 joint column to a fixed spatial abscissa,
including the two closed detuning faces. -/
theorem quadrature_fixed_abscissa_contDiffOne {U : Uniform} {r z : ℝ}
    {F : Plane→ℝ} {A : Plane→Plane→L[ℝ] ℝ}
    (valid : U.valid) (hz : z∈Icc 0 (fixedRadiusQuadratureEnd U r))
    (reg : ∀ p∈fixedRadiusQuadratureRect U r,
      HasFDerivWithinAt F (A p) (fixedRadiusQuadratureRect U r) p)
    (cont : ContinuousOn A (fixedRadiusQuadratureRect U r)) :
    ContDiffOn ℝ 1 (fun L=>F (z,L)) (Icc U.Llo U.Lhi) := by
  let I := Icc U.Llo U.Lhi
  let l := fun L : ℝ=>(z,L)
  have map : MapsTo l I (fixedRadiusQuadratureRect U r) := fun L hL=>⟨hz,hL⟩
  have der (L : ℝ) (hL : L∈I) : HasDerivWithinAt (F ∘ l) (A (z,L) (0,1)) I L :=
    (reg (z,L) (map hL)).comp_hasDerivWithinAt L
      ((hasDerivAt_const L z).prodMk (hasDerivAt_id' L)).hasDerivWithinAt map
  have cc : ContinuousOn (fun L=>A (z,L) (0,1)) I :=
    (cont.comp (by unfold l; fun_prop) map).clm_apply continuousOn_const
  have uid := uniqueDiffOn_Icc valid.2.1
  apply (contDiffOn_one_iff_derivWithin uid).mpr
  refine ⟨fun L hL=>(der L hL).differentiableWithinAt,?_⟩
  exact cc.congr (fun L hL=>(der L hL).derivWithin (uid L hL))

/-- The actual continuous R38 coefficient is C¹ on the entire
admitted detuning interval. No step or count enters this proof. -/
theorem fixed_radius_stopped_anchor_contDiffOne {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {r Mv Kq : ℝ} {V : Plane→ℝ}
    (valid : U.valid) (rp : 0<r) (reg : boundedJointJet 4 Mv V)
    (kernel : QuadratureSpatialJet (fixedRadiusQuadratureRect U r)
      (fixedRadiusNormalKernel U f w r) (quadratureKernelColumn U f w r) Kq)
    (source : QuadratureSpatialJet (fixedRadiusQuadratureRect U r)
      (fixedRadiusWeightedSource T U f w r) (quadratureWeightedSourceColumn T U f w r) Kq) :
    ContDiffOn ℝ 1 (fixedRadiusStoppedAnchor T U f w r V) (Icc U.Llo U.Lhi) := by
  let z := 3*U.δ/(4*r)
  let I := Icc U.Llo U.Lhi
  let F := fixedRadiusWeightedSource T U f w r
  have hz : z∈Icc 0 (fixedRadiusQuadratureEnd U r) :=
    (fixed_radius_overlap_rectangle valid rp (fixed_radius_anchor_mem valid rp)
      (show U.Llo∈I from ⟨le_rfl,valid.2.1.le⟩)).1
  have k := quadrature_fixed_abscissa_contDiffOne valid hz kernel.regular kernel.continuous
  have Z0 : 0≤fixedRadiusQuadratureEnd U r := hz.1.trans hz.2
  obtain ⟨preg,pcont⟩ := quadrature_primitive_regular Z0 source
  have p := quadrature_fixed_abscissa_contDiffOne valid hz preg pcont
  have g : ContDiff ℝ 1 (fun L=>fixedRadiusGamma T w r V (z,L)) := by
    unfold fixedRadiusGamma OverlapOrbit.base
    exact ((reg.1.of_le (by decide : (1:ℕ∞ω)≤↑(4:ℕ))).comp (by fun_prop)).sub contDiff_const
  exact (k.mul g.contDiffOn).sub (contDiffOn_const.mul p)

/-- Genuine regularity of the continuous reference center in the
same L coordinate, read from the actual comparator. -/
theorem actual_flow_center_contDiffOne {U : Uniform} {f : Selection} {w : Wing} {r : ℝ}
    (valid : U.valid) (geom : ActualFlowComparatorGeometry U f w r) :
    ContDiffOn ℝ 1 (f.u w 0) (Icc U.Llo U.Lhi) := by
  let I := Icc U.Llo U.Lhi
  have map : MapsTo (fun l : ℝ=>((0:ℝ),l)) I (comparatorRectangle U) :=
    fun l hl=>⟨⟨le_rfl,valid.1.le⟩,hl⟩
  have der (l : ℝ) (hl : l∈I) : HasDerivWithinAt (f.u w 0)
      (comparatorFlowDetuning U f w (0,l)) I l := by
    simpa only [orientedFlowHeight,mul_zero] using geom.detuning (0,l) (map hl)
  have cc : ContinuousOn (fun l=>comparatorFlowDetuning U f w (0,l)) I :=
    geom.detuningCont.comp (by fun_prop) map
  have uid := uniqueDiffOn_Icc valid.2.1
  apply (contDiffOn_one_iff_derivWithin uid).mpr
  exact ⟨fun l hl=>(der l hl).differentiableWithinAt,
    cc.congr (fun l hl=>(der l hl).derivWithin (uid l hl))⟩

/-- Global fixed-r comparison, in the literal center function and
L derivative. E is independent of the step in an application of R38.
The C² field is the selected physical numerical center. -/
structure ActualFixedRadiusCenterComparison {ρ : Radii} {n : ℕ} (T : Table n)
    (φ : ℝ→ℝ) (U : Uniform) (f : Selection) (w : Wing)
    (d r h E : ℝ) (S V : Plane→ℝ) (a : ℝ→ℝ) (N : ℝ→ℕ) : Prop where
  physical : ContDiffOn ℝ 2 (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0) (Icc U.Llo U.Lhi)
  normalized : ContDiffOn ℝ 1
    (normalizedHermiteCenter T f w r h (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0)) (Icc U.Llo U.Lhi)
  coefficient : ContDiffOn ℝ 1 (fixedRadiusStoppedAnchor T U f w r V) (Icc U.Llo U.Lhi)
  bound :
    let I := Icc U.Llo U.Lhi
    let cn := normalizedHermiteCenter T f w r h (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0)
    let χ := fixedRadiusStoppedAnchor T U f w r V
    ∀ L∈I, |cn L-χ L|≤E*h ∧ |derivWithin cn I L-derivWithin χ I L|≤E*h

set_option maxHeartbeats 2800000 in
/-- Read every local R38 chart as the germ of the single selected
center function, even when the retained count changes. The actual
R22 phase regularity supplies the C² center, and local comparison
becomes a global C¹ bound with precisely the R38 constant. -/
theorem same_completed_fixed_radius_global_center {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing} {f : Selection} {S V : Plane→ℝ}
    {a : ℝ→ℝ} {N : ℝ→ℕ} {b : Rates}
    {d r h C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter
      Cstar Ccenter G A M Cquad Bmul Cmul Cgap Kq : ℝ}
    (valid : U.valid) (rp : 0<r) (reg : boundedJointJet 4 Mv V)
    (geom : ActualFlowComparatorGeometry U f w r)
    (kernel : QuadratureSpatialJet (fixedRadiusQuadratureRect U r)
      (fixedRadiusNormalKernel U f w r) (quadratureKernelColumn U f w r) Kq)
    (source : QuadratureSpatialJet (fixedRadiusQuadratureRect U r)
      (fixedRadiusWeightedSource T U f w r) (quadratureWeightedSourceColumn T U f w r) Kq)
    (phaseReg : ∀ L∈Icc U.Llo U.Lhi, ∀ i≤N L+1, ∀ t∈Icc (3*U.δ/4) (a L),
      ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L))
    (data : SameCompletedFixedRadiusCompatibility (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
      B Bmix Mv K C Γ Qmax f S V Couter a N Cstar Ccenter G A M Cquad Bmul Cmul Cgap b) :
    ActualFixedRadiusCenterComparison (ρ:=ρ) T φ U f w d r h (Ccenter+Cquad*r+Cgap*r) S V a N := by
  let I := Icc U.Llo U.Lhi
  let y := sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0
  let cn := normalizedHermiteCenter T f w r h y
  let χ := fixedRadiusStoppedAnchor T U f w r V
  have yreg : ContDiffOn ℝ 2 y I := by
    intro L hl
    obtain ⟨t,ht,zero,g,germ,_⟩ := data.2.2 L hl
    have atZero : target (phaseImage T (canonicalDatum ρ) φ w d r h S (N L+1)) (t,L)=(0,L) := by
      refine Prod.ext ?_ rfl
      change outward w*(arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0
      rw [zero,mul_zero]
    have e := g.height_smooth (phaseReg L hl _ le_rfl t ht)
    rw [atZero] at e
    have d : ContDiffAt ℝ 2 (fun l : ℝ=>g.height (0,l)) L := e.comp L (by fun_prop)
    exact d.contDiffWithinAt.congr_of_eventuallyEq germ (germ.eq_of_nhdsWithin hl)
  have cnreg : ContDiffOn ℝ 1 cn I := by
    unfold cn normalizedHermiteCenter
    exact (((yreg.of_le (by decide)).sub (actual_flow_center_contDiffOne valid geom)).div_const _).sub contDiffOn_const
  have cr := fixed_radius_stopped_anchor_contDiffOne (T:=T) valid rp reg kernel source
  refine ⟨yreg,cnreg,cr,?_⟩
  dsimp only
  intro L hl
  obtain ⟨t,ht,zero,g,germ,chart,actual,each,fD,fV,fRate,motion,gap,edges,quad,read,cell,pre,newRead,endData⟩ :=
    data.2.2 L hl
  have bd := endData.center
  have dc : HasDerivWithinAt cn (derivWithin cn I L) I L :=
    ((cnreg.differentiableOn (by decide)) L hl).hasDerivWithinAt
  have dh : HasDerivWithinAt χ (derivWithin χ I L) I L :=
    ((cr.differentiableOn (by decide)) L hl).hasDerivWithinAt
  have eq := (dc.sub dh).derivWithin (uniqueDiffOn_Icc valid.2.1 L hl)
  refine ⟨bd.value,?_⟩
  rw [←eq]
  exact bd.rate

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
