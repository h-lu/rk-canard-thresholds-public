module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusCompatibilityEndpoints

/-! R38. Attach continuous compatibility to the very same R37 moving
terminal, with the original correction and count. The R25 reference
and correction clauses are retained explicitly, because the R37
aggregate by itself does not contain the R09 equation. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport Finset
open A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

/-- At a fixed admissible overlap radius the joint quadrature and
the actual V give the fixed-abscissa L derivative, at both L faces. -/
theorem fixed_radius_stopped_fixed_L_column {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {r z L Mv Kq : ℝ} {V : Plane→ℝ}
    (valid : U.valid) (rp : 0<r) (reg : boundedJointJet 4 Mv V)
    (kernel : QuadratureSpatialJet (fixedRadiusQuadratureRect U r)
      (fixedRadiusNormalKernel U f w r) (quadratureKernelColumn U f w r) Kq)
    (source : QuadratureSpatialJet (fixedRadiusQuadratureRect U r)
      (fixedRadiusWeightedSource T U f w r) (quadratureWeightedSourceColumn T U f w r) Kq)
    (hz : z∈fixedRadiusRetainedOverlap U r) (hl : L∈Icc U.Llo U.Lhi) :
    HasDerivWithinAt (fun l=>fixedRadiusStoppedAt T U f w r V (z,l))
      (fixedRadiusStoppedLColumn T U f w r V (z,L)) (Icc U.Llo U.Lhi) L := by
  let I := Icc U.Llo U.Lhi
  let Z := fun _ : ℝ=>z
  let F := fixedRadiusWeightedSource T U f w r
  let C := quadratureWeightedSourceColumn T U f w r
  have room := fixed_radius_overlap_rectangle valid rp hz hl
  have near : ∀ᶠ l in 𝓝[I] L,(Z l,l)∈fixedRadiusQuadratureRect U r := by
    filter_upwards [self_mem_nhdsWithin] with l h
    exact fixed_radius_overlap_rectangle valid rp hz h
  have dz : HasDerivWithinAt Z 0 I L := hasDerivWithinAt_const L I z
  have kg := quadrature_moving_column kernel.regular room near dz
  rw [fixed_radius_normal_kernel_column_apply] at kg
  simp only [mul_zero,zero_add,mul_one] at kg
  have dg := fixed_radius_gamma_moving (T:=T) (w:=w) (r:=r) reg dz
  simp only [mul_zero,zero_add] at dg
  have Z0 : 0≤fixedRadiusQuadratureEnd U r := by
    unfold fixedRadiusQuadratureEnd
    exact div_nonneg (mul_nonneg (by norm_num) (div_nonneg valid.1.le rp.le)) (by norm_num)
  have dc := quadrature_moving_column (u:=Z) (quadrature_primitive_regular Z0 source).1 room near dz
  rw [show quadraturePrimitiveColumn F C (z,L) (0,1)=
    (∫ t in (0:ℝ)..z,C (t,L) (0,1)) by simp [quadraturePrimitiveColumn,quadraturePrimitive,comparatorColumns_apply]] at dc
  exact (kg.mul dg).sub (dc.const_mul (outward w))

/-- Local terminal and anchor readback on one original fixed-count
moving graph. This does not assert identification of two different
stopping-count constructions. -/
structure FixedRadiusRetainedEndpointCompatibility {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (r L E : ℝ) (N : ℕ) (p : ℕ→ℝ→Plane)
    (V : Plane→ℝ) (cn : ℝ→ℝ) : Prop where
  terminalOverlap : ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,(p N l).1/r∈fixedRadiusRetainedOverlap U r
  stoppedGerm : retainedFixedRadiusContinuousStoppedExpression T U f w r N p V=ᶠ[𝓝[Icc U.Llo U.Lhi] L]
    fixedRadiusStoppedAnchor T U f w r V
  movingColumn : HasDerivWithinAt (retainedFixedRadiusContinuousStoppedExpression T U f w r N p V)
    (fixedRadiusStoppedLColumn T U f w r V ((p N L).1/r,L)) (Icc U.Llo U.Lhi) L
  anchorColumn : HasDerivWithinAt (fixedRadiusStoppedAnchor T U f w r V)
    (fixedRadiusStoppedLColumn T U f w r V (3*U.δ/(4*r),L)) (Icc U.Llo U.Lhi) L
  columnEquality : fixedRadiusStoppedLColumn T U f w r V ((p N L).1/r,L)=
    fixedRadiusStoppedLColumn T U f w r V (3*U.δ/(4*r),L)
  center : DetuningJetBound (Icc U.Llo U.Lhi) L E
    (fun l=>cn l-fixedRadiusStoppedAnchor T U f w r V l)

set_option maxHeartbeats 2000000 in
/-- Remove the moving terminal only after the actual overlap
membership, endpoint identity, and total derivative cancellation
have been proved. The R37 bound and normalized numerical center
are unchanged. -/
theorem actual_fixed_radius_retained_endpoint_readback {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {φ : ℝ→ℝ} {w : Wing} {r cap κ m B Mv d h0 Bmix h Kmesh L Cquad Kq Cgap Ccenter : ℝ}
    {buf : CompletionBuffer U w m} {f : Selection} {Sf V : Plane→ℝ} {cn : ℝ→ℝ}
    {N : ℕ} {p : ℕ→ℝ→Plane}
    (data : ActualFixedRadiusCollarCorrection (ρ:=ρ) T U φ w r cap κ m B Mv buf f Sf V)
    (valid : U.valid) (valid' : (bridgeAdmissionGeometry U cap).valid)
    (Bm1 : 1≤Bmix) (ord : orderTwo T) (rows : RowBound (oriented T w).1 Bmix)
    (faces : HermiteMixedFaces T (bridgeAdmissionGeometry U cap) d r h0 Bmix)
    (geom : ActualFlowComparatorGeometry (bridgeAdmissionGeometry U cap) f w r)
    (kernel : QuadratureSpatialJet (fixedRadiusQuadratureRect (bridgeAdmissionGeometry U cap) r)
      (fixedRadiusNormalKernel (bridgeAdmissionGeometry U cap) f w r)
      (quadratureKernelColumn (bridgeAdmissionGeometry U cap) f w r) Kq)
    (source : QuadratureSpatialJet (fixedRadiusQuadratureRect (bridgeAdmissionGeometry U cap) r)
      (fixedRadiusWeightedSource T (bridgeAdmissionGeometry U cap) f w r)
      (quadratureWeightedSourceColumn T (bridgeAdmissionGeometry U cap) f w r) Kq)
    (hl : L∈Icc U.Llo U.Lhi)
    (motion : FixedRadiusRetainedNodeMotion (ρ:=ρ) T (bridgeAdmissionGeometry U cap) f w d r h Kmesh L N p)
    (quad : ActualRetainedFixedRadiusQuadrature T (bridgeAdmissionGeometry U cap) f w r h L Cquad N p)
    (radius : 3*U.δ/(4*r)≤(p N L).1/r)
    (old : FixedRadiusSameTerminalReadback (ρ:=ρ) T (bridgeAdmissionGeometry U cap) f w d r h L Cgap Ccenter N p V cn) :
    FixedRadiusRetainedEndpointCompatibility T (bridgeAdmissionGeometry U cap) f w r L
      ((Ccenter+Cgap*r)*h) N p V cn := by
  let U' := bridgeAdmissionGeometry U cap
  let I := Icc U.Llo U.Lhi
  let Fc := retainedFixedRadiusContinuousStoppedExpression T U' f w r N p V
  let Fa := fixedRadiusStoppedAnchor T U' f w r V
  have rp := faces.radius.1
  have near := actual_fixed_radius_terminal_overlap valid' rp hl motion quad radius
  have same : Fc=ᶠ[𝓝[I] L] Fa := by
    filter_upwards [near,self_mem_nhdsWithin] with l hz hl'
    unfold Fc
    rw [fixed_radius_stopped_at_terminal T U' f w rp N p V l]
    exact actual_fixed_radius_stopped_endpoint_independent data valid valid' Bm1 ord rows faces geom kernel source hz hl'
  have dc := actual_fixed_radius_moving_terminal_cancellation data valid valid' Bm1 ord rows faces geom hl motion quad radius
  have da : HasDerivWithinAt Fa (fixedRadiusStoppedLColumn T U' f w r V (3*U.δ/(4*r),L)) I L :=
    fixed_radius_stopped_fixed_L_column valid' rp data.correction kernel source (fixed_radius_anchor_mem valid rp) hl
  have dm := dc.congr_of_eventuallyEq same.symm (same.eq_of_nhdsWithin hl).symm
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have cols := (dm.derivWithin uid).symm.trans (da.derivWithin uid)
  refine ⟨near,same,dc,da,cols,old.center.congr hl ?_⟩
  filter_upwards [same] with l e
  change cn l-Fa l=cn l-Fc l
  rw [e]

/-- The literal R37 local chart statement with the new endpoint conclusion appended. -/
def SameCompletedFixedRadiusCompatibility {ρ : Radii} {n : ℕ} (T : Table n)
    (φ : ℝ→ℝ) (U : Uniform) (w : Wing)
    (d r h C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax : ℝ)
    (f : Selection) (S V : Plane→ℝ) (Couter : ℝ) (a : ℝ→ℝ) (N : ℝ→ℕ)
    (Cstar Ccenter G A M Cquad Bmul Cmul Cgap : ℝ) (b : Rates) : Prop :=
  SameCompletedFixedRadiusMultiplier (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
    B Bmix Mv K C Γ Qmax f S V Couter a N Cstar Ccenter G A M Cquad Bmul Cmul Cgap b ∧
  (∀ L∈Icc U.Llo U.Lhi, ∀ z∈fixedRadiusRetainedOverlap U r,
    HasDerivWithinAt (fun t=>fixedRadiusNormalKernel U f w r (t,L)*fixedRadiusGamma T w r V (t,L))
      (outward w*fixedRadiusWeightedSource T U f w r (z,L)) (fixedRadiusRetainedOverlap U r) z) ∧
  let I := Icc U.Llo U.Lhi
  let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
  let Cl := C27*(1+Kflow)
  let Cmult := movingMultiplierBudget U C27 Cjet Kmesh Cl Kflow (numericalMovingBudget U Csection Cpar Kseed)
  ∀ L∈I, ∃ t∈Icc (3*U.δ/4) (a L),
    (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0 ∧
    let q := phaseImage T (canonicalDatum ρ) φ w d r h S
    ∃ g : TargetChart (q (N L+1)) (t,L),
      (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0=ᶠ[𝓝[I] L] fun l=>g.height (0,l)) ∧
      let p := fun k=>retainedMovingPoint q g (N L+1-k)
      let center := sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0
      let cn := normalizedHermiteCenter T f w r h center
      let F0 := retainedFixedRadiusStoppedExpression (ρ:=ρ) T U f w d r h (N L+1) p V
      ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L (N L+1) p ∧
      ActualRetainedHermiteCenterDerivative (ρ:=ρ) T U f w d r h L B Bmix K C Kflow Kmesh Cl Cmult
        ((1+Kmesh*U.δ)*Couter) Mv Γ Qmax b (N L+1) p V center
        (movingCorrectedLaunchError q g w r h (f.m w) V) ∧
      ActualRetainedFixedRadiusResidual (ρ:=ρ) T U f w d r h L Cstar (N L+1) p ∧
      HasDerivWithinAt F0 (derivWithin F0 I L) I L ∧
      |cn L-F0 L|≤Ccenter*h ∧
      |derivWithin cn I L-derivWithin F0 I L|≤Ccenter*h ∧
      FixedRadiusRetainedNodeMotion (ρ:=ρ) T U f w d r h Kmesh L (N L+1) p ∧
      RetainedFixedRadiusJointGap (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p) I L (h*r) G (N L+1) ∧
      (∀ k<N L+1,
        FixedRadiusAlignedSourceGap (ρ:=ρ) T U f w d r h L A G (p (k+1)) (p k) ∧
        FixedRadiusMeshExpansion U f w r h L M (p (k+1)) (p k) ∧
        FixedRadiusMeshTimeExpansion U f w r h L
          (fixedRadiusMeshLengthBudget U r Kflow Kmesh M)
          (fixedRadiusTargetMeshBudget U r Kflow Kmesh M)
          (fixedRadiusMeshTimeBudget U r Kflow Kmesh M) (p (k+1)) (p k)) ∧
      ActualRetainedFixedRadiusQuadrature T U f w r h L Cquad (N L+1) p ∧
      FixedRadiusStoppedQuadratureReadback (ρ:=ρ) T U f w d r h L (Ccenter+Cquad*r) (N L+1) p V cn ∧
      (∀ k<N L+1,RetainedFixedRadiusMultiplierCell (ρ:=ρ) T U f w d r h L Bmul Cmul (p (k+1)) (p k)) ∧
      (∀ j≤N L+1,DetuningJetBound I L (fixedRadiusPrefixComparisonBudget U r Bmul Cmul*(h*r))
        (fun l=>retainedHermitePrefix (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p) j l-
          fixedRadiusNormalKernel U f w r ((p j l).1/r,l))) ∧
      FixedRadiusSameTerminalReadback (ρ:=ρ) T U f w d r h L Cgap (Ccenter+Cquad*r) (N L+1) p V cn ∧
      FixedRadiusRetainedEndpointCompatibility T U f w r L ((Ccenter+Cquad*r+Cgap*r)*h) (N L+1) p V cn

set_option maxHeartbeats 4000000 in
/-- Use the same quantitative positive R37 step ceiling, with no
new smallness comparison of h and r. The actual R25 reference and
correction data are chosen before h; the quadrature regularity is
obtained from the existing actual aligned comparator, not assumed
as a new compatibility hypothesis. -/
theorem same_completed_fixed_radius_compatibility {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {cap κ m Bref : ℝ}
    {buf : (w : Wing)→CompletionBuffer U w m}
    {d r h0 C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter
      G A M Cquad Cstar Ccenter : ℝ}
    (valid : U.valid) (valid' : (bridgeAdmissionGeometry U cap).valid)
    (Bm1 : 1≤Bmix) (ord : orderTwo T)
    (rows : RowBound T.1 Bmix) (inv : RowBound (inverseTable T).1 Bmix)
    (weights : ∑ i,|T.2.1 i|≤Bmix)
    (C270 : 0≤C27) (Cj0 : 0≤Cjet) (Kf0 : 0≤Kflow) (Cs0 : 0≤Csection)
    (Cp0 : 0≤Cpar) (Ks0 : 0≤Kseed) (G0 : 0≤G) (A0 : 0≤A) (M0 : 0≤M)
    (Mv0 : 0≤Mv) (qB : |heightShift T|≤Qmax)
    (upper : HermiteMixedFaces T (bridgeAdmissionGeometry U cap) d r h0 Bmix) :
    let U' := bridgeAdmissionGeometry U cap
    ∃ hmax>0,hmax≤h0 ∧ ∃ Bmul≥0,∃ Cmul≥0,∃ Cgap≥0,
      ∀ (w : Wing) (f : Selection) (Sf V : Plane→ℝ),
        ActualFixedRadiusCollarCorrection (ρ:=ρ) T U φ w r cap κ m Bref Mv (buf w) f Sf V →
        ∀ (h : ℝ) (S : Plane→ℝ) (a : ℝ→ℝ) (N : ℝ→ℕ) (b : Rates),
        h∈Ioc 0 hmax →
        HermiteMixedFaces T U' d r h Bmix →
        SameCompletedAlignedFlow (ρ:=ρ) T φ U' w d r h C27 Kflow Csection Cpar Kseed f S V Couter a N →
        ActualFiniteChordJets (ρ:=ρ) T U' d r h Cjet →
        SameCompletedFixedRadiusQuadrature (ρ:=ρ) T φ U' w d r h C27 Cjet Kflow Csection Cpar Kseed
          B Bmix Mv K C Γ Qmax f S V Couter a N Cstar Ccenter G A M Cquad b →
        SameCompletedFixedRadiusCompatibility (ρ:=ρ) T φ U' w d r h C27 Cjet Kflow Csection Cpar Kseed
          B Bmix Mv K C Γ Qmax f S V Couter a N Cstar Ccenter G A M Cquad Bmul Cmul Cgap b := by
  let U' := bridgeAdmissionGeometry U cap
  obtain ⟨hmax,hmaxp,le0,Bmul,Bmul0,Cmul,Cmul0,Cgap,Cgap0,mult⟩ :=
    same_completed_fixed_radius_multiplier (ρ:=ρ) (φ:=φ)
      (B:=B) (K:=K) (C:=C) (Γ:=Γ) (Couter:=Couter) (Cquad:=Cquad) (Cstar:=Cstar) (Ccenter:=Ccenter)
      valid' Bm1 ord rows inv weights C270 Cj0 Kf0 Cs0 Cp0 Ks0 G0 A0 M0 Mv0 qB upper
  obtain ⟨Kq,Kq1,jets⟩ := actual_fixed_radius_quadrature_integrands valid' Bm1 ord rows inv upper Kf0
  refine ⟨hmax,hmaxp,le0,Bmul,Bmul0,Cmul,Cmul0,Cgap,Cgap0,?_⟩
  intro w f Sf V correction h S a N b hh faces aligned finite data
  have old := mult w h f S V a N b hh faces aligned finite data
  obtain ⟨_,kernel,source,_⟩ := jets f w aligned.geometry aligned.parameterColumn
  have row : RowBound (oriented T w).1 Bmix := by cases w <;> assumption
  refine ⟨old,?_,?_⟩
  · intro L hl z hz
    exact actual_fixed_radius_continuous_compatibility correction valid valid' Bm1 ord row upper
      aligned.geometry kernel hz hl
  dsimp only
  intro L hl
  obtain ⟨t,ht,zero,g,germ,chart,actual,each,fD,fV,fRate,motion,gap,edges,quad,read,cell,pre,newRead⟩ := old.2 L hl
  let J := N L+1
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let p := fun k=>retainedMovingPoint q g (J-k)
  have radius : 3*U.δ/(4*r)≤(p J L).1/r := actual.2.2.2.1.radiusRoom.1
  have endData := actual_fixed_radius_retained_endpoint_readback correction valid valid' Bm1 ord row upper
    aligned.geometry kernel source hl motion quad radius newRead
  exact ⟨t,ht,zero,g,germ,chart,actual,each,fD,fV,fRate,motion,gap,edges,quad,read,cell,pre,newRead,endData⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
