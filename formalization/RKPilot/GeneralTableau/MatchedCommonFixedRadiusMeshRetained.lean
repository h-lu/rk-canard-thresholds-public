module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusMeshTime

/-! R35. Read the actual gap and mesh estimates on precisely the
R34 fixed-count charts. The old finite recurrence is transported
by uniqueness of the actual inverse phase, not by choosing an
independent graph or requiring differentiability of its count. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport Finset
open A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The R28 finite comparison is invariant under equality of the
actual moving node germs. This includes the differentiated
recurrence and not just the values at the central parameter. -/
theorem actual_retained_finite_comparison_germ {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h Cmult L : ℝ} {b : Rates} {N : ℕ}
    {p q : ℕ→ℝ→Plane} (same : ∀ k,p k=ᶠ[𝓝 L] q k)
    (old : ActualRetainedFiniteComparison (ρ:=ρ) T U f w d r h Cmult L b N q) :
    ActualRetainedFiniteComparison (ρ:=ρ) T U f w d r h Cmult L b N p := by
  let I := Icc U.Llo U.Lhi
  have atL (k : ℕ) : p k L=q k L := (same k).eq_of_nhds
  have eG (k : ℕ) : movingFiniteError T f w r h (p k)=ᶠ[𝓝 L] movingFiniteError T f w r h (q k) := by
    filter_upwards [same k] with l hl
    unfold movingFiniteError
    rw [hl]
  have mG (k : ℕ) : movingFiniteMultiplier (ρ:=ρ) T U f w d r h (p (k+1)) (p k)=ᶠ[𝓝 L]
      movingFiniteMultiplier (ρ:=ρ) T U f w d r h (q (k+1)) (q k) := by
    filter_upwards [same (k+1),same k] with l h1 h2
    unfold movingFiniteMultiplier movingAlignedSource
    rw [h1,h2]
  have rG (k : ℕ) : movingFiniteResidual (ρ:=ρ) T U f w d r h (p k)=ᶠ[𝓝 L]
      movingFiniteResidual (ρ:=ρ) T U f w d r h (q k) := by
    filter_upwards [same k] with l hl
    unfold movingFiniteResidual movingAlignedSource
    rw [hl]
  have ev (k : ℕ) := (eG k).eq_of_nhds
  have mv (k : ℕ) := (mG k).eq_of_nhds
  have rv (k : ℕ) := (rG k).eq_of_nhds
  have ed (k : ℕ) := (eG k).derivWithin_eq_of_nhds (s:=I)
  have md (k : ℕ) := (mG k).derivWithin_eq_of_nhds (s:=I)
  have rd (k : ℕ) := (rG k).derivWithin_eq_of_nhds (s:=I)
  unfold ActualRetainedFiniteComparison at old ⊢
  dsimp only at old ⊢
  simp only [I] at ed md rd
  simpa only [atL,ev,mv,rv,ed,md,rd] using old

/-- Every R34 stopped expression is retained as an unchanged
conjunct. The new local clause uses exactly its retained numerical
points, actual moving terminal, V and fixed-count phase; it contains
the actual full-chain gap, horizontal alignment and mesh expansion. -/
def SameCompletedFixedRadiusMesh {ρ : Radii} {n : ℕ} (T : Table n)
    (φ : ℝ→ℝ) (U : Uniform) (w : Wing)
    (d r h C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax : ℝ)
    (f : Selection) (S V : Plane→ℝ) (Couter : ℝ) (a : ℝ→ℝ) (N : ℝ→ℕ)
    (Cstar Ccenter G A M : ℝ) (b : Rates) : Prop :=
  SameCompletedFixedRadiusStopped (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
    B Bmix Mv K C Γ Qmax f S V Couter a N Cstar Ccenter b ∧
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
      ∀ k<N L+1,
        FixedRadiusAlignedSourceGap (ρ:=ρ) T U f w d r h L A G (p (k+1)) (p k) ∧
        FixedRadiusMeshExpansion U f w r h L M (p (k+1)) (p k) ∧
        FixedRadiusMeshTimeExpansion U f w r h L
          (fixedRadiusMeshLengthBudget U r Kflow Kmesh M)
          (fixedRadiusTargetMeshBudget U r Kflow Kmesh M)
          (fixedRadiusMeshTimeBudget U r Kflow Kmesh M) (p (k+1)) (p k)

set_option maxHeartbeats 4500000 in
/-- Uniform fixed-positive-radius actual numerical mesh expansion
on exactly the R34 same-selection family. Constants are chosen
before h, the wing, detuning, selected witnesses and stopping
count. The only hypotheses beyond the literal R34 data are the
already accepted aligned flow, phase regularity, wing admission
and R28 physical chord jets/smallness. -/
theorem same_completed_fixed_radius_mesh {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform}
    {d r h0 C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter η Ccell : ℝ}
    (valid : U.valid) (region : U.stageRegion=ball 0 d)
    (Bm1 : 1≤Bmix) (ord : orderTwo T)
    (rows : RowBound T.1 Bmix) (inv : RowBound (inverseTable T).1 Bmix)
    (weights : ∑ i,|T.2.1 i|≤Bmix)
    (C270 : 0≤C27) (Cj0 : 0≤Cjet) (Kf0 : 0≤Kflow) (Cs0 : 0≤Csection)
    (Cp0 : 0≤Cpar) (Ks0 : 0≤Kseed) (Ce0 : 0≤Couter) (Mv0 : 0≤Mv)
    (qB : |heightShift T|≤Qmax)
    (upper : HermiteMixedFaces T U d r h0 Bmix)
    (smallUpper : C27*h0*(1+comparatorSpatialBudget U)≤1/16) :
    ∃ G≥1, ∃ A≥1, ∃ M≥1, ∀ (w : Wing) (h : ℝ) (f : Selection) (Pmap : State→State)
      (S V : Plane→ℝ) (σ : Plane→Plane) (a : ℝ→ℝ) (N : ℝ→ℕ) (Cstar Ccenter : ℝ),
      HermiteMixedFaces T U d r h Bmix → h≤h0 →
      SameCompletedAlignedFlow (ρ:=ρ) T φ U w d r h C27 Kflow Csection Cpar Kseed f S V Couter a N →
      SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K Ccell Csection Pmap S σ a N →
      (∀ L∈Icc U.Llo U.Lhi, ∀ i≤N L+1, ∀ t∈Icc (3*U.δ/4) (a L),
        ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L)) →
      ActualFiniteChordJets (ρ:=ρ) T U d r h Cjet →
      SameCompletedFixedRadiusStopped (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
        B Bmix Mv K C Γ Qmax f S V Couter a N Cstar Ccenter (actualFiniteRates U Cjet valid Cj0) →
      SameCompletedFixedRadiusMesh (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
        B Bmix Mv K C Γ Qmax f S V Couter a N Cstar Ccenter G A M (actualFiniteRates U Cjet valid Cj0) := by
  let b := actualFiniteRates U Cjet valid Cj0
  let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
  let Cl := C27*(1+Kflow)
  let Cmult := movingMultiplierBudget U C27 Cjet Kmesh Cl Kflow (numericalMovingBudget U Csection Cpar Kseed)
  let Claunch := (1+Kmesh*U.δ)*Couter
  let T0 := Mv+Qmax+Claunch
  let T1 := Mv*(1+Kmesh*U.δ)+Claunch
  have rp := upper.radius.1
  have δp := valid.1
  have W0 := detuningWidth_nonneg U
  have Km0 : 0≤Kmesh := by unfold Kmesh retainedDetuningBudget retainedPhysicalSlopeBudget; positivity
  have Cl0 : 0≤Cl := by unfold Cl; positivity
  have Cm0 : 0≤Cmult := by
    unfold Cmult movingMultiplierBudget finiteMultiplierDerivativeBudget movingComparatorSlopeBudget movingEndpointBudget
      numericalMovingBudget comparatorSpatialBudget retainedDetuningBudget retainedPhysicalSlopeBudget
    positivity
  have Cel0 : 0≤Claunch := by unfold Claunch; positivity
  have Q0 := (abs_nonneg _).trans qB
  have T00 : 0≤T0 := by unfold T0; positivity
  have T10 : 0≤T1 := by unfold T1; positivity
  obtain ⟨R,R1,rawEdge⟩ := actual_fixed_radius_raw_residual_bound (ρ:=ρ) valid region Bm1 ord rows inv weights Cl0 Km0 Kf0 upper
  have R0 := zero_le_one.trans R1
  let G := fixedRadiusJointGapBudget U r R T0 T1 Cmult b
  let A := fixedRadiusAlignmentFactorBudget U r C27 Cjet Kmesh Cl Kflow G
  let M := fixedRadiusMeshComparisonBudget U r Bmix C27 Cjet Kflow Kmesh Cl G
  have amp := (Real.exp_pos (b.loss^2/(2*b.decay*b.lower))).le
  have amp0 : 0≤transportAmplitude b := (Real.exp_pos _).le
  have gv : 0≤fixedRadiusGapValueBudget U r R T0 b := by unfold fixedRadiusGapValueBudget; positivity
  have gd : 0≤fixedRadiusGapDerivativeBudget U r R T0 T1 Cmult b := by unfold fixedRadiusGapDerivativeBudget; positivity
  have G1 : 1≤G := by unfold G fixedRadiusJointGapBudget; linarith only [gv,gd]
  have G0 := zero_le_one.trans G1
  have av : 0≤fixedRadiusAlignmentVelocityBudget U r Kmesh Cl Kflow G := by
    unfold fixedRadiusAlignmentVelocityBudget comparatorSpatialBudget
    positivity
  have ab : 0≤fixedRadiusAlignmentSlopeBudget U r Kmesh Cl Kflow := by
    unfold fixedRadiusAlignmentSlopeBudget movingComparatorSlopeBudget
    positivity
  have sb : 0≤comparatorSpatialBudget U := by unfold comparatorSpatialBudget; positivity
  have A1 : 1≤A := by
    unfold A fixedRadiusAlignmentFactorBudget
    dsimp only
    have e : 0≤2*(Cjet*fixedRadiusAlignmentVelocityBudget U r Kmesh Cl Kflow G+
      2*C27*(Cjet*fixedRadiusAlignmentVelocityBudget U r Kmesh Cl Kflow G*(1+comparatorSpatialBudget U)+
        C27*fixedRadiusAlignmentSlopeBudget U r Kmesh Cl Kflow)) := by positivity
    linarith only [e,C270]
  have A0 := zero_le_one.trans A1
  have K0 : 0≤fixedRadiusFlowBudget U Kflow r := by unfold fixedRadiusFlowBudget; positivity
  have stage0 : 0≤fixedRadiusMeshStageBudget U Bmix Kflow Cl Kmesh r := by unfold fixedRadiusMeshStageBudget; dsimp only; positivity
  have M1 : 1≤M := by
    unfold M fixedRadiusMeshComparisonBudget
    dsimp only
    have e : 0≤A*G*(3+fixedRadiusFlowBudget U Kflow r*(10+3*Kmesh*U.δ)) := by positivity
    linarith only [e,stage0]
  refine ⟨G,G1,A,A1,M,M1,?_⟩
  intro w h f Pmap S V σ a N Cstar Ccenter faces hmax aligned ad reg jets data
  have hp := faces.step.1
  have small : C27*h*(1+comparatorSpatialBudget U)≤1/16 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax C270) (by positivity)).trans smallUpper
  refine ⟨data,?_⟩
  have old := data.1
  obtain ⟨b',blo,bhi,bdec,bloss,read⟩ := old
  have eqb : b'=b := by
    cases b' with
    | mk lo hi dec los lop hip decp los0 =>
      dsimp only at blo bhi bdec bloss
      subst lo; subst hi; subst dec; subst los
      rfl
  subst b'
  dsimp only
  intro L hl
  obtain ⟨t,ht,zero,g,germ,chart,actual,each,fD,fV,fRate⟩ := data.2 L hl
  let J := N L+1
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let p := fun k=>retainedMovingPoint q g (J-k)
  let I := Icc U.Llo U.Lhi
  let A₀ := actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p
  obtain ⟨t',ht',zero',g',_,_,finite,_,_,_,_,_,_⟩ := read L hl
  have eq := same_completed_center_phase_unique rp hp (ad.arcs L hl) ht ht' zero zero'
  subst t'
  let p' := fun k=>retainedMovingPoint q g' (J-k)
  have same (k : ℕ) : p k=ᶠ[𝓝 L] p' k := retained_moving_point_germ_unique g g' _
  have finite' : ActualRetainedFiniteComparison (ρ:=ρ) T U f w d r h Cmult L b J p :=
    actual_retained_finite_comparison_germ same finite
  have loc := actual.1
  have endData := actual.2.2.2.1
  have motion := actual_retained_fixed_radius_node_motion valid rp faces.launch hl ht ad aligned.geometry g
    (fun i hi=>reg L hl i hi t ht) chart endData
  have raw (k : ℕ) (hk : k<J) : FixedRadiusRawResidualBound I L (h*r) R
      (movingFiniteResidual (ρ:=ρ) T U f w d r h (p k)) :=
    rawEdge f w h L C27 (C27*(1+comparatorSpatialBudget U)) (p (k+1) L) (p k L) (fun l=>(p k l).1)
      faces hmax aligned.geometry aligned.parameterColumn aligned.cells aligned.inverse (chart.2.2.2 k hk).1
  have gap := actual_retained_fixed_radius_joint_gap valid rp hp faces.step.2 hl R0 Cm0 Km0 Cel0 Mv0
    qB chart finite' loc endData raw motion.gapColumn
  refine ⟨t,ht,zero,g,germ,chart,actual,each,fD,fV,fRate,motion,gap,?_⟩
  intro k hk
  have edge := (chart.2.2.2 k hk).1
  have hks : k+1≤J := by omega
  have ag := actual_fixed_radius_aligned_source_gap valid rp faces.radius.2 hp faces.step.2 C270 Cj0
    Cl0 Km0 Kf0 G0 small aligned.geometry aligned.parameterColumn aligned.cells jets aligned.inverse edge
    (motion.points _ hks) (motion.base _ hks).1 (motion.base _ hks).2 (motion.germ _ hks) (motion.step k hk)
    (gap.value _ hks) (gap.derivative _ hks)
  have mesh := actual_fixed_radius_mesh_expansion valid region Bm1 ord rows inv weights Cl0 Km0 Kf0 G0
    faces aligned.geometry aligned.parameterColumn aligned.cells aligned.inverse edge
    (motion.base _ hks).1 (motion.base _ hks).2 (motion.germ _ hks) ag
  have time := actual_fixed_radius_mesh_time_expansion valid rp faces.radius.2 hp faces.step.2 hl Km0 Kf0
    (zero_le_one.trans M1) aligned.geometry aligned.parameterColumn chart motion hk mesh
  exact ⟨ag,mesh,time⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
