module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusStopped

/-! R34. Same-selection readback of the fixed-radius quotient and
stopped center estimate. All constants are fixed before h, and
the R33 witness, original phase/count germ and V are retained.
The comparison expression still depends on the numerical mesh,
prefix products and stopping point, so this is not yet the
step-independent continuous stopped limit. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport Finset
open A06 FoldResidual
open scoped ContDiff Topology BigOperators
noncomputable section

/-- Extension of the actual R33 family data. The old proposition is
an unchanged conjunct. In the new clause the original count, phase
image, h-independent correction argument, and center germ occur
literally, and the R33 terminal readback is retained. -/
def SameCompletedFixedRadiusStopped {ρ : Radii} {n : ℕ} (T : Table n)
    (φ : ℝ→ℝ) (U : Uniform) (w : Wing) (d r h C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax : ℝ)
    (f : Selection) (S V : Plane→ℝ) (Couter : ℝ) (a : ℝ→ℝ) (N : ℝ→ℕ)
    (Cstar Ccenter : ℝ) (b : Rates) : Prop :=
  SameCompletedHermiteCenterDerivative (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
    B Bmix Mv K C Γ Qmax f S V Couter a N ∧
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
      |derivWithin cn I L-derivWithin F0 I L|≤Ccenter*h

set_option maxHeartbeats 3500000 in
/-- For fixed positive r and the given tableau, the O_r(h) constants
are uniform in both signed wings, detuning, numerical step, count
and the selected witnesses satisfying the independently accepted
R27/R33 literal hypotheses. The new comparison is still discrete. -/
theorem same_completed_fixed_radius_stopped {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform}
    {d r h0 C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter : ℝ}
    (valid : U.valid) (region : U.stageRegion=ball 0 d)
    (Bm1 : 1≤Bmix) (ord : orderTwo T)
    (rows : RowBound T.1 Bmix) (inv : RowBound (inverseTable T).1 Bmix)
    (weights : ∑ i,|T.2.1 i|≤Bmix)
    (C270 : 0≤C27) (Cj0 : 0≤Cjet) (Kf0 : 0≤Kflow) (Cs0 : 0≤Csection)
    (Cp0 : 0≤Cpar) (Ks0 : 0≤Kseed) (Ce0 : 0≤Couter)
    (upper : HermiteMixedFaces T U d r h0 Bmix) :
    ∃ Cstar>0, ∃ Ccenter>0, ∀ (w : Wing) (h : ℝ) (f : Selection) (S V : Plane→ℝ)
      (a : ℝ→ℝ) (N : ℝ→ℕ),
      HermiteMixedFaces T U d r h Bmix → h≤h0 →
      SameCompletedAlignedFlow (ρ:=ρ) T φ U w d r h C27 Kflow Csection Cpar Kseed f S V Couter a N →
      SameCompletedHermiteCenterDerivative (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
        B Bmix Mv K C Γ Qmax f S V Couter a N →
      SameCompletedFixedRadiusStopped (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
        B Bmix Mv K C Γ Qmax f S V Couter a N Cstar Ccenter (actualFiniteRates U Cjet valid Cj0) := by
  let b := actualFiniteRates U Cjet valid Cj0
  let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
  let Cl := C27*(1+Kflow)
  let Cmult := movingMultiplierBudget U C27 Cjet Kmesh Cl Kflow (numericalMovingBudget U Csection Cpar Kseed)
  let Claunch := (1+Kmesh*U.δ)*Couter
  let Amp := transportAmplitude b
  let W := 16*Cmult*r*(6+U.δ/r)^4
  have rp := upper.radius.1
  have δp := valid.1
  have Wdet0 := detuningWidth_nonneg U
  have Km0 : 0≤Kmesh := by unfold Kmesh retainedDetuningBudget retainedPhysicalSlopeBudget; positivity
  have Cl0 : 0≤Cl := by unfold Cl; positivity
  have Cm0 : 0≤Cmult := by
    unfold Cmult movingMultiplierBudget finiteMultiplierDerivativeBudget movingComparatorSlopeBudget movingEndpointBudget
      numericalMovingBudget comparatorSpatialBudget retainedDetuningBudget retainedPhysicalSlopeBudget
    positivity
  have Cel0 : 0≤Claunch := by unfold Claunch; positivity
  have Amp0 : 0≤Amp := (Real.exp_pos _).le
  have W0 : 0≤W := by unfold W; positivity
  have mass0 := retained_polynomial_mass_nonneg b 0
  have mass4 := retained_polynomial_mass_nonneg b 4
  obtain ⟨Cstar,Csp,eachEdge⟩ := actual_retained_fixed_radius_residual (ρ:=ρ) valid region Bm1 ord
    rows inv weights Cl0 Km0 Kf0 upper
  let Ccenter := Cstar*r*(retainedPolynomialMass b 0+16*Cmult*r*retainedPolynomialMass b 4)+
    Amp*(1+W)*Claunch+1
  have Ccp : 0<Ccenter := by unfold Ccenter; positivity
  refine ⟨Cstar,Csp,Ccenter,Ccp,?_⟩
  intro w h f S V a N faces hmax aligned data
  have hp := faces.step.1
  refine ⟨data,?_⟩
  obtain ⟨b',blo,bhi,bdec,bloss,read⟩ := data
  have eqb : b'=b := by
    cases b' with
    | mk lo hi dec los lop hip decp los0 =>
      dsimp only at blo bhi bdec bloss
      subst lo; subst hi; subst dec; subst los
      rfl
  subst b'
  dsimp only
  intro L hl
  obtain ⟨t,ht,zero,g,germ,launch,finite,old,quad,mixed,joint,mass,new⟩ := read L hl
  let N' := N L+1
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let p := fun k=>retainedMovingPoint q g (N'-k)
  let center := sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0
  let I := Icc U.Llo U.Lhi
  let A := actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p
  let P := retainedHermitePrefix A N' L
  let dP := retainedHermitePrefixColumn A I L N'
  have chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N' p := quad.1
  have each := eachEdge f w h L C27 (C27*(1+comparatorSpatialBudget U)) Cmult N' p
    faces hmax aligned.geometry aligned.parameterColumn aligned.cells aligned.inverse chart
  have centerData := new.2.2.1
  have endData := new.2.2.2.1
  have est := actual_retained_fixed_radius_stopped_center valid rp faces.step.1 faces.radius.2 faces.step.2 hl Csp.le Cm0
    finite quad each centerData endData
  have pp : 0<P ∧ P≤Amp*Real.exp (-b.exponent*(A.z N' L)^2) := finite.2.2.1 N' le_rfl
  have exp0 : -b.exponent*(A.z N' L)^2≤0 := by
    have a : 0<b.exponent := div_pos b.decay_pos (mul_pos (by norm_num) b.upper_pos)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a.le) (sq_nonneg _)
  have pB : P≤Amp := pp.2.trans (by
    have e := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr exp0) Amp0
    simpa only [mul_one] using e)
  have zr := endData.radiusRoom
  have z0 : 0≤A.z N' L := chart.2.1 N' le_rfl
  have db : |dP|≤W*Amp := by
    have e := (quad.2.2.2.1 N' le_rfl).2
    change |dP|≤16*Cmult*r*P*(6+A.z N' L)^4 at e
    refine e.trans ?_
    unfold W
    calc
      _≤16*Cmult*r*Amp*(6+U.δ/r)^4 := by
        gcongr
        exact zr.2
      _=_ := by ring
  have term : (P+|dP|)*Claunch*h≤Amp*(1+W)*Claunch*h := by
    have e := add_le_add pB db
    have ep : P+|dP|≤Amp*(1+W) := e.trans_eq (by ring)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ep Cel0) faces.step.1.le
  have term0 : P*Claunch*h≤Amp*(1+W)*Claunch*h := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg dP] : P≤P+|dP|) Cel0)
      faces.step.1.le).trans term
  refine ⟨t,ht,zero,g,germ,chart,new,each,est.1,?_,?_⟩
  · refine est.2.1.trans ?_
    unfold Ccenter
    nlinarith only [term0,show 0≤Cstar*r*(16*Cmult*r*retainedPolynomialMass b 4)*h by positivity,
      faces.step.1.le]
  · refine est.2.2.trans ?_
    unfold Ccenter
    nlinarith only [term,faces.step.1.le]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
