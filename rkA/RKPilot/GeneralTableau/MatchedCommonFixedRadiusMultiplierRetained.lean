module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusMultiplierStopped

/-! R37. Same-selection extension of R36. Uniform constants and
the reduced positive step ceiling are chosen before the wing,
step, detuning and count. The actual stopped terminal is retained
throughout; only the numerical product discrepancy is now bounded. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport Finset
open A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section


/-- R36 is retained verbatim, including its original moving phase
and stopped expression. -/
def SameCompletedFixedRadiusMultiplier {ρ : Radii} {n : ℕ} (T : Table n)
    (φ : ℝ→ℝ) (U : Uniform) (w : Wing)
    (d r h C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax : ℝ)
    (f : Selection) (S V : Plane→ℝ) (Couter : ℝ) (a : ℝ→ℝ) (N : ℝ→ℕ)
    (Cstar Ccenter G A M Cquad Bmul Cmul Cgap : ℝ) (b : Rates) : Prop :=
  SameCompletedFixedRadiusQuadrature (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
    B Bmix Mv K C Γ Qmax f S V Couter a N Cstar Ccenter G A M Cquad b ∧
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
      FixedRadiusSameTerminalReadback (ρ:=ρ) T U f w d r h L Cgap (Ccenter+Cquad*r) (N L+1) p V cn

set_option maxHeartbeats 4200000 in
/-- Uniform fixed-radius one-cell comparison and accumulation on
the very same R36 local charts. This proves the actual multiplier
part of app-tr:moving-terminal, including the full retained
prefixes and their total L derivatives. The stopped comparison
is at the numerical moving terminal, not already a limit in h.

The step ceiling is reduced quantitatively to the minimum of the
old ceiling, the R36 mixed-fibre ceiling, and the actual quotient
margin ceiling. No comparison of h with a variable radius is
imposed; r is fixed before these constants. -/
theorem same_completed_fixed_radius_multiplier {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform}
    {d r h0 C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter
      G A M Cquad Cstar Ccenter : ℝ}
    (valid : U.valid) (Bm1 : 1≤Bmix) (ord : orderTwo T)
    (rows : RowBound T.1 Bmix) (inv : RowBound (inverseTable T).1 Bmix)
    (weights : ∑ i,|T.2.1 i|≤Bmix)
    (C270 : 0≤C27) (Cj0 : 0≤Cjet) (Kf0 : 0≤Kflow) (Cs0 : 0≤Csection)
    (Cp0 : 0≤Cpar) (Ks0 : 0≤Kseed) (G0 : 0≤G) (A0 : 0≤A) (M0 : 0≤M)
    (Mv0 : 0≤Mv) (qB : |heightShift T|≤Qmax) (upper : HermiteMixedFaces T U d r h0 Bmix) :
    ∃ hmax>0,hmax≤h0 ∧ ∃ Bmul≥0,∃ Cmul≥0,∃ Cgap≥0,
      ∀ (w : Wing) (h : ℝ) (f : Selection) (S V : Plane→ℝ) (a : ℝ→ℝ) (N : ℝ→ℕ) (b : Rates),
        h∈Ioc 0 hmax →
        HermiteMixedFaces T U d r h Bmix →
        SameCompletedAlignedFlow (ρ:=ρ) T φ U w d r h C27 Kflow Csection Cpar Kseed f S V Couter a N →
        ActualFiniteChordJets (ρ:=ρ) T U d r h Cjet →
        SameCompletedFixedRadiusQuadrature (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
          B Bmix Mv K C Γ Qmax f S V Couter a N Cstar Ccenter G A M Cquad b →
        SameCompletedFixedRadiusMultiplier (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
          B Bmix Mv K C Γ Qmax f S V Couter a N Cstar Ccenter G A M Cquad Bmul Cmul Cgap b := by
  let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
  let Cl := C27*(1+Kflow)
  let Dtime := fixedRadiusMeshLengthBudget U r Kflow Kmesh M
  let Btime := fixedRadiusTargetMeshBudget U r Kflow Kmesh M
  let Ctime := fixedRadiusMeshTimeBudget U r Kflow Kmesh M
  let Vm := Kmesh*U.δ
  have rp := upper.radius.1
  have r1 := upper.radius.2
  have δp := valid.1
  have dp : 0<d := by
    have e := mul_pos rp (show 0<1+2*U.δ by linarith only [δp])
    linarith only [e,upper.tube]
  have Km0 : 0≤Kmesh := by unfold Kmesh retainedDetuningBudget retainedPhysicalSlopeBudget; positivity
  have Cl0 : 0≤Cl := by unfold Cl; positivity
  have Vm0 : 0≤Vm := by unfold Vm; positivity
  have D0 : 0≤Dtime := by unfold Dtime fixedRadiusMeshLengthBudget fixedRadiusFlowBudget; positivity
  have B0 : 0≤Btime := by unfold Btime fixedRadiusTargetMeshBudget fixedRadiusMeshLengthBudget fixedRadiusFlowBudget; dsimp only; positivity
  have Ct0 : 0≤Ctime := by
    change 0≤16*Btime+256*Btime*fixedRadiusFlowBudget U Kflow r*(3*(Kmesh*U.δ)+1)
    have e : 0≤fixedRadiusFlowBudget U Kflow r := by unfold fixedRadiusFlowBudget; positivity
    positivity
  obtain ⟨Kraw,Kr1,jetsRaw⟩ := actual_fixed_radius_normal_source_jets valid Bm1 ord rows inv upper Kf0
  let Kq := max Kraw (quadratureSpeedBudget U r Kflow)
  have Kq1 : 1≤Kq := Kr1.trans (le_max_left ..)
  have Kq0 := zero_le_one.trans Kq1
  let Kp := 4*Kq^2
  have Kp1 : 1≤Kp := by unfold Kp; nlinarith only [mul_le_mul_of_nonneg_right Kq1 Kq0,Kq1]
  let Slope := Kp*(Vm+1)
  let Csl := fixedRadiusSlopeAlignmentBudget Kp Vm A G Dtime
  let Cnorm := fixedRadiusQuadratureCellBudget Kq Vm Dtime Ctime
  let Cr := fixedRadiusRatioBudget Cnorm Slope
  have S0 : 0≤Slope := by unfold Slope; positivity
  have Csl0 : 0≤Csl := by unfold Csl fixedRadiusSlopeAlignmentBudget; positivity
  have Cnorm0 : 0≤Cnorm := by unfold Cnorm fixedRadiusQuadratureCellBudget; positivity
  have Cr0 : 0≤Cr := by unfold Cr fixedRadiusRatioBudget; positivity
  obtain ⟨Hf,Hfp,Cfib,Cfibp,Hf1,fibre⟩ :=
    uniform_actual_retained_fixed_radius_fibre_columns (ρ:=ρ) valid dp rp r1 Bm1 rows inv weights Cl0 Km0 Kf0 G0
  let Mvel := fixedRadiusFibreVelocityBudget U r Kmesh Cl Kflow G
  have Sp : 0≤comparatorSpatialBudget U := by unfold comparatorSpatialBudget; have := detuningWidth_nonneg U; positivity
  have Mvel0 : 0≤Mvel := by unfold Mvel fixedRadiusFibreVelocityBudget; positivity
  let Bphys := fixedRadiusPhysicalColumnBudget C27 Cjet Cfib Mvel
  have Bphys1 : 1≤Bphys := by
    unfold Bphys fixedRadiusPhysicalColumnBudget
    nlinarith only [C270,Cj0,Cfibp,mul_nonneg Cj0 Mvel0]
  let Cmul := fixedRadiusMultiplierCellBudget r Bphys (Slope+Csl) Csl Cr
  let Bmul := Cmul+Cr+Slope
  let Cpre := fixedRadiusPrefixComparisonBudget U r Bmul Cmul
  let Vterm := Mv*(1+Vm)+Qmax
  let Cgap := fixedRadiusMultiplierGapBudget U r Cpre Vterm Slope
  have Q0 := (abs_nonneg _).trans qB
  have Cmul0 : 0≤Cmul := by
    unfold Cmul fixedRadiusMultiplierCellBudget fixedRadiusMultiplierExpansionBudget fixedRadiusAlphaBudget
    dsimp only
    have := zero_le_one.trans Bphys1
    positivity
  have Bmul0 : 0≤Bmul := by unfold Bmul; positivity
  have Cpre0 : 0≤Cpre := by unfold Cpre fixedRadiusPrefixComparisonBudget; positivity
  have Cgap0 : 0≤Cgap := by unfold Cgap fixedRadiusMultiplierGapBudget Vterm; positivity
  let hMargin := 1/(16*(Bphys+1)*(1+(Slope+Csl)))
  let hmax := min h0 (min Hf hMargin)
  have hMp : 0<hMargin := by unfold hMargin; positivity
  have hmaxp : 0<hmax := lt_min upper.step.1 (lt_min Hfp hMp)
  refine ⟨hmax,hmaxp,min_le_left ..,Bmul,Bmul0,Cmul,Cmul0,Cgap,Cgap0,?_⟩
  intro w h f S V a N b hh faces aligned jets data
  have hp := hh.1
  have hF : h≤Hf := hh.2.trans ((min_le_right ..).trans (min_le_left Hf hMargin))
  have h1 : h≤1 := hF.trans Hf1
  have small : (Bphys+1)*h*(1+(Slope+Csl))≤1/16 := by
    have hm : h≤hMargin := hh.2.trans ((min_le_right ..).trans (min_le_right Hf hMargin))
    have e := (le_div_iff₀ (show 0<16*(Bphys+1)*(1+(Slope+Csl)) by positivity)).mp hm
    nlinarith only [e]
  obtain ⟨nr,dr⟩ := jetsRaw f w aligned.geometry aligned.parameterColumn
  have normal := nr.mono Subset.rfl (le_max_left Kraw (quadratureSpeedBudget U r Kflow))
  have density := dr.mono Subset.rfl (le_max_left Kraw (quadratureSpeedBudget U r Kflow))
  have speed := (actual_fixed_radius_quadrature_speed valid rp r1 Kf0 aligned.geometry aligned.parameterColumn).mono
    Subset.rfl (le_max_right Kraw (quadratureSpeedBudget U r Kflow))
  have slope := actual_fixed_radius_slope_jet valid rp Kq1 aligned.geometry normal speed
  refine ⟨data,?_⟩
  dsimp only
  intro L hl
  obtain ⟨t,ht,zero,g,germ,chart,actual,each,fD,fV,fRate,motion,gap,edges,quad,read⟩ := data.2 L hl
  let J := N L+1
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let p := fun k=>retainedMovingPoint q g (J-k)
  let I := Icc U.Llo U.Lhi
  let center := sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0
  let cn := normalizedHermiteCenter T f w r h center
  let Cmult := movingMultiplierBudget U C27 Cjet Kmesh Cl Kflow (numericalMovingBudget U Csection Cpar Kseed)
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have time (k : ℕ) (hk : k<J) : FixedRadiusMeshTimeExpansion U f w r h L Dtime Btime Ctime (p (k+1)) (p k) :=
    (edges k hk).2.2
  have cell (k : ℕ) (hk : k<J) :
      RetainedFixedRadiusMultiplierCell (ρ:=ρ) T U f w d r h L Bmul Cmul (p (k+1)) (p k) := by
    obtain ⟨_,_,_,sl,sa⟩ := actual_fixed_radius_aligned_slope valid rp r1 hp h1 hl Km0 Kp1 A0 G0 D0
      faces.launch aligned.geometry aligned.inverse slope chart motion quad.buffer hk (edges k hk).1 (time k hk)
    obtain ⟨ratio,ratioInc⟩ := actual_fixed_radius_continuous_ratio valid rp r1 hp h1 hl Km0 Kq1 D0 Ct0
      aligned.geometry normal speed chart motion quad.buffer hk (time k hk) sl
    have fib := fibre w f h L J p (C27*(1+comparatorSpatialBudget U)) Cmult ⟨hp,hF⟩
      aligned.geometry aligned.parameterColumn aligned.inverse chart motion gap k hk
    have phys := actual_retained_fixed_radius_physical_columns valid rp r1 hp h1 C270 Cj0 Cfibp.le Cl0 Km0 Kf0 G0
      aligned.geometry aligned.parameterColumn aligned.cells jets aligned.inverse chart motion gap hk fib
    exact actual_fixed_radius_multiplier_cell valid hl rp r1 hp h1 Bphys1 S0 Csl0 small phys sl sa ratio ratioInc
  have pre := actual_retained_fixed_radius_multiplier_prefix valid rp hp hl Bmul0 Cmul0 chart quad.zero cell
  have coef := actual_retained_fixed_radius_coefficient_bound valid rp Kq1 Km0 hl aligned.geometry density speed motion quad.buffer
  have endData := actual.2.2.2.1
  let v := retainedHermiteCorrection V w (p J)
  have vb : DetuningJetBound I L (Mv*(1+Vm)) v := by
    refine ⟨endData.correction,?_,endData.correctionRate⟩
    exact endData.correctionValue.trans (by nlinarith only [mul_nonneg Mv0 Vm0])
  have term := (vb.sub uid (DetuningJetBound.const uid (heightShift T))).mono
    (show Mv*(1+Vm)+|heightShift T|≤Vterm from by unfold Vterm; linarith only [qB])
  have gapB := actual_fixed_radius_multiplier_gap_bound valid rp hp hl Cpre0 S0 chart pre
    (fun k hk=>coef k hk.le) term
  have newRead := actual_fixed_radius_same_terminal_readback valid hl read gapB
  exact ⟨t,ht,zero,g,germ,chart,actual,each,fD,fV,fRate,motion,gap,edges,quad,read,cell,pre,newRead⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
