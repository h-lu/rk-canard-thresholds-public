module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusCenterLimit

/-! R39. Choose all fixed-radius constants in their actual order
from R34--R38, before selecting the step and the numerical graph.
The inputs are the already retained R25/R27/R33 objects, and the
global comparison concerns the identical glued graph. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot.Sharp ParallelWeightedTransport
open A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 5000000 in
/-- Complete the fixed-r chain of the accepted transport results.
All constants here precede the wing, actual f,Sf,V, h, L and count.
The tableau and positive radius are fixed. R33's separately uniform
small-radius criterion is returned as well; its constants do not
depend on the new fixed-radius comparison budget. -/
theorem same_completed_fixed_radius_global_limit {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {cap κ m Bref : ℝ}
    {buf : (w : Wing)→CompletionBuffer U w m}
    {d r h0 C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter η Ccell : ℝ}
    (valid : U.valid) (valid' : (bridgeAdmissionGeometry U cap).valid)
    (region : (bridgeAdmissionGeometry U cap).stageRegion=ball 0 d)
    (Bm1 : 1≤Bmix) (ord : orderTwo T)
    (rows : RowBound T.1 Bmix) (inv : RowBound (inverseTable T).1 Bmix)
    (weights : ∑ i,|T.2.1 i|≤Bmix)
    (C270 : 0≤C27) (Cj0 : 0≤Cjet) (Kf0 : 0≤Kflow) (Cs0 : 0≤Csection)
    (Cp0 : 0≤Cpar) (Ks0 : 0≤Kseed) (Ce0 : 0≤Couter)
    (Mv0 : 0≤Mv) (qB : |heightShift T|≤Qmax)
    (upper : HermiteMixedFaces T (bridgeAdmissionGeometry U cap) d r h0 Bmix)
    (smallUpper : C27*h0*(1+comparatorSpatialBudget (bridgeAdmissionGeometry U cap))≤1/16) :
    let U' := bridgeAdmissionGeometry U cap
    let b := actualFiniteRates U' Cjet valid' Cj0
    ∃ hmax>0,hmax≤h0 ∧ ∃ E>0,
    ∃ Cstar>0,∃ Ccenter>0,∃ G≥1,∃ A≥1,∃ M≥1,∃ Cquad≥0,∃ Bmul≥0,∃ Cmul≥0,∃ Cgap≥0,
      E=Ccenter+Cquad*r+Cgap*r ∧
      ∀ (w : Wing) (f : Selection) (Sf V : Plane→ℝ),
        ActualFixedRadiusCollarCorrection (ρ:=ρ) T U φ w r cap κ m Bref Mv (buf w) f Sf V →
        ∀ (h : ℝ) (Pmap : State→State) (S : Plane→ℝ) (σ : Plane→Plane) (a : ℝ→ℝ) (N : ℝ→ℕ),
          h∈Ioc 0 hmax →
          HermiteMixedFaces T U' d r h Bmix →
          SameCompletedAlignedFlow (ρ:=ρ) T φ U' w d r h C27 Kflow Csection Cpar Kseed f S V Couter a N →
          SameCompletedWingAdmission (ρ:=ρ) T φ U' w d r h η K Ccell Csection Pmap S σ a N →
          (∀ L∈Icc U'.Llo U'.Lhi, ∀ i≤N L+1, ∀ t∈Icc (3*U'.δ/4) (a L),
            ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L)) →
          ActualFiniteChordJets (ρ:=ρ) T U' d r h Cjet →
          SameCompletedHermiteCenterDerivative (ρ:=ρ) T φ U' w d r h C27 Cjet Kflow Csection Cpar Kseed
            B Bmix Mv K C Γ Qmax f S V Couter a N →
          SameCompletedFixedRadiusCompatibility (ρ:=ρ) T φ U' w d r h C27 Cjet Kflow Csection Cpar Kseed
            B Bmix Mv K C Γ Qmax f S V Couter a N Cstar Ccenter G A M Cquad Bmul Cmul Cgap b ∧
          ActualFixedRadiusCenterComparison (ρ:=ρ) T φ U' f w d r h E S V a N ∧
          SameCompletedHermiteCenterCriterion (ρ:=ρ) T φ U' w d r h C27 Cjet Kflow Csection Cpar Kseed
            B Bmix Mv K C Γ Qmax Couter b f S a N := by
  let U' := bridgeAdmissionGeometry U cap
  let b := actualFiniteRates U' Cjet valid' Cj0
  obtain ⟨Cstar,Cstarp,Ccenter,Ccenterp,stop⟩ :=
    same_completed_fixed_radius_stopped (ρ:=ρ) (φ:=φ) (B:=B) (Mv:=Mv) (K:=K) (C:=C) (Γ:=Γ)
      (Qmax:=Qmax) valid' region Bm1 ord rows inv weights C270 Cj0 Kf0 Cs0 Cp0 Ks0 Ce0 upper
  obtain ⟨G,G1,A,A1,M,M1,mesh⟩ :=
    same_completed_fixed_radius_mesh (ρ:=ρ) (φ:=φ) (B:=B) (K:=K) (C:=C) (Γ:=Γ) (η:=η) (Ccell:=Ccell)
      valid' region Bm1 ord rows inv weights C270 Cj0 Kf0 Cs0 Cp0 Ks0 Ce0 Mv0 qB upper smallUpper
  obtain ⟨Cquad,Cquad0,quadrature⟩ :=
    same_completed_fixed_radius_quadrature (ρ:=ρ) (φ:=φ)
      (C27:=C27) (Cjet:=Cjet) (B:=B) (Mv:=Mv) (K:=K) (C:=C) (Γ:=Γ) (Qmax:=Qmax)
      (Couter:=Couter) (η:=η) (Ccell:=Ccell) valid' Bm1 ord rows inv Kf0 Cs0 Cp0 Ks0 (zero_le_one.trans M1) upper
  obtain ⟨hmax,hmaxp,hmax0,Bmul,Bmul0,Cmul,Cmul0,Cgap,Cgap0,compat⟩ :=
    same_completed_fixed_radius_compatibility (ρ:=ρ) (φ:=φ) (buf:=buf) (κ:=κ) (Bref:=Bref)
      (B:=B) (K:=K) (C:=C) (Γ:=Γ) (Cquad:=Cquad) (Cstar:=Cstar) (Ccenter:=Ccenter)
      valid valid' Bm1 ord rows inv weights C270 Cj0 Kf0 Cs0 Cp0 Ks0
      (zero_le_one.trans G1) (zero_le_one.trans A1) (zero_le_one.trans M1) Mv0 qB upper
  obtain ⟨Kq,Kq1,jets⟩ := actual_fixed_radius_quadrature_integrands valid' Bm1 ord rows inv upper Kf0
  let E := Ccenter+Cquad*r+Cgap*r
  have Ep : 0<E := by dsimp [E]; have := upper.radius.1; positivity
  refine ⟨hmax,hmaxp,hmax0,E,Ep,Cstar,Cstarp,Ccenter,Ccenterp,G,G1,A,A1,M,M1,Cquad,Cquad0,
    Bmul,Bmul0,Cmul,Cmul0,Cgap,Cgap0,rfl,?_⟩
  intro w f Sf V correction h Pmap S σ a N hh faces aligned ad phaseReg finite hermite
  have small := hh.2.trans hmax0
  have stopped := stop w h f S V a N faces small aligned hermite
  have meshData := mesh w h f Pmap S V σ a N Cstar Ccenter faces small aligned ad phaseReg finite stopped
  have quadr := quadrature w h f Pmap S V σ a N Cstar Ccenter G A b faces aligned ad meshData
  have co := compat w f Sf V correction h S a N b hh faces aligned finite quadr
  obtain ⟨_,kernel,source,_⟩ := jets f w aligned.geometry aligned.parameterColumn
  refine ⟨co,?_,same_completed_hermite_center_criterion valid' Cj0 hermite⟩
  exact same_completed_fixed_radius_global_center valid' upper.radius.1 correction.correction aligned.geometry kernel source phaseReg co

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
