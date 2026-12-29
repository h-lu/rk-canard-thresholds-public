module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusGlobalLimit

/-! R39. Pass the genuinely radius-uniform R33 bounds to the
h-independent coefficient. The fixed-radius convergence budget
may depend on r and T; it disappears in the radius envelope, not
the finite terminal shield. The selected graphs at all steps are
arguments of the theorem. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot.Sharp ParallelWeightedTransport
open A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

/-- Exactly the R33 radius envelope with its actual finite
terminal shield. No fixed-radius constant occurs on its RHS. -/
def RetainedCenterRadiusBounds (U : Uniform)
    (r C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter : ℝ)
    (b : Rates) (g : ℝ→ℝ) : Prop :=
  let I := Icc U.Llo U.Lhi
  let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
  let Cl := C27*(1+Kflow)
  let Cmult := movingMultiplierBudget U C27 Cjet Kmesh Cl Kflow (numericalMovingBudget U Csection Cpar Kseed)
  let Claunch := (1+Kmesh*U.δ)*Couter
  let Cjoint := retainedJointColumnBudget U Bmix Kflow Cl Kmesh b
  let Cprod := retainedProductColumnBudget U B Cmult b
  let Cquad := retainedHermiteQuadratureColumnBudget Cmult Kmesh Cl b
  let Cval := retainedCenterValueBudget U B b
  let Cq := retainedCenterQuadratureBudget U K C b
  let shield := retainedCenterShield U b r
  ∀ L∈I,
    |derivWithin g I L|≤(Cjoint+Cprod*(2+detuningWidth U)+Γ*Cquad)*r+
      (Mv*(1+Kmesh*U.δ)+Claunch+16*Cmult*(6+U.δ)^4*(Mv+Qmax+Claunch))*shield/r^3 ∧
    ∀ CW≥0, |L|≤CW*r →
      |g L|≤(Cval*(2+CW)+2*Γ*Cq)*r^2+shield*(Mv+Qmax+Claunch+Γ*U.δ/2)

theorem same_completed_center_radius_bounds {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing} {f : Selection} {S : Plane→ℝ}
    {a : ℝ→ℝ} {N : ℝ→ℕ} {b : Rates}
    {d r h C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter : ℝ}
    (data : SameCompletedHermiteCenterCriterion (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
      B Bmix Mv K C Γ Qmax Couter b f S a N) :
    RetainedCenterRadiusBounds U r C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter b
      (normalizedHermiteCenter T f w r h (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0)) := by
  unfold RetainedCenterRadiusBounds
  dsimp only
  intro L hl
  exact (data L hl).2

/-- The h-independent anchor is the genuine global C¹ limit on
the fixed closed detuning interval. This is a statement about
the same family S(h),a(h),N(h), not a sequence of reselected
comparison graphs. -/
def ActualFixedRadiusOneWingLimit {ρ : Radii} {n : ℕ} (T : Table n)
    (φ : ℝ→ℝ) (U : Uniform) (f : Selection) (w : Wing)
    (d r H E : ℝ) (S : ℝ→Plane→ℝ) (V : Plane→ℝ)
    (a : ℝ→ℝ→ℝ) (N : ℝ→ℝ→ℕ) : Prop :=
  let I := Icc U.Llo U.Lhi
  let χ := fixedRadiusStoppedAnchor T U f w r V
  let cn := fun h=>normalizedHermiteCenter T f w r h
    (sameGluedGraph (ρ:=ρ) T φ U w d r h (S h) (a h) (N h) 0)
  ContDiffOn ℝ 1 χ I ∧
  (∀ h∈Ioc 0 H, ActualFixedRadiusCenterComparison (ρ:=ρ) T φ U f w d r h E (S h) V (a h) (N h)) ∧
  ∀ ε>0, ∃ δ∈Ioc 0 H, ∀ h∈Ioc 0 δ, ∀ L∈I,
    |cn h L-χ L|<ε ∧ |derivWithin (cn h) I L-derivWithin χ I L|<ε

theorem actual_fixed_radius_one_wing_limit {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {f : Selection} {w : Wing}
    {d r H E : ℝ} {S : ℝ→Plane→ℝ} {V : Plane→ℝ} {a : ℝ→ℝ→ℝ} {N : ℝ→ℝ→ℕ}
    (Hp : 0<H) (Ep : 0<E)
    (steps : ∀ h∈Ioc 0 H, ActualFixedRadiusCenterComparison (ρ:=ρ) T φ U f w d r h E (S h) V (a h) (N h)) :
    ActualFixedRadiusOneWingLimit (ρ:=ρ) T φ U f w d r H E S V a N := by
  unfold ActualFixedRadiusOneWingLimit
  refine ⟨(steps H ⟨Hp,le_rfl⟩).coefficient,steps,?_⟩
  intro ε εp
  let δ := min H (ε/(2*E))
  have δp : 0<δ := lt_min Hp (div_pos εp (by positivity))
  refine ⟨δ,⟨δp,min_le_left ..⟩,?_⟩
  intro h hh L hl
  have hH : h∈Ioc 0 H := ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  have small : E*h<ε := by
    have e := (le_div_iff₀ (show 0<2*E by positivity)).mp (hh.2.trans (min_le_right H (ε/(2*E))))
    linarith only [e,εp]
  obtain ⟨v,j⟩ := (steps h hH).bound L hl
  exact ⟨v.trans_lt small,j.trans_lt small⟩

set_option maxHeartbeats 2400000 in
/-- Actual transfer of the R33 uniform radius control to the
continuous coefficient, after taking h to zero at each fixed r.
The finite exponential term is retained at fixed r; E does not
remain in either radius bound. This can be applied separately
for each tableau even if its fixed-r rate constant is different. -/
theorem actual_fixed_radius_anchor_radius_bounds {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {f : Selection} {w : Wing}
    {d r H E C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter : ℝ}
    {S : ℝ→Plane→ℝ} {V : Plane→ℝ} {a : ℝ→ℝ→ℝ} {N : ℝ→ℝ→ℕ} {b : Rates}
    (Hp : 0<H) (Ep : 0<E)
    (steps : ∀ h∈Ioc 0 H,
      ActualFixedRadiusCenterComparison (ρ:=ρ) T φ U f w d r h E (S h) V (a h) (N h) ∧
      SameCompletedHermiteCenterCriterion (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
        B Bmix Mv K C Γ Qmax Couter b f (S h) (a h) (N h)) :
    ActualFixedRadiusOneWingLimit (ρ:=ρ) T φ U f w d r H E S V a N ∧
    RetainedCenterRadiusBounds U r C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter b
      (fixedRadiusStoppedAnchor T U f w r V) := by
  let I := Icc U.Llo U.Lhi
  let χ := fixedRadiusStoppedAnchor T U f w r V
  let cn := fun h=>normalizedHermiteCenter T f w r h
    (sameGluedGraph (ρ:=ρ) T φ U w d r h (S h) (a h) (N h) 0)
  have compare := actual_fixed_radius_one_wing_limit Hp Ep (fun h hh=>(steps h hh).1)
  refine ⟨compare,?_⟩
  unfold RetainedCenterRadiusBounds
  dsimp only
  intro L hl
  have close (ε : ℝ) (εp : 0<ε) :
      ∃ h∈Ioc 0 H, E*h≤ε := by
    let h := min H (ε/E)
    have hp : 0<h := lt_min Hp (div_pos εp Ep)
    exact ⟨h,⟨hp,min_le_left ..⟩,by
      have b := (le_div_iff₀ Ep).mp (min_le_right H (ε/E))
      linarith only [b]⟩
  constructor
  · apply le_of_forall_pos_le_add
    intro ε εp
    obtain ⟨h,hh,small⟩ := close ε εp
    obtain ⟨c,b⟩ := steps h hh
    have bd := c.bound L hl
    have env := (same_completed_center_radius_bounds b L hl).1
    have a := (abs_add_le (derivWithin (cn h) I L) (derivWithin χ I L-derivWithin (cn h) I L))
    rw [show derivWithin (cn h) I L+(derivWithin χ I L-derivWithin (cn h) I L)=derivWithin χ I L by ring,
      abs_sub_comm] at a
    exact a.trans (add_le_add env (bd.2.trans small))
  · intro CW CW0 win
    apply le_of_forall_pos_le_add
    intro ε εp
    obtain ⟨h,hh,small⟩ := close ε εp
    obtain ⟨c,b⟩ := steps h hh
    have bd := c.bound L hl
    have env := (same_completed_center_radius_bounds b L hl).2 CW CW0 win
    have a := abs_add_le (cn h L) (χ L-cn h L)
    rw [show cn h L+(χ L-cn h L)=χ L by ring,abs_sub_comm] at a
    exact a.trans (add_le_add env (bd.1.trans small))


set_option maxHeartbeats 5000000 in
/-- The family limit with no convergence premise. Its step data
are precisely the old same-selection admission, aligned comparator,
phase regularity, finite jets and R33 center theorem. All R34--R38
constants and the reduced step ceiling are obtained by the preceding
actual theorem, before the wing and selected functions. -/
theorem same_completed_fixed_radius_family_limit {ρ : Radii} {n : ℕ} {T : Table n}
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
    ∃ H>0,H≤h0 ∧ ∃ E>0,
      ∀ (w : Wing) (f : Selection) (Sf V : Plane→ℝ),
        ActualFixedRadiusCollarCorrection (ρ:=ρ) T U φ w r cap κ m Bref Mv (buf w) f Sf V →
        ∀ (Pmap : ℝ→State→State) (S : ℝ→Plane→ℝ) (invBase : ℝ→Plane→Plane)
          (a : ℝ→ℝ→ℝ) (N : ℝ→ℝ→ℕ),
          (∀ h∈Ioc 0 H,
            HermiteMixedFaces T U' d r h Bmix ∧
            SameCompletedAlignedFlow (ρ:=ρ) T φ U' w d r h C27 Kflow Csection Cpar Kseed f (S h) V Couter (a h) (N h) ∧
            SameCompletedWingAdmission (ρ:=ρ) T φ U' w d r h η K Ccell Csection
              (Pmap h) (S h) (invBase h) (a h) (N h) ∧
            (∀ L∈Icc U'.Llo U'.Lhi, ∀ i≤N h L+1, ∀ t∈Icc (3*U'.δ/4) (a h L),
              ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h (S h) i) (t,L)) ∧
            ActualFiniteChordJets (ρ:=ρ) T U' d r h Cjet ∧
            SameCompletedHermiteCenterDerivative (ρ:=ρ) T φ U' w d r h C27 Cjet Kflow Csection Cpar Kseed
              B Bmix Mv K C Γ Qmax f (S h) V Couter (a h) (N h)) →
          ActualFixedRadiusOneWingLimit (ρ:=ρ) T φ U' f w d r H E S V a N ∧
          RetainedCenterRadiusBounds U' r C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter b
            (fixedRadiusStoppedAnchor T U' f w r V) := by
  obtain ⟨H,Hp,H0,E,Ep,cs,csp,cc,ccp,G,G1,A,A1,M,M1,cq,cq0,bm,bm0,cm,cm0,cg,cg0,eq,step⟩ :=
    same_completed_fixed_radius_global_limit (ρ:=ρ) (φ:=φ) (buf:=buf) (κ:=κ) (Bref:=Bref)
      (B:=B) (K:=K) (C:=C) (Γ:=Γ) (η:=η) (Ccell:=Ccell)
      valid valid' region Bm1 ord rows inv weights C270 Cj0 Kf0 Cs0 Cp0 Ks0 Ce0 Mv0 qB upper smallUpper
  refine ⟨H,Hp,H0,E,Ep,?_⟩
  intro w f Sf V correction Pmap S invBase a N inputs
  apply actual_fixed_radius_anchor_radius_bounds Hp Ep
  intro h hh
  obtain ⟨faces,aligned,ad,phaseReg,finite,hermite⟩ := inputs h hh
  exact (step w f Sf V correction h (Pmap h) (S h) (invBase h) (a h) (N h) hh faces aligned ad phaseReg finite hermite).2

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
