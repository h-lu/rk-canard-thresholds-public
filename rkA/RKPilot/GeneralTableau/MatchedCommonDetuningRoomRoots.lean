module
public import RKPilot.GeneralTableau.MatchedCommonDetuningRoomAdmission
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusTableauRate
import all RKPilot.GeneralTableau.MatchedCommonActualBridgeDetuning
import all RKPilot.GeneralTableau.MatchedCommonActualBridgeAlignment
import all RKPilot.GeneralTableau.MatchedCommonActualBridgeFiniteTransport
import all RKPilot.GeneralTableau.MatchedCommonActualBridgeHermiteTransport
import all RKPilot.GeneralTableau.MatchedCommonBridgeDetuningColumns
import all RKPilot.GeneralTableau.MatchedCommonBridgeJointJet
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusMatchedRoots
import all RKPilot.GeneralTableau.MatchedCommonActualBridgeHermiteQuadratureTransport
import all RKPilot.GeneralTableau.MatchedCommonRetainedHermiteMixedResidual
import all RKPilot.GeneralTableau.MatchedCommonRetainedHermiteJointResidual
public import RKPilot.GeneralTableau.MatchedCommonRetainedHermiteCenterDerivative

/-! R40. The retained strict room is at the same original U in
every existential, not a new geometric premise. The root-ready
view below extracts the actual R25 graphs, then applies the literal
R26--R33 comparison to those same graphs and phase choices. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport
open A06 FoldResidual
open scoped Topology ContDiff BigOperators NNReal
noncomputable section
set_option maxRecDepth 5000

set_option maxHeartbeats 4500000 in
/-- Erasing the new retained fields recovers every old existential
clause, with exactly the same witness tuple. -/
theorem r25_room_forget {ρ : Radii} {F : Family}
    (data : ActualAmbientBridgeCorrectedHessianWithRoom (ρ:=ρ) F) :
    ActualAmbientBridgeCorrectedHessian (ρ:=ρ) F := by
  unfold ActualAmbientBridgeCorrectedHessianWithRoom at data
  unfold ActualAmbientBridgeCorrectedHessian
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    Kbridge,Kbridgep,Klaunch,Klaunchp,Ccell,Ccellp,Csection,Csectionp,η,ηp,Cjoint,CjointP,M₂,M₂p,K23,K23p,Ch,Chp,K24,K24p,
    Jr25,Jr0,Cr25,Cr0,Jt25,Jt0,Cf25,Cf0,Ic25,Ic0,Ib25,Ib0,Cs25,Cs0,Cz25,Cz0,Cp25,Cp0,Ct25,Ct0,Ch25,Ch25p,
    U,φ,d,dp,old,m,mp,ms,buf,sat,_,tail⟩ := data
  exact ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    Kbridge,Kbridgep,Klaunch,Klaunchp,Ccell,Ccellp,Csection,Csectionp,η,ηp,Cjoint,CjointP,M₂,M₂p,K23,K23p,Ch,Chp,K24,K24p,
    Jr25,Jr0,Cr25,Cr0,Jt25,Jt0,Cf25,Cf0,Ic25,Ic0,Ib25,Ib0,Cs25,Cs0,Cz25,Cz0,Cp25,Cp0,Ct25,Ct0,Ch25,Ch25p,
    U,φ,d,dp,old,m,mp,ms,buf,sat,tail⟩

/-- The original common completed map in the R25--R30 witness. -/
def retainedRoomMap {ρ : Radii} {n : ℕ} (T : Table n) (φ : ℝ→ℝ) (w : Wing)
    (d r h : ℝ) (χ Sf : Plane→ℝ) (g : State→ℝ→State) : State→State :=
  ambientCommonMap χ Sf (originalMap T (canonicalDatum ρ) φ w d (r^2) h) (fun p=>g p h)

/-- All graph and phase arguments are those of the retained actual
R25 step, with its R30 quadrature transport. The fixed graph and
corrected Hessian are included;
the R33 center comparison is proved on this very same graph. -/
structure RetainedRoomCenterStep {ρ : Radii} {n : ℕ} (T : Table n) (φ : ℝ→ℝ)
    (U : Uniform) (w : Wing)
    (d r h B Av Aj η K Ccell Csection Cpar Kseed C27 Cjet Kflow Bt Bmix Mv Csharp Γ Qmax Couter Ch25 : ℝ)
    (f : Selection) (χ Sf V : Plane→ℝ) (g : State→ℝ→State)
    (S : Plane→ᵇ ℝ) (σ : Plane→Plane) (a : ℝ→ℝ) (N : ℝ→ℕ) : Prop where
  fixed : C1ClosedConeFixedGraphData (retainedRoomMap (ρ:=ρ) T φ w d r h χ Sf g)
    Sf (r^2) h Av Aj B S σ
  regular : ContDiff ℝ 2 (S:Plane→ℝ)
  corrected : ∀ z, FiniteJetBound 2 (Ch25*h^3*r^2)
      (fun u=>S u-correctedReferenceGraph Sf V (r^2) h u) z ∧
    FiniteJetBound 2 (Ch25*h^3*r^4)
      (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-
        (liftHeight φ (r^2) u.1 (correctedReferenceGraph Sf V (r^2) h u)).2) z
  admission : SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K Ccell Csection
    (retainedRoomMap (ρ:=ρ) T φ w d r h χ Sf g) S σ a N
  phase : ∀ L∈Icc U.Llo U.Lhi, ∀ i≤N L+1, ∀ t∈Icc (3*U.δ/4) (a L),
    ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L)
  detuning : SameCompletedBridgeDetuning (ρ:=ρ) T φ U w d r h Ccell Csection Kseed Cpar S (f.m w) V Couter a N
  aligned : SameCompletedAlignedFlow (ρ:=ρ) T φ U w d r h C27 Kflow Csection Cpar Kseed f S V Couter a N
  mixedFaces : HermiteMixedFaces T U d r h Bmix
  finiteChord : ActualFiniteChordJets (ρ:=ρ) T U d r h Cjet
  finite : SameCompletedFiniteTransport (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed f S V Couter a N
  quadrature : SameCompletedHermiteQuadratureTransport (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
    Bt Mv K Csharp f S V Couter a N
  hermite : SameCompletedHermiteCenterDerivative (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
    Bt Bmix Mv K Csharp Γ Qmax f S V Couter a N

set_option maxHeartbeats 3000000 in
/-- Canonical center matching on the same common geometry, with the
actual reference/correction and actual completed graph selection.
The fixed-r convergence and root ceilings may still depend on the
tableau. The original detuning room is proved, not a premise. -/
def ActualCanonicalRoomMatchedCenter {ρ : Radii} (F : Family) : Prop :=
  ∃ R>0, ∃ H>0, ∃ CW>0,
    ∃ B>0,∃ Benh>0,∃ ℓenh>0,∃ cap>0,∃ H₀≥H,∃ Kref≥(1:ℝ),∃ Ktime≥(1:ℝ),∃ γ>0,
    ∃ Av>0,∃ Aj>0,∃ Mv>0,∃ K>0,∃ η>0,∃ Ccell>0,∃ Csection>0,∃ Cpar>0,∃ Kseed>0,
    ∃ C27>0,∃ Cjet>0,∃ Kflow>0,∃ Bt≥(1:ℝ),∃ Bmix≥(1:ℝ),∃ Csharp>0,∃ Γ>0,∃ Qmax>0,∃ Couter>0,∃ Ch25>0,
    ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d>0,
    ∃ old : TransitionCompletion U, ∃ m>0, ∃ buf : (w : Wing)→CompletionBuffer U w m, ∃ sat : Wing→ℝ→ℝ,
    ∃ b : Rates,
    let U' := bridgeAdmissionGeometry U cap
    RetainedOriginalDetuningRoom U ∧ U.valid ∧ U'.valid ∧
    b.lower=1/8 ∧ b.upper=3 ∧ b.decay=finiteDampingRate U' ∧ b.loss=finiteDampingLoss U' Cjet ∧ critical (canonicalDatum ρ) U' φ ∧
    U'.stageRegion=ball 0 d ∧ U'.graphRegion=ball 0 (d/2) ∧ U'.driftLo=1/16 ∧ U'.driftHi=3 ∧
    (∀ x, |x|≤3*U.δ → φ x=x^2) ∧
    ∀ r∈Ioc 0 R,
      (∀ Kbox : ℝ, ∃ Dbox≥1, ∀ θ : F.Param, ∀ w,
        FixedRadiusRateControl (F.atParam θ) w U' r H Kbox Dbox) ∧
      ∃ (Sf : Wing→Plane→ℝ) (f : Selection)
      (refg : Wing→Plane→ℝ→Plane) (g : Wing→State→ℝ→State) (lamf : ℝ),
      flowOK U' φ (canonicalDatum ρ) r f ∧ enhanced U' φ (canonicalDatum ρ) r Benh ℓenh f ∧
      (∀ w, FlowCollarData (canonicalDatum ρ) U φ w d r B (Sf w) ∧
        f.m w=(fun x L=>φ x+r^2*Sf w (x,L)) ∧
        TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B old (Sf w) ∧
        ReferenceTimePaths w (r^2) old.κ H₀ Kref (buf w).χ₁ (Sf w) (refg w) ∧
        AmbientTimeData w (r^2) old.κ H₀ Ktime γ (buf w).χ₁ (Sf w) (sat w) (g w) (refg w) ∧
        (∀ p∈normalStrip (Sf w), (buf w).χ₀ p.1≠0 →
          ∃ y : ℝ→Plane, y 0=chartInput φ (r^2) p.2 p.1 ∧
            (∀ t∈Icc (-(2*H₀)) (2*H₀), ‖y t‖≤3*d/4 ∧
              HasDerivAt y (vector (canonicalDatum ρ) (r^2) (r^2*p.1.2) (y t)) t) ∧
            ∀ h∈Icc (-(2*H₀)) (2*H₀), dividedEndpoint φ (r^2) p.1 (y (w.sign*h))=g w p h)) ∧
      ActualCanonicalFlowWindow U' f r CW ∧
      simple (canonicalDatum ρ) f r CW (actualFlowCenterLower U'/2) lamf ∧
      ∀ θ : F.Param, let T := F.atParam θ
        ∃ (V : Wing→Plane→ℝ),
          (∀ w, ActualFixedRadiusCollarCorrection (ρ:=ρ) T U φ w r cap old.κ m B Mv (buf w) f (Sf w) (V w)) ∧
          ∃ Hθ∈Ioc 0 H,∃ Eθ>0,
          ∃ (S : Wing→ℝ→Plane→ᵇ ℝ) (σ : Wing→ℝ→Plane→Plane)
            (a : Wing→ℝ→ℝ→ℝ) (N : Wing→ℝ→ℝ→ℕ),
            (∀ h∈Ioc 0 Hθ, ∀ w, RetainedRoomCenterStep (ρ:=ρ) T φ U' w
              d r h B Av Aj η K Ccell Csection Cpar Kseed C27 Cjet Kflow Bt Bmix Mv Csharp Γ Qmax Couter Ch25
              f (buf w).χ₀ (Sf w) (V w) (g w) (S w h) (σ w h) (a w h) (N w h)) ∧
            (∀ w, ActualFixedRadiusOneWingLimit (ρ:=ρ) T φ U' f w d r Hθ Eθ
              (fun h=>S w h) (V w) (a w) (N w) ∧
              RetainedCenterRadiusBounds U' r C27 Cjet Kflow Csection Cpar Kseed Bt Bmix Mv K Csharp Γ Qmax Couter
                b (fixedRadiusStoppedAnchor T U' f w r (V w))) ∧
            ∃ Hstar∈Ioc 0 Hθ,∃ Cr>0,
              let κ := fixedRadiusSplitResponse T U' f r V lamf/deriv (split f r) lamf
              ∀ h∈Ioc 0 Hstar,
                let map := gluedSelection T (canonicalDatum ρ) φ U' d r h (fun w=>S w h) (fun w=>a w h) (fun w=>N w h)
                ∃ lamm, simple (canonicalDatum ρ) map r CW (actualFlowCenterLower U'/2) lamm ∧
                  |lamm-lamf-h^2*κ|≤Cr*h^3


set_option maxHeartbeats 24000000 in
/-- Unpack the retained R25 witness once. Replay R26--R33's
actual transport lemmas on its step tuple, without re-selecting
a graph or repeating the progressively larger existential types.
Then apply the R39 family limit and root expansion to that tuple. -/
theorem matched_center_of_retained_hessian {ρ : Radii} {F : Family}
    (parent : ActualAmbientBridgeCorrectedHessianWithRoom (ρ:=ρ) F) :
    ActualCanonicalRoomMatchedCenter (ρ:=ρ) F := by
  classical
  unfold ActualCanonicalRoomMatchedCenter
  unfold ActualAmbientBridgeCorrectedHessianWithRoom at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    Kbridge,Kbridgep,Klaunch,Klaunchp,Ccell,Ccellp,Csection,Csectionp,η,ηp,Cjoint,CjointP,M₂,M₂p,K23,K23p,Ch,Chp,K24,K24p,
    Jr25,Jr0,Cr25,Cr0,Jt25,Jt0,Cf25,Cf0,Ic25,Ic0,Ib25,Ib0,Cs25,Cs0,Cz25,Cz0,Cp25,Cp0,Ct25,Ct0,Ch25,Ch25p,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,ηδ,select⟩ := parent
  let U' := bridgeAdmissionGeometry U cap
  have δp : 0<U'.δ := valid'.1
  have strip0 := zero_le_one.trans old.strip_one
  -- The R26 uniform physical parameter columns.
  obtain ⟨Hpar,Hparp,Cpar,Cparp,_,columns⟩ := uniform_physical_parameter_columns (ρ:=ρ) F U' dp
  let KrefL := bridgeReferenceDetuningBudget U.δ old.strip B
  let Kseed := KrefL+Mv+C18
  have KrefLp : 0<KrefL := by unfold KrefL bridgeReferenceDetuningBudget; have := valid.1; positivity
  have Kseedp : 0<Kseed := by unfold Kseed; positivity
  -- The R27 actual comparator and shifted inverse.
  obtain ⟨Hcell,Hcellp,C27,C27p,Q,Qp,_,shift,cells⟩ := uniform_comparator_physical_cells (ρ:=ρ) F U' dp region
  let Kflow := comparatorDetuningBudget U' KrefL
  have Kflowp : 0<Kflow := by
    unfold Kflow comparatorDetuningBudget
    have := comparatorGaussianMass_nonneg
    positivity
  let margin := d/2-‖((2*U'.δ,(2*U'.δ)^2):Plane)‖
  have marginp : 0<margin := comparatorCriticalMargin valid' crit graph curve
  let Speed := comparatorStageSpeed U'
  have Speedp : 0<Speed := by unfold Speed comparatorStageSpeed; have := detuningWidth_nonneg U'; positivity
  let Sp := comparatorSpatialBudget U'
  have Sp0 : 0≤Sp := by unfold Sp comparatorSpatialBudget; have := detuningWidth_nonneg U'; positivity
  -- The exact finite chord constant used throughout R28--R39.
  obtain ⟨Hjet,Hjetp,Cjet,Cjetp,_,jets⟩ := uniform_actual_finite_chord_jets (ρ:=ρ) F U' dp
  obtain ⟨Hsharp,Hsharpp,Csharp,Csharpp,_,sharpCells⟩ := uniform_actual_sharp_fold_cells (ρ:=ρ) F U' dp
  obtain ⟨Bmix,Bmix1,Rmix,Rmixp,Hmix,Hmixp,mixfaces⟩ := uniform_hermite_mixed_faces F U' valid' dp
  obtain ⟨Bq,Bq1,tables⟩ := family_cubic_bounds F
  let Qmax := Bq^3+1
  have Qmaxp : 0<Qmax := by unfold Qmax; positivity
  have qB (θ : F.Param) : |heightShift (F.atParam θ)|≤Qmax := by
    obtain ⟨_,_,_,_,_,_,_,_,alpha,beta⟩ := tables θ
    unfold heightShift Qmax
    rw [abs_div,show |(2:ℝ)|=2 by norm_num,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    linarith only [abs_sub (Cubic.alpha (F.atParam θ)) (Cubic.beta (F.atParam θ)),alpha,beta]
  let Gm := 8*Bq^5
  have Gmp : 0<Gm := by unfold Gm; positivity
  have gammaBound (θ : F.Param) : |FoldResidual.gamma (F.atParam θ)|≤Gm := by
    obtain ⟨ord,rows,weights,_,_,_,_,_,_,_⟩ := tables θ
    have a := FoldResidual.uniform_hermite_coefficient ord Bq1 rows weights
    unfold FoldResidual.gamma Gm
    rw [abs_mul,show |(-4:ℝ)|=4 by norm_num]
    linarith only [a]
  -- The window is on U', which has precisely U's detuning faces.
  obtain ⟨Rroot,Rrootp,CW,CWp,window⟩ := actual_canonical_flow_window valid' ((retainedRoom.admitted cap).strict) Kflowp.le
  -- Independent restrictions of the original upper faces, as in
  -- R26--R32; neither a section nor a detuning interval is moved.
  let R₁ := min R (min 1 (min Rmix (min Rroot (min (1/(64*(Ccell*(1+Csection))))
    (min (1/(128*Kbridge)) (min (margin/8) (1/(32*Q))))))))
  let H₁ := min H (min Hmix (min Hpar (min Hcell (min Hjet (min Hsharp
    (min (1/(64*(C27*Speed))) (min (1/(16*(C27*(1+Sp)))) (1/(2*Cjet)))))))))
  have R₁p : 0<R₁ := by unfold R₁; positivity
  have H₁p : 0<H₁ := by unfold H₁; positivity
  have rfaces : R₁≤R ∧ R₁≤1 ∧ R₁≤Rmix ∧ R₁≤Rroot ∧
      R₁≤1/(64*(Ccell*(1+Csection))) ∧ R₁≤1/(128*Kbridge) ∧
      R₁≤margin/8 ∧ R₁≤1/(32*Q) := by
    have e : R₁≤R₁ := le_rfl
    simpa only [R₁,le_min_iff] using e
  obtain ⟨rR,rOne,rMix,rRoot,rCell,rBridge,rMargin,rShift⟩ := rfaces
  have hfaces : H₁≤H ∧ H₁≤Hmix ∧ H₁≤Hpar ∧ H₁≤Hcell ∧ H₁≤Hjet ∧ H₁≤Hsharp ∧
      H₁≤1/(64*(C27*Speed)) ∧ H₁≤1/(16*(C27*(1+Sp))) ∧ H₁≤1/(2*Cjet) := by
    have e : H₁≤H₁ := le_rfl
    simpa only [H₁,le_min_iff] using e
  obtain ⟨hH,hMix,hPar,hCell,hJet,hSharp,hEuler,hSpatial,hChord⟩ := hfaces
  have smallUpper : C27*H₁*(1+comparatorSpatialBudget U')≤1/16 := by
    have e := (le_div_iff₀ (show 0<16*(C27*(1+Sp)) by positivity)).mp hSpatial
    change C27*H₁*(1+Sp)≤1/16
    nlinarith only [e]
  let b := actualFiniteRates U' Cjet valid' Cjetp.le
  refine ⟨R₁,R₁p,H₁,H₁p,CW,CWp,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,H₀,hH.trans H₀H,Kref,Kref1,K,K1,
    γ,γp,Av,Avp,Aj,Ajp,Mv,Mvp,Kbridge,Kbridgep,η,ηp,Ccell,Ccellp,Csection,Csectionp,Cpar,Cparp,Kseed,Kseedp,
    C27,C27p,Cjet,Cjetp,Kflow,Kflowp,Bmix,Bmix1,Bmix,Bmix1,Csharp,Csharpp,Gm,Gmp,Qmax,Qmaxp,C18,C18p,Ch25,Ch25p,
    U,φ,d,dp,old,m,mp,buf,sat,b,retainedRoom,valid,valid',rfl,rfl,rfl,rfl,crit,region,graph,lo,hi,curve,?_⟩
  intro r hr
  have rp := hr.1
  have r1 := hr.2.trans rOne
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_left r1 rp.le]
  have smallCell : Ccell*(1+Csection)*r≤1/64 := by
    have e := (le_div_iff₀ (show 0<64*(Ccell*(1+Csection)) by positivity)).mp (hr.2.trans rCell)
    nlinarith only [e]
  have kr : Kbridge*r≤1/128 := by
    have e := (le_div_iff₀ (show 0<128*Kbridge by positivity)).mp (hr.2.trans rBridge)
    nlinarith only [e]
  have physRoom : 4*r^2<margin := by linarith only [νr,hr.2.trans rMargin,marginp]
  have qr : Q*r≤1/32 := by
    have e := (le_div_iff₀ (show 0<32*Q by positivity)).mp (hr.2.trans rShift)
    linarith only [e]
  -- Fixed-r compact-tableau control on these same mixed faces.
  refine ⟨fun Kbox=>uniform_fixed_radius_rate_control F Bmix1 (K:=Kbox) (fun θ=>by
    obtain ⟨_,row,inv,_,faces⟩ := mixfaces r ⟨rp,hr.2.trans rMix⟩ H₁ ⟨H₁p,hMix⟩ θ
    exact ⟨row,inv,faces⟩),?_⟩
  obtain ⟨Sf,f,refg,g,hflow,henh,refs,selected⟩ := select r ⟨rp,hr.2.trans rR⟩
  -- These two continuous columns depend on f and r, not on any
  -- numerical graph or tableau; use the literal R27 construction.
  have geom (w : Wing) : ActualFlowComparatorGeometry U' f w r :=
    actual_flow_comparator_geometry valid' rp lo hi curve hflow
  have param (w : Wing) := actual_flow_detuning_secant valid' rp r1 KrefLp.le (geom w)
    (comparator_terminal_detuning valid rp Bp.le mp (U':=U') rfl ⟨rfl,rfl⟩
      curve (refs w).2.2.1 (buf w) hflow (refs w).2.1)
  have flowWin := window r ⟨rp,hr.2.trans rRoot⟩ f geom
    (fun w p hp=>comparator_flow_detuning_column valid' rp Kflowp.le (geom w) (param w) hp)
  have cp : 0<actualFlowCenterLower U' := by unfold actualFlowCenterLower; positivity
  have mg := sub_pos.mpr flowWin.margin
  have br := actual_canonical_flow_window_bracket flowWin
  obtain ⟨Lf,_,_,flowRoot⟩ := actual_canonical_simple_root_from_bracket (ρ:=ρ) valid' rp
    (show 0<actualFlowCenterLower U'/2 by positivity) CWp flowWin.interior
    (show detuningSplit f r (-CW*r)<0 by linarith only [br.1,mul_pos mg (pow_pos rp 4)])
    (show 0<detuningSplit f r (CW*r) by linarith only [br.2,mul_pos mg (pow_pos rp 4)])
    (fun L hl=>⟨(flowWin.slope L hl).1,by nlinarith only [(flowWin.slope L hl).2,mul_pos cp (pow_pos rp 3)]⟩)
  let lf := r^2*Lf
  refine ⟨Sf,f,refg,g,lf,hflow,henh,refs,flowWin,flowRoot,?_⟩
  intro θ
  dsimp only
  let T := F.atParam θ
  obtain ⟨V,Vlaw,Vbounded,maps⟩ := selected θ
  have correction (w : Wing) : ActualFixedRadiusCollarCorrection (ρ:=ρ) T U φ w
      r cap old.κ m B Mv (buf w) f (Sf w) (V w) :=
    fixed_radius_collar_correction_of_selected (θ:=θ) mp hflow curve (refs w).2.1 (refs w).2.2.1
      (Vbounded w).2.1 (Vlaw w)
  obtain ⟨ord,rows,inv,weights,upper⟩ := mixfaces r ⟨rp,hr.2.trans rMix⟩ H₁ ⟨H₁p,hMix⟩ θ
  obtain ⟨Hθ,Hθp,Hθle,Eθ,Eθp,lim⟩ :=
    same_completed_fixed_radius_family_limit (ρ:=ρ) (φ:=φ) (buf:=buf) (κ:=old.κ) (Bref:=B)
      (B:=Bmix) (K:=Kbridge) (C:=Csharp) (Γ:=Gm) (η:=η) (Ccell:=Ccell)
      valid valid' region Bmix1 ord rows inv weights C27p.le Cjetp.le Kflowp.le Csectionp.le Cparp.le Kseedp.le
      C18p.le Mvp.le (qB θ) upper smallUpper
  have step (w : Wing) (t : Ioc (0:ℝ) Hθ) :
    ∃ (S : Plane→ᵇ ℝ) (σ : Plane→Plane) (a : ℝ→ℝ) (N : ℝ→ℕ),
      RetainedRoomCenterStep (ρ:=ρ) T φ U' w
        d r t B Av Aj η Kbridge Ccell Csection Cpar Kseed C27 Cjet Kflow Bmix Bmix Mv Csharp Gm Qmax C18 Ch25
        f (buf w).χ₀ (Sf w) (V w) (g w) S σ a N := by
    let h : ℝ := t
    have hp : 0<h := t.property.1
    have hh : h≤H₁ := t.property.2.trans Hθle
    obtain ⟨_,_,_,_,faces⟩ := mixfaces r ⟨rp,hr.2.trans rMix⟩ h ⟨hp,hh.trans hMix⟩ θ
    have h1 := faces.step.2
    have room := faces.launch
    have room26 : 3*(h*r^2)≤U'.δ/8 := by
      linarith only [room,mul_nonneg hp.le (sq_nonneg r),δp]
    have small : C27*h*(1+Sp)≤1/16 := by
      have e := (le_div_iff₀ (show 0<16*(C27*(1+Sp)) by positivity)).mp (hh.trans hSpatial)
      nlinarith only [e]
    have jSmall : Cjet*h≤1/2 := by
      have e := (le_div_iff₀ (show 0<2*Cjet by positivity)).mp (hh.trans hChord)
      nlinarith only [e]
    have eulerSmall : C27*h*Speed≤1/64 := by
      have e := (le_div_iff₀ (show 0<64*(C27*Speed) by positivity)).mp (hh.trans hEuler)
      nlinarith only [e]
    have h2 : h^2≤1 := pow_le_one₀ hp.le h1
    have shiftSmall : Q*h^2*r^2≤1/32 := by
      calc
        _≤Q*r^2 := mul_le_mul_of_nonneg_right
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 Qp.le) (sq_nonneg r)
        _≤Q*r := mul_le_mul_of_nonneg_left νr Qp.le
        _≤_ := qr
    -- One extraction of the entire actual R25 step, including its
    -- inverse, section phases, corrected second jet, and center germ.
    obtain ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,
      τdata,fixval,corrEntry,q0,qgap,gap,recur,fibreMap,fibre,sharp,bridgeData,sharpLaunch,sectionData,a,N,admission,
      md,dl,rem,remPhys,pjet,drift,tail,s2,sj2,phase,gap₂,sc3,scReg3,fibre2,mh,hb,corrected,centerReg,centerGerm⟩ :=
      maps h ⟨hp,hh.trans hH⟩ w
    have ref := (refs w).2.2.1
    have vjet := (Vbounded w).2.1
    have launch (z : Plane) (hz : z∈collar U'.δ w×ˢ Icc U'.Llo U'.Lhi) :
        |axisPartial (0,1) S z|≤Kseed*r^2 := by
      have initial := canonical_reference_launch_detuning valid rp Bp.le mp curve ref (buf w) hz
      exact corrected_bridge_launch_detuning (sq_nonneg r) hp.le h1 Mvp.le C18p.le
        (ref.joint.1.differentiable (by decide) z) vjet initial ((sharp z).1)
    have errPhys (z : Plane) : FiniteJetBound 1 (C18*h^3*r^4)
        (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-f.m w u.1 u.2-h^2*r^4*V w u) z := (sharp z).2.2
    have reg (L : ℝ) (hl : L∈Icc U'.Llo U'.Lhi) (i : ℕ) (hi : i≤N L+1)
        (t : ℝ) (ht : t∈Icc (3*U'.δ/4) (a L)) :
        ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L) :=
      ((phase L hl).2.1 i hi t ht).1
    -- R26.
    have detuningData : SameCompletedBridgeDetuning (ρ:=ρ) T φ U' w d r h Ccell Csection Kseed Cpar S (f.m w) (V w) C18 a N :=
      same_completed_bridge_detuning rp r1 hp h1 valid' ηp.le Csectionp.le Cparp.le Kseedp.le room26 smallCell kr
        graph curve (columns r ⟨rp,r1⟩ h ⟨hp,hh.trans hPar⟩ θ) admission s2 C18p.le errPhys launch
        (fun L hl=>(phase L hl).1) reg centerGerm
    -- R27.
    have physical := cells r ⟨rp,r1⟩ h ⟨hp,hh.trans hCell⟩ θ
    have projection := actual_shifted_flow_projection valid' rp r1 hp h1 C27p.le Qp.le Kflowp.le
      physRoom (shift θ) shiftSmall eulerSmall (geom w) (param w) physical
    have sm2 : C27*(1+Sp)*h≤1/2 := by nlinarith only [small]
    have inverse := actual_shifted_flow_inverse valid' rp hp (show 0≤C27*(1+Kflow) by positivity)
      sm2 room projection
    have alignedData : SameCompletedAlignedFlow (ρ:=ρ) T φ U' w d r h C27 Kflow Csection Cpar Kseed f S (V w) C18 a N :=
      same_completed_aligned_flow valid' rp r1 hp C27p.le Kflowp.le Csectionp.le Cparp.le Kseedp.le ηp.le
        small room graph (geom w) (param w) physical inverse admission detuningData reg
    -- R28: the actual same Cjet and finite comparison.
    have finite := jets r ⟨rp,r1⟩ h ⟨hp,hh.trans hJet⟩ θ
    have finiteData := same_completed_finite_detuning valid' rp r1 hp h1 C27p.le Cjetp.le Kflowp.le
      Csectionp.le Cparp.le Kseedp.le room small curve admission detuningData alignedData finite reg
    have comparison := same_completed_finite_comparison_sum valid' rp r1 hp h1 C27p.le Cjetp.le Kflowp.le
      Csectionp.le Cparp.le Kseedp.le small jSmall alignedData finite finiteData
    have finiteTransport : SameCompletedFiniteTransport (ρ:=ρ) T φ U' w d r h C27 Cjet Kflow Csection Cpar Kseed f S (V w) C18 a N :=
      ⟨finiteData,⟨actualFiniteRates U' Cjet valid' Cjetp.le,rfl,rfl,rfl,rfl,comparison⟩⟩
    -- R29--R30: both the true shifted residual and weighted quadrature.
    have VB : ∀ z, |V w z|≤Mv := by
      intro z
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using vjet.2 z 0 (by decide)
    have hermiteTransport : SameCompletedHermiteTransport (ρ:=ρ) T φ U' w d r h C27 Cjet Kflow Csection Cpar Kseed Bmix Mv f S (V w) C18 a N :=
      same_completed_hermite_transport valid' rp r1 hp h1 Bmix1 region ord rows inv weights hflow VB room
        faces.parameter.le faces.envelope faces.shift faces.tube faces.stage admission alignedData finiteTransport
    have quadrature : SameCompletedHermiteQuadratureTransport (ρ:=ρ) T φ U' w d r h C27 Cjet Kflow Csection Cpar Kseed Bmix Mv Kbridge Csharp f S (V w) C18 a N :=
      same_completed_hermite_quadrature_transport valid' rp r1 hp h1 Kbridgep.le C27p.le Cjetp.le Kflowp.le
        Csectionp.le Cparp.le Kseedp.le Csharpp.le curve room small faces.shift admission alignedData finiteTransport
        hermiteTransport (sharpCells r ⟨rp,r1⟩ h ⟨hp,hh.trans hSharp⟩ θ) VB
    -- R31--R33: the real total detuning derivative, not a pointwise bound.
    have mixed := same_completed_hermite_mixed_flow_taylor valid' rp r1 hp Kflowp.le Csectionp.le Cparp.le Kseedp.le alignedData quadrature
    have joint := same_completed_hermite_joint_residual valid' region Bmix1 ord rows inv weights
      C27p.le Kflowp.le Csectionp.le Cparp.le Kseedp.le faces alignedData mixed
    have hermite := same_completed_hermite_center_derivative valid' rp hp r1 h1
      Bmix1 Bmix1 C27p.le Cjetp.le Kflowp.le Csectionp.le Cparp.le Kseedp.le Kbridgep.le Csharpp.le C18p.le Mvp.le
      (gammaBound θ) (qB θ) room hflow vjet admission detuningData reg alignedData joint
    obtain ⟨τ,τl,τr,τreg,resReg,resJet,pre2,recur2,sharpRecur,taylor,drift2,rem2,lastCorr⟩ := corrected
    exact ⟨S,σ,a,N,Sdata,s2,(fun z=>(lastCorr z).2.2.2),admission,reg,detuningData,alignedData,faces,finite,finiteTransport,quadrature,hermite⟩
  -- Choose each complete tuple, not its separate graph/phase components.
  choose S0 σ0 a0 N0 ready using step
  let S : Wing→ℝ→Plane→ᵇ ℝ := fun w h =>
    if hh : h∈Ioc 0 Hθ then S0 w ⟨h,hh⟩ else 0
  let σ : Wing→ℝ→Plane→Plane := fun w h =>
    if hh : h∈Ioc 0 Hθ then σ0 w ⟨h,hh⟩ else id
  let a : Wing→ℝ→ℝ→ℝ := fun w h =>
    if hh : h∈Ioc 0 Hθ then a0 w ⟨h,hh⟩ else fun _=>0
  let N : Wing→ℝ→ℝ→ℕ := fun w h =>
    if hh : h∈Ioc 0 Hθ then N0 w ⟨h,hh⟩ else fun _=>0
  have data (w : Wing) (h : ℝ) (hh : h∈Ioc 0 Hθ) :
      RetainedRoomCenterStep (ρ:=ρ) T φ U' w
        d r h B Av Aj η Kbridge Ccell Csection Cpar Kseed C27 Cjet Kflow Bmix Bmix Mv Csharp Gm Qmax C18 Ch25
        f (buf w).χ₀ (Sf w) (V w) (g w) (S w h) (σ w h) (a w h) (N w h) := by
    simpa only [S,σ,a,N,dite_eq_left hh] using ready w ⟨h,hh⟩
  have limits (w : Wing) := lim w f (Sf w) (V w) (correction w)
    (fun h=>retainedRoomMap (ρ:=ρ) T φ w d r h (buf w).χ₀ (Sf w) (g w))
    (fun h=>S w h) (σ w) (a w) (N w) (fun h hh=>by
      have e := data w h hh
      exact ⟨e.mixedFaces,e.aligned,e.admission,e.phase,e.finiteChord,e.hermite⟩)
  obtain ⟨lf',root',Hstar,Hstarroom,Cr,Crp,expansion⟩ :=
    actual_fixed_radius_same_selection_root_expansion valid' Hθp Eθp hflow flowWin (fun w=>(limits w).1)
  have eq : lf'=lf := flowRoot.2.2 lf' root'.1
  rw [eq] at expansion
  exact ⟨V,correction,Hθ,⟨Hθp,Hθle⟩,Eθ,Eθp,S,σ,a,N,
    (fun h hh w=>data w h hh),limits,Hstar,Hstarroom,Cr,Crp,expansion⟩

/-- The original room and the actual canonical matched roots,
without a new detuning-room premise. -/
theorem theorem_a_ii_actual_room_matched_center {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualCanonicalRoomMatchedCenter (ρ:=ρ) F :=
  matched_center_of_retained_hessian (theorem_a_ii_ambient_bridge_corrected_hessian_with_room hΩ F)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
