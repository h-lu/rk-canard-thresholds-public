module
public import RKPilot.GeneralTableau.MatchedCommonHermiteNormalizedCenter
import all RKPilot.GeneralTableau.MatchedCommonActualBridgeHermiteQuadratureTransport
import all RKPilot.GeneralTableau.MatchedCommonRetainedHermiteJointResidual

/-! R33. Actual one-wing center value and total detuning
derivative on the same R30--R32 retained local moving graph.
The two-wing split and fixed-r coefficient limit are separate. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport
open A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

def retainedCenterShield (U : Uniform) (b : Rates) (r : ℝ) : ℝ :=
  transportAmplitude b*Real.exp (-b.exponent*(3*U.δ/(4*r))^2)

def retainedCenterValueBudget (U : Uniform) (B : ℝ) (b : Rates) : ℝ :=
  8*hermiteResidualBudget U B*finiteDetuningMassBudget b

def retainedCenterQuadratureBudget (U : Uniform) (K C : ℝ) (b : Rates) : ℝ :=
  (sharpHermiteMultiplierBudget U C+K+C+20)*finiteDetuningMassBudget b/2

/-- The value and first detuning derivative of the normalized
center error on the inherited section. All terms in the finite
Green identity, including the actual multiplier-gap forcing and
moving launch, are retained. The independent small radius and
step faces are used only for uniform constants. -/
def ActualRetainedHermiteCenterDerivative {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h L B Bmix K C Kflow Kmesh Cl Cmult Claunch Mv Γ Qmax : ℝ)
    (b : Rates) (N : ℕ) (p : ℕ→ℝ→Plane) (V : Plane→ℝ) (center E : ℝ→ℝ) : Prop :=
  let A := actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let cn := normalizedHermiteCenter T f w r h center
  let v := retainedHermiteCorrection V w (p N)
  let P := fun k=>retainedHermitePrefix A k L
  let R := hermiteValueScale r h L
  let Cρ := hermiteRawResidualBudget T U B r h L
  let T0 := hermiteTerminalBudget T h Claunch Mv
  let Cjoint := retainedJointColumnBudget U Bmix Kflow Cl Kmesh b
  let Cprod := retainedProductColumnBudget U B Cmult b
  let Cquad := retainedHermiteQuadratureColumnBudget Cmult Kmesh Cl b
  let Cval := retainedCenterValueBudget U B b
  let Cq := retainedCenterQuadratureBudget U K C b
  let shield := retainedCenterShield U b r
  RetainedHermitePartialGap A L H Cρ T0 b N ∧
  (∑ k∈Finset.range N,P k*|derivWithin (A.m k) I L*A.e (k+1) L|)≤
    Cmult*Cρ*retainedPolynomialMass b 3*retainedPolynomialMass b 6*H^2*r+
      P N*H^2*T0*(16*Cmult*r*(6+A.z N L)^4) ∧
  HermiteCenterReadback A I L H cn ∧
  HermiteTerminalReadback A I L H r (heightShift T) Claunch h Mv Kmesh U.δ N v E ∧
  RetainedHermiteGreenDerivative A I L H (outward w) (FoldResidual.gamma T) N ∧
  RetainedHermiteDerivativeMass A I L H r R Cjoint Cprod Cquad N ∧
  HermiteNormalizedCenterEstimate A I L r h (outward w) (FoldResidual.gamma T) (heightShift T)
    Claunch Mv Kmesh U.δ R Cjoint Cprod Cquad N cn v E ∧
  (let dP := retainedHermitePrefixColumn A I L N
   let F := retainedHermiteQuadrature A H N
   let M := retainedHermiteTerminalMoment A H (outward w) (FoldResidual.gamma T) N
   let Bq := retainedHermiteBalancedQuadrature A H N
   HasDerivWithinAt Bq (derivWithin F I L+(dP*A.z N L+P N*derivWithin (A.z N) I L)/2) I L ∧
   -outward w*H*FoldResidual.gamma T*derivWithin F I L=
      derivWithin M I L-outward w*H*FoldResidual.gamma T*derivWithin Bq I L ∧
   |outward w*H*FoldResidual.gamma T*derivWithin Bq I L|≤H*|FoldResidual.gamma T| *Cquad*r+
      |FoldResidual.gamma T| *U.δ/2*(|dP|+P N*Kmesh*r)) ∧
  |derivWithin cn I L|≤(Cjoint+Cprod*(2+detuningWidth U)+Γ*Cquad)*r+
    (Mv*(1+Kmesh*U.δ)+Claunch+16*Cmult*(6+U.δ)^4*(Mv+Qmax+Claunch))*shield/r^3 ∧
  |derivWithin (retainedHermiteTerminalMoment A H (outward w) (FoldResidual.gamma T) N) I L|≤
    Γ*U.δ/2*(16*Cmult*(6+U.δ)^4+Kmesh)*shield/r^3 ∧
  ∀ CW≥0, |L|≤CW*r →
    |cn L|≤(Cval*(2+CW)+2*Γ*Cq)*r^2+shield*(Mv+Qmax+Claunch+Γ*U.δ/2)

set_option maxHeartbeats 3500000 in
theorem actual_retained_hermite_center_derivative {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h L B Bmix K C Kflow Kmesh Cl Cmult Claunch Mv Γ Qmax : ℝ}
    {b : Rates} {N : ℕ} {p : ℕ→ℝ→Plane} {V : Plane→ℝ} {center E : ℝ→ℝ}
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (r1 : r≤1) (h1 : h≤1)
    (hl : L∈Icc U.Llo U.Lhi) (B1 : 1≤B) (Bm1 : 1≤Bmix)
    (blo : b.lower=1/8) (bhi : b.upper=3)
    (K0 : 0≤K) (C0 : 0≤C) (Kf0 : 0≤Kflow) (Km0 : 0≤Kmesh)
    (Cl0 : 0≤Cl) (Cm0 : 0≤Cmult) (Ce0 : 0≤Claunch) (Mv0 : 0≤Mv)
    (gB : |FoldResidual.gamma T|≤Γ) (qB : |heightShift T|≤Qmax)
    (VB : ∀ z, |V z|≤Mv)
    (finite : ActualRetainedFiniteComparison (ρ:=ρ) T U f w d r h Cmult L b N p)
    (old : ActualRetainedHermiteComparison (ρ:=ρ) T U f w d r h L B Claunch Mv b N p V (center L) (E L))
    (quad : ActualRetainedHermiteQuadrature (ρ:=ρ) T U f w d r h L B K C Kmesh Cl Cmult Claunch Mv b N p V (center L))
    (joint : ActualRetainedHermiteJointResidual (ρ:=ρ) T U f w d r h L Bmix Kflow Cl Kmesh N p)
    (centerData : HermiteCenterReadback (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p)
      (Icc U.Llo U.Lhi) L (h*r) (normalizedHermiteCenter T f w r h center))
    (endData : HermiteTerminalReadback (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p)
      (Icc U.Llo U.Lhi) L (h*r) r (heightShift T) Claunch h Mv Kmesh U.δ N
      (retainedHermiteCorrection V w (p N)) E) :
    ActualRetainedHermiteCenterDerivative (ρ:=ρ) T U f w d r h L B Bmix K C Kflow Kmesh Cl Cmult Claunch Mv Γ Qmax
      b N p V center E := by
  let A := actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let cn := normalizedHermiteCenter T f w r h center
  let R := hermiteValueScale r h L
  let Cρ := hermiteRawResidualBudget T U B r h L
  let T0 := hermiteTerminalBudget T h Claunch Mv
  let Cjoint := retainedJointColumnBudget U Bmix Kflow Cl Kmesh b
  let Cprod := retainedProductColumnBudget U B Cmult b
  let Cquad := retainedHermiteQuadratureColumnBudget Cmult Kmesh Cl b
  let Cval := retainedCenterValueBudget U B b
  let Cq := retainedCenterQuadratureBudget U K C b
  let shield := retainedCenterShield U b r
  have Hp := mul_pos hp rp
  have H1 : H≤1 := (mul_le_mul h1 r1 rp.le zero_le_one).trans_eq (one_mul 1)
  have Hr : H≤r := mul_le_of_le_one_left rp.le h1
  have pre : ∀ j≤N,0<retainedHermitePrefix A j L ∧
      retainedHermitePrefix A j L≤transportAmplitude b*Real.exp (-b.exponent*(A.z j L)^2) := finite.2.2.1
  have B0 := (hermite_residual_budget_pos valid B1).le
  have W0 := detuningWidth_nonneg U
  have Cρ0 : 0≤Cρ := by unfold Cρ hermiteRawResidualBudget hermiteValueScale; positivity
  have Cprod0 : 0≤Cprod := by unfold Cprod retainedProductColumnBudget; have := retained_polynomial_mass_nonneg b 7; positivity
  have Cquad0 : 0≤Cquad := by
    unfold Cquad retainedHermiteQuadratureColumnBudget
    have e : 0≤finiteHermiteSixthMass b := retained_polynomial_mass_nonneg b 6
    positivity
  have mass0 : 0≤finiteDetuningMassBudget b := by
    unfold finiteDetuningMassBudget transportAmplitude gaussianPowerBudget
    positivity
  have Cval0 : 0≤Cval := by unfold Cval retainedCenterValueBudget; positivity
  have Cq0 : 0≤Cq := by
    unfold Cq retainedCenterQuadratureBudget
    have := sharp_hermite_multiplier_budget_nonneg valid C0
    positivity
  have Rb : R≤2+detuningWidth U := by
    unfold R hermiteValueScale
    have r2 : r^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ rp.le r1 2
    have h2 : H^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ Hp.le H1 2
    have t := mul_le_of_le_one_left (abs_nonneg L) r1
    linarith only [r2,h2,t,detuning_le_width hl]
  have loc := actual_retained_hermite_partial_gap valid rp hp H1 B1 blo bhi VB finite old quad
  have green := actual_retained_hermite_green_derivative valid rp hp hl finite quad joint
  have mass := actual_retained_hermite_derivative_mass valid rp hp r1 h1 B1 Bm1 Km0 Cl0 Kf0 Cm0 finite old quad joint
  obtain ⟨chart,sharp,_,pD,aD,ADread,_,_,shielded⟩ := quad
  have mlo (k : ℕ) (hk : k<N) : (1/2:ℝ)≤A.m k L := (sharp k hk).1.1
  have mder (k : ℕ) (hk : k<N) : |derivWithin (A.m k) I L|≤Cmult*H*r*(6+A.z (k+1) L)^3 :=
    (finite.2.1 k hk).2.2
  have absMass := retained_hermite_multiplier_mass (A:=A) (I:=I) b Hp H1 rp Cρ0 Cm0
    chart.1 chart.2.1 chart.2.2.1 pre mlo mder loc
  have est := hermite_normalized_center_estimate rp hp h1 (uniqueDiffOn_Icc valid.2.1 L hl) (outward_abs w)
    valid.1 Km0 (fun k hk=>(pre k hk).1) (pD N le_rfl).1 centerData endData green mass
  have psh : retainedHermitePrefix A N L≤shield := by
    obtain ⟨_,_,_,_,_,_,_,_,_,bound,_⟩ := old
    exact bound
  have rate := hermite_normalized_center_shield_bound rp r1 hp h1 valid.1 Km0 Cm0 Ce0 Mv0 Cprod0 Cquad0 gB qB Rb
    (pre N le_rfl).1.le psh (pD N le_rfl).2 endData est
  have aDer : HasDerivWithinAt (retainedHermiteQuadrature A H N)
      (derivWithin (retainedHermiteQuadrature A H N) I L) I L := ADread.symm ▸ aD
  have balance := retained_hermite_balanced_endpoint (A:=A) (N:=N) rp hp (uniqueDiffOn_Icc valid.2.1 L hl)
    (outward_abs w) (pD N le_rfl).1 aDer endData est mass
  refine ⟨loc,absMass,centerData,endData,green,mass,est,balance,rate.1,rate.2,?_⟩
  intro CW CW0 window
  exact hermite_normalized_center_root_window rp hp h1 CW0 window Cval0 Cq0 Ce0 Mv0 valid.1.le
    ((pre N le_rfl).1.le.trans psh) gB qB shielded

/-- Append R33 to the exact R32 chart, without replacing its witness. -/
def SameCompletedHermiteCenterDerivative {ρ : Radii} {n : ℕ} (T : Table n)
    (φ : ℝ→ℝ) (U : Uniform) (w : Wing) (d r h C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax : ℝ)
    (f : Selection) (S V : Plane→ℝ) (Couter : ℝ) (a : ℝ→ℝ) (N : ℝ→ℕ) : Prop :=
  ∃ b : Rates,
    b.lower=1/8 ∧ b.upper=3 ∧ b.decay=finiteDampingRate U ∧ b.loss=finiteDampingLoss U Cjet ∧
    let I := Icc U.Llo U.Lhi
    let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
    let Cl := C27*(1+Kflow)
    let Cmult := movingMultiplierBudget U C27 Cjet Kmesh Cl Kflow (numericalMovingBudget U Csection Cpar Kseed)
    ∀ L∈I, ∃ t∈Icc (3*U.δ/4) (a L),
      (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0 ∧
      let q := phaseImage T (canonicalDatum ρ) φ w d r h S
      ∃ g : TargetChart (q (N L+1)) (t,L),
        (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0=ᶠ[𝓝[I] L] fun l=>g.height (0,l)) ∧
        FiniteJetBound 1 ((1+Kmesh*U.δ)*Couter*h^3*r^4)
          (movingCorrectedLaunchError q g w r h (f.m w) V) L ∧
        ActualRetainedFiniteComparison (ρ:=ρ) T U f w d r h Cmult L b (N L+1)
          (fun k=>retainedMovingPoint q g (N L+1-k)) ∧
        ActualRetainedHermiteComparison (ρ:=ρ) T U f w d r h L B ((1+Kmesh*U.δ)*Couter) Mv b (N L+1)
          (fun k=>retainedMovingPoint q g (N L+1-k)) V
          (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0 L)
          (movingCorrectedLaunchError q g w r h (f.m w) V L) ∧
        ActualRetainedHermiteQuadrature (ρ:=ρ) T U f w d r h L B K C Kmesh Cl Cmult
          ((1+Kmesh*U.δ)*Couter) Mv b (N L+1) (fun k=>retainedMovingPoint q g (N L+1-k)) V
          (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0 L) ∧
        ActualRetainedMixedFlowTaylor (ρ:=ρ) T U f w d r h L Kflow Kmesh (N L+1)
          (fun k=>retainedMovingPoint q g (N L+1-k)) ∧
        let p := fun k=>retainedMovingPoint q g (N L+1-k)
        let H := h*r
        let P := fun j=>∏ k∈Finset.range j,movingFiniteMultiplier (ρ:=ρ) T U f w d r h (p (k+1)) (p k) L
        ActualRetainedHermiteJointResidual (ρ:=ρ) T U f w d r h L Bmix Kflow Cl Kmesh (N L+1) p ∧
        (∑ k∈Finset.range (N L+1),P k*
          |derivWithin (retainedHermiteRemainder (ρ:=ρ) T U f w d r h (p k)) I L|)≤
          (2:ℝ)^24*jointHermiteResidualBudget U Bmix Kflow Cl Kmesh*jointHermiteMassBudget b*H^2*r ∧
        ActualRetainedHermiteCenterDerivative (ρ:=ρ) T U f w d r h L B Bmix K C Kflow Kmesh Cl Cmult
          ((1+Kmesh*U.δ)*Couter) Mv Γ Qmax b (N L+1) p V
          (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0)
          (movingCorrectedLaunchError q g w r h (f.m w) V)

set_option maxHeartbeats 3500000 in
theorem same_completed_hermite_center_derivative {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing}
    {d r h C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Couter Γ Qmax η Ccell : ℝ}
    {f : Selection} {Pmap : State→State} {S V : Plane→ℝ} {σ : Plane→Plane} {a : ℝ→ℝ} {N : ℝ→ℕ}
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (r1 : r≤1) (h1 : h≤1)
    (B1 : 1≤B) (Bm1 : 1≤Bmix)
    (C270 : 0≤C27) (Cj0 : 0≤Cjet) (Kf0 : 0≤Kflow) (Cs0 : 0≤Csection)
    (Cp0 : 0≤Cpar) (Ks0 : 0≤Kseed) (K0 : 0≤K) (C0 : 0≤C) (Ce0 : 0≤Couter) (Mv0 : 0≤Mv)
    (gB : |FoldResidual.gamma T|≤Γ) (qB : |heightShift T|≤Qmax)
    (room : 5*(h*r^2)≤U.δ/16)
    (flow : flowOK U φ (canonicalDatum ρ) r f) (VB : boundedJointJet 4 Mv V)
    (ad : SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K Ccell Csection Pmap S σ a N)
    (detuning : SameCompletedBridgeDetuning (ρ:=ρ) T φ U w d r h Ccell Csection Kseed Cpar S (f.m w) V Couter a N)
    (reg : ∀ L∈Icc U.Llo U.Lhi, ∀ i≤N L+1, ∀ t∈Icc (3*U.δ/4) (a L),
      ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L))
    (aligned : SameCompletedAlignedFlow (ρ:=ρ) T φ U w d r h C27 Kflow Csection Cpar Kseed f S V Couter a N)
    (jointData : SameCompletedHermiteJointResidual (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
      B Bmix Mv K C f S V Couter a N) :
    SameCompletedHermiteCenterDerivative (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
      B Bmix Mv K C Γ Qmax f S V Couter a N := by
  let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
  let Cl := C27*(1+Kflow)
  let Cmult := movingMultiplierBudget U C27 Cjet Kmesh Cl Kflow (numericalMovingBudget U Csection Cpar Kseed)
  let Claunch := (1+Kmesh*U.δ)*Couter
  have δp := valid.1
  have W0 := detuningWidth_nonneg U
  have Km0 : 0≤Kmesh := by unfold Kmesh retainedDetuningBudget retainedPhysicalSlopeBudget; positivity
  have Cl0 : 0≤Cl := by unfold Cl; positivity
  have Cm0 : 0≤Cmult := by
    unfold Cmult movingMultiplierBudget finiteMultiplierDerivativeBudget movingComparatorSlopeBudget movingEndpointBudget
      numericalMovingBudget comparatorSpatialBudget retainedDetuningBudget retainedPhysicalSlopeBudget
    positivity
  have Clau0 : 0≤Claunch := by unfold Claunch; positivity
  have Vvalue (z : Plane) : |V z|≤Mv := by
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using VB.2 z 0 (by decide)
  obtain ⟨b,blo,bhi,bdec,bloss,read⟩ := jointData
  refine ⟨b,blo,bhi,bdec,bloss,?_⟩
  dsimp only
  intro L hl
  obtain ⟨t,ht,zero,g,germ,launch,finite,old,quad,mixed,joint,mass⟩ := read L hl
  refine ⟨t,ht,zero,g,germ,launch,finite,old,quad,mixed,joint,mass,?_⟩
  have radius := actual_hermite_terminal_radius valid rp hp Cs0 Cp0 Ks0 room ad detuning hl ht zero g
  have centerData := actual_hermite_center_readback valid rp hp hl aligned.geometry zero g (reg L hl _ le_rfl t ht) germ
  have endData := actual_hermite_terminal_readback valid rp r1 hp hl Km0 Mv0 flow VB g radius launch
  exact actual_retained_hermite_center_derivative valid rp hp r1 h1 hl B1 Bm1 blo bhi
    K0 C0 Kf0 Km0 Cl0 Cm0 Clau0 Mv0 gB qB Vvalue finite old quad joint centerData endData

/-- Direct criterion on the original selected center function;
no chart, chain length or stopping index occurs in the constants.
The Rates argument below is the R28 fixed uniform rate. -/
def SameCompletedHermiteCenterCriterion {ρ : Radii} {n : ℕ} (T : Table n)
    (φ : ℝ→ℝ) (U : Uniform) (w : Wing)
    (d r h C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter : ℝ)
    (b : Rates) (f : Selection) (S : Plane→ℝ) (a : ℝ→ℝ) (N : ℝ→ℕ) : Prop :=
  let I := Icc U.Llo U.Lhi
  let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
  let Cl := C27*(1+Kflow)
  let Cmult := movingMultiplierBudget U C27 Cjet Kmesh Cl Kflow (numericalMovingBudget U Csection Cpar Kseed)
  let Claunch := (1+Kmesh*U.δ)*Couter
  let cn := normalizedHermiteCenter T f w r h (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0)
  let Cjoint := retainedJointColumnBudget U Bmix Kflow Cl Kmesh b
  let Cprod := retainedProductColumnBudget U B Cmult b
  let Cquad := retainedHermiteQuadratureColumnBudget Cmult Kmesh Cl b
  let Cval := retainedCenterValueBudget U B b
  let Cq := retainedCenterQuadratureBudget U K C b
  let shield := retainedCenterShield U b r
  ∀ L∈I,
    HasDerivWithinAt cn (derivWithin cn I L) I L ∧
    |derivWithin cn I L|≤(Cjoint+Cprod*(2+detuningWidth U)+Γ*Cquad)*r+
      (Mv*(1+Kmesh*U.δ)+Claunch+16*Cmult*(6+U.δ)^4*(Mv+Qmax+Claunch))*shield/r^3 ∧
    ∀ CW≥0, |L|≤CW*r →
      |cn L|≤(Cval*(2+CW)+2*Γ*Cq)*r^2+shield*(Mv+Qmax+Claunch+Γ*U.δ/2)

theorem same_completed_hermite_center_criterion {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing}
    {d r h C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter : ℝ}
    {f : Selection} {S V : Plane→ℝ} {a : ℝ→ℝ} {N : ℝ→ℕ}
    (valid : U.valid) (Cj0 : 0≤Cjet)
    (data : SameCompletedHermiteCenterDerivative (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
      B Bmix Mv K C Γ Qmax f S V Couter a N) :
    SameCompletedHermiteCenterCriterion (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
      B Bmix Mv K C Γ Qmax Couter (actualFiniteRates U Cjet valid Cj0) f S a N := by
  obtain ⟨b,blo,bhi,bdec,bloss,read⟩ := data
  have eq : b=actualFiniteRates U Cjet valid Cj0 := by
    cases b with
    | mk lo hi dec los lop hip decp los0 =>
      dsimp only at blo bhi bdec bloss
      subst lo; subst hi; subst dec; subst los
      rfl
  subst b
  intro L hl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,new⟩ := read L hl
  obtain ⟨_,_,_,_,_,_,est,_,rate,_,value⟩ := new
  exact ⟨est.column.differentiableWithinAt.hasDerivWithinAt,rate,value⟩

/-- Compact-tableau uniformity of the new result. Intersect the
independent radius/step faces with those of the already established
R32 family. The same selection, correction, retained chart data
and stopping function are arguments, not new choices. -/
theorem uniform_same_completed_hermite_center_derivative {ρ : Radii} (F : Family)
    {φ : ℝ→ℝ} {U : Uniform}
    {d C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Couter η Ccell : ℝ}
    (valid : U.valid) (B1 : 1≤B) (Bm1 : 1≤Bmix)
    (C270 : 0≤C27) (Cj0 : 0≤Cjet) (Kf0 : 0≤Kflow) (Cs0 : 0≤Csection)
    (Cp0 : 0≤Cpar) (Ks0 : 0≤Kseed) (K0 : 0≤K) (C0 : 0≤C) (Ce0 : 0≤Couter) (Mv0 : 0≤Mv) :
    ∃ Γ≥(0:ℝ), ∃ Qmax≥(0:ℝ), ∃ R>0, ∃ H>0,
      ∀ r∈Ioc 0 R, ∀ h∈Ioc 0 H, ∀ θ : F.Param, ∀ w : Wing,
        let T := F.atParam θ
        ∀ (f : Selection) (Pmap : State→State) (S V : Plane→ℝ) (σ : Plane→Plane) (a : ℝ→ℝ) (N : ℝ→ℕ),
          flowOK U φ (canonicalDatum ρ) r f → boundedJointJet 4 Mv V →
          SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K Ccell Csection Pmap S σ a N →
          SameCompletedBridgeDetuning (ρ:=ρ) T φ U w d r h Ccell Csection Kseed Cpar S (f.m w) V Couter a N →
          (∀ L∈Icc U.Llo U.Lhi, ∀ i≤N L+1, ∀ t∈Icc (3*U.δ/4) (a L),
            ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L)) →
          SameCompletedAlignedFlow (ρ:=ρ) T φ U w d r h C27 Kflow Csection Cpar Kseed f S V Couter a N →
          SameCompletedHermiteJointResidual (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
            B Bmix Mv K C f S V Couter a N →
          SameCompletedHermiteCenterDerivative (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
            B Bmix Mv K C Γ Qmax f S V Couter a N ∧
          SameCompletedHermiteCenterCriterion (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
            B Bmix Mv K C Γ Qmax Couter (actualFiniteRates U Cjet valid Cj0) f S a N := by
  obtain ⟨Bq,Bq1,tables⟩ := family_cubic_bounds F
  let Γ := 8*Bq^5
  let Qmax := Bq^3+1
  let H := min 1 (U.δ/80)
  have δp := valid.1
  have Bq0 := zero_le_one.trans Bq1
  refine ⟨Γ,by unfold Γ; positivity,Qmax,by unfold Qmax; positivity,1,by norm_num,H,by unfold H; positivity,?_⟩
  intro r hr h hh θ w
  dsimp only
  intro f Pmap S V σ a N flow VB ad detuning reg aligned joint
  let T := F.atParam θ
  obtain ⟨ord,rows,weights,_,_,_,_,_,α,β⟩ := tables θ
  have gB : |FoldResidual.gamma T|≤Γ := by
    unfold FoldResidual.gamma Γ
    rw [abs_mul,abs_of_neg (by norm_num : (-4:ℝ)<0)]
    have e := uniform_hermite_coefficient ord Bq1 rows weights
    linarith only [e]
  have qB : |heightShift T|≤Qmax := by
    unfold heightShift Qmax
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_sub (Cubic.alpha T) (Cubic.beta T),α,β]
  have h1 := hh.2.trans (min_le_left ..)
  have r2 : r^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ hr.1.le hr.2 2
  have room : 5*(h*r^2)≤U.δ/16 := by
    linarith only [hh.2.trans (min_le_right ..),mul_le_of_le_one_right hh.1.le r2]
  have data := same_completed_hermite_center_derivative valid hr.1 hh.1 hr.2 h1 B1 Bm1
    C270 Cj0 Kf0 Cs0 Cp0 Ks0 K0 C0 Ce0 Mv0 gB qB room flow VB ad detuning reg aligned joint
  exact ⟨data,same_completed_hermite_center_criterion valid Cj0 data⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
