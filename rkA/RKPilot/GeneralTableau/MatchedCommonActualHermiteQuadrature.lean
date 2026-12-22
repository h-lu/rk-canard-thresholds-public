module
public import RKPilot.GeneralTableau.MatchedCommonHermiteRetainedChart
import all RKPilot.GeneralTableau.MatchedCommonBridgeStack
import all RKPilot.GeneralTableau.MatchedCommonBridgeGlueRoom
import all RKPilot.GeneralTableau.MatchedCommonHermiteCenterTransport

/-! R30. Actual Hermite quadrature cancellation, with its first
detuning derivative on the same fixed-count local numerical chart.
Both the terminal moment of the finite telescope and the inherited
h-independent characteristic correction at the moving launch remain
explicit in the normalized physical center comparison. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The genuine weighted Hermite sum and its within-detuning
first derivative. The functions in this statement are the actual
finite multipliers and moving aligned sources, not ideal Gaussian
weights or sources of an artificial orbit. -/
def ActualRetainedHermiteQuadrature {ρ : Radii} {n : ℕ} (T : Table n)
    (U : Uniform) (f : Selection) (w : Wing) (d r h L B K C Kmesh Cl Cmult Claunch Mv : ℝ)
    (b : Rates) (N : ℕ) (p : ℕ→ℝ→Plane) (V : Plane→ℝ) (center : ℝ) : Prop :=
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let Q := heightShift T
  let z := fun k=>(p k L).1/r
  let X := fun k l=>movingAlignedSource (ρ:=ρ) T U f w d r h (p k) l/r
  let M := fun k=>movingFiniteMultiplier (ρ:=ρ) T U f w d r h (p (k+1)) (p k)
  let P := fun j l=>∏ k∈Finset.range j,M k l
  let dm := fun k=>derivWithin (M k) I L
  let dx := fun k=>derivWithin (X k) I L
  let dP := fun j=>P j L*(∑ k∈Finset.range j,dm k/M k L)
  let A := fun l=>H*(∑ k∈Finset.range N,P k l*FoldResidual.hermite (X k l))
  let DA := H*(∑ k∈Finset.range N,(dP k*FoldResidual.hermite (X k L)+P k L*(2*X k L*dx k)))
  let Cq := (sharpHermiteMultiplierBudget U C+K+C+20)*finiteDetuningMassBudget b/2
  let Cd := (16*Cmult+2*(2*Kmesh+2*Cl))*finiteHermiteSixthMass b
  let R := r^2+r*|L|+H^2
  let Crem := 8*hermiteResidualBudget U B*finiteDetuningMassBudget b
  let Vₙ := V (outward w*(p N L).1,L)
  let shield := transportAmplitude b*Real.exp (-b.exponent*(3*U.δ/(4*r))^2)
  ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N p ∧
  (∀ k<N, M k L∈Icc (1/2:ℝ) 2 ∧
    |M k L-1+2*H*z (k+1)|≤sharpHermiteMultiplierBudget U C*H*(r+H)*(1+z (k+1))^2 ∧
    |z (k+1)-z k-H/2|≤(K+C)*H*(r+H)*(1+z (k+1)) ∧
    |X k L-z (k+1)|≤5*H ∧
    HasDerivWithinAt (X k) (dx k) I L ∧
      |dx k|≤2*Kmesh*r*z k+2*Cl*h*r^2) ∧
  |A L+P N L*z N/2|≤Cq*(r+H) ∧
  (∀ j≤N,HasDerivWithinAt (P j) (dP j) I L ∧ |dP j|≤16*Cmult*r*P j L*(6+z j)^4) ∧
  HasDerivWithinAt A DA I L ∧ derivWithin A I L=DA ∧ |DA|≤Cd*r ∧
  |(center-f.u w 0 L)/(h^2*r^4)-Q-P N L*(Vₙ-Q)|≤
    Crem*R+P N L*Claunch*h+H*|FoldResidual.gamma T| *(Cq*(r+H)+P N L*z N/2) ∧
  |(center-f.u w 0 L)/(h^2*r^4)-Q|≤
    Crem*R+H*|FoldResidual.gamma T| *Cq*(r+H)+shield*(Mv+|Q|+Claunch*h+|FoldResidual.gamma T| *U.δ/2)

/-- This appends the sharpened value and first derivative of the
actual finite Hermite quadrature to the R29 comparison at its own
selected center germ. -/
def SameCompletedHermiteQuadratureTransport {ρ : Radii} {n : ℕ} (T : Table n)
    (φ : ℝ→ℝ) (U : Uniform) (w : Wing) (d r h C27 Cjet Kflow Csection Cpar Kseed B Mv K C : ℝ)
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
          (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0 L)

set_option maxHeartbeats 12000000 in
theorem same_completed_hermite_quadrature_transport {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing}
    {d r h η K C C27 Cjet Kflow Csection Cpar Kseed B Mv Couter Csharp : ℝ}
    {f : Selection} {Pmap : State→State} {S V : Plane→ℝ} {σ : Plane→Plane} {a : ℝ→ℝ} {N : ℝ→ℕ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1)
    (K0 : 0≤K) (C270 : 0≤C27) (Cj0 : 0≤Cjet) (Kf0 : 0≤Kflow) (Cs0 : 0≤Csection)
    (Cp0 : 0≤Cpar) (Ks0 : 0≤Kseed) (Csharp0 : 0≤Csharp)
    (curve : ∀ x, |x|≤3*U.δ→φ x=x^2)
    (launchRoom : 5*(h*r^2)≤U.δ/16)
    (small : C27*h*(1+comparatorSpatialBudget U)≤1/16)
    (shift : |heightShift T| *(h*r)^2≤1/16)
    (ad : SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K C Csection Pmap S σ a N)
    (aligned : SameCompletedAlignedFlow (ρ:=ρ) T φ U w d r h C27 Kflow Csection Cpar Kseed f S V Couter a N)
    (finite : SameCompletedFiniteTransport (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed f S V Couter a N)
    (hermite : SameCompletedHermiteTransport (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed B Mv f S V Couter a N)
    (sharp : ActualSharpFoldCells (ρ:=ρ) T U d r h Csharp)
    (_VB : ∀ z, |V z|≤Mv) :
    SameCompletedHermiteQuadratureTransport (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed B Mv K Csharp f S V Couter a N := by
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
  let Cl := C27*(1+Kflow)
  let Cmult := movingMultiplierBudget U C27 Cjet Kmesh Cl Kflow (numericalMovingBudget U Csection Cpar Kseed)
  let Claunch := (1+Kmesh*U.δ)*Couter
  have Hp : 0<H := mul_pos hp rp
  have Hr : H≤r := mul_le_of_le_one_left rp.le h1
  have H1 : H≤1 := Hr.trans r1
  have δp := valid.1
  have Km0 : 0≤Kmesh := by unfold Kmesh retainedDetuningBudget retainedPhysicalSlopeBudget; positivity
  have Cl0 : 0≤Cl := by unfold Cl; positivity
  have Cmult0 : 0≤Cmult := by
    unfold Cmult movingMultiplierBudget finiteMultiplierDerivativeBudget movingComparatorSlopeBudget movingEndpointBudget numericalMovingBudget comparatorSpatialBudget
      retainedDetuningBudget retainedPhysicalSlopeBudget
    have := detuningWidth_nonneg U
    positivity
  obtain ⟨b,blo,bhi,bdec,bloss,read⟩ := hermite
  refine ⟨b,blo,bhi,bdec,bloss,?_⟩
  dsimp only
  intro L hl
  obtain ⟨t,ht,zero,g,germ,launch,comparison,old⟩ := read L hl
  refine ⟨t,ht,zero,g,germ,launch,comparison,old,?_⟩
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let j := N L+1
  let p := fun k=>retainedMovingPoint q g (j-k)
  let z := fun k=>(p k L).1/r
  let X := fun k l=>movingAlignedSource (ρ:=ρ) T U f w d r h (p k) l/r
  let M := fun k=>movingFiniteMultiplier (ρ:=ρ) T U f w d r h (p (k+1)) (p k)
  let P := fun k l=>∏ i∈Finset.range k,M i l
  let dx := fun k=>derivWithin (X k) I L
  let dm := fun k=>derivWithin (M k) I L
  let dP := fun k=>P k L*(∑ i∈Finset.range k,dm i/M i L)
  let A := fun l=>H*(∑ k∈Finset.range j,P k l*FoldResidual.hermite (X k l))
  let DA := H*(∑ k∈Finset.range j,(dP k*FoldResidual.hermite (X k L)+P k L*(2*X k L*dx k)))
  let Cq := (sharpHermiteMultiplierBudget U Csharp+K+Csharp+20)*finiteDetuningMassBudget b/2
  let Cd := (16*Cmult+2*(2*Kmesh+2*Cl))*finiteHermiteSixthMass b
  let R := r^2+r*|L|+H^2
  let Crem := 8*hermiteResidualBudget U B*finiteDetuningMassBudget b
  let Q := heightShift T
  let cn := sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0 L
  let Vₙ := V (outward w*(p j L).1,L)
  let G := H^2*FoldResidual.gamma T*(∑ k∈Finset.range j,P k L*FoldResidual.hermite (X k L))
  let shield := transportAmplitude b*Real.exp (-b.exponent*(3*U.δ/(4*r))^2)
  have chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L j p :=
    same_completed_hermite_chart_data rp hp ad finite hl ht zero g
  have ⟨zz,nodes,mesh,edges⟩ := chart
  change z 0=0 at zz
  change ∀ k≤j,0≤z k at nodes
  change ∀ k<j,z (k+1)-z k∈Icc (H/8) (3*H) at mesh
  have edge (k : ℕ) (hk : k<j) :
      AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L (p (k+1) L) (p k L) (fun l=>(p k l).1) :=
    (edges k hk).1
  have atL (k : ℕ) : p k L=q (j-k) (t,L) := retained_moving_point_at g _
  have terminal : (p j L).1=t := by rw [atL,Nat.sub_self]; exact radius_base w L t
  have arc := ad.arcs L hl
  have st := same_completed_stack rp hp arc
  have bound (i : ℕ) (hi : i≤j) : (q i (t,L)).1≤7*U.δ/8 := by
    have e := st.earlier (i:=0) (j:=i) (Nat.zero_le _) hi ht
    change (q i (t,L)).1≤(q 0 (t,L)).1 at e
    rw [show (q 0 (t,L)).1=t from radius_base w L t] at e
    linarith only [e,ht.2,arc.range.2,launchRoom,δp]
  have range (k : ℕ) (hk : k≤j) : (p k L).1≤7*U.δ/8 := by rw [atL]; exact bound _ (Nat.sub_le ..)
  obtain ⟨stop,live,keep⟩ := arc.retained t ht
  have numericalHeight (k : ℕ) (hk : k<j) :
      |((p (k+1) L).2-(p (k+1) L).1^2)/r^2+1/2|≤min (1/64) (K*r) := by
    let i := j-(k+1)
    let s := arcPoint T (canonicalDatum ρ) φ w d r h L S i t
    have before : i≤N L := by dsimp [i,j]; omega
    have pos : 0<radius w s := arc.arc.positive i before t ht
    have ar : |s.1|=radius w s := (bridge_abs_radius w s).trans (abs_of_pos pos)
    have up : radius w s≤7*U.δ/8 := bound i (by dsimp [i]; omega)
    have absX : |s.1|<3*U.δ := by rw [ar]; linarith only [up,δp]
    have nz : s.1≠0 := by intro e; rw [e,abs_zero] at ar; linarith only [pos,ar]
    have gam := canonical_bridge_gamma (ρ:=ρ) (φ:=φ) (δ:=U.δ) (L:=L) curve absX nz
    have e := keep.height i (before.trans live)
    change |ActualInnerTube.excess (canonicalDatum ρ) φ (r^2) L s|≤_ at e
    unfold ActualInnerTube.excess at e
    rw [gam,sub_neg_eq_add] at e
    rw [atL]
    change |(s.2-(radius w s)^2)/r^2+1/2|≤_
    have sq : (radius w s)^2=s.1^2 := by cases w <;> simp [OverlapOrbit.radius,outward]
    rw [sq]
    unfold dividedHeight at e
    rw [curve _ absX.le] at e
    exact e
  obtain ⟨oldCell,_,_,_,_,_,_,_,normalized,shieldBound,last⟩ := old
  have sharpCell (k : ℕ) (hk : k<j) :
      M k L∈Icc (1/2:ℝ) 2 ∧
      |M k L-1+2*H*z (k+1)|≤sharpHermiteMultiplierBudget U Csharp*H*(r+H)*(1+z (k+1))^2 ∧
      |z (k+1)-z k-H/2|≤(K+Csharp)*H*(r+H)*(1+z (k+1)) := by
    have nb := numericalHeight k hk
    have pbuf : (p (k+1) L).1≤15*U.δ/16 := by linarith only [range (k+1) (by omega),δp]
    have ξbuf : movingAlignedSource (ρ:=ρ) T U f w d r h (p k) L≤15*U.δ/16 := (oldCell k hk).2.1
    exact actual_sharp_hermite_cell (ρ:=ρ) (T:=T) (w:=w) (f:=f) (p:=p (k+1) L) (q:=p k L)
      (target:=fun l=>(p k l).1) (K:=K) valid rp r1 hp h1 C270 Csharp0 small aligned.geometry aligned.cells sharp
      (edge k hk) shift pbuf ξbuf (nb.trans (min_le_right ..)) (nb.trans (min_le_left ..))
  have sources (k : ℕ) (hk : k<j) : 0≤X k L :=
    div_nonneg (edge k hk).source.1.1.le rp.le
  have gap (k : ℕ) (hk : k<j) : |X k L-z (k+1)|≤5*H := by
    have e := (edge k hk).source.2.1
    change |movingAlignedSource (ρ:=ρ) T U f w d r h (p k) L-(p (k+1) L).1|≤5*(h*r^2) at e
    unfold X z
    rw [←sub_div,abs_div,abs_of_pos rp,div_le_iff₀ rp]
    exact e.trans_eq (by unfold H; ring)
  have xDerivative (k : ℕ) (hk : k<j) :
      HasDerivWithinAt (X k) (dx k) I L ∧ |dx k|≤2*Kmesh*r*z k+2*Cl*h*r^2 := by
    have d := (edge k hk).derivative
    have x := d.1.div_const r
    exact ⟨x.differentiableWithinAt.hasDerivWithinAt,d.2⟩
  have xDer (k : ℕ) (hk : k<j) :
      HasDerivWithinAt (X k) (dx k) I L ∧ |dx k|≤(2*Kmesh+2*Cl)*r*(6+z (k+1)) := by
    have d := xDerivative k hk
    have s := mesh_mono Hp mesh (by omega : k≤k+1) (by omega : k+1≤j)
    have r2 : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_left r1 rp.le]
    have e := mul_le_mul_of_nonneg_right h1 (show 0≤2*Cl*r^2 by positivity)
    have e' := mul_le_mul_of_nonneg_left r2 (show 0≤2*Cl by positivity)
    refine ⟨d.1,d.2.trans ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left s (show 0≤2*Kmesh*r by positivity),e,e',
      mul_nonneg (show 0≤2*Cl*r by positivity) (nodes (k+1) (by omega)),
      show 0≤2*Kmesh*r by positivity,show 0≤2*Cl*r by positivity]
  have mDer (k : ℕ) (hk : k<j) :
      HasDerivWithinAt (M k) (dm k) I L ∧ |dm k|≤Cmult*H*r*(6+z (k+1))^3 := by
    have d := (edges k hk).2
    exact ⟨d.1,d.2.trans_eq (by unfold H; ring)⟩
  obtain ⟨_,_,pre,_,mass,_,_⟩ := comparison
  change ∀ k≤j,0<P k L ∧ P k L≤transportAmplitude b*Real.exp (-b.exponent*(z k)^2) at pre
  change H*(∑ k∈Finset.range j,P k L*(6+z (k+1))^3)≤finiteDetuningMassBudget b at mass
  have telescope : |A L+P j L*z j/2|≤Cq*(r+H) := by
    have e := finite_hermite_telescope Hp H1 rp (sharp_hermite_multiplier_budget_nonneg valid Csharp0)
      (add_nonneg K0 Csharp0) zz nodes sources gap
      (fun k hk=>(sharpCell k hk).2.2) (fun k hk=>(sharpCell k hk).2.1) (fun k hk=>(pre k hk).1) mass
    exact e.trans_eq (by unfold Cq; ring)
  have derivative := finite_hermite_quadrature_derivative b Hp H1 rp Cmult0
    (show 0≤2*Kmesh+2*Cl by positivity) zz nodes mesh
    (fun k hk=>(sharpCell k hk).1.1) pre mDer xDer sources gap
  change (∀ k≤j,HasDerivWithinAt (P k) (dP k) I L ∧ |dP k|≤16*Cmult*r*P k L*(6+z k)^4) ∧
    HasDerivWithinAt A DA I L ∧ |DA|≤Cd*r at derivative
  have aDer : derivWithin A I L=DA := derivative.2.1.derivWithin (uniqueDiffOn_Icc valid.2.1 L hl)
  have Aval : |A L|≤Cq*(r+H)+P j L*z j/2 := by
    have e := abs_sub (A L+P j L*z j/2) (P j L*z j/2)
    rw [add_sub_cancel_right,abs_of_nonneg (show 0≤P j L*z j/2 by have := (pre j le_rfl).1.le; have := nodes j le_rfl; positivity)] at e
    linarith only [e,telescope]
  have Gval : |G|≤H*|FoldResidual.gamma T| *(Cq*(r+H)+P j L*z j/2) := by
    have e : G=H*FoldResidual.gamma T*A L := by unfold G A; ring
    rw [e,abs_mul,abs_mul,abs_of_pos Hp]
    exact mul_le_mul_of_nonneg_left Aval (by positivity)
  change |(cn-f.u w 0 L)/(h^2*r^4)-Q-P j L*(Vₙ-Q)+outward w*G|≤
    Crem*R+P j L*Claunch*h at normalized
  have main : |(cn-f.u w 0 L)/(h^2*r^4)-Q-P j L*(Vₙ-Q)|≤
      Crem*R+P j L*Claunch*h+H*|FoldResidual.gamma T| *(Cq*(r+H)+P j L*z j/2) := by
    have e := abs_sub ((cn-f.u w 0 L)/(h^2*r^4)-Q-P j L*(Vₙ-Q)+outward w*G) (outward w*G)
    rw [add_sub_cancel_right,abs_mul,outward_abs,one_mul] at e
    exact e.trans (add_le_add normalized Gval)
  change P j L≤shield at shieldBound
  change |(cn-f.u w 0 L)/(h^2*r^4)-Q+outward w*G|≤
    Crem*R+shield*(Mv+|Q|+Claunch*h) at last
  have tailWeight : H*|FoldResidual.gamma T| *(P j L*z j/2)≤shield*(|FoldResidual.gamma T| *U.δ/2) := by
    have zmax : H*z j≤U.δ := by
      have b := mul_le_mul_of_nonneg_right Hr (nodes j le_rfl)
      have x : r*z j=(p j L).1 := by unfold z; field_simp [rp.ne']
      rw [x] at b
      linarith only [b,range j le_rfl,δp]
    have a := mul_le_mul shieldBound zmax (show 0≤H*z j by have := nodes j le_rfl; positivity) (by unfold shield transportAmplitude; positivity)
    have e := mul_le_mul_of_nonneg_left a (show 0≤|FoldResidual.gamma T|/2 by positivity)
    linarith only [e]
  have shielded : |(cn-f.u w 0 L)/(h^2*r^4)-Q|≤
      Crem*R+H*|FoldResidual.gamma T| *Cq*(r+H)+shield*(Mv+|Q|+Claunch*h+|FoldResidual.gamma T| *U.δ/2) := by
    have e := abs_sub ((cn-f.u w 0 L)/(h^2*r^4)-Q+outward w*G) (outward w*G)
    rw [add_sub_cancel_right,abs_mul,outward_abs,one_mul] at e
    linarith only [e,last,Gval,tailWeight]
  exact ⟨chart,fun k hk=>⟨(sharpCell k hk).1,(sharpCell k hk).2.1,(sharpCell k hk).2.2,gap k hk,
    (xDerivative k hk).1,(xDerivative k hk).2⟩,telescope,derivative.1,derivative.2.1,aDer,derivative.2.2,main,shielded⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
