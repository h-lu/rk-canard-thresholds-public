module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusNodeMotion

/-! R35. Solve the horizontal part of the actual R27 common-target
two-input chord. Its normal-gap coefficient carries a factor h in
both value and total L derivative. This is the moving numerical
source versus the distinct actual shifted-flow inverse source. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot.Sharp
open A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

theorem fixed_radius_horizontal_denominator {Tx Ty E C h S : ℝ}
    (C0 : 0≤C) (h0 : 0≤h) (small : C*h*(1+S)≤1/16)
    (tx : |Tx-1|≤C*h) (ty : |Ty|≤C*h) (es : |E|≤S) :
    3/4≤Tx+Ty*E := by
  have a : |Ty*E|≤C*h*S := by
    rw [abs_mul]
    exact mul_le_mul ty es (abs_nonneg _) (mul_nonneg C0 h0)
  linarith only [(abs_le.mp tx).1,(abs_le.mp a).1,small]

/-- Exact differentiation of the horizontal coefficient, keeping
all three moving physical chord columns (including the reference
slope). Its numerator contains h and the derivative of its
denominator is of order h as well. -/
theorem fixed_radius_horizontal_factor_differential {I : Set ℝ} {L r h C S J K da db de : ℝ}
    {Tx Ty E : ℝ→ℝ}
    (rp : 0<r) (h0 : 0≤h) (h1 : h≤1) (C0 : 0≤C) (S0 : 0≤S) (J0 : 0≤J) (K0 : 0≤K)
    (small : C*h*(1+S)≤1/16)
    (tx : |Tx L-1|≤C*h) (ty : |Ty L|≤C*h) (es : |E L|≤S)
    (ad : HasDerivWithinAt Tx da I L) (bd : HasDerivWithinAt Ty db I L)
    (ed : HasDerivWithinAt E de I L)
    (aB : |da|≤J*h) (bB : |db|≤J*h) (eB : |de|≤K) :
    let den := fun l=>Tx l+Ty l*E l
    let denD := da+db*E L+Ty L*de
    let α := fun l=>-r*Ty l/den l
    let αD := (-r*db-α L*denD)/den L
    HasDerivWithinAt α αD I L ∧ |α L|≤2*C*(h*r) ∧
      |αD|≤2*(J+2*C*(J*(1+S)+C*K))*(h*r) := by
  let den := fun l=>Tx l+Ty l*E l
  let denD := da+db*E L+Ty L*de
  let α := fun l=>-r*Ty l/den l
  let αD := (-r*db-α L*denD)/den L
  let H := h*r
  let D := J*(1+S)+C*K
  have H0 : 0≤H := mul_nonneg h0 rp.le
  have D0 : 0≤D := by unfold D; positivity
  have denLo : 3/4≤den L := fixed_radius_horizontal_denominator C0 h0 small tx ty es
  have dp : 0<den L := lt_of_lt_of_le (by norm_num) denLo
  have dd : HasDerivWithinAt den denD I L := by
    convert ad.add (bd.mul ed) using 1
    unfold denD
    ring
  have αd : HasDerivWithinAt α αD I L := by
    convert ((bd.const_mul (-r)).div dd dp.ne') using 1
    unfold αD α
    field_simp [dp.ne']
  have αB : |α L|≤2*C*H := by
    unfold α
    rw [abs_div,abs_mul,abs_neg,abs_of_pos rp,abs_of_pos dp,div_le_iff₀ dp]
    have a := mul_le_mul_of_nonneg_left ty rp.le
    have b := mul_le_mul_of_nonneg_right denLo (show 0≤2*C*H by positivity)
    unfold H at b
    nlinarith only [a,b,mul_nonneg C0 H0]
  have denB : |denD|≤D*h := by
    unfold denD
    refine ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans ?_
    rw [abs_mul,abs_mul]
    have a := mul_le_mul bB es (abs_nonneg _) (mul_nonneg J0 h0)
    have b := mul_le_mul ty eB (abs_nonneg _) (mul_nonneg C0 h0)
    unfold D
    nlinarith only [a,b,aB]
  refine ⟨αd,αB,?_⟩
  change |αD|≤2*(J+2*C*D)*H
  unfold αD
  rw [abs_div,abs_of_pos dp,div_le_iff₀ dp]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos rp]
  have a := mul_le_mul_of_nonneg_left bB rp.le
  have b := mul_le_mul αB (denB.trans (mul_le_of_le_one_right D0 h1))
    (abs_nonneg _) (show 0≤2*C*H by positivity)
  have c := mul_le_mul_of_nonneg_right denLo (show 0≤2*(J+2*C*D)*H by positivity)
  unfold H at a b c
  nlinarith only [a,b,c,show 0≤J*H by positivity,show 0≤C*D*H by positivity]

/-- The actual horizontal factor of the R27 finite two-input
common-target comparison, in inner abscissa per divided height. -/
def movingHorizontalAlignmentFactor {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h : ℝ) (p q : ℝ→Plane) (l : ℝ) : ℝ :=
  let ξ := movingAlignedSource (ρ:=ρ) T U f w d r h q l
  let c := shiftedFlowInput T f w r h (ξ,l)
  let F := cell T (canonicalDatum ρ) w d (r^2) h
  let Tx := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) (p l) c l (1,0)
  let Ty := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) (p l) c l (0,1)
  let E := averagedComparatorSlope f w r (p l).1 ξ l
  (-r*Ty/(Tx+Ty*E))

set_option maxHeartbeats 2000000 in
/-- The horizontal part of the genuine common-target two-source
chord, before differentiating it. It uses the full physical height
difference and the exact averaged reference slope. -/
theorem fixed_radius_horizontal_factor_identity {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h C L ξ : ℝ} {p q : Plane}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (h0 : 0≤h) (C0 : 0≤C)
    (small : C*h*(1+comparatorSpatialBudget U)≤1/16)
    (geom : ActualFlowComparatorGeometry U f w r)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (hl : L∈Icc U.Llo U.Lhi) (pr : ‖p‖<d/2) (ps : p.1∈Icc 0 U.δ) (cs : ξ∈Icc 0 U.δ)
    (cr : ‖shiftedFlowInput T f w r h (ξ,L)‖<d/2)
    (step : q=cell T (canonicalDatum ρ) w d (r^2) h (p,L))
    (xeq : shiftedFlowBase (ρ:=ρ) T f w d r h (ξ,L)=q.1) :
    let c := shiftedFlowInput T f w r h (ξ,L)
    let F := cell T (canonicalDatum ρ) w d (r^2) h
    let Tx := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p c L (1,0)
    let Ty := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p c L (0,1)
    let E := averagedComparatorSlope f w r p.1 ξ L
    p.1/r-ξ/r=(-r*Ty/(Tx+Ty*E))*dividedComparatorError T f w r h L p := by
  let c := shiftedFlowInput T f w r h (ξ,L)
  let F := cell T (canonicalDatum ρ) w d (r^2) h
  let Tx := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p c L (1,0)
  let Ty := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p c L (0,1)
  let E := averagedComparatorSlope f w r p.1 ξ L
  let e := dividedComparatorError T f w r h L p
  have reg (s : ℝ) (hs : s∈Icc 0 1) : ContDiffAt ℝ 2 F (comparatorChord p c s,L) :=
    cells.regular w L hl _ (comparator_chord_room pr cr hs).le
  have bound := comparator_averaged_column_bound (w:=w) h0 C0 cells hl pr cr
  have tx : |Tx-1|≤C*h := by simpa [Tx,Prod.norm_def] using bound (.fst ℝ ℝ ℝ) (fun a=>norm_fst_le a) (1,0)
  have ty : |Ty|≤C*h := by simpa [Ty,Prod.norm_def] using bound (.fst ℝ ℝ ℝ) (fun a=>norm_fst_le a) (0,1)
  have es := comparator_slope_chord valid rp r1 geom ps cs hl
  have den := fixed_radius_horizontal_denominator C0 h0 small tx ty es.1
  have dp : 0<Tx+Ty*E := (by norm_num : (0:ℝ)<3/4).trans_le den
  have core := physical_column_chord_identity reg (.fst ℝ ℝ ℝ)
  change (F (c,L)).1=q.1 at xeq
  change q=F (p,L) at step
  have eqn : Tx*(p.1-ξ)+Ty*(p.2-c.2)=0 := by
    change (F (p,L)).1-(F (c,L)).1=Tx*(p.1-ξ)+Ty*(p.2-c.2) at core
    rw [←step,xeq,sub_self] at core
    exact core.symm
  have er : shiftedFlowHeight T f w r h (p.1,L)-c.2=E*(p.1-ξ) := by
    unfold c shiftedFlowInput shiftedFlowHeight E
    change orientedFlowHeight f w (p.1,L)+_-(orientedFlowHeight f w (ξ,L)+_)=_
    rw [add_sub_add_right_eq_sub]
    exact es.2
  have eEq : r^2*e=p.2-shiftedFlowHeight T f w r h (p.1,L) := by
    unfold e dividedComparatorError
    field_simp [rp.ne']
  have hgt : p.2-c.2=r^2*e+E*(p.1-ξ) := by linarith only [er,eEq]
  have law : (Tx+Ty*E)*(p.1-ξ)=-Ty*r^2*e := by
    rw [hgt] at eqn
    linear_combination eqn
  change p.1/r-ξ/r=(-r*Ty/(Tx+Ty*E))*e
  field_simp [rp.ne',dp.ne']
  linear_combination law

def fixedRadiusAlignmentVelocityBudget (U : Uniform) (r Kmesh Cl Kflow G : ℝ) : ℝ :=
  1+(1+comparatorSpatialBudget U)*(Kmesh*r*U.δ+(2*Kmesh+2*Cl)*r^2*(1+U.δ/r))+
    Kflow*r^3+r^2*G

def fixedRadiusAlignmentSlopeBudget (U : Uniform) (r Kmesh Cl Kflow : ℝ) : ℝ :=
  movingComparatorSlopeBudget U (2*Kmesh+2*Cl) Kflow*r^2*(6+U.δ/r)^3

def fixedRadiusAlignmentFactorBudget (U : Uniform) (r C Cjet Kmesh Cl Kflow G : ℝ) : ℝ :=
  let J := Cjet*fixedRadiusAlignmentVelocityBudget U r Kmesh Cl Kflow G
  let E := fixedRadiusAlignmentSlopeBudget U r Kmesh Cl Kflow
  1+2*C+2*(J+2*C*(J*(1+comparatorSpatialBudget U)+C*E))

structure FixedRadiusAlignedSourceGap {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h L A G : ℝ) (p q : ℝ→Plane) : Prop where
  germ : let I := Icc U.Llo U.Lhi
    let ξ := movingAlignedSource (ρ:=ρ) T U f w d r h q
    let e := movingFiniteError T f w r h p
    let α := movingHorizontalAlignmentFactor (ρ:=ρ) T U f w d r h p q
    (fun l=>(p l).1/r-ξ l/r)=ᶠ[𝓝[I] L] fun l=>α l*e l
  factorColumn : let I := Icc U.Llo U.Lhi
    let α := movingHorizontalAlignmentFactor (ρ:=ρ) T U f w d r h p q
    HasDerivWithinAt α (derivWithin α I L) I L
  factorValue : |movingHorizontalAlignmentFactor (ρ:=ρ) T U f w d r h p q L|≤A*(h*r)
  factorRate : |derivWithin (movingHorizontalAlignmentFactor (ρ:=ρ) T U f w d r h p q) (Icc U.Llo U.Lhi) L|≤A*(h*r)
  column : let I := Icc U.Llo U.Lhi
    let ξ := movingAlignedSource (ρ:=ρ) T U f w d r h q
    let e := movingFiniteError T f w r h p
    let α := movingHorizontalAlignmentFactor (ρ:=ρ) T U f w d r h p q
    HasDerivWithinAt (fun l=>(p l).1/r-ξ l/r)
      (derivWithin α I L*e L+α L*derivWithin e I L) I L
  value : |(p L).1/r-movingAlignedSource (ρ:=ρ) T U f w d r h q L/r|≤A*G*(h*r)^3
  rate : let I := Icc U.Llo U.Lhi
    let ξ := movingAlignedSource (ρ:=ρ) T U f w d r h q
    |derivWithin (fun l=>(p l).1/r-ξ l/r) I L|≤2*A*G*(h*r)^3

set_option maxHeartbeats 3500000 in
/-- Quantitative horizontal alignment on a literal moving R28
edge, now using the actual R35 partial-chain gap and both velocity
columns. The full chord stays in the original physical half-ball. -/
theorem actual_fixed_radius_aligned_source_gap {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h C Cjet Cx Cl Kmesh Kflow G L : ℝ} {p q : ℝ→Plane}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1)
    (C0 : 0≤C) (Cj0 : 0≤Cjet) (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow) (G0 : 0≤G)
    (small : C*h*(1+comparatorSpatialBudget U)≤1/16)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (jets : ActualFiniteChordJets (ρ:=ρ) T U d r h Cjet)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L (p L) (q L) (fun l=>(q l).1))
    (pD : HasDerivAt p (deriv p L) L)
    (zD : HasDerivAt (fun l=>(p l).1) (deriv (fun l=>(p l).1) L) L)
    (pMotion : |deriv (fun l=>(p l).1) L|≤Kmesh*r*(p L).1)
    (pGerm : ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,((p l).1,l)∈comparatorRectangle U)
    (step : ∀ l,q l=cell T (canonicalDatum ρ) w d (r^2) h (p l,l))
    (eB : |movingFiniteError T f w r h p L|≤G*(h*r)^2)
    (eDB : |derivWithin (movingFiniteError T f w r h p) (Icc U.Llo U.Lhi) L|≤G*(h*r)^2) :
    FixedRadiusAlignedSourceGap (ρ:=ρ) T U f w d r h L
      (fixedRadiusAlignmentFactorBudget U r C Cjet Kmesh Cl Kflow G) G p q := by
  let I := Icc U.Llo U.Lhi
  let D := comparatorRectangle U
  let Z := U.δ/r
  let H := h*r
  let S := comparatorSpatialBudget U
  let ζ := fun l=>(p l).1
  let target := fun l=>(q l).1
  let ξ := movingAlignedSource (ρ:=ρ) T U f w d r h q
  let v := alignedPhysicalSourceVelocity (ρ:=ρ) T U f w d r h L target
  let c := fun l=>shiftedFlowInput T f w r h (ξ l,l)
  let F := cell T (canonicalDatum ρ) w d (r^2) h
  let M := fixedRadiusAlignmentVelocityBudget U r Kmesh Cl Kflow G
  let K := fixedRadiusAlignmentSlopeBudget U r Kmesh Cl Kflow
  let J := Cjet*M
  let A := fixedRadiusAlignmentFactorBudget U r C Cjet Kmesh Cl Kflow G
  let α := movingHorizontalAlignmentFactor (ρ:=ρ) T U f w d r h p q
  let e := movingFiniteError T f w r h p
  let Tx := fun l=>averagedPhysicalColumn F (.fst ℝ ℝ ℝ) (p l) (c l) l (1,0)
  let Ty := fun l=>averagedPhysicalColumn F (.fst ℝ ℝ ℝ) (p l) (c l) l (0,1)
  let E := fun l=>averagedComparatorSlope f w r (ζ l) (ξ l) l
  have hl : L∈I := edge.targetRoom.2
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have Hp : 0<H := mul_pos hp rp
  have H1 : H≤1 := (mul_le_mul h1 r1 rp.le zero_le_one).trans_eq (one_mul 1)
  have δp := valid.1
  have Z0 : 0≤Z := div_nonneg δp.le rp.le
  have S0 : 0≤S := by unfold S comparatorSpatialBudget; have := detuningWidth_nonneg U; positivity
  have K0 : 0≤K := by unfold K fixedRadiusAlignmentSlopeBudget movingComparatorSlopeBudget; have := detuningWidth_nonneg U; positivity
  have M1 : 1≤M := by
    unfold M fixedRadiusAlignmentVelocityBudget
    linarith only [show 0≤(1+comparatorSpatialBudget U)*(Kmesh*r*U.δ+(2*Kmesh+2*Cl)*r^2*(1+U.δ/r)) by positivity,
      show 0≤Kflow*r^3 by positivity,show 0≤r^2*G by positivity]
  have M0 := zero_le_one.trans M1
  have J0 : 0≤J := by unfold J; positivity
  have Aeq : A=1+2*C+2*(J+2*C*(J*(1+S)+C*K)) := rfl
  have aB : 2*C≤A := by rw [Aeq]; linarith only [show 0≤2*(J+2*C*(J*(1+S)+C*K)) by positivity]
  have adB : 2*(J+2*C*(J*(1+S)+C*K))≤A := by rw [Aeq]; linarith only [C0]
  have ξmem : (ξ L,L)∈D := ⟨Ioo_subset_Icc_self edge.source.1,hl⟩
  have ξnear : ∀ᶠ l in 𝓝[I] L,(ξ l,l)∈D := by
    filter_upwards [edge.targetGerm] with l hmem
    exact ⟨Ioo_subset_Icc_self (inverse.source (target l,l) hmem).1,hmem.2⟩
  have ζmem : (ζ L,L)∈D := ⟨edge.numericalSource,hl⟩
  have dξ : HasDerivWithinAt ξ v I L := edge.derivative.1
  let ds := comparatorFlowSlope f w r (ξ L,L)*v+comparatorFlowDetuning U f w (ξ L,L)
  let vc : Plane := (v,ds)
  have cD : HasDerivWithinAt c vc I L := dξ.prodMk
    (moving_shifted_flow_height_derivative (T:=T) (h:=h) geom ξmem ξnear dξ)
  have zd : deriv ζ L=(deriv p L).1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt L pD).deriv
  have hD := moving_shifted_flow_height_derivative (T:=T) (h:=h) geom ζmem pGerm zD.hasDerivWithinAt
  have yD := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt L pD
  have eD : HasDerivWithinAt e (derivWithin e I L) I L :=
    ((yD.hasDerivWithinAt.sub hD).div_const (r^2)).differentiableWithinAt.hasDerivWithinAt
  have ec := ((yD.hasDerivWithinAt.sub hD).div_const (r^2)).derivWithin uid
  change derivWithin e I L=((deriv p L).2-(comparatorFlowSlope f w r (ζ L,L)*deriv ζ L+
    comparatorFlowDetuning U f w (ζ L,L)))/r^2 at ec
  have py : (deriv p L).2=r^2*derivWithin e I L+
      (comparatorFlowSlope f w r (ζ L,L)*deriv ζ L+comparatorFlowDetuning U f w (ζ L,L)) := by
    have eq := (eq_div_iff (pow_ne_zero 2 rp.ne')).mp ec
    linarith only [eq]
  let P0 := Kmesh*r*U.δ
  let X0 := (2*Kmesh+2*Cl)*r^2*(1+Z)
  have P00 : 0≤P0 := by unfold P0; positivity
  have X00 : 0≤X0 := by unfold X0; positivity
  have zB : |deriv ζ L|≤P0 := pMotion.trans (mul_le_mul_of_nonneg_left edge.numericalSource.2 (by positivity))
  have xb : |v|≤X0 := (aligned_comparator_source_motion valid rp r1 hp h1 Cl0 Km0 edge).trans
    (mul_le_mul_of_nonneg_left (by have e := div_le_div_of_nonneg_right edge.source.1.2.le rp.le; linarith only [e])
      (show 0≤(2*Kmesh+2*Cl)*r^2 by positivity))
  have eDb : |derivWithin e I L|≤G := eDB.trans (mul_le_of_le_one_right G0 (pow_le_one₀ Hp.le H1))
  have pyB : |(deriv p L).2|≤r^2*G+S*P0+Kflow*r^3 := by
    rw [py,←add_assoc]
    refine ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans ?_
    simp only [abs_mul,abs_of_nonneg (sq_nonneg r)]
    have a := mul_le_mul_of_nonneg_left eDb (sq_nonneg r)
    have b := mul_le_mul (comparator_flow_slope_bound valid rp r1 geom ζmem) zB (abs_nonneg _) S0
    linarith only [a,b,param _ ζmem]
  have cyB : |ds|≤S*X0+Kflow*r^3 := by
    unfold ds
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    exact add_le_add (mul_le_mul (comparator_flow_slope_bound valid rp r1 geom ξmem) xb (abs_nonneg _) S0) (param _ ξmem)
  have Mformula : M=1+(1+S)*(P0+X0)+Kflow*r^3+r^2*G := rfl
  have pB : chordDirectionWeight (r^2) (deriv p L,1)≤M := by
    have pN : ‖deriv p L‖≤M := by
      apply norm_prod_le_iff.mpr
      refine ⟨?_,?_⟩
      · change |(deriv p L).1|≤M
        rw [←zd]
        refine zB.trans ?_
        rw [Mformula]
        nlinarith only [P00,X00,mul_nonneg S0 P00,mul_nonneg S0 X00,show 0≤Kflow*r^3 by positivity,show 0≤r^2*G by positivity]
      · refine pyB.trans ?_
        rw [Mformula]
        nlinarith only [P00,X00,mul_nonneg S0 X00]
    refine max_le pN ?_
    simp only [mul_one,abs_of_nonneg (sq_nonneg r)]
    exact (pow_le_one₀ rp.le r1).trans M1
  have cB : chordDirectionWeight (r^2) (vc,1)≤M := by
    have cN : ‖vc‖≤M := by
      apply norm_prod_le_iff.mpr
      refine ⟨xb.trans ?_,cyB.trans ?_⟩
      · rw [Mformula]
        nlinarith only [P00,X00,mul_nonneg S0 P00,mul_nonneg S0 X00,show 0≤Kflow*r^3 by positivity,show 0≤r^2*G by positivity]
      · rw [Mformula]
        nlinarith only [P00,X00,mul_nonneg S0 P00,show 0≤r^2*G by positivity]
    refine max_le cN ?_
    simp only [mul_one,abs_of_nonneg (sq_nonneg r)]
    exact (pow_le_one₀ rp.le r1).trans M1
  have pr := edge.numericalRoom
  have cr : ‖c L‖<d/2 := edge.source.2.2.2.1
  have pn : ∀ᶠ l in 𝓝[I] L,‖p l‖<d/2 :=
    (pD.continuousAt.norm.eventually_lt continuousAt_const pr).filter_mono nhdsWithin_le_nhds
  have cn : ∀ᶠ l in 𝓝[I] L,‖c l‖<d/2 := ξnear.mono fun l hl=>inverse.projected.room _ hl
  have near : ∀ᶠ l in 𝓝[I] L,‖p l‖≤d/2 ∧ ‖c l‖≤d/2 := (pn.and cn).mono fun _ h=>⟨h.1.le,h.2.le⟩
  have cols := moving_physical_chord_column (w:=w) hp.le Cj0 M0 jets hl pr.le cr.le near pD.hasDerivWithinAt cD pB cB
  obtain ⟨dx,dxB⟩ := cols (.fst ℝ ℝ ℝ) (fun a=>norm_fst_le a) (1,0)
  obtain ⟨dy,dyB⟩ := cols (.fst ℝ ℝ ℝ) (fun a=>norm_fst_le a) (0,1)
  have n1 : ‖((1,0):Plane)‖=1 := by norm_num [Prod.norm_def]
  have n2 : ‖((0,1):Plane)‖=1 := by norm_num [Prod.norm_def]
  rw [n1,mul_one] at dxB
  rw [n2,mul_one] at dyB
  have bound := comparator_averaged_column_bound (w:=w) hp.le C0 cells hl pr cr
  have tx : |Tx L-1|≤C*h := by simpa [Tx,Prod.norm_def] using bound (.fst ℝ ℝ ℝ) (fun a=>norm_fst_le a) (1,0)
  have ty : |Ty L|≤C*h := by simpa [Ty,Prod.norm_def] using bound (.fst ℝ ℝ ℝ) (fun a=>norm_fst_le a) (0,1)
  have es : |E L|≤S := (comparator_slope_chord valid rp r1 geom edge.numericalSource ξmem.1 hl).1
  obtain ⟨de,deB⟩ := moving_aligned_comparator_slope_average valid rp r1 hp h1 Cl0 Km0 Kf0
    geom param inverse edge rfl zD pMotion pGerm
  have deB' := deB.trans (show movingComparatorSlopeBudget U (2*Kmesh+2*Cl) Kflow*r^2*(6+(p L).1/r)^3≤K by
    unfold K fixedRadiusAlignmentSlopeBudget
    have zz := div_le_div_of_nonneg_right edge.numericalSource.2 rp.le
    have z0 := div_nonneg edge.numericalSource.1 rp.le
    have a := pow_le_pow_left₀ (show 0≤6+(p L).1/r by positivity) (show 6+(p L).1/r≤6+U.δ/r by linarith only [zz]) 3
    exact mul_le_mul_of_nonneg_left a (by unfold movingComparatorSlopeBudget; have := detuningWidth_nonneg U; positivity))
  have ar := fixed_radius_horizontal_factor_differential rp hp.le h1 C0 S0 J0 K0 small tx ty es dx dy de
    (dxB.trans_eq (by unfold J; ring)) (dyB.trans_eq (by unfold J; ring)) deB'
  have αd : HasDerivWithinAt α (derivWithin α I L) I L := ar.1.differentiableWithinAt.hasDerivWithinAt
  have αv : |α L|≤A*H := ar.2.1.trans (mul_le_mul_of_nonneg_right aB Hp.le)
  have αD : |derivWithin α I L|≤A*H := by
    change |derivWithin (fun l=>-r*Ty l/(Tx l+Ty l*E l)) I L|≤A*H
    rw [ar.1.derivWithin uid]
    exact ar.2.2.trans (mul_le_mul_of_nonneg_right adB Hp.le)
  have law : (fun l=>ζ l/r-ξ l/r)=ᶠ[𝓝[I] L] fun l=>α l*e l := by
    filter_upwards [pn,cn,pGerm,ξnear,edge.targetGerm,self_mem_nhdsWithin] with l pR cR pS cS tar hl
    exact fixed_radius_horizontal_factor_identity valid rp r1 hp.le C0 small geom cells hl pR pS.1 cS.1 cR
      (step l) (inverse.source (target l,l) tar).2.1
  have atL := law.eq_of_nhdsWithin hl
  have der := (αd.mul eD).congr_of_eventuallyEq law atL
  refine ⟨law,αd,αv,αD,der,?_,?_⟩
  · change |ζ L/r-ξ L/r|≤A*G*H^3
    rw [atL,abs_mul]
    exact (mul_le_mul αv eB (abs_nonneg _) (show 0≤A*H from (abs_nonneg _).trans αv)).trans_eq (by ring)
  · change |derivWithin (fun l=>ζ l/r-ξ l/r) I L|≤2*A*G*H^3
    rw [der.derivWithin uid]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    have a := mul_le_mul αD eB (abs_nonneg _) ((abs_nonneg _).trans αD)
    have b := mul_le_mul αv eDB (abs_nonneg _) ((abs_nonneg _).trans αv)
    nlinarith only [a,b]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
