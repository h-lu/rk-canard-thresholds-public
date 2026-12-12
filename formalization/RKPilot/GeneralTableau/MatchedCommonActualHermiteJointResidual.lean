module
public import RKPilot.GeneralTableau.MatchedCommonActualHermiteStageReadback

/-! R32. Close the actual aligned mixed residual, using the
literal physical column readback and the separately certified
input, stage, and continuous mixed Taylor interfaces. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit
open A06 FoldResidual NumericRoot.Sharp
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The two R31 joint balances in the actual moving excess
coordinates, with no substitution of an ideal flow profile. -/
structure HermiteMovingBalances (m : HermiteInputMotion) (j : InnerComparatorColumns) (L : ℝ) : Prop where
  first : (1/2-m.g L)*(j.b (m.x L)*m.vx+j.Q₁ (m.x L))-j.p (m.x L)*m.vg=m.vx-m.vl
  second : -m.vg/2-(j.c (m.x L)*m.vx+j.Q₂ (m.x L))*(1/2-m.g L)^2/2+
      j.b (m.x L)*(1/2-m.g L)*m.vg=
    ((j.b (m.x L)*m.vx+j.Q₁ (m.x L))*hermiteInputRate m L+
      j.p (m.x L)*hermiteInputRateDerivative m L)/2

theorem actual_hermite_moving_balances {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h L : ℝ} {target : ℝ→ℝ}
    (valid : U.valid) (rp : 0<r) (hl : L∈Icc U.Llo U.Lhi)
    (geom : ActualFlowComparatorGeometry U f w r)
    (room : HermiteInputRoom U r h L (actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target)) :
    let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
    HermiteMovingBalances m (innerComparatorColumns U f w r L) L := by
  let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
  let j := innerComparatorColumns U f w r L
  let x := m.x L
  have D := actual_inner_comparator_derivatives valid rp hl geom
  have bal := actual_inner_comparator_moving_balances (U:=U) (f:=f) (w:=w) (r:=r) (L:=L)
    (x:=x) D room.source m.vx
  have aEq : j.a x=1/2-m.g L := by
    change x^2-orientedFlowHeight f w (r*x,L)/r^2=
      1/2-(orientedFlowHeight f w (r*x,L)/r^2-x^2+1/2)
    ring
  have first : j.a x*(j.b x*m.vx+j.Q₁ x)-j.p x*m.vg=m.vx-m.vl := bal.1
  have second : -m.vg/2-(j.c x*m.vx+j.Q₂ x)*(j.a x)^2/2+j.b x*j.a x*m.vg=
      ((j.b x*m.vx+j.Q₁ x)*hermiteInputRate m L+j.p x*hermiteInputRateDerivative m L)/2 := bal.2
  rw [aEq] at first second
  exact ⟨first,second⟩

/-- All continuous coefficients in the scalar weight W, including
the two genuine mixed Taylor remainders to the moving target. -/
structure HermiteFlowCellBounds (r L Bf W : ℝ) (m : HermiteInputMotion)
    (j : InnerComparatorColumns) : Prop where
  slope : |j.p (m.x L)|≤W
  curvature : |j.b (m.x L)|≤32*W^2
  third : |j.c (m.x L)|≤1600*W^3
  mixedOne : |j.Q₁ (m.x L)|≤32*W^2*r
  mixedTwo : |j.Q₂ (m.x L)|≤1600*W^3*r
  spatialTaylor : let x := m.x L
    let y := m.y L
    let Δ := y-x
    |j.p y-j.p x-j.b x*Δ-j.c x*Δ^2/2|≤160000*(Bf*(1+x))^4*|Δ|^3
  detuningTaylor : let x := m.x L
    let y := m.y L
    let Δ := y-x
    |j.Q y-j.Q x-j.Q₁ x*Δ-j.Q₂ x*Δ^2/2|≤160000*Bf*r*(Bf*(1+x))^3*|Δ|^3

theorem actual_hermite_flow_cell_bounds {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h B Cl Kmesh Kflow L : ℝ}
    {target : ℝ→ℝ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (Kf0 : 0≤Kflow)
    (hl : L∈Icc U.Llo U.Lhi)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3)
    (room : HermiteInputRoom U r h L (actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target))
    (bounds : let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
      HermiteInputMotionBounds r L B (mixedFlowColumnBudget U Kflow)
        (hermiteMotionWeight U B Kflow Cl Kmesh m L) (hermiteRadiusWeight m L) m) :
    let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
    HermiteFlowCellBounds r L (mixedFlowColumnBudget U Kflow)
      (hermiteMotionWeight U B Kflow Cl Kmesh m L) m (innerComparatorColumns U f w r L) := by
  let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
  let j := innerComparatorColumns U f w r L
  let x := m.x L
  let y := m.y L
  let Bf := mixedFlowColumnBudget U Kflow
  let W := hermiteMotionWeight U B Kflow Cl Kmesh m L
  have cols := actual_inner_comparator_column_bounds (U:=U) (f:=f) (w:=w)
    (r:=r) (L:=L) (Kflow:=Kflow) (z:=x) valid rp r1 Kf0 hl room.source geom param
  have Taylor := actual_inner_comparator_mixed_taylor (U:=U) (f:=f) (w:=w)
    (r:=r) (L:=L) (Kflow:=Kflow) (x:=x) (y:=y) valid rp r1 Kf0 hl room.source room.target geom param
  have Bf0 : 0≤Bf := zero_le_one.trans bounds.budget_one
  have x0 : 0≤x := room.source.1
  have W0 : 0≤W := zero_le_one.trans bounds.weight_one
  have F0 : 0≤Bf*(1+x) := by positivity
  have ff : Bf*(1+x)≤W := bounds.flow_le
  have pW : |j.p x|≤W := cols.2.1.trans ff
  have bB : |j.b x|≤32*(Bf*(1+x))^2 := cols.2.2.1
  have bW : |j.b x|≤32*W^2 :=
    bB.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ F0 ff 2) (by norm_num))
  have cB : |j.c x|≤1600*(Bf*(1+x))^3 := cols.2.2.2.1
  have cW : |j.c x|≤1600*W^3 :=
    cB.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ F0 ff 3) (by norm_num))
  have q1B : |j.Q₁ x|≤32*Bf*r*(Bf*(1+x)) := cols.2.2.2.2.2.2.1
  have q2B : |j.Q₂ x|≤1600*Bf*r*(Bf*(1+x))^2 := cols.2.2.2.2.2.2.2.1
  have BfW : Bf≤W := bounds.budget_le
  have q1W : |j.Q₁ x|≤32*W^2*r := q1B.trans (by
    calc
      _≤32*W*r*W := by gcongr
      _=_ := by ring)
  have q2W : |j.Q₂ x|≤1600*W^3*r := q2B.trans (by
    calc
      _≤1600*W*r*W^2 := by gcongr
      _=_ := by ring)
  exact ⟨pW,bW,cW,q1W,q2W,Taylor.1,Taylor.2⟩

/-- A small scalar-interface lemma: apply the accepted joint
cancellation to named stage rates and flow coefficients. No
physical-map definitions are unfolded in this arithmetic step. -/
theorem hermite_joint_column_bound {n : ℕ} {T : Table n} {I : Set ℝ}
    {r L H t B Bf R W Yd Pd dc : ℝ} {m : HermiteInputMotion} {j : InnerComparatorColumns}
    (rp : 0<r) (Hp : 0<H) (H1 : H≤1) (time : |t|=H) (B0 : 0≤B)
    (room : 0≤m.x L) (ΔB : |m.y L-m.x L|≤5*H)
    (bounds : HermiteInputMotionBounds r L B Bf W R m)
    (domain : HermiteStageDomain T t B R L m)
    (rates : HermiteStageRates T I L t B R (4*W^2*r) m Yd Pd)
    (flow : HermiteFlowCellBounds r L Bf W m j)
    (balances : HermiteMovingBalances m j L)
    (mesh : m.y L-m.x L=t*(1/2-m.g L+hermiteStageMean T t m L))
    (motion : m.vy-m.vx=t*(-m.vg+Yd))
    (column : dc=j.p (m.x L)*m.vx+j.Q (m.x L)+t*(m.vx-m.vl)+t^2*(-m.vg/2+Pd)-
      (j.p (m.y L)*m.vy+j.Q (m.y L))) :
    |dc|≤40*(21000000:ℝ)^3*W^24*H^3*r := by
  let x := m.x L
  let y := m.y L
  let a := 1/2-m.g L
  let Y := hermiteStageMean T t m L
  let d := hermiteInputRate m L
  let dd := hermiteInputRateDerivative m L
  let Δ := y-x
  have Bf0 := zero_le_one.trans bounds.budget_one
  have R0 := zero_le_one.trans bounds.radius_one
  have F0 : 0≤Bf*(1+x) := by change 0≤Bf*(1+m.x L); positivity
  have aB : |a|≤1 := by
    unfold a
    exact (abs_sub ..).trans (by norm_num; linarith only [domain.excess])
  have t2 : t^2=H^2 := by rw [←sq_abs t,time]
  have yB := rates.meanBound
  have ylin := rates.meanLinear
  have ydB := rates.meanDerivativeBound
  have pdB := rates.rowMeanDerivativeBound
  have ydlin := rates.meanDerivativeLinear
  rw [time] at yB ydB pdB
  rw [t2] at ylin ydlin
  rw [column]
  exact aligned_mixed_cubic_weighted_bound (t:=t) (H:=H) (r:=r) (W:=W) (B:=B) (Bf:=Bf)
    (R:=R) (F:=Bf*(1+x)) (a:=a) (p:=j.p x) (b:=j.b x) (c:=j.c x)
    (Q:=j.Q x) (Q1:=j.Q₁ x) (Q2:=j.Q₂ x) (vx:=m.vx) (vy:=m.vy)
    (vv:=m.vg) (vl:=m.vl) (d:=d) (dd:=dd) (Y:=Y) (Yd:=Yd) (Pd:=Pd)
    (Δ:=Δ) (py:=j.p y) (Qy:=j.Q y)
    Hp H1 time rp bounds.weight_one B0 Bf0 R0 F0 bounds.table_le bounds.budget_le
    bounds.radius_le bounds.flow_le balances.first balances.second mesh motion ΔB aB
    flow.slope flow.curvature flow.third flow.mixedOne flow.mixedTwo
    bounds.source_velocity bounds.target_velocity bounds.excess_velocity
    yB ylin ydB pdB ydlin flow.spatialTaylor flow.detuningTaylor

set_option maxHeartbeats 2000000 in
/-- The actual raw aligned divided residual has the cubic total
detuning derivative bound on the same retained physical edge.
The exact R27 column is certified as its derivative. -/
theorem actual_hermite_joint_column_bound {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h B C Cx Cl Kmesh Kflow L : ℝ}
    {p q : Plane} {target : ℝ→ℝ}
    (valid : U.valid) (region : U.stageRegion=ball 0 d) (B1 : 1≤B)
    (ord : orderTwo T) (rows : RowBound T.1 B) (inv : RowBound (inverseTable T).1 B)
    (weights : ∑ i,|T.2.1 i|≤B)
    (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow)
    (faces : HermiteMixedFaces T U d r h B)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target) :
    let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
    let dc := actualHermiteResidualColumn (ρ:=ρ) T U f w d r h L target
    HasDerivWithinAt (actualHermiteAlignedResidual (ρ:=ρ) T U f w d r h target) dc
      (Icc U.Llo U.Lhi) L ∧
    |dc|≤40*(21000000:ℝ)^3*(hermiteMotionWeight U B Kflow Cl Kmesh m L)^24*(h*r)^3*r := by
  let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
  let H := h*r
  let t := -H
  let R := hermiteRadiusWeight m L
  let W := hermiteMotionWeight U B Kflow Cl Kmesh m L
  let Bf := mixedFlowColumnBudget U Kflow
  let j := innerComparatorColumns U f w r L
  let I := Icc U.Llo U.Lhi
  let TT := oriented T w
  let dc := actualHermiteResidualColumn (ρ:=ρ) T U f w d r h L target
  have rp := faces.radius.1
  have Hp : 0<H := mul_pos faces.step.1 rp
  have H1 : H≤1 := (mul_le_mul faces.step.2 faces.radius.2 rp.le zero_le_one).trans_eq (one_mul 1)
  have time : |t|=H := by unfold t; rw [abs_neg,abs_of_pos Hp]
  have hl := edge.targetRoom.2
  have rows' : RowBound TT.1 B := by cases w <;> assumption
  have room := actual_hermite_input_room faces inverse edge
  have bounds := actual_hermite_input_motion_bounds valid B1 Cl0 Km0 Kf0 faces geom param edge room
  have domain := actual_hermite_stage_domain valid ord faces hl geom room
  have flow := actual_hermite_flow_cell_bounds valid rp faces.radius.2 Kf0 hl geom param room bounds
  have balances := actual_hermite_moving_balances valid rp hl geom room
  obtain ⟨Yd,Pd,rates⟩ := actual_hermite_stage_rates valid B1 ord rows inv weights Cl0 Km0 Kf0
    faces geom param inverse edge
  have base := actual_hermite_stage_base_readback valid region B1 ord rows' faces geom cells inverse edge rates
  have column := actual_hermite_stage_column_readback valid region B1 ord rows' faces geom cells inverse edge rates
  have bd := hermite_joint_column_bound (T:=TT) (I:=I) (L:=L) (m:=m) (j:=j)
    (H:=H) (t:=t) (B:=B) (Bf:=Bf) (R:=R) (W:=W) (dc:=dc) (Yd:=Yd) (Pd:=Pd)
    rp Hp H1 time (zero_le_one.trans B1) room.source.1 room.mesh bounds domain rates
    flow balances base.1 base.2 column
  exact ⟨actual_hermite_residual_column_derivative geom cells inverse edge,bd⟩

def jointHermiteResidualBudget (U : Uniform) (B Kflow Cl Kmesh : ℝ) : ℝ :=
  let K := hermiteMotionConstant U B Kflow Cl Kmesh
  40*(21000000:ℝ)^3*K^24+16*B^5*K

/-- The genuine total derivative of the R29 aligned Hermite
remainder, including the actual derivative of the quartic
term, at the literal moving comparator inverse source. -/
theorem actual_aligned_hermite_joint_residual_derivative {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h B C Cx Cl Kmesh Kflow L : ℝ}
    {p q : Plane} {target : ℝ→ℝ}
    (valid : U.valid) (region : U.stageRegion=ball 0 d) (B1 : 1≤B)
    (ord : orderTwo T) (rows : RowBound T.1 B) (inv : RowBound (inverseTable T).1 B)
    (weights : ∑ i,|T.2.1 i|≤B)
    (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow)
    (faces : HermiteMixedFaces T U d r h B)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target) :
    let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
    let H := h*r
    let dc := actualHermiteResidualColumn (ρ:=ρ) T U f w d r h L target
    let D := dc+outward w*H^4*FoldResidual.gamma T*(2*m.x L*m.vx)
    HasDerivWithinAt (fun l=>actualHermiteAlignedResidual (ρ:=ρ) T U f w d r h target l+
        outward w*H^4*FoldResidual.gamma T*FoldResidual.hermite (m.x l))
      D (Icc U.Llo U.Lhi) L ∧
    |D|≤jointHermiteResidualBudget U B Kflow Cl Kmesh*H^3*r*(hermiteRadiusWeight m L)^24 := by
  let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
  let H := h*r
  let R := hermiteRadiusWeight m L
  let W := hermiteMotionWeight U B Kflow Cl Kmesh m L
  let K := hermiteMotionConstant U B Kflow Cl Kmesh
  let dc := actualHermiteResidualColumn (ρ:=ρ) T U f w d r h L target
  let G := outward w*H^4*FoldResidual.gamma T
  let D := dc+G*(2*m.x L*m.vx)
  let I := Icc U.Llo U.Lhi
  have rp := faces.radius.1
  have Hp : 0<H := mul_pos faces.step.1 rp
  have H1 : H≤1 := (mul_le_mul faces.step.2 faces.radius.2 rp.le zero_le_one).trans_eq (one_mul 1)
  have room := actual_hermite_input_room faces inverse edge
  have bounds := actual_hermite_input_motion_bounds valid B1 Cl0 Km0 Kf0 faces geom param edge room
  have raw := actual_hermite_joint_column_bound valid region B1 ord rows inv weights Cl0 Km0 Kf0
    faces geom param cells inverse edge
  have R1 : 1≤R := bounds.radius_one
  have x0 : 0≤m.x L := room.source.1
  have K0 : 0≤K := by unfold K hermiteMotionConstant mixedFlowColumnBudget; have := detuningWidth_nonneg U; positivity
  have dx : HasDerivWithinAt m.x m.vx I L := edge.derivative.1.div_const r
  have hd : HasDerivWithinAt (fun l=>FoldResidual.hermite (m.x l)) (2*m.x L*m.vx) I L := by
    unfold FoldResidual.hermite
    convert (dx.pow 2).sub_const (1/4) using 1
    simp
  have derivR := raw.1.add (hd.const_mul G)
  have gammaB : |FoldResidual.gamma T|≤8*B^5 := by
    unfold FoldResidual.gamma
    rw [abs_mul,abs_of_neg (by norm_num : (-4:ℝ)<0)]
    have e := uniform_hermite_coefficient ord B1 rows weights
    linarith only [e]
  have vel : |m.vx|≤K*r*R := bounds.source_velocity.trans_eq (by change K*R*r=K*r*R; ring)
  have gammaTerm : |G*(2*m.x L*m.vx)|≤16*B^5*K*H^3*r*R^24 :=
    moving_hermite_leading_term_bound Hp H1 rp R1 (zero_le_one.trans B1) K0 x0
      (by change 2*m.x L≤1+2*m.x L; linarith) (outward_abs w) gammaB vel
  have total := (abs_add_le dc (G*(2*m.x L*m.vx))).trans (add_le_add raw.2 gammaTerm)
  change HasDerivWithinAt (fun l=>actualHermiteAlignedResidual (ρ:=ρ) T U f w d r h target l+
    G*FoldResidual.hermite (m.x l)) D I L ∧ |D|≤jointHermiteResidualBudget U B Kflow Cl Kmesh*H^3*r*R^24
  exact ⟨derivR,total.trans_eq (mixed_residual_weight_repack K R H r B K)⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
