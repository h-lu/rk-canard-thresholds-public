module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusActualFactor

/-! R34. The literal moving stage/chord input and its zero-step
target input have O_r(H) distance in value and true total detuning
velocity. The inverse-source velocity gap uses R32's differentiated
physical base identity. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit
open A06 FoldResidual NumericRoot.Sharp
open scoped ContDiff Topology BigOperators
noncomputable section

def fixedRadiusMotionWeight (U : Uniform) (B Kflow Cl Kmesh r : ℝ) : ℝ :=
  hermiteMotionConstant U B Kflow Cl Kmesh*(1+2*U.δ/r)

def fixedRadiusMotionBudget (U : Uniform) (B Kflow Cl Kmesh r : ℝ) : ℝ :=
  let W := fixedRadiusMotionWeight U B Kflow Cl Kmesh r
  1+W+4*W^2*(1+36*B^3*(1+2*U.δ/r))

structure FixedRadiusVelocityBounds (m : HermiteInputMotion) (A H : ℝ) : Prop where
  one : 1≤A
  source : |m.vx|≤A
  target : |m.vy|≤A
  gap : |m.vy-m.vx|≤A*H

set_option maxHeartbeats 1500000 in
theorem actual_fixed_radius_velocity_bounds {ρ : Radii} {n : ℕ} {T : Table n}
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
    FixedRadiusVelocityBounds (actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target)
      (fixedRadiusMotionBudget U B Kflow Cl Kmesh r) (h*r) := by
  let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
  let H := h*r
  let W := hermiteMotionWeight U B Kflow Cl Kmesh m L
  let R := hermiteRadiusWeight m L
  let M := hermiteMotionConstant U B Kflow Cl Kmesh
  let W' := fixedRadiusMotionWeight U B Kflow Cl Kmesh r
  let R' := 1+2*U.δ/r
  let A := fixedRadiusMotionBudget U B Kflow Cl Kmesh r
  have rp := faces.radius.1
  have Hp := mul_pos faces.step.1 rp
  have H1 : H≤1 := (mul_le_mul faces.step.2 faces.radius.2 rp.le zero_le_one).trans_eq (one_mul 1)
  have B0 := zero_le_one.trans B1
  have room := actual_hermite_input_room faces inverse edge
  have bd := actual_hermite_input_motion_bounds valid B1 Cl0 Km0 Kf0 faces geom param edge room
  have Rb : R≤R' := by change 1+2*m.x L≤_; unfold R'; rw [mul_div_assoc]; linarith only [room.source.2]
  have R0 : 0≤R := zero_le_one.trans bd.radius_one
  have r1 := faces.radius.2
  have M0 : 0≤M := by
    unfold M hermiteMotionConstant
    have b := bd.budget_one
    linarith only [B1,b,Km0,Cl0]
  have Wb : W≤W' := mul_le_mul_of_nonneg_left Rb M0
  have W0 := zero_le_one.trans bd.weight_one
  have W'0 := W0.trans Wb
  have R'0 := zero_le_one.trans (bd.radius_one.trans Rb)
  have Aeq : A=1+W'+4*W'^2*(1+36*B^3*R') := rfl
  have A1 : 1≤A := by rw [Aeq]; linarith only [W'0,show 0≤4*W'^2*(1+36*B^3*R') by positivity]
  have WA : W'≤A := by rw [Aeq]; linarith only [show 0≤4*W'^2*(1+36*B^3*R') by positivity]
  have vx : |m.vx|≤A := (bd.source_velocity.trans (mul_le_of_le_one_right W0 faces.radius.2)).trans (Wb.trans WA)
  have vy : |m.vy|≤A := (bd.target_velocity.trans (mul_le_of_le_one_right W0 faces.radius.2)).trans (Wb.trans WA)
  have vg : |m.vg|≤4*W'^2 := by
    calc
      _≤4*W^2*r := bd.excess_velocity
      _≤4*W^2 := mul_le_of_le_one_right (by positivity) faces.radius.2
      _≤_ := by gcongr
  obtain ⟨Yd,Pd,rates⟩ := actual_hermite_stage_rates valid B1 ord rows inv weights Cl0 Km0 Kf0 faces geom param inverse edge
  have rd : RowBound (oriented T w).1 B := by cases w <;> assumption
  have eq := (actual_hermite_stage_base_readback valid region B1 ord rd faces geom cells inverse edge rates).2
  have Yb : |Yd|≤36*B^3*R'*(4*W'^2) := by
    have e := rates.meanDerivativeBound
    change |Yd|≤36*B^3*|-H| *R*(4*W^2*r) at e
    rw [abs_neg,abs_of_pos Hp] at e
    calc
      _≤36*B^3*H*R*(4*W^2*r) := e
      _≤36*B^3*1*R'*(4*W'^2*1) := by gcongr
      _=_ := by ring
  have adv : |-m.vg+Yd|≤A := by
    refine ((abs_add_le ..).trans ?_)
    rw [abs_neg,Aeq]
    nlinarith only [vg,Yb,W'0]
  have gap : |m.vy-m.vx|≤A*H := by
    rw [eq,abs_mul,abs_neg,abs_of_pos Hp,mul_comm A H]
    exact mul_le_mul_of_nonneg_left adv Hp.le
  exact ⟨A1,vx,vy,gap⟩

/-- The excess is the actual unshifted reference height minus the
parabola, including its true total detuning velocity. -/
theorem fixed_radius_excess_pair_bounds {j : InnerComparatorColumns} {x y vx vy K A H : ℝ}
    (bx : FixedRadiusFlowBounds j x K) (by' : FixedRadiusFlowBounds j y K)
    (seg : FixedRadiusFlowSegment j x y K) (A1 : 1≤A) (H0 : 0≤H)
    (mesh : |y-x|≤5*H) (Vx : |vx|≤A) (Vy : |vy|≤A) (dv : |vy-vx|≤A*H) :
    |(j.Y x-x^2)-(j.Y y-y^2)|≤15*K*H ∧
    |(j.p x-2*x)*vx+j.Q x|≤4*K*(A+1) ∧
    |(j.p y-2*y)*vy+j.Q y|≤4*K*(A+1) ∧
    |((j.p x-2*x)*vx+j.Q x)-((j.p y-2*y)*vy+j.Q y)|≤30*K*(A+1)*H := by
  have K0 := zero_le_one.trans bx.one
  have A0 := zero_le_one.trans A1
  have xy : |x-y|≤5*H := by rw [abs_sub_comm]; exact mesh
  have sx : |j.p x-2*x|≤3*K := by
    refine (abs_sub ..).trans ?_
    rw [abs_of_nonneg (show 0≤2*x by linarith only [bx.radius.1])]
    linarith only [bx.slope,bx.radius.2]
  have sy : |j.p y-2*y|≤3*K := by
    refine (abs_sub ..).trans ?_
    rw [abs_of_nonneg (show 0≤2*y by linarith only [by'.radius.1])]
    linarith only [by'.slope,by'.radius.2]
  have sp : |(j.p x-2*x)-(j.p y-2*y)|≤3*K*|y-x| := by
    rw [show j.p x-2*x-(j.p y-2*y)=j.p x-j.p y-2*(x-y) by ring]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_sub_comm (j.p x) (j.p y),abs_sub_comm x y]
    nlinarith only [seg.slopeGap,mul_le_mul_of_nonneg_right bx.one (abs_nonneg (y-x))]
  have xx : |x^2-y^2|≤2*K*|y-x| := by
    rw [show x^2-y^2=(x+y)*(x-y) by ring,abs_mul,
      abs_of_nonneg (add_nonneg bx.radius.1 by'.radius.1),abs_sub_comm x y]
    exact mul_le_mul_of_nonneg_right (by linarith only [bx.radius.2,by'.radius.2]) (abs_nonneg _)
  have g : |(j.Y x-x^2)-(j.Y y-y^2)|≤15*K*H := by
    rw [show j.Y x-x^2-(j.Y y-y^2)=j.Y x-j.Y y-(x^2-y^2) by ring]
    refine (abs_sub ..).trans ?_
    rw [abs_sub_comm (j.Y x) (j.Y y)]
    linarith only [seg.heightGap,xx,mul_le_mul_of_nonneg_left mesh K0]
  have vel {p u Q : ℝ} (pB : |p|≤3*K) (uB : |u|≤A) (QB : |Q|≤K) :
      |p*u+Q|≤4*K*(A+1) := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    have e := mul_le_mul pB uB (abs_nonneg u) (show 0≤3*K by positivity)
    nlinarith only [e,QB,mul_nonneg K0 A0,K0]
  refine ⟨g,vel sx Vx bx.detuning,vel sy Vy by'.detuning,?_⟩
  rw [show (j.p x-2*x)*vx+j.Q x-((j.p y-2*y)*vy+j.Q y)=
    (j.p x-2*x)*(vx-vy)+((j.p x-2*x)-(j.p y-2*y))*vy+(j.Q x-j.Q y) by ring]
  refine ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans ?_
  simp only [abs_mul]
  rw [abs_sub_comm vx vy,abs_sub_comm (j.Q x) (j.Q y)]
  calc
    _≤3*K*(A*H)+(3*K*|y-x|)*A+K*|y-x| := by gcongr; exact seg.detuningGap
    _≤3*K*(A*H)+(3*K*(5*H))*A+K*(5*H) := by gcongr
    _≤_ := by nlinarith only [mul_nonneg (mul_nonneg K0 A0) H0,mul_nonneg K0 H0]

/-- Uniform pair of true moving arguments for the regular divided
stage rate. The constants are independent of h, L, the count and
the particular numerical edge. -/
structure FixedRadiusInputComparison (U : Uniform) (r h0 K A H L : ℝ)
    (P Q : ℝ→FixedRadiusStageInput×ℝ) : Prop where
  budget : 1≤K ∧ 1≤A
  sourceRoom : P L∈fixedRadiusRateBox U r h0 (11*K)
  targetRoom : Q L∈fixedRadiusRateBox U r h0 (11*K)
  valueGap : ‖P L-Q L‖≤100*K*(A+1)*H
  velocities : ∃ v u : FixedRadiusStageInput×ℝ,
    HasDerivWithinAt P v (Icc U.Llo U.Lhi) L ∧
    HasDerivWithinAt Q u (Icc U.Llo U.Lhi) L ∧
    ‖v‖≤100*K*(A+1) ∧ ‖u‖≤100*K*(A+1) ∧ ‖v-u‖≤100*K*(A+1)*H

set_option maxHeartbeats 2500000 in
theorem actual_fixed_radius_input_comparison {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h h0 B C Cx Cl Kmesh Kflow L : ℝ}
    {p q : Plane} {target : ℝ→ℝ}
    (valid : U.valid) (region : U.stageRegion=ball 0 d) (B1 : 1≤B)
    (ord : orderTwo T) (rows : RowBound T.1 B) (inv : RowBound (inverseTable T).1 B)
    (weights : ∑ i,|T.2.1 i|≤B)
    (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow)
    (faces : HermiteMixedFaces T U d r h B) (hmax : h≤h0)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target) :
    FixedRadiusInputComparison U r h0 (fixedRadiusFlowBudget U Kflow r)
      (fixedRadiusMotionBudget U B Kflow Cl Kmesh r) (h*r) L
      (fixedRadiusAlignedInput (ρ:=ρ) T U f w d r h target)
      (fun l=>fixedRadiusLimitInput U f w r (target l/r) l) := by
  let I := Icc U.Llo U.Lhi
  let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
  let x := m.x L
  let y := m.y L
  let j := innerComparatorColumns U f w r L
  let K := fixedRadiusFlowBudget U Kflow r
  let A := fixedRadiusMotionBudget U B Kflow Cl Kmesh r
  let H := h*r
  let M := 100*K*(A+1)
  let P := fixedRadiusAlignedInput (ρ:=ρ) T U f w d r h target
  let Q := fun l=>fixedRadiusLimitInput U f w r (m.y l) l
  have rp := faces.radius.1
  have Hp := mul_pos faces.step.1 rp
  have H1 : H≤1 := (mul_le_mul faces.step.2 faces.radius.2 rp.le zero_le_one).trans_eq (one_mul 1)
  have hl := edge.targetRoom.2
  have mem : (target L,L)∈comparatorTargetRectangle U := by rw [edge.targetAt]; exact edge.targetRoom
  have room : FixedRadiusActualRoom U f w r h L x y := actual_fixed_radius_comparator_room valid faces geom inverse mem
  have hy : y∈Icc 0 (U.δ/r) := ⟨room.target.1,room.target.2.trans room.source.2⟩
  have vel := actual_fixed_radius_velocity_bounds valid region B1 ord rows inv weights Cl0 Km0 Kf0 faces geom param cells inverse edge
  have bx := actual_fixed_radius_flow_bounds valid rp faces.radius.2 Kf0 hl room.source geom param
  have by' := actual_fixed_radius_flow_bounds valid rp faces.radius.2 Kf0 hl hy geom param
  have seg := actual_fixed_radius_flow_segment valid rp faces.radius.2 Kf0 hl room.source room.target geom param
  have K1 : 1≤K := bx.one
  have K0 := zero_le_one.trans K1
  have A1 : 1≤A := vel.one
  have A0 := zero_le_one.trans A1
  have der := actual_hermite_input_derivatives valid rp geom inverse edge
  have nx : ∀ᶠ l in 𝓝[I] L,m.x l∈Icc 0 (U.δ/r) := by
    filter_upwards [edge.targetGerm] with l hmem
    exact (actual_fixed_radius_comparator_room valid faces geom inverse hmem).source
  have ny : ∀ᶠ l in 𝓝[I] L,m.y l∈Icc 0 (U.δ/r) := by
    filter_upwards [edge.targetGerm] with l hmem
    have rr := actual_fixed_radius_comparator_room valid faces geom inverse hmem
    exact ⟨rr.target.1,rr.target.2.trans rr.source.2⟩
  have cx := actual_fixed_radius_moving_flow_columns valid rp geom hl room.source nx der.source
  have cy := actual_fixed_radius_moving_flow_columns valid rp geom hl hy ny der.target
  let cd := (j.d x*m.vx+j.Q₃ x)/6+fixedRadiusTaylorErrorVelocity j x y m.vx m.vy/(y-x)^3-
      3*fixedRadiusTaylorError j x y*(m.vy-m.vx)/(y-x)^4
  let c0d := (j.d y*m.vy+j.Q₃ y)/6
  let g0d := (j.p y-2*y)*m.vy+j.Q y
  let u : FixedRadiusStageInput×ℝ := ((m.vl,0,m.vy,g0d),c0d)
  let v : FixedRadiusStageInput×ℝ := ((m.vl,0,m.vx,m.vg),cd)
  have cdD := fixed_radius_moving_third_chord_derivative der.source der.target cx cy room.strict
  have chord := fixed_radius_third_chord_comparison bx seg A1 Hp.le room.strict room.mesh vel.target vel.gap
  have eg := fixed_radius_excess_pair_bounds bx by' seg A1 Hp.le room.mesh vel.source vel.target vel.gap
  have g0D : HasDerivWithinAt (fun l=>actualFlowExcess f w r l (m.y l)) g0d I L := by
    convert (cy.height.sub (der.target.pow 2)).add_const (1/2) using 1
    · rfl
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    change g0d=j.p y*m.vy+j.Q y-2*y*m.vy
    unfold g0d
    ring
  have Pd : HasDerivWithinAt P v I L :=
    (der.affine.prodMk ((hasDerivWithinAt_const L I (-H)).prodMk (der.source.prodMk der.excess))).prodMk cdD
  have Qd : HasDerivWithinAt Q u I L :=
    (der.affine.prodMk ((hasDerivWithinAt_const L I (0:ℝ)).prodMk (der.target.prodMk g0D))).prodMk (cy.third.div_const 6)
  have ell : |m.ell L|≤r*detuningWidth U := by
    change |outward w*r*L|≤r*detuningWidth U
    rw [abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos rp]
    exact mul_le_mul_of_nonneg_left (detuning_le_width hl) rp.le
  have HB : H≤h0*r := mul_le_mul_of_nonneg_right hmax rp.le
  have c0B : |j.c y/6|≤K/6 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<6)]
    exact div_le_div_of_nonneg_right by'.third (by norm_num)
  have cB : |fixedRadiusThirdChord j x y|≤11*K := by
    have e := (abs_add_le (fixedRadiusThirdChord j x y-j.c y/6) (j.c y/6)).trans
      (add_le_add chord.value c0B)
    rw [sub_add_cancel] at e
    nlinarith only [e,mul_le_of_le_one_right K0 H1,K0]
  have PM : P L∈fixedRadiusRateBox U r h0 (11*K) := by
    refine ⟨⟨abs_le.mp ell,⟨⟨?_,?_⟩,room.source,abs_le.mp room.sourceExcess⟩⟩,abs_le.mp cB⟩
    · change -(h0*r)≤-H; linarith only [HB]
    · change -H≤h0*r; linarith only [Hp,HB]
  have QM : Q L∈fixedRadiusRateBox U r h0 (11*K) := by
    refine ⟨⟨abs_le.mp ell,⟨⟨?_,?_⟩,hy,abs_le.mp room.targetExcess⟩⟩,abs_le.mp (c0B.trans ?_)⟩
    · change -(h0*r)≤0; linarith only [Hp,HB]
    · change 0≤h0*r; linarith only [Hp,HB]
    · linarith only [K0]
  have gb : |m.g L-actualFlowExcess f w r L y|≤15*K*H := by
    change |j.Y x-x^2+1/2-(j.Y y-y^2+1/2)|≤_
    rw [show j.Y x-x^2+1/2-(j.Y y-y^2+1/2)=(j.Y x-x^2)-(j.Y y-y^2) by ring]
    exact eg.1
  have sB : |m.vl|≤1 := by
    change |outward w*r|≤1
    rw [abs_mul,outward_abs,one_mul,abs_of_pos rp]
    exact faces.radius.2
  have c0dB : |c0d|≤K*(A+1)/6 := by
    unfold c0d
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<6)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    have e := mul_le_mul by'.fourth vel.target (abs_nonneg m.vy) K0
    nlinarith only [e,by'.mixedThree]
  have cdB : |cd|≤21*K*(A+1) := by
    have e := (abs_add_le (cd-c0d) c0d).trans (add_le_add chord.velocity c0dB)
    rw [sub_add_cancel] at e
    nlinarith only [e,mul_le_of_le_one_right (show 0≤K*(A+1) by positivity) H1,mul_nonneg K0 (show 0≤A+1 by positivity)]
  have M0 : 0≤M := by unfold M; positivity
  have M1 : 1≤M := by
    unfold M
    nlinarith only [mul_le_mul K1 (show 1≤A+1 by linarith only [A1]) zero_le_one K0]
  have AM : A≤M := by
    unfold M
    nlinarith only [mul_le_mul_of_nonneg_right K1 (show 0≤A+1 by positivity),A1]
  have KM : K≤K*(A+1) := by nlinarith only [mul_nonneg K0 A0]
  have MH : H≤M*H := by nlinarith only [mul_le_mul_of_nonneg_right M1 Hp.le]
  have dxB : |x-y|≤M*H := by
    rw [abs_sub_comm]
    exact room.mesh.trans (by change 5*H≤M*H; unfold M; nlinarith only [mul_le_mul_of_nonneg_right (K1.trans KM) (show 0≤H from Hp.le),show 0≤H from Hp.le])
  have gxB : |m.g L-actualFlowExcess f w r L y|≤M*H := gb.trans (by
    unfold M
    nlinarith only [mul_le_mul_of_nonneg_right KM Hp.le,mul_nonneg K0 Hp.le])
  have cgap : |fixedRadiusThirdChord j x y-j.c y/6|≤M*H := chord.value.trans (by
    unfold M
    nlinarith only [mul_le_mul_of_nonneg_right KM Hp.le,mul_nonneg K0 Hp.le])
  have vxB : |m.vx|≤M := vel.source.trans AM
  have vyB : |m.vy|≤M := vel.target.trans AM
  have vgap : |m.vx-m.vy|≤M*H := by
    rw [abs_sub_comm]
    exact vel.gap.trans (mul_le_mul_of_nonneg_right AM Hp.le)
  have vgB : |m.vg|≤M := eg.2.1.trans (by unfold M; nlinarith only [mul_nonneg K0 (show 0≤A+1 by positivity)])
  have g0B : |g0d|≤M := eg.2.2.1.trans (by unfold M; nlinarith only [mul_nonneg K0 (show 0≤A+1 by positivity)])
  have vggap : |m.vg-g0d|≤M*H := eg.2.2.2.trans (by
    unfold M; nlinarith only [mul_nonneg (mul_nonneg K0 (show 0≤A+1 by positivity)) Hp.le])
  have cdB' : |cd|≤M := cdB.trans (by unfold M; nlinarith only [mul_nonneg K0 (show 0≤A+1 by positivity)])
  have c0dB' : |c0d|≤M := c0dB.trans (by unfold M; nlinarith only [mul_nonneg K0 (show 0≤A+1 by positivity)])
  have dcgap : |cd-c0d|≤M*H := chord.velocity.trans (by
    unfold M; nlinarith only [mul_nonneg (mul_nonneg K0 (show 0≤A+1 by positivity)) Hp.le])
  have gap : ‖P L-Q L‖≤M*H := by
    change ‖((m.ell L,-H,x,m.g L),fixedRadiusThirdChord j x y)-
      ((m.ell L,0,y,actualFlowExcess f w r L y),j.c y/6)‖≤_
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff,sub_self,abs_zero,
      sub_zero,abs_neg,abs_of_pos (show 0<H from Hp)]
    exact ⟨⟨by positivity,MH,dxB,gxB⟩,cgap⟩
  have vn : ‖v‖≤M := by
    unfold v
    simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_zero]
    exact ⟨⟨sB.trans M1,M0,vxB,vgB⟩,cdB'⟩
  have un : ‖u‖≤M := by
    unfold u
    simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_zero]
    exact ⟨⟨sB.trans M1,M0,vyB,g0B⟩,c0dB'⟩
  have vug : ‖v-u‖≤M*H := by
    unfold v u
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff,sub_self,abs_zero]
    exact ⟨⟨by positivity,by positivity,vgap,vggap⟩,dcgap⟩
  exact ⟨⟨K1,A1⟩,PM,QM,gap,⟨v,u,Pd,Qd,vn,un,vug⟩⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
