module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusAlignment

/-! R35. The genuine mesh expansion at the actual numerical
predecessor, not at a reference-step proxy. The R32 shifted
comparator step is read on its own inverse, and the R35 horizontal
alignment transports its leading speed to the distinct numerical
source. All moving total L columns are included. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot.Sharp
open A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

def fixedRadiusMeshStageBudget (U : Uniform) (B Kflow Cl Kmesh r : ℝ) : ℝ :=
  let R := 1+2*U.δ/r
  let W := fixedRadiusMotionWeight U B Kflow Cl Kmesh r
  1+7*B^4*R+36*B^3*R*(4*W^2*r)

structure FixedRadiusComparatorMesh (I : Set ℝ) (L H C : ℝ) (m : HermiteInputMotion) : Prop where
  column : HasDerivWithinAt (fun l=>m.x l-m.y l-H*(1/2-m.g l))
    (m.vx-m.vy+H*m.vg) I L
  value : |m.x L-m.y L-H*(1/2-m.g L)|≤C*H^2
  derivative : |m.vx-m.vy+H*m.vg|≤C*H^2

set_option maxHeartbeats 2000000 in
/-- The actual comparator-step mesh, in value and total derivative.
This is the literal R32 stage readback, before replacing its inverse
source by the numerical predecessor. -/
theorem actual_fixed_radius_comparator_mesh {ρ : Radii} {n : ℕ} {T : Table n}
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
    FixedRadiusComparatorMesh (Icc U.Llo U.Lhi) L (h*r) (fixedRadiusMeshStageBudget U B Kflow Cl Kmesh r)
      (actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target) := by
  let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let R := hermiteRadiusWeight m L
  let W := hermiteMotionWeight U B Kflow Cl Kmesh m L
  let R' := 1+2*U.δ/r
  let W' := fixedRadiusMotionWeight U B Kflow Cl Kmesh r
  let A := fixedRadiusMeshStageBudget U B Kflow Cl Kmesh r
  let M := hermiteMotionConstant U B Kflow Cl Kmesh
  have rp := faces.radius.1
  have Hp := mul_pos faces.step.1 rp
  have B0 := zero_le_one.trans B1
  have room := actual_hermite_input_room faces inverse edge
  have bd := actual_hermite_input_motion_bounds valid B1 Cl0 Km0 Kf0 faces geom param edge room
  have R0 : 0≤R := zero_le_one.trans bd.radius_one
  have Rb : R≤R' := by change 1+2*m.x L≤_; unfold R'; rw [mul_div_assoc]; linarith only [room.source.2]
  have M0 : 0≤M := by
    unfold M hermiteMotionConstant
    have b := bd.budget_one
    linarith only [B1,b,Km0,Cl0]
  have Wb : W≤W' := mul_le_mul_of_nonneg_left Rb M0
  have W0 := zero_le_one.trans bd.weight_one
  have W'0 := W0.trans Wb
  have R'0 := R0.trans Rb
  obtain ⟨Yd,Pd,rates⟩ := actual_hermite_stage_rates valid B1 ord rows inv weights Cl0 Km0 Kf0 faces geom param inverse edge
  have rd : RowBound (oriented T w).1 B := by cases w <;> assumption
  have eq := actual_hermite_stage_base_readback valid region B1 ord rd faces geom cells inverse edge rates
  have der := actual_hermite_input_derivatives valid rp geom inverse edge
  have col : HasDerivWithinAt (fun l=>m.x l-m.y l-H*(1/2-m.g l))
      (m.vx-m.vy+H*m.vg) I L := by
    have e := (der.source.sub der.target).sub ((der.excess.const_sub (1/2)).const_mul H)
    convert e using 1
    ring
  have Aeq : A=1+7*B^4*R'+36*B^3*R'*(4*W'^2*r) := rfl
  have meanB : |hermiteStageMean (oriented T w) (-H) m L|≤A*H := by
    have e := rates.meanBound
    change |hermiteStageMean (oriented T w) (-H) m L|≤7*B^4*|-H| *R at e
    rw [abs_neg,abs_of_pos Hp] at e
    have b := mul_le_mul_of_nonneg_left Rb (show 0≤7*B^4*H by positivity)
    rw [Aeq]
    nlinarith only [e,b,Hp,show 0≤36*B^3*R'*(4*W'^2*r)*H by positivity]
  have rateB : |Yd|≤A*H := by
    have e := rates.meanDerivativeBound
    change |Yd|≤36*B^3*|-H| *R*(4*W^2*r) at e
    rw [abs_neg,abs_of_pos Hp] at e
    have b : 36*B^3*H*R*(4*W^2*r)≤36*B^3*H*R'*(4*W'^2*r) := by gcongr
    rw [Aeq]
    nlinarith only [e,b,Hp,show 0≤7*B^4*R'*H by positivity]
  have val : m.x L-m.y L-H*(1/2-m.g L)=H*hermiteStageMean (oriented T w) (-H) m L := by
    have e := eq.1
    change m.y L-m.x L=-H*(1/2-m.g L+hermiteStageMean (oriented T w) (-H) m L) at e
    linarith only [e]
  have dv : m.vx-m.vy+H*m.vg=H*Yd := by
    have e := eq.2
    change m.vy-m.vx=-H*(-m.vg+Yd) at e
    linarith only [e]
  refine ⟨col,?_,?_⟩
  · change |m.x L-m.y L-H*(1/2-m.g L)|≤A*H^2
    rw [val,abs_mul,abs_of_pos Hp]
    exact (mul_le_mul_of_nonneg_left meanB Hp.le).trans_eq (by ring)
  · change |m.vx-m.vy+H*m.vg|≤A*H^2
    rw [dv,abs_mul,abs_of_pos Hp]
    exact (mul_le_mul_of_nonneg_left rateB Hp.le).trans_eq (by ring)

/-- The actual inward speed of the continuous reference in inner
coordinates. Its physical readback is comparatorFast, not the
canonical constant half-speed. -/
def fixedRadiusFlowSpeed (U : Uniform) (f : Selection) (w : Wing) (r z L : ℝ) : ℝ :=
  (innerComparatorColumns U f w r L).a z

theorem fixed_radius_flow_speed_readback (U : Uniform) (f : Selection) (w : Wing)
    {r u L : ℝ} (rp : 0<r) :
    fixedRadiusFlowSpeed U f w r (u/r) L=comparatorFast f w r (u,L) := by
  unfold fixedRadiusFlowSpeed innerComparatorColumns comparatorFast
  dsimp only
  rw [show r*(u/r)=u by field_simp [rp.ne']]
  field_simp [rp.ne']

/-- True total column of the state-dependent speed along a moving
abscissa on the real closed comparator rectangle. -/
theorem actual_fixed_radius_moving_speed_column {U : Uniform} {f : Selection} {w : Wing}
    {r L du : ℝ} {u : ℝ→ℝ}
    (valid : U.valid) (rp : 0<r) (geom : ActualFlowComparatorGeometry U f w r)
    (hl : L∈Icc U.Llo U.Lhi) (hu : u L∈Icc 0 (U.δ/r))
    (near : ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,u l∈Icc 0 (U.δ/r))
    (ud : HasDerivWithinAt u du (Icc U.Llo U.Lhi) L) :
    let j := innerComparatorColumns U f w r L
    HasDerivWithinAt (fun l=>fixedRadiusFlowSpeed U f w r (u l) l)
      ((2*u L-j.p (u L))*du-j.Q (u L)) (Icc U.Llo U.Lhi) L := by
  let j := innerComparatorColumns U f w r L
  let c := actual_fixed_radius_moving_flow_columns valid rp geom hl hu near ud
  have d := (ud.pow 2).sub c.height
  convert d using 1
  · rfl
  change (2*u L-j.p (u L))*du-j.Q (u L)=_
  norm_num
  ring

/-- The actual spatial Lipschitz columns required to move the speed
from the comparator inverse to the numerical predecessor. The
two abscissae need not be ordered relative to one another. -/
theorem actual_fixed_radius_speed_columns_lipschitz {U : Uniform} {f : Selection} {w : Wing}
    {r L Kflow x y : ℝ} (valid : U.valid) (rp : 0<r) (r1 : r≤1) (Kf0 : 0≤Kflow)
    (hl : L∈Icc U.Llo U.Lhi) (hx : x∈Icc 0 (U.δ/r)) (hy : y∈Icc 0 (U.δ/r))
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3) :
    let j := innerComparatorColumns U f w r L
    let K := fixedRadiusFlowBudget U Kflow r
    |j.Y x-j.Y y|≤K*|x-y| ∧ |j.p x-j.p y|≤K*|x-y| ∧ |j.Q x-j.Q y|≤K*|x-y| := by
  let j := innerComparatorColumns U f w r L
  let K := fixedRadiusFlowBudget U Kflow r
  let D := Icc 0 (U.δ/r)
  let cols := actual_inner_comparator_derivatives valid rp hl geom
  have B (u : ℝ) (hu : u∈D) : FixedRadiusFlowBounds j u K :=
    actual_fixed_radius_flow_bounds valid rp r1 Kf0 hl hu geom param
  have gap {g g' : ℝ→ℝ} (der : ∀ u∈D,HasDerivWithinAt g (g' u) D u)
      (b : ∀ u∈D,|g' u|≤K) : |g x-g y|≤K*|x-y| := by
    have e := (convex_Icc 0 (U.δ/r)).norm_image_sub_le_of_norm_hasDerivWithin_le der
      (fun u hu=>by simpa only [Real.norm_eq_abs] using b u hu) hy hx
    simpa only [Real.norm_eq_abs] using e
  exact ⟨gap (fun u hu=>(cols.spatial u hu).1) (fun u hu=>(B u hu).slope),
    gap (fun u hu=>(cols.spatial u hu).2.1) (fun u hu=>(B u hu).curvature),
    gap (fun u hu=>(cols.mixed u hu).1) (fun u hu=>(B u hu).mixedOne)⟩

/-- Exact comparison of the speed columns for two moving real
reference points. The difference of velocities is retained. -/
theorem fixed_radius_speed_pair_bounds {j : InnerComparatorColumns} {x z vx vz K : ℝ}
    (bx : FixedRadiusFlowBounds j x K) (bz : FixedRadiusFlowBounds j z K)
    (ax : j.a x=x^2-j.Y x) (az : j.a z=z^2-j.Y z)
    (yB : |j.Y x-j.Y z|≤K*|x-z|) (pB : |j.p x-j.p z|≤K*|x-z|)
    (qB : |j.Q x-j.Q z|≤K*|x-z|) :
    |j.a x-j.a z|≤3*K*|x-z| ∧
    |((2*x-j.p x)*vx-j.Q x)-((2*z-j.p z)*vz-j.Q z)|≤
      3*K*|vx-vz|+K*(3*|vz|+1)*|x-z| := by
  have K0 := zero_le_one.trans bx.one
  have xx : |x^2-z^2|≤2*K*|x-z| := by
    rw [show x^2-z^2=(x+z)*(x-z) by ring,abs_mul,
      abs_of_nonneg (add_nonneg bx.radius.1 bz.radius.1)]
    exact mul_le_mul_of_nonneg_right (by linarith only [bx.radius.2,bz.radius.2]) (abs_nonneg _)
  have val : |j.a x-j.a z|≤3*K*|x-z| := by
    rw [ax,az,show x^2-j.Y x-(z^2-j.Y z)=(x^2-z^2)-(j.Y x-j.Y z) by ring]
    refine (abs_sub ..).trans ?_
    linarith only [xx,yB]
  have sx : |2*x-j.p x|≤3*K := by
    refine (abs_sub ..).trans ?_
    rw [abs_of_nonneg (show 0≤2*x by linarith only [bx.radius.1])]
    linarith only [bx.radius.2,bx.slope]
  have sp : |(2*x-j.p x)-(2*z-j.p z)|≤3*K*|x-z| := by
    rw [show 2*x-j.p x-(2*z-j.p z)=2*(x-z)-(j.p x-j.p z) by ring]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [pB,mul_le_mul_of_nonneg_right bx.one (abs_nonneg (x-z))]
  refine ⟨val,?_⟩
  rw [show (2*x-j.p x)*vx-j.Q x-((2*z-j.p z)*vz-j.Q z)=
    (2*x-j.p x)*(vx-vz)+((2*x-j.p x)-(2*z-j.p z))*vz-(j.Q x-j.Q z) by ring]
  refine ((abs_sub ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans ?_
  simp only [abs_mul]
  calc
    _≤(3*K)*|vx-vz|+(3*K*|x-z|)*|vz|+K*|x-z| := by gcongr
    _=_ := by ring


def actualFixedRadiusMeshResidual (U : Uniform) (f : Selection) (w : Wing)
    (r h : ℝ) (p q : ℝ→Plane) (l : ℝ) : ℝ :=
  (p l).1/r-(q l).1/r-(h*r)*fixedRadiusFlowSpeed U f w r ((p l).1/r) l

def fixedRadiusMeshComparisonBudget (U : Uniform) (r B C Cjet Kflow Kmesh Cl G : ℝ) : ℝ :=
  let K := fixedRadiusFlowBudget U Kflow r
  let A := fixedRadiusAlignmentFactorBudget U r C Cjet Kmesh Cl Kflow G
  1+fixedRadiusMeshStageBudget U B Kflow Cl Kmesh r+A*G*(3+K*(10+3*Kmesh*U.δ))

structure FixedRadiusMeshExpansion (U : Uniform) (f : Selection) (w : Wing)
    (r h L C : ℝ) (p q : ℝ→Plane) : Prop where
  speedRoom : fixedRadiusFlowSpeed U f w r ((p L).1/r) L∈Icc (1/16:ℝ) 3
  speedColumn : let z := (p L).1/r
    let vz := deriv (fun l=>(p l).1) L/r
    let j := innerComparatorColumns U f w r L
    HasDerivWithinAt (fun l=>fixedRadiusFlowSpeed U f w r ((p l).1/r) l)
      ((2*z-j.p z)*vz-j.Q z) (Icc U.Llo U.Lhi) L
  meshColumn : let z := (p L).1/r
    let vz := deriv (fun l=>(p l).1) L/r
    let vy := deriv (fun l=>(q l).1) L/r
    let j := innerComparatorColumns U f w r L
    HasDerivWithinAt (actualFixedRadiusMeshResidual U f w r h p q)
      (vz-vy-(h*r)*((2*z-j.p z)*vz-j.Q z)) (Icc U.Llo U.Lhi) L
  value : |actualFixedRadiusMeshResidual U f w r h p q L|≤C*(h*r)^2
  derivative : |derivWithin (actualFixedRadiusMeshResidual U f w r h p q) (Icc U.Llo U.Lhi) L|≤C*(h*r)^2

set_option maxHeartbeats 2500000 in
/-- The actual mesh estimate at the same numerical predecessor as
in the paper's fixed-r-mesh assertion. All speed and gap columns
are true total derivatives on the original fixed-target germ. -/
theorem actual_fixed_radius_mesh_expansion {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h B C Cjet Cx Cl Kmesh Kflow G L : ℝ}
    {p q : ℝ→Plane}
    (valid : U.valid) (region : U.stageRegion=ball 0 d) (B1 : 1≤B)
    (ord : orderTwo T) (rows : RowBound T.1 B) (inv : RowBound (inverseTable T).1 B)
    (weights : ∑ i,|T.2.1 i|≤B)
    (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow) (G0 : 0≤G)
    (faces : HermiteMixedFaces T U d r h B)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L (p L) (q L) (fun l=>(q l).1))
    (zD : HasDerivAt (fun l=>(p l).1) (deriv (fun l=>(p l).1) L) L)
    (zMotion : |deriv (fun l=>(p l).1) L|≤Kmesh*r*(p L).1)
    (zGerm : ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,((p l).1,l)∈comparatorRectangle U)
    (align : FixedRadiusAlignedSourceGap (ρ:=ρ) T U f w d r h L
      (fixedRadiusAlignmentFactorBudget U r C Cjet Kmesh Cl Kflow G) G p q) :
    FixedRadiusMeshExpansion U f w r h L (fixedRadiusMeshComparisonBudget U r B C Cjet Kflow Kmesh Cl G) p q := by
  let I := Icc U.Llo U.Lhi
  let Z := U.δ/r
  let H := h*r
  let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L (fun l=>(q l).1)
  let j := innerComparatorColumns U f w r L
  let ζ := fun l=>(p l).1
  let z := fun l=>ζ l/r
  let x := m.x L
  let vz := deriv ζ L/r
  let K := fixedRadiusFlowBudget U Kflow r
  let A := fixedRadiusAlignmentFactorBudget U r C Cjet Kmesh Cl Kflow G
  let S := fixedRadiusMeshStageBudget U B Kflow Cl Kmesh r
  let V := Kmesh*U.δ
  let M := fixedRadiusMeshComparisonBudget U r B C Cjet Kflow Kmesh Cl G
  let aX := j.a x
  let aZ := j.a (z L)
  let vaX := (2*x-j.p x)*m.vx-j.Q x
  let vaZ := (2*z L-j.p (z L))*vz-j.Q (z L)
  have rp := faces.radius.1
  have Hp : 0<H := mul_pos faces.step.1 rp
  have H1 : H≤1 := (mul_le_mul faces.step.2 faces.radius.2 rp.le zero_le_one).trans_eq (one_mul 1)
  have H32 : H^3≤H^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg H) H1
  have H42 : H^4≤H^2 := by
    rw [show H^4=H^2*H^2 by ring]
    exact mul_le_of_le_one_right (sq_nonneg H) (pow_le_one₀ Hp.le H1)
  have hl := edge.targetRoom.2
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have room := actual_hermite_input_room faces inverse edge
  have hz : z L∈Icc 0 Z :=
    ⟨div_nonneg edge.numericalSource.1 rp.le,div_le_div_of_nonneg_right edge.numericalSource.2 rp.le⟩
  have hx : x∈Icc 0 Z := room.source
  have zn : ∀ᶠ l in 𝓝[I] L,z l∈Icc 0 Z := by
    filter_upwards [zGerm] with l hl
    exact ⟨div_nonneg hl.1.1 rp.le,div_le_div_of_nonneg_right hl.1.2 rp.le⟩
  have zd : HasDerivWithinAt z vz I L := (zD.div_const r).hasDerivWithinAt
  have bz := actual_fixed_radius_flow_bounds valid rp faces.radius.2 Kf0 hl hz geom param
  have bx := actual_fixed_radius_flow_bounds valid rp faces.radius.2 Kf0 hl hx geom param
  have K0 : 0≤K := zero_le_one.trans bx.one
  have V0 : 0≤V := mul_nonneg Km0 valid.1.le
  have Vb : |vz|≤V := by
    unfold vz
    rw [abs_div,abs_of_pos rp,div_le_iff₀ rp]
    have a := mul_le_mul_of_nonneg_left edge.numericalSource.2 (show 0≤Kmesh*r by positivity)
    exact zMotion.trans (a.trans_eq (by unfold V; ring))
  have A0 : 0≤A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans align.factorValue) Hp
  have cm := actual_fixed_radius_comparator_mesh valid region B1 ord rows inv weights Cl0 Km0 Kf0 faces geom param cells inverse edge
  have S0 : 0≤S := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans cm.value) (sq_pos_of_pos Hp)
  have der := actual_hermite_input_derivatives valid rp geom inverse edge
  have speed := actual_fixed_radius_moving_speed_column valid rp geom hl hz zn zd
  have sr : aZ∈Icc (1/16:ℝ) 3 := ((actual_inner_comparator_derivatives valid rp hl geom).physical (z L) hz).2.2
  have δB : |x-z L|≤A*G*H^3 := by
    rw [abs_sub_comm]
    exact align.value
  have δcol : HasDerivWithinAt (fun l=>z l-m.x l) (vz-m.vx) I L := zd.sub der.source
  have δDB : |m.vx-vz|≤2*A*G*H^3 := by
    rw [abs_sub_comm,←δcol.derivWithin uid]
    exact align.rate
  have both := actual_fixed_radius_speed_columns_lipschitz valid rp faces.radius.2 Kf0 hl hx hz geom param
  have pair := fixed_radius_speed_pair_bounds (vx:=m.vx) (vz:=vz) bx bz rfl rfl both.1 both.2.1 both.2.2
  have spB : |aX-aZ|≤3*K*(A*G*H^3) := pair.1.trans (mul_le_mul_of_nonneg_left δB (by positivity))
  have sdB : |vaX-vaZ|≤K*(7+3*V)*(A*G*H^3) := by
    refine pair.2.trans ?_
    calc
      _≤3*K*(2*A*G*H^3)+K*(3*V+1)*(A*G*H^3) := by gcongr
      _=_ := by ring
  have aeq : aX=1/2-m.g L := (fixed_radius_flow_input_columns U f w r (-H) x L).1.symm
  have veq : vaX=-m.vg := by
    have e : m.vg=(j.p x-2*x)*m.vx+j.Q x := rfl
    rw [e]
    unfold vaX
    ring
  have col : HasDerivWithinAt (actualFixedRadiusMeshResidual U f w r h p q)
      (vz-m.vy-H*vaZ) I L :=
    (zd.sub der.target).sub (speed.const_mul H)
  have val : actualFixedRadiusMeshResidual U f w r h p q L=
      (m.x L-m.y L-H*(1/2-m.g L))+(z L-x)+H*(aX-aZ) := by
    change z L-m.y L-H*aZ=_
    rw [aeq]
    ring
  have dval : vz-m.vy-H*vaZ=(m.vx-m.vy+H*m.vg)+(vz-m.vx)+H*(vaX-vaZ) := by rw [veq]; ring
  have Mformula : M=1+S+A*G*(3+K*(10+3*V)) := by
    unfold M fixedRadiusMeshComparisonBudget V S A K
    dsimp only
    ring
  have g0 : 0≤A*G := mul_nonneg A0 G0
  have v1 : S+A*G*(1+3*K)≤M := by
    rw [Mformula]
    nlinarith only [g0,mul_nonneg g0 K0,mul_nonneg (mul_nonneg g0 K0) V0]
  have d1 : S+A*G*(2+K*(7+3*V))≤M := by
    rw [Mformula]
    nlinarith only [g0,mul_nonneg g0 K0]
  refine ⟨sr,speed,col,?_,?_⟩
  · change |actualFixedRadiusMeshResidual U f w r h p q L|≤M*H^2
    rw [val]
    refine ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans ?_
    rw [abs_mul,abs_of_pos Hp,abs_sub_comm (z L) x]
    have e := cm.value
    calc
      _≤S*H^2+A*G*H^3+H*(3*K*(A*G*H^3)) := by gcongr
      _=S*H^2+(A*G)*H^3+(3*K*(A*G))*H^4 := by ring
      _≤S*H^2+(A*G)*H^2+(3*K*(A*G))*H^2 := by gcongr
      _=(S+A*G*(1+3*K))*H^2 := by ring
      _≤_ := mul_le_mul_of_nonneg_right v1 (sq_nonneg H)
  · change |derivWithin (actualFixedRadiusMeshResidual U f w r h p q) I L|≤M*H^2
    rw [col.derivWithin uid,dval]
    refine ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans ?_
    rw [abs_mul,abs_of_pos Hp,abs_sub_comm vz m.vx]
    have e := cm.derivative
    calc
      _≤S*H^2+2*A*G*H^3+H*(K*(7+3*V)*(A*G*H^3)) := by gcongr
      _=S*H^2+(2*A*G)*H^3+(K*(7+3*V)*(A*G))*H^4 := by ring
      _≤S*H^2+(2*A*G)*H^2+(K*(7+3*V)*(A*G))*H^2 := by gcongr
      _=(S+A*G*(2+K*(7+3*V)))*H^2 := by ring
      _≤_ := mul_le_mul_of_nonneg_right d1 (sq_nonneg H)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
