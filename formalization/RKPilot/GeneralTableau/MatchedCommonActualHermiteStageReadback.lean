module
public import RKPilot.GeneralTableau.MatchedCommonActualHermiteInputMotion
import all RKPilot.FoldResidualStages
import all RKPilot.GeneralTableau.MatchedCommonActualHermiteMixedResidual

/-! R32. Instantiate the jointly differentiable implicit stage
rates at the actual moving inverse. Read the output germ and
both moving velocities back in the original physical chart. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit
open A06 FoldResidual NumericRoot.Sharp
open scoped Topology ContDiff BigOperators
noncomputable section

theorem hermite_oriented_shift {n : ℕ} {T : Table n} (o : orderTwo T) (w : Wing) :
    FoldResidual.shift (oriented T w)=heightShift T := by
  cases w
  · rfl
  · exact (FoldResidual.inverse_coefficients o).1

/-- The exact domains of the R31 moving-stage theorem. -/
structure HermiteStageDomain {n : ℕ} (T : Table n) (t B R L : ℝ) (m : HermiteInputMotion) : Prop where
  detuning : |m.ell L|<1
  excess : |m.g L|≤1/4
  shifted : |m.g L+FoldResidual.shift T*t^2|<1/4
  weight : 1+|2*m.x L|≤R
  small : |t| *B^2*R≤1/32

theorem actual_hermite_stage_domain {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h B L : ℝ}
    {target : ℝ→ℝ}
    (valid : U.valid) (ord : orderTwo T) (faces : HermiteMixedFaces T U d r h B)
    (hl : L∈Icc U.Llo U.Lhi) (geom : ActualFlowComparatorGeometry U f w r)
    (room : HermiteInputRoom U r h L (actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target)) :
    let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
    HermiteStageDomain (oriented T w) (-(h*r)) B (hermiteRadiusWeight m L) L m := by
  let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
  let H := h*r
  let R := hermiteRadiusWeight m L
  have rp := faces.radius.1
  have hp := faces.step.1
  have Hp := mul_pos hp rp
  have x0 : 0≤m.x L := room.source.1
  have ellBound : |m.ell L|<1 := by
    change |outward w*r*L|<1
    rw [abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos rp]
    exact (mul_le_mul_of_nonneg_left (detuning_le_width hl) rp.le).trans_lt faces.parameter
  have vB := actual_excess_buffer_bound valid rp hl geom room.source.1 room.buffer
  change |m.g L|+|m.ell L|≤_ at vB
  have gB : |m.g L|≤1/8 := by
    have e := mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left (detuning_le_width hl) rp.le] :
      r^2+r*|L|≤r^2+r*detuningWidth U) (actual_excess_budget_pos valid).le
    linarith only [vB,e,faces.envelope,abs_nonneg (m.ell L)]
  have sh : |m.g L+FoldResidual.shift (oriented T w)*(-H)^2|<1/4 := by
    rw [hermite_oriented_shift ord w,neg_sq]
    have e := abs_add_le (m.g L) (heightShift T*H^2)
    rw [abs_mul,abs_of_nonneg (sq_nonneg H)] at e
    exact e.trans_lt (by linarith only [gB,faces.shift])
  have weight : 1+|2*m.x L|≤R := by
    change 1+|2*m.x L|≤1+2*m.x L
    rw [abs_of_nonneg (by positivity)]
  have small : |-H| *B^2*R≤1/32 := by
    rw [abs_neg,abs_of_pos Hp]
    have rX : r*m.x L≤U.δ := by
      have e := (le_div_iff₀ rp).mp room.source.2
      linarith only [e]
    have b : r*R≤r+2*U.δ := by change r*(1+2*m.x L)≤_; linarith only [rX]
    have e := mul_le_mul_of_nonneg_left b (show 0≤h*B^2 by positivity)
    exact (show H*B^2*R≤h*B^2*(r+2*U.δ) by unfold H; nlinarith only [e]).trans faces.stage
  exact ⟨ellBound,gB.trans (by norm_num),sh,weight,small⟩

def hermiteStageOutput {n : ℕ} (T : Table n) (t : ℝ) (m : HermiteInputMotion) : ℝ→Plane :=
  fun l=>out T 0 (m.ell l) (t,m.x l,m.g l+FoldResidual.shift T*t^2)

def hermiteStageMean {n : ℕ} (T : Table n) (t : ℝ) (m : HermiteInputMotion) (l : ℝ) : ℝ :=
  mean T (movingStageMode T t m.x m.g m.ell l)

def hermiteStageRowMean {n : ℕ} (T : Table n) (t : ℝ) (m : HermiteInputMotion) (l : ℝ) : ℝ :=
  mean T (row T.1 (movingStageMode T t m.x m.g m.ell l))

def hermiteInputRate (m : HermiteInputMotion) (L : ℝ) : ℝ :=
  m.ell L-2*m.x L*m.g L

def hermiteInputRateDerivative (m : HermiteInputMotion) (L : ℝ) : ℝ :=
  m.vl-2*m.vx*m.g L-2*m.x L*m.vg

/-- The scalar stage-rate derivatives in named slots, to keep
physical germ proofs separate from the row-norm algebra. -/
structure HermiteStageRates {n : ℕ} (T : Table n) (I : Set ℝ) (L t B R E : ℝ)
    (m : HermiteInputMotion) (Yd Pd : ℝ) : Prop where
  baseDerivative : HasDerivWithinAt (fun l=>(hermiteStageOutput T t m l).1)
    (m.vx+t*(-m.vg+Yd)) I L
  heightDerivative : HasDerivWithinAt (fun l=>(hermiteStageOutput T t m l).2)
    (2*m.x L*m.vx+m.vg+t*(m.vx-m.vl)+t^2*(-m.vg/2+Pd)) I L
  baseValue : (hermiteStageOutput T t m L).1=m.x L+t*(1/2-m.g L+hermiteStageMean T t m L)
  meanDerivative : HasDerivWithinAt (hermiteStageMean T t m) Yd I L
  rowMeanDerivative : HasDerivWithinAt (hermiteStageRowMean T t m) Pd I L
  meanBound : |hermiteStageMean T t m L|≤7*B^4*|t| *R
  meanLinear : |hermiteStageMean T t m L-t*hermiteInputRate m L/2|≤30*B^5*t^2*R^2
  meanDerivativeBound : |Yd|≤36*B^3*|t| *R*E
  rowMeanDerivativeBound : |Pd|≤36*B^4*|t| *R*E
  meanDerivativeLinear : |Yd-t*hermiteInputRateDerivative m L/2|≤400*B^6*t^2*R^2*E

set_option maxHeartbeats 2000000 in
/-- Instantiate the genuine coupled stage theorem with the actual
inverse source and the already derived velocity envelope. -/
theorem actual_hermite_stage_rates {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h B Cx Cl Kmesh Kflow L : ℝ}
    {p q : Plane} {target : ℝ→ℝ}
    (valid : U.valid) (B1 : 1≤B)
    (ord : orderTwo T) (rows : RowBound T.1 B) (inv : RowBound (inverseTable T).1 B)
    (weights : ∑ i,|T.2.1 i|≤B)
    (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow)
    (faces : HermiteMixedFaces T U d r h B)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target) :
    let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
    ∃ Yd Pd, HermiteStageRates (oriented T w) (Icc U.Llo U.Lhi) L (-(h*r)) B
      (hermiteRadiusWeight m L) (hermiteInputVelocityBudget U B Kflow Cl Kmesh r m L) m Yd Pd := by
  let I := Icc U.Llo U.Lhi
  let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
  let R := hermiteRadiusWeight m L
  let W := hermiteMotionWeight U B Kflow Cl Kmesh m L
  let E := hermiteInputVelocityBudget U B Kflow Cl Kmesh r m L
  let t := -(h*r)
  let TT := oriented T w
  have rp := faces.radius.1
  have hl := edge.targetRoom.2
  have room := actual_hermite_input_room faces inverse edge
  have der := actual_hermite_input_derivatives valid rp geom inverse edge
  have bd := actual_hermite_input_motion_bounds valid B1 Cl0 Km0 Kf0 faces geom param edge room
  have dom := actual_hermite_stage_domain valid ord faces hl geom room
  have ord' : orderTwo TT := by cases w <;> first | exact ord | exact (Cubic.inverse_coordinates ord).1
  have rows' : RowBound TT.1 B := by cases w <;> assumption
  have wt' : ∑ i,|TT.2.1 i|≤B := by cases w <;> exact weights
  have W1 : 1≤W := bd.weight_one
  have W0 := zero_le_one.trans W1
  have WE : W*r≤E := by
    change W*r≤4*W^2*r
    have e : W≤W^2 := by nlinarith only [mul_le_mul_of_nonneg_right W1 W0]
    nlinarith only [mul_le_mul_of_nonneg_right e rp.le,show 0≤W^2*r by positivity]
  have vxB := bd.source_velocity.trans WE
  have vgB : |m.vg|≤E := bd.excess_velocity
  have vlB : |m.vl|≤E := bd.affine_velocity
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  obtain ⟨Yd,Pd,d1,d2,v1,dy,dp,yb,yl,dyb,dpb,dyl⟩ :=
    moving_shifted_output_mixed_rates (T:=TT) (I:=I) (L:=L) (t:=t) (B:=B) (R:=R) (E:=E)
      (vx:=m.vx) (vv:=m.vg) (vl:=m.vl) (x:=m.x) (v:=m.g) (ell:=m.ell)
      ord' B1 rows' wt' dom.detuning dom.excess dom.shifted dom.weight dom.small uid
      der.source der.excess der.affine vxB vgB vlB
  exact ⟨Yd,Pd,⟨d1,d2,v1,dy,dp,yb,yl,dyb,dpb,dyl⟩⟩

/-- The literal R27 divided residual (with original comparator
shift and the same moving numerical target). -/
def actualHermiteAlignedResidual {ρ : Radii} {n : ℕ} (T : Table n)
    (U : Uniform) (f : Selection) (w : Wing) (d r h : ℝ) (target : ℝ→ℝ) : ℝ→ℝ :=
  fun l=>dividedAlignedResidual (ρ:=ρ) T f w d r h l
    (shiftedFlowSource (ρ:=ρ) T U f w d r h (target l,l)) (target l)

def actualHermiteTargetHeight {n : ℕ} (T : Table n) (f : Selection) (w : Wing)
    (r h : ℝ) (target : ℝ→ℝ) : ℝ→ℝ :=
  fun l=>orientedFlowHeight f w (target l,l)/r^2+heightShift T*(h*r)^2

/-- The literal R27 column combination, including both physical
moving height derivatives and the affine detuning slot 1. -/
def actualHermiteResidualColumn {ρ : Radii} {n : ℕ} (T : Table n)
    (U : Uniform) (f : Selection) (w : Wing) (d r h L : ℝ) (target : ℝ→ℝ) : ℝ :=
  let ξ := shiftedFlowSource (ρ:=ρ) T U f w d r h (target L,L)
  let v := alignedPhysicalSourceVelocity (ρ:=ρ) T U f w d r h L target
  let ds := comparatorFlowSlope f w r (ξ,L)*v+comparatorFlowDetuning U f w (ξ,L)
  let dt := comparatorFlowSlope f w r (target L,L)*deriv target L+comparatorFlowDetuning U f w (target L,L)
  let F := cell T (canonicalDatum ρ) w d (r^2) h
  let src := shiftedFlowInput T f w r h (ξ,L)
  ((fderiv ℝ F (src,L) ((v,ds),1)).2-dt)/r^2

theorem actual_hermite_residual_column_derivative {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h C Cx Cl Kmesh L : ℝ}
    {p q : Plane} {target : ℝ→ℝ}
    (geom : ActualFlowComparatorGeometry U f w r)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target) :
    HasDerivWithinAt (actualHermiteAlignedResidual (ρ:=ρ) T U f w d r h target)
      (actualHermiteResidualColumn (ρ:=ρ) T U f w d r h L target) (Icc U.Llo U.Lhi) L :=
  actual_aligned_residual_derivative geom cells inverse edge

/-- Actual output equality on the local detuning germ, in the
same stage coordinates as the differentiated rates. -/
structure HermiteStepGerm (I : Set ℝ) (L : ℝ) (m : HermiteInputMotion)
    (O : ℝ→Plane) (res targetHeight : ℝ→ℝ) : Prop where
  baseGerm : (fun l=>(O l).1)=ᶠ[𝓝[I] L] m.y
  baseAt : (O L).1=m.y L
  residualGerm : res=ᶠ[𝓝[I] L] fun l=>(O l).2-targetHeight l
  residualAt : res L=(O L).2-targetHeight L

theorem actual_hermite_step_germ {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h B C Cx Cl Kmesh L : ℝ}
    {p q : Plane} {target : ℝ→ℝ}
    (valid : U.valid) (region : U.stageRegion=ball 0 d) (B1 : 1≤B)
    (ord : orderTwo T) (rows : RowBound (oriented T w).1 B)
    (faces : HermiteMixedFaces T U d r h B)
    (geom : ActualFlowComparatorGeometry U f w r)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target) :
    let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
    HermiteStepGerm (Icc U.Llo U.Lhi) L m
      (hermiteStageOutput (oriented T w) (-(h*r)) m)
      (actualHermiteAlignedResidual (ρ:=ρ) T U f w d r h target)
      (actualHermiteTargetHeight T f w r h target) := by
  let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let O := fun l=>out (oriented T w) 0 (m.ell l) (-H,m.x l,m.g l+heightShift T*H^2)
  let res := actualHermiteAlignedResidual (ρ:=ρ) T U f w d r h target
  let Y := actualHermiteTargetHeight T f w r h target
  have e := actual_aligned_inner_step_germ (ρ:=ρ) (T:=T) (U:=U) (f:=f) (w:=w)
    (d:=d) (r:=r) (h:=h) (B:=B) (C:=C) (Cx:=Cx) (Cl:=Cl) (Kmesh:=Kmesh)
    (L:=L) (p:=p) (q:=q) (target:=target) valid region B1 rows faces geom cells inverse edge
  change ((fun l=>(O l).1)=ᶠ[𝓝[I] L] m.y) ∧ (O L).1=m.y L ∧
    (res=ᶠ[𝓝[I] L] fun l=>(O l).2-Y l) ∧ res L=(O L).2-Y L at e
  have eq : hermiteStageOutput (oriented T w) (-H) m=O := by
    unfold hermiteStageOutput O
    rw [hermite_oriented_shift ord w,neg_sq]
  change HermiteStepGerm I L m (hermiteStageOutput (oriented T w) (-H) m) res Y
  rw [eq]
  exact ⟨e.1,e.2.1,e.2.2.1,e.2.2.2⟩

/-- The actual target comparator height has its total derivative
at the same target germ, including the target velocity. -/
theorem actual_hermite_target_height_derivative {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h Cl Kmesh L : ℝ}
    {p q : Plane} {target : ℝ→ℝ}
    (valid : U.valid) (rp : 0<r) (geom : ActualFlowComparatorGeometry U f w r)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target) :
    let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
    let j := innerComparatorColumns U f w r L
    HasDerivWithinAt (actualHermiteTargetHeight T f w r h target)
      (j.p (m.y L)*m.vy+j.Q (m.y L)) (Icc U.Llo U.Lhi) L := by
  have atTarget : (target L,L)∈comparatorTargetRectangle U := by rw [edge.targetAt]; exact edge.targetRoom
  have atL : (target L,L)∈comparatorRectangle U :=
    ⟨⟨atTarget.1.1,by linarith only [atTarget.1.2,valid.1]⟩,atTarget.2⟩
  have near : ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,(target l,l)∈comparatorRectangle U := by
    filter_upwards [edge.targetGerm] with l hl
    exact ⟨⟨hl.1.1,by linarith only [hl.1.2,valid.1]⟩,hl.2⟩
  have d := actual_inner_comparator_moving_height valid rp geom atL near edge.targetDerivative.1.hasDerivWithinAt
  exact d.add_const (heightShift T*(h*r)^2)

/-- Uniqueness of the within-L derivative on the literal output
germ, as well as equality of the two base values. -/
theorem hermite_stage_base_readback {n : ℕ} {T : Table n} {I : Set ℝ} {L t B R E Yd Pd : ℝ}
    {m : HermiteInputMotion} {res targetHeight : ℝ→ℝ}
    (uid : UniqueDiffWithinAt ℝ I L)
    (dy : HasDerivWithinAt m.y m.vy I L)
    (germ : HermiteStepGerm I L m (hermiteStageOutput T t m) res targetHeight)
    (rates : HermiteStageRates T I L t B R E m Yd Pd) :
    m.y L-m.x L=t*(1/2-m.g L+hermiteStageMean T t m L) ∧
    m.vy-m.vx=t*(-m.vg+Yd) := by
  have value := germ.baseAt.symm.trans rates.baseValue
  have der := rates.baseDerivative.congr_of_eventuallyEq germ.baseGerm.symm germ.baseAt.symm
  have eq := (dy.derivWithin uid).symm.trans (der.derivWithin uid)
  exact ⟨by linarith only [value],by linarith only [eq]⟩

/-- Exact value and velocity identities on the actual shifted-flow
inverse of the same numerical target. Its stage rates are those
certified by actual_hermite_stage_rates. -/
theorem actual_hermite_stage_base_readback {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h B C Cx Cl Kmesh Kflow L Yd Pd : ℝ}
    {p q : Plane} {target : ℝ→ℝ}
    (valid : U.valid) (region : U.stageRegion=ball 0 d) (B1 : 1≤B)
    (ord : orderTwo T) (rows : RowBound (oriented T w).1 B)
    (faces : HermiteMixedFaces T U d r h B)
    (geom : ActualFlowComparatorGeometry U f w r)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target)
    (rates : let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
      HermiteStageRates (oriented T w) (Icc U.Llo U.Lhi) L (-(h*r)) B
        (hermiteRadiusWeight m L) (hermiteInputVelocityBudget U B Kflow Cl Kmesh r m L) m Yd Pd) :
    let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
    m.y L-m.x L=-(h*r)*(1/2-m.g L+hermiteStageMean (oriented T w) (-(h*r)) m L) ∧
    m.vy-m.vx=-(h*r)*(-m.vg+Yd) := by
  let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
  have uid := uniqueDiffOn_Icc valid.2.1 L edge.targetRoom.2
  have dy : HasDerivWithinAt m.y m.vy (Icc U.Llo U.Lhi) L :=
    edge.targetDerivative.1.hasDerivWithinAt.div_const r
  have germ := actual_hermite_step_germ valid region B1 ord rows faces geom cells inverse edge
  exact hermite_stage_base_readback uid dy germ rates

/-- Differentiate the actual common-target residual germ and compare
it with the R27 physical column by uniqueness, not by replacing the
nonlinear numerical derivative with continuous transport. -/
theorem hermite_stage_column_readback {n : ℕ} {T : Table n} {I : Set ℝ} {L t B R E Yd Pd dc : ℝ}
    {m : HermiteInputMotion} {res targetHeight : ℝ→ℝ} {j : InnerComparatorColumns}
    (uid : UniqueDiffWithinAt ℝ I L)
    (sourceColumn : 2*m.x L*m.vx+m.vg=j.p (m.x L)*m.vx+j.Q (m.x L))
    (tarD : HasDerivWithinAt targetHeight (j.p (m.y L)*m.vy+j.Q (m.y L)) I L)
    (resD : HasDerivWithinAt res dc I L)
    (germ : HermiteStepGerm I L m (hermiteStageOutput T t m) res targetHeight)
    (rates : HermiteStageRates T I L t B R E m Yd Pd) :
    dc=j.p (m.x L)*m.vx+j.Q (m.x L)+t*(m.vx-m.vl)+t^2*(-m.vg/2+Pd)-
      (j.p (m.y L)*m.vy+j.Q (m.y L)) := by
  have dr := (rates.heightDerivative.sub tarD).congr_of_eventuallyEq germ.residualGerm germ.residualAt
  have eq := (resD.derivWithin uid).symm.trans (dr.derivWithin uid)
  rw [sourceColumn] at eq
  exact eq

/-- The entire literal R27 column on the actual two-source edge is
the joint inner expression with the true moving stage and target
velocities. The original physical parameter direction is untouched. -/
theorem actual_hermite_stage_column_readback {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h B C Cx Cl Kmesh Kflow L Yd Pd : ℝ}
    {p q : Plane} {target : ℝ→ℝ}
    (valid : U.valid) (region : U.stageRegion=ball 0 d) (B1 : 1≤B)
    (ord : orderTwo T) (rows : RowBound (oriented T w).1 B)
    (faces : HermiteMixedFaces T U d r h B)
    (geom : ActualFlowComparatorGeometry U f w r)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target)
    (rates : let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
      HermiteStageRates (oriented T w) (Icc U.Llo U.Lhi) L (-(h*r)) B
        (hermiteRadiusWeight m L) (hermiteInputVelocityBudget U B Kflow Cl Kmesh r m L) m Yd Pd) :
    let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
    let j := innerComparatorColumns U f w r L
    actualHermiteResidualColumn (ρ:=ρ) T U f w d r h L target=
      j.p (m.x L)*m.vx+j.Q (m.x L)+(-(h*r))*(m.vx-m.vl)+(-(h*r))^2*(-m.vg/2+Pd)-
        (j.p (m.y L)*m.vy+j.Q (m.y L)) := by
  let m := actualHermiteInputMotion (ρ:=ρ) T U f w d r h L target
  let j := innerComparatorColumns U f w r L
  have uid := uniqueDiffOn_Icc valid.2.1 L edge.targetRoom.2
  have sourceColumn : 2*m.x L*m.vx+m.vg=j.p (m.x L)*m.vx+j.Q (m.x L) := by
    have e : m.vg=(j.p (m.x L)-2*m.x L)*m.vx+j.Q (m.x L) := rfl
    rw [e]
    ring
  have tarD := actual_hermite_target_height_derivative valid faces.radius.1 geom edge
  have resD := actual_hermite_residual_column_derivative geom cells inverse edge
  have germ := actual_hermite_step_germ valid region B1 ord rows faces geom cells inverse edge
  exact hermite_stage_column_readback uid sourceColumn tarD resD germ rates

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
