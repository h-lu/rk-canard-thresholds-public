module
public import RKPilot.GeneralTableau.MatchedCommonHermiteMixedCancellation
import all RKPilot.GeneralTableau.MatchedCommonActualHermiteResidual
import all RKPilot.GeneralTableau.MatchedCommonShiftedFlowReference
import all RKPilot.GeneralTableau.MatchedCommonComparatorSlopeDetuning

/-! R31. The total differentiated Hermite remainder on the actual
common-target two-source edge. The inner-stage germ is identified
with the original continued physical RK branch on a neighbourhood
within the admitted detuning interval, not just at one value. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit
open A06 FoldResidual NumericRoot.Sharp
open scoped Topology ContDiff BigOperators
noncomputable section

/-- Exact rescaling of the R27 continuous column combination along
a moving physical radius. No estimate of the moving derivative is
substituted for the genuine fixed-abscissa detuning column. -/
theorem actual_inner_comparator_moving_height {U : Uniform} {f : Selection} {w : Wing}
    {r L du : ℝ} {u : ℝ→ℝ}
    (valid : U.valid) (rp : 0<r) (geom : ActualFlowComparatorGeometry U f w r)
    (atL : (u L,L)∈comparatorRectangle U)
    (near : ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,(u l,l)∈comparatorRectangle U)
    (der : HasDerivWithinAt u du (Icc U.Llo U.Lhi) L) :
    let j := innerComparatorColumns U f w r L
    HasDerivWithinAt (fun l=>orientedFlowHeight f w (u l,l)/r^2)
      (j.p (u L/r)*(du/r)+j.Q (u L/r)) (Icc U.Llo U.Lhi) L := by
  let I := Icc U.Llo U.Lhi
  let D := comparatorRectangle U
  let s := I∩{l | (u l,l)∈D}
  let j := innerComparatorColumns U f w r L
  have h := (actual_flow_comparator_joint geom atL).comp_hasDerivWithinAt L
    ((der.mono (inter_subset_left)).prodMk (hasDerivAt_id' L).hasDerivWithinAt)
    (f:=fun l : ℝ=>(u l,l)) (s:=s) (fun l hl=>hl.2)
  have d := h.div_const (r^2)
  have same : s=ᶠ[𝓝 L] I := by
    have e := eventually_nhdsWithin_iff.mp near
    filter_upwards [e] with l hyp
    exact ⟨fun h=>h.1,fun h=>⟨h,hyp h⟩⟩
  have eq : r*(u L/r)=u L := by field_simp [rp.ne']
  have hu : u L/r∈Icc 0 (U.δ/r) :=
    ⟨div_nonneg atL.1.1 rp.le,div_le_div_of_nonneg_right atL.1.2 rp.le⟩
  have pe := (actual_inner_comparator_derivatives valid rp atL.2 geom).physical _ hu |>.2.1
  rw [comparatorColumns_apply,mul_one] at d
  have read : j.p (u L/r)*(du/r)+j.Q (u L/r)=
      (comparatorFlowSlope f w r (u L,L)*du+comparatorFlowDetuning U f w (u L,L))/r^2 := by
    rw [pe,eq]
    change comparatorFlowSlope f w r (u L,L)/r*(du/r)+
      comparatorFlowDetuning U f w (r*(u L/r),L)/r^2=_
    rw [eq]
    field_simp [rp.ne']
  dsimp only
  rw [read]
  exact d.congr_set same

/-- Independent smallness conditions for the same inner/physical
continued branch. They are only upper faces, never h << r. -/
structure HermiteMixedFaces {n : ℕ} (T : Table n) (U : Uniform)
    (d r h B : ℝ) : Prop where
  radius : r∈Ioc 0 (1:ℝ)
  step : h∈Ioc 0 (1:ℝ)
  parameter : r*detuningWidth U<1
  envelope : actualExcessBudget U*(r^2+r*detuningWidth U)≤1/8
  shift : |heightShift T| *(h*r)^2≤1/16
  tube : r*(1+2*U.δ)≤d/2
  stage : h*B^2*(r+2*U.δ)≤1/32
  launch : 5*(h*r^2)≤U.δ/16

set_option maxHeartbeats 3000000 in
/-- The exact inner residual and both stage output functions on the
real moving comparator-source germ. The same numerical target appears
on the right of the base equality. -/
theorem actual_aligned_inner_step_germ {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h B C Cx Cl Kmesh L : ℝ}
    {p q : Plane} {target : ℝ→ℝ}
    (valid : U.valid) (region : U.stageRegion=ball 0 d) (B1 : 1≤B)
    (rows : RowBound (oriented T w).1 B)
    (faces : HermiteMixedFaces T U d r h B)
    (geom : ActualFlowComparatorGeometry U f w r)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target) :
    let I := Icc U.Llo U.Lhi
    let H := h*r
    let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (target l,l)
    let x := fun l=>ξ l/r
    let y := fun l=>target l/r
    let v := fun l=>actualFlowExcess f w r l (x l)
    let O := fun l=>out (oriented T w) 0 (outward w*r*l) (-H,x l,v l+heightShift T*H^2)
    let R := fun l=>dividedAlignedResidual (ρ:=ρ) T f w d r h l (ξ l) (target l)
    let Y := fun l=>orientedFlowHeight f w (target l,l)/r^2+heightShift T*H^2
    ((fun l=>(O l).1)=ᶠ[𝓝[I] L] y) ∧ (O L).1=y L ∧
    (R=ᶠ[𝓝[I] L] fun l=>(O l).2-Y l) ∧ R L=(O L).2-Y L := by
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (target l,l)
  let x := fun l=>ξ l/r
  let y := fun l=>target l/r
  let v := fun l=>actualFlowExcess f w r l (x l)
  let O := fun l=>out (oriented T w) 0 (outward w*r*l) (-H,x l,v l+heightShift T*H^2)
  let R := fun l=>dividedAlignedResidual (ρ:=ρ) T f w d r h l (ξ l) (target l)
  let Y := fun l=>orientedFlowHeight f w (target l,l)/r^2+heightShift T*H^2
  have rp := faces.radius.1
  have hp := faces.step.1
  have ap := (actual_excess_budget_pos valid).le
  have atL : (target L,L)∈comparatorTargetRectangle U := by rw [edge.targetAt]; exact edge.targetRoom
  have read (l : ℝ) (hl : (target l,l)∈comparatorTargetRectangle U) :
      (O l).1=y l ∧ R l=(O l).2-Y l := by
    have spec := inverse.source (target l,l) hl
    change ξ l∈Ioo 0 U.δ ∧ shiftedFlowBase (ρ:=ρ) T f w d r h (ξ l,l)=target l ∧
      ξ l-target l∈Icc (h*r^2/64) (5*(h*r^2)) ∧ _ at spec
    have xmem : x l∈Icc 0 (U.δ/r) := ⟨div_nonneg spec.1.1.le rp.le,div_le_div_of_nonneg_right spec.1.2.le rp.le⟩
    have xbuf : ξ l≤15*U.δ/16 := by linarith only [spec.2.2.1.2,hl.1.2,faces.launch]
    have xroom : x l≤15*(U.δ/r)/16 := by
      unfold x
      apply (div_le_iff₀ rp).mpr
      have e : 15*(U.δ/r)/16*r=15*U.δ/16 := by field_simp [rp.ne']
      rwa [e]
    have env := actual_excess_buffer_bound valid rp hl.2 geom xmem.1 xroom
    change |v l|+|outward w*r*l|≤_ at env
    have bound : |v l|+|outward w*r*l|≤1/8 := env.trans
      ((mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left (detuning_le_width hl.2) rp.le]) ap).trans faces.envelope)
    have Wsmall : |v l+heightShift T*H^2|<1/4 := by
      have e := abs_add_le (v l) (heightShift T*H^2)
      rw [abs_mul,abs_of_nonneg (sq_nonneg H)] at e
      linarith only [bound,faces.shift,e,abs_nonneg (outward w*r*l)]
    have parameter : |outward w*r*l|≤1 := by
      rw [abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos rp]
      exact (mul_le_mul_of_nonneg_left (detuning_le_width hl.2) rp.le).trans faces.parameter.le
    have sm : H*B^2*(1+2*x l)≤1/32 := by
      have e : H*B^2*(1+2*x l)=h*B^2*(r+2*ξ l) := by unfold H x; field_simp [rp.ne']
      rw [e]
      exact (mul_le_mul_of_nonneg_left (by linarith only [spec.1.2]) (by positivity : 0≤h*B^2)).trans faces.stage
    have mem : (ξ l,l)∈comparatorRectangle U := ⟨Ioo_subset_Icc_self spec.1,hl.2⟩
    have room := inverse.projected.room (ξ l,l) mem
    have physical := actual_shifted_inner_branch (ρ:=ρ) (T:=T) valid rp faces.radius.2 hp B1 region rows parameter
      (Ioo_subset_Icc_self spec.1) room faces.tube sm Wsmall
      (cells.branchLaw w l hl.2 _ room.le)
    change cell T (canonicalDatum ρ) w d (r^2) h (shiftedFlowInput T f w r h (ξ l,l),l)=
      (r*(O l).1,r^2*(O l).2) at physical
    have base := spec.2.1
    unfold shiftedFlowBase at base
    rw [physical] at base
    change r*(O l).1=target l at base
    refine ⟨(eq_div_iff rp.ne').mpr (by linarith only [base]),?_⟩
    unfold R dividedAlignedResidual
    rw [physical]
    unfold Y shiftedFlowHeight H
    dsimp only
    field_simp [rp.ne']
  have near : ∀ᶠ l in 𝓝[I] L,(O l).1=y l ∧ R l=(O l).2-Y l :=
    edge.targetGerm.mono (fun l hl=>read l hl)
  have val := read L atL
  exact ⟨near.mono fun l hh=>hh.1,val.1,near.mono fun l hh=>hh.2,val.2⟩

set_option maxHeartbeats 2000000 in
/-- The actual target-height derivative has the required cubic
mixed Taylor remainder. Its Taylor expansion contains the *target*
velocity, and the source derivative and R27 exact column law are
retained alongside it. This is the continuous-comparator term of
the full differentiated residual, not yet that full residual. -/
theorem actual_aligned_mixed_flow_taylor {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h C Cx Cl Kmesh Kflow L : ℝ}
    {p q : Plane} {target : ℝ→ℝ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target) :
    let I := Icc U.Llo U.Lhi
    let H := h*r
    let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (target l,l)
    let x := ξ L/r
    let y := target L/r
    let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) (comparatorRectangle U) (ξ L,L)
    let v := (deriv target L-A (0,1))/A (1,0)
    let vx := v/r
    let vy := deriv target L/r
    let j := innerComparatorColumns U f w r L
    let Δ := y-x
    let Bf := mixedFlowColumnBudget U Kflow
    AlignedResidualDerivative (ρ:=ρ) T U f w d r h L target ∧
    HasDerivWithinAt (fun l=>orientedFlowHeight f w (ξ l,l)/r^2)
      (j.p x*vx+j.Q x) I L ∧
    HasDerivWithinAt (fun l=>orientedFlowHeight f w (target l,l)/r^2)
      (j.p y*vy+j.Q y) I L ∧
    |j.p y*vy+j.Q y-(j.p x+j.b x*Δ+j.c x*Δ^2/2)*vy-
        (j.Q x+j.Q₁ x*Δ+j.Q₂ x*Δ^2/2)|≤
      20000000*Bf^4*(Kmesh+1)*H^3*r*(1+x)^5 := by
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (target l,l)
  let x := ξ L/r
  let y := target L/r
  let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) (comparatorRectangle U) (ξ L,L)
  let v := (deriv target L-A (0,1))/A (1,0)
  let vx := v/r
  let vy := deriv target L/r
  let j := innerComparatorColumns U f w r L
  let Δ := y-x
  let Bf := mixedFlowColumnBudget U Kflow
  have hl := edge.targetRoom.2
  have atTarget : (target L,L)∈comparatorTargetRectangle U := by rw [edge.targetAt]; exact edge.targetRoom
  have spec := inverse.source (target L,L) atTarget
  change ξ L∈Ioo 0 U.δ ∧ shiftedFlowBase (ρ:=ρ) T f w d r h (ξ L,L)=target L ∧
    ξ L-target L∈Icc (h*r^2/64) (5*(h*r^2)) ∧ _ at spec
  have hx : x∈Icc 0 (U.δ/r) := ⟨div_nonneg spec.1.1.le rp.le,div_le_div_of_nonneg_right spec.1.2.le rp.le⟩
  have x0 := hx.1
  have yx : target L≤ξ L := by linarith only [spec.2.2.1.1,mul_pos hp (sq_pos_of_pos rp)]
  have hy : y∈Icc 0 x := ⟨div_nonneg atTarget.1.1 rp.le,div_le_div_of_nonneg_right yx rp.le⟩
  have ΔB : |Δ|≤5*H := by
    unfold Δ
    rw [abs_of_nonpos (sub_nonpos.mpr hy.2)]
    change -(target L/r-ξ L/r)≤5*(h*r)
    rw [←sub_div,←neg_div,neg_sub,div_le_iff₀ rp]
    nlinarith only [spec.2.2.1.2]
  have sourceRect : (ξ L,L)∈comparatorRectangle U := ⟨Ioo_subset_Icc_self spec.1,hl⟩
  have targetRect : (target L,L)∈comparatorRectangle U :=
    ⟨⟨atTarget.1.1,by linarith only [atTarget.1.2,valid.1]⟩,hl⟩
  have nearξ : ∀ᶠ l in 𝓝[I] L,(ξ l,l)∈comparatorRectangle U := by
    filter_upwards [edge.targetGerm] with l hl
    exact ⟨Ioo_subset_Icc_self (inverse.source (target l,l) hl).1,hl.2⟩
  have neart : ∀ᶠ l in 𝓝[I] L,(target l,l)∈comparatorRectangle U := by
    filter_upwards [edge.targetGerm] with l hl
    exact ⟨⟨hl.1.1,by linarith only [hl.1.2,valid.1]⟩,hl.2⟩
  have srcD := actual_inner_comparator_moving_height valid rp geom sourceRect nearξ edge.derivative.1
  have dstD := actual_inner_comparator_moving_height valid rp geom targetRect neart edge.targetDerivative.1.hasDerivWithinAt
  have vyB : |vy|≤Kmesh*r*(1+x) := by
    unfold vy
    rw [abs_div,abs_of_pos rp,div_le_iff₀ rp]
    have e := edge.targetDerivative.2
    rw [←edge.targetAt] at e
    have f : r*x=ξ L := by unfold x; field_simp [rp.ne']
    have c := mul_le_mul_of_nonneg_left yx (show 0≤Kmesh*r by positivity)
    rw [←f] at c
    nlinarith only [e,c,mul_nonneg Km0 (sq_nonneg r)]
  have tp := actual_inner_comparator_mixed_taylor (U:=U) (f:=f) (w:=w) (r:=r) (L:=L) (Kflow:=Kflow) (x:=x) (y:=y)
    valid rp r1 Kf0 hl hx hy geom param
  have Bf0 : 0≤Bf := by unfold Bf mixedFlowColumnBudget; have := detuningWidth_nonneg U; positivity
  have X1 : 1≤1+x := by linarith only [x0]
  have W0 : 0≤Bf*(1+x) := by positivity
  have pB : |j.p y-j.p x-j.b x*Δ-j.c x*Δ^2/2|≤20000000*Bf^4*(1+x)^4*H^3 := calc
    _≤160000*(Bf*(1+x))^4*|Δ|^3 := tp.1
    _≤160000*(Bf*(1+x))^4*(5*H)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg Δ) ΔB 3) (by positivity)
    _=_ := by ring
  have qB : |j.Q y-j.Q x-j.Q₁ x*Δ-j.Q₂ x*Δ^2/2|≤20000000*Bf^4*r*(1+x)^3*H^3 := calc
    _≤160000*Bf*r*(Bf*(1+x))^3*|Δ|^3 := tp.2
    _≤160000*Bf*r*(Bf*(1+x))^3*(5*H)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg Δ) ΔB 3) (by positivity)
    _=_ := by ring
  let ep := j.p y-j.p x-j.b x*Δ-j.c x*Δ^2/2
  let eq := j.Q y-j.Q x-j.Q₁ x*Δ-j.Q₂ x*Δ^2/2
  have e1 := mul_le_mul pB vyB (abs_nonneg _) (by positivity : 0≤20000000*Bf^4*(1+x)^4*H^3)
  have e2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ X1 (by decide : 3≤5))
    (show 0≤20000000*Bf^4*r*H^3 by positivity)
  have algebra : j.p y*vy+j.Q y-(j.p x+j.b x*Δ+j.c x*Δ^2/2)*vy-
      (j.Q x+j.Q₁ x*Δ+j.Q₂ x*Δ^2/2)=ep*vy+eq := by unfold ep eq; ring
  refine ⟨actual_aligned_residual_derivative geom cells inverse edge,srcD,dstD,?_⟩
  rw [algebra]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  change |ep| *|vy|+|eq|≤_
  nlinarith only [e1,e2,qB]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
