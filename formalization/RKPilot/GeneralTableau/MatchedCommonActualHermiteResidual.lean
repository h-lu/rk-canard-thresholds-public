module
public import RKPilot.GeneralTableau.MatchedCommonHermiteFlowProfile
public import RKPilot.GeneralTableau.MatchedCommonHermiteStage
import all RKPilot.GeneralTableau.MatchedCommonShiftedFlowAlignedSource
import all RKPilot.GeneralTableau.BridgeDetuningTransport
import all RKPilot.GeneralTableau.CommonGeometryShield
import all RKPilot.DividedFoldBranch

/-! R29. The Hermite expansion at the actual aligned inverse source.
The inner calculation is read back through the original continued
physical RK branch, on its original ball and at its actual output
abscissa. The parabola is only a subtracted expansion coefficient. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar NumericRoot.Sharp
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit
open A06 FoldResidual
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

theorem canonical_radius_coefficient (ρ : Radii) (a b z : ℝ) :
    Fold.q10 (canonicalDatum ρ).1 a b z=0 := by
  simp [canonicalDatum,Fold.q10]

set_option maxHeartbeats 2500000 in
/-- Read the actual physical output in inner coordinates. The full
zero-step continuation, including its stage isolations, fits in the
original physical stage ball; it is not just a root of the endpoint rows. -/
theorem actual_shifted_inner_branch {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h L ξ B : ℝ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (B1 : 1≤B)
    (region : U.stageRegion=ball 0 d)
    (rows : A06.RowBound (oriented T w).1 B)
    (hl : |outward w*r*L|≤1)
    (hx : ξ∈Icc 0 U.δ)
    (room : ‖shiftedFlowInput T f w r h (ξ,L)‖<d/2)
    (tubeRoom : r*(1+2*U.δ)≤d/2)
    (small : (h*r)*B^2*(1+2*(ξ/r))≤1/32)
    (height : |actualFlowExcess f w r L (ξ/r)+heightShift T*(h*r)^2|<1/4)
    (law : ∀ y, branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*L)) U.stageRegion w.sign h
        (frame w (shiftedFlowInput T f w r h (ξ,L))) y ↔
      y=frame w (cell T (canonicalDatum ρ) w d (r^2) h (shiftedFlowInput T f w r h (ξ,L),L))) :
    let x := ξ/r
    let H := h*r
    let W := actualFlowExcess f w r L x+heightShift T*H^2
    let O := A06.out (oriented T w) 0 (outward w*r*L) (-H,x,W)
    cell T (canonicalDatum ρ) w d (r^2) h (shiftedFlowInput T f w r h (ξ,L),L)=(r*O.1,r^2*O.2) := by
  let x := ξ/r
  let H := h*r
  let W := actualFlowExcess f w r L x+heightShift T*H^2
  let l := outward w*r*L
  let TT := oriented T w
  let O := A06.out TT 0 l (-H,x,W)
  let p := shiftedFlowInput T f w r h (ξ,L)
  let base := (x,A05.graph 0 W x)
  have B0 := zero_le_one.trans B1
  have Hpos : 0<H := mul_pos hp rp
  have x0 : 0≤x := div_nonneg hx.1 rp.le
  have rx : r*x=ξ := by unfold x; field_simp [rp.ne']
  have H0 := Hpos.le
  have sg : outward w=-1 ∨ outward w=1 := by cases w <;> simp [outward]
  have time : w.sign= -outward w := by cases w <;> norm_num [Wing.sign,outward]
  have bscale : scale (outward w) r base=frame w p := by
    apply Prod.ext
    · change outward w*r*x=outward w*ξ
      rw [mul_assoc,rx]
    · change r^2*(x^2+0*x-1/2+W)=(p).2
      unfold W actualFlowExcess p shiftedFlowInput shiftedFlowHeight H
      dsimp only
      rw [rx]
      field_simp [rp.ne']; ring
  have domain (τ : ℝ) (hτ : τ∈Icc 0 H) : ((-1)*τ,x,W)∈A06.domain B 0 := by
    refine ⟨?_,height⟩
    change |(-1)*τ| *B*(1+|2*x+0|)<1/16
    rw [neg_one_mul,abs_neg,abs_of_nonneg hτ.1,add_zero,abs_of_nonneg (by positivity : 0≤2*x)]
    have e := mul_le_mul_of_nonneg_right hτ.2 (show 0≤B*(1+2*x) by positivity)
    have b := mul_le_mul_of_nonneg_right (show B≤B^2 by nlinarith only [mul_le_mul_of_nonneg_right B1 B0])
      (show 0≤H*(1+2*x) by positivity)
    change H*B^2*(1+2*x)≤1/32 at small
    nlinarith only [e,b,small]
  have inner : branch TT (A05.field 0 l) (stageTube 0 x W) (-1) H base O := by
    simpa only [neg_one_mul] using (continued_branch TT B0 rows hl H0 domain)
  have phys := physical_branch ρ TT sg rp (c:=0) (L:=L) (h:=h) (D:=stageTube 0 x W) (q:=base) (y:=O)
    (by simpa only [mul_zero] using inner)
  have field : vector (A05.datum ρ 0) (r^2) (r^2*L)=vector (canonicalDatum ρ) (r^2) (r^2*L) := by
    funext q
    simp [A05.datum_vector,canonical_vector]
  rw [field,←time,bscale] at phys
  have subset : scale (outward w) r '' stageTube 0 x W⊆U.stageRegion := by
    rintro v ⟨q,hq,rfl⟩
    have hx' : |q.1-x|<1 := hq.1
    have hy' : |q.2-(A05.graph 0 W x)-(2*x)*(q.1-x)|<1 := by
      simpa only [add_zero] using hq.2
    let Δ := scale (outward w) r q-scale (outward w) r base
    have dx : |Δ.1|≤r := by
      change |outward w*r*q.1-outward w*r*x|≤r
      rw [show outward w*r*q.1-outward w*r*x=outward w*r*(q.1-x) by ring,abs_mul,abs_mul,
        outward_abs,one_mul,abs_of_pos rp]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hx'.le rp.le
    have dy : |Δ.2|≤r*(1+2*U.δ) := by
      have sum := abs_add_le (q.2-A05.graph 0 W x-2*x*(q.1-x)) (2*x*(q.1-x))
      have b : |q.2-A05.graph 0 W x|≤1+2*x := by
        rw [show q.2-A05.graph 0 W x-2*x*(q.1-x)+2*x*(q.1-x)=q.2-A05.graph 0 W x by ring,abs_mul,
          abs_of_nonneg (show 0≤2*x by positivity)] at sum
        nlinarith only [sum,hy',mul_le_mul_of_nonneg_left hx'.le (show 0≤2*x by positivity)]
      change |r^2*q.2-r^2*A05.graph 0 W x|≤_
      rw [←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg r)]
      have c := mul_le_mul_of_nonneg_left b (sq_nonneg r)
      have d := mul_le_mul_of_nonneg_left hx.2 rp.le
      have e := mul_le_mul_of_nonneg_left r1 rp.le
      nlinarith only [c,d,e,congrArg (fun a : ℝ=>2*r*a) rx]
    have bound : ‖Δ‖≤d/2 := (norm_prod_le_iff.mpr ⟨dx.trans
      (tubeRoom.trans' (by nlinarith only [mul_nonneg rp.le valid.1.le])),dy.trans tubeRoom⟩)
    rw [region,mem_ball_zero_iff]
    have baseRoom : ‖scale (outward w) r base‖<d/2 := by
      rw [bscale,frame_norm_single]; exact room
    have t := norm_le_norm_sub_add (scale (outward w) r q) (scale (outward w) r base)
    linarith only [t,bound,baseRoom]
  have link := (law _).mp (CommonGeometry.branch_mono subset phys)
  apply Prod.ext
  · have e := congrArg Prod.fst link
    cases w <;> simp only [frame,OverlapOrbit.radius,outward,scale_apply,A05.physicalPoint] at e <;> linarith only [e]
  · exact (congrArg Prod.snd link).symm

/-- Combine exact signed-stage coefficients with the value, curvature and
Taylor balances of a flow graph on the actual source-target interval.
Here the caller uses `actual_excess_segment_taylor`; the step is the
selected inner RK branch which the preceding lemma identifies physically. -/
private theorem hermite_residual_from_taylor {n : ℕ} {T : Table n}
    {B H x y l η Pmax : ℝ} {g : ℝ→ℝ}
    (o : orderTwo T) (B1 : 1≤B) (rows : A06.RowBound T.1 B)
    (weights : ∑ i, |T.2.1 i|≤B) (Hp : 0<H) (H1 : H≤1)
    (hx : 0<x) (hy : y∈Icc 0 x) (mesh : x-y≤5*H)
    (parameter : |l|≤1) (ηsmall : η≤1/4) (Pmax1 : 1≤Pmax) (smallp : 4*(1+2*x)*η≤Pmax)
    (small : H*B^2*(1+2*x)≤1/32)
    (shifted : |g x+FoldResidual.shift T*H^2|<1/4)
    (value : ∀ u∈Icc y x, |g u|+|l|≤η)
    (target : (A06.out T 0 l (-H,x,g x+FoldResidual.shift T*H^2)).1=y)
    (Taylor : let p := deriv g x
      let b := iteratedDeriv 2 g x
      let R := 1+2*x
      (1/2-g x)*p=2*x*g x-l ∧
      (1/2-g x)*(2+b)-(2*x+p)*p=1 ∧
      |p|≤4*R*η ∧ |2+b|≤8*Pmax^2*R ∧
      |g y-g x-p*(y-x)-b*(y-x)^2/2|≤512*Pmax^2*R^3*η*|y-x|^3) :
    |(A06.out T 0 l (-H,x,g x+FoldResidual.shift T*H^2)).2 -
      A05.graph 0 (g y+FoldResidual.shift T*H^2) y -
      H^4*FoldResidual.gamma T*FoldResidual.hermite x| ≤
      70000*B^7*Pmax^2*H^3*(1+2*x)^3*(η+H^2) := by
  let t := -H
  let a := 1/2-g x
  let m := 2*x
  let d := l-m*g x
  let R := 1+2*x
  let U := mean T (row T.1 (mode T))
  let p := deriv g x
  let b₂ := iteratedDeriv 2 g x
  let O := out T 0 l (-H,x,g x+shift T*H^2)
  let E := η+H^2
  let F := η+H^2
  let G := g y-g x-p*(y-x)-b₂*(y-x)^2/2
  have H0 := Hp.le
  have R1 : 1 ≤ R := by dsimp [R]; linarith only [hx]
  have R0 := zero_le_one.trans R1
  have wx : 1+|2*x|≤R := by unfold R; rw [abs_of_nonneg (by positivity : 0≤2*x)]
  have vx := value x ⟨hy.2,le_rfl⟩
  have signedSmall : |t| *B^2*R≤1/32 := by unfold t; rw [abs_neg,abs_of_nonneg H0]; exact small
  have t2 : t^2 = H^2 := by dsimp [t]; ring
  obtain ⟨Y,P,Xout,Yout,Y₀,Y₁,P₁,Y₃⟩ := uniform_shifted_output_rates o B1 rows weights parameter
    (show |g x|≤1/4 by linarith only [vx,ηsmall,abs_nonneg l]) (t := t) (by rw [t2]; exact shifted) vx wx signedSmall
  change (out T 0 l (t,x,g x+shift T*t^2)).1 = x+t*(a+Y) at Xout
  change (out T 0 l (t,x,g x+shift T*t^2)).2 = _ at Yout
  rw [t2] at Xout Yout
  have dx : y-x=t*(a+Y) := by linarith only [Xout,target]
  have dy : O.2=A05.graph 0 (g x+shift T*H^2) x+t*(x-l)+H^2*(a/2+P) := Yout.trans (by ring)
  have abs_t : |t| = H := by simp [t,abs_of_nonneg H0]
  change |Y| ≤ 60*B^6*|t| *R*(η+t^2) at Y₁
  change |P-t^2*U| ≤ 60*B^7*|t| *R*(η+t^2) at P₁
  change |Y-t*d/2-t^3*m*U| ≤ 111*B^7*t^2*R^2*(η+t^2) at Y₃
  rw [abs_t,t2] at Y₁ P₁
  rw [t2] at Y₃
  obtain ⟨tangent,second,pη,bR,err⟩ := Taylor
  have balance : (m+p)*a = x-l := by dsimp [m,p,a]; linarith only [tangent]
  have pd : a*p = -d := by dsimp [a,p,d,m]; linarith only [tangent]
  
  change a*(2+b₂)-(m+p)*p = 1 at second
  have cancel : a/2-(1+b₂/2)*a^2 = (m+p)*d/2 := by
    linear_combination -(a/2)*second - ((m+p)/2)*pd
  
  change |p| ≤ 4*R*η at pη
  have curvature : |1+b₂/2| ≤ 4*Pmax^2*R := by
    rw [show 1+b₂/2 = (2+b₂)/2 by ring,abs_div]
    norm_num
    linarith only [bR]
  have delta : |y-x| ≤ 5*H := by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hy.2)]; exact mesh
  have η0 : 0 ≤ η := by linarith only [vx,abs_nonneg (g x),abs_nonneg l]
  have ge : |G| ≤ 64000*Pmax^2*R^3*η*H^3 := err.trans (by have e := pow_le_pow_left₀ (abs_nonneg (y-x)) delta 3; nlinarith only [mul_le_mul_of_nonneg_left e (show 0≤512*Pmax^2*R^3*η by positivity)])
  have Rm : |m| ≤ R := by dsimp [m]; linarith only [wx]
  have Pmax0 := zero_le_one.trans Pmax1
  have Pmax2 : 1≤Pmax^2 := one_le_pow₀ Pmax1
  have Rp : |m+p| ≤ Pmax*R := (abs_add_le ..).trans (by
    have a := mul_le_mul_of_nonneg_right Pmax1 (abs_nonneg m)
    have b := mul_le_mul_of_nonneg_left wx Pmax0
    change |m|+|p|≤Pmax*R
    linarith only [a,b,pη,smallp])
  have a1 : |a| ≤ 1 := (abs_sub ..).trans (by norm_num; linarith only [vx,ηsmall,abs_nonneg l])
  have aY : |2*a+Y| ≤ 5*B := (abs_add_le ..).trans (by rw [abs_mul]; norm_num; linarith only [a1,Y₀,B1])
  have U2 : |U|≤2*B^5 := uniform_hermite_coefficient o B1 rows weights
  let e₁ := -(m+p)*t*(Y-t*d/2-t^3*m*U)
  let e₂ := t^2*(P-t^2*U)
  let e₃ := t^2*(1+b₂/2)*(2*a+Y)*Y
  let e₄ := t^4*p*m*U
  have algebra : O.2-A05.graph 0 (g y+shift T*H^2) y-H^4*gamma T*hermite x =
      e₁+e₂-e₃-e₄-G := by
    rw [dy,← balance,← t2,show H^4 = t^4 by dsimp [t]; ring]
    dsimp only [A05.graph,hermite,e₁,e₂,e₃,e₄,G]
    rw [show gamma T = -4*U from rfl]
    rw [show y = x+t*(a+Y) by linarith only [dx]]
    dsimp only [m] at cancel ⊢
    linear_combination t^2*cancel
  have ηF : η ≤ F := by dsimp [F]; linarith only [sq_nonneg H]
  have F0 := η0.trans ηF
  have R23 : R^2 ≤ R^3 := by simpa only [pow_succ R 2,mul_one] using
    mul_le_mul_of_nonneg_left R1 (sq_nonneg R)
  have R13 : R ≤ R^3 := (by simpa only [pow_two,mul_one] using
    mul_le_mul_of_nonneg_left R1 R0 : R ≤ R^2).trans R23
  let M := B^7*Pmax^2*H^3*R^3*F
  have b₁ : |e₁| ≤ 111*M := calc
    _ = |m+p| *H*|Y-t*d/2-t^3*m*U| := by simp only [e₁,abs_mul,abs_neg,abs_t]
    _ ≤ (Pmax*R)*H*(111*B^7*H^2*R^2*F) := by gcongr
    _≤(Pmax^2*R)*H*(111*B^7*H^2*R^2*F) := by gcongr; simpa only [pow_one] using pow_le_pow_right₀ Pmax1 (by decide : 1≤2)
    _ = _ := by dsimp [M]; ring
  have b₂' : |e₂| ≤ 60*M := calc
    _ = H^2*|P-H^2*U| := by simp only [e₂,t2,abs_mul,abs_of_nonneg (sq_nonneg H)]
    _ ≤ H^2*(60*B^7*H*R^3*F) := by gcongr; exact P₁.trans (by gcongr)
    _≤H^2*(60*B^7*Pmax^2*H*R^3*F) := by
      have b := mul_le_mul_of_nonneg_left Pmax2 (show 0≤H^2*(60*B^7*H*R^3*F) by positivity)
      linarith only [b]
    _ = _ := by dsimp [M]; ring
  have b₃ : |e₃| ≤ 1200*M := calc
    _ = H^2*|1+b₂/2| *|2*a+Y| *|Y| := by simp only [e₃,t2,abs_mul,abs_of_nonneg (sq_nonneg H)]
    _ ≤ H^2*(4*Pmax^2*R)*(5*B)*(60*B^6*H*R*F) := by gcongr
    _ = 1200*B^7*Pmax^2*H^3*R^2*F := by ring
    _ ≤ 1200*B^7*Pmax^2*H^3*R^3*F := by gcongr
    _ = _ := by dsimp [M]; ring
  have b₄ : |e₄| ≤ 8*M := calc
    _ = H^3*|t| *|p| *|m| *|U| := by simp only [e₄,abs_mul,abs_pow,abs_t]; ring
    _ ≤ H^3*1*(4*R*F)*R*(2*B^5) := by rw [abs_t]; gcongr; exact pη.trans (by gcongr)
    _ = 8*B^5*H^3*R^2*F := by ring
    _ ≤ 8*B^7*H^3*R^3*F := by gcongr; norm_num
    _≤8*B^7*Pmax^2*H^3*R^3*F := by
      have b := mul_le_mul_of_nonneg_left Pmax2 (show 0≤8*B^7*H^3*R^3*F by positivity)
      linarith only [b]
    _ = _ := by dsimp [M]; ring
  have bG : |G|≤64000*M := ge.trans (by
    unfold M
    have bb : 1≤B^7 := one_le_pow₀ B1
    have e := mul_le_mul bb ηF η0 (by positivity : 0≤B^7)
    nlinarith only [mul_le_mul_of_nonneg_left e (show 0≤64000*Pmax^2*H^3*R^3 by positivity)])
  change |O.2-_-_|≤70000*B^7*Pmax^2*H^3*R^3*F
  rw [algebra]
  have total : |e₁+e₂-e₃-e₄-G| ≤ |e₁|+|e₂|+|e₃|+|e₄|+|G| := by
    linarith only [abs_add_le e₁ e₂,abs_sub (e₁+e₂) e₃,abs_sub (e₁+e₂-e₃) e₄,
      abs_sub (e₁+e₂-e₃-e₄) G]
  dsimp only [M] at b₁ b₂' b₃ b₄ bG
  nlinarith only [total,b₁,b₂',b₃,b₄,bG,show 0≤B^7*Pmax^2*H^3*R^3*F by positivity]

/-- The physical shifted height agrees *exactly* with the inner
representation. The table shift is dimensionless, H² in divided
height and h² r⁴ in the original ordinate. -/
theorem shifted_height_inner_readback {n : ℕ} {T : Table n} {f : Selection} {w : Wing}
    {r h L u : ℝ} (rp : 0<r) :
    A05.graph 0 (actualFlowExcess f w r L (u/r)+heightShift T*(h*r)^2) (u/r)=
      shiftedFlowHeight T f w r h (u,L)/r^2 := by
  unfold A05.graph actualFlowExcess shiftedFlowHeight
  have e : r*(u/r)=u := by field_simp [rp.ne']
  rw [e]
  field_simp [rp.ne']; ring

/-- A uniform slope cap on the original full detuning rectangle.
Unlike a unit cap it does not require shrinking the detuning interval. -/
def hermiteSlopeCap (U : Uniform) : ℝ :=
  4*actualExcessBudget U*(1+2*U.δ)*(1+detuningWidth U)+1

theorem hermite_slope_cap_one {U : Uniform} (valid : U.valid) : 1≤hermiteSlopeCap U := by
  unfold hermiteSlopeCap
  have := (actual_excess_budget_pos valid).le
  have := valid.1.le
  have := detuningWidth_nonneg U
  have e : 0≤4*actualExcessBudget U*(1+2*U.δ)*(1+detuningWidth U) := by positivity
  linarith only [e]

def hermiteResidualBudget (U : Uniform) (B : ℝ) : ℝ :=
  70000*B^7*(hermiteSlopeCap U)^2*(actualExcessBudget U+1)

theorem hermite_residual_budget_pos {U : Uniform} {B : ℝ} (valid : U.valid) (B1 : 1≤B) :
    0<hermiteResidualBudget U B := by
  unfold hermiteResidualBudget
  have := actual_excess_budget_pos valid
  have : 0<B := zero_lt_one.trans_le B1
  have := zero_lt_one.trans_le (hermite_slope_cap_one valid)
  positivity

set_option maxHeartbeats 2500000 in
/-- A literal first-order Hermite expansion for the R27 aligned
comparator residual. Smallness uses the physical strip and an
explicit detuning envelope. At |L|≤K r the remainder is uniformly
O((hr)³ r² (1+ξ/r)³), with no restriction h/r. -/
theorem actual_aligned_hermite_residual {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h L ξ t B : ℝ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1) (B1 : 1≤B)
    (region : U.stageRegion=ball 0 d)
    (ord : orderTwo T) (rows : A06.RowBound T.1 B)
    (inv : A06.RowBound (inverseTable T).1 B) (weights : ∑ i, |T.2.1 i|≤B)
    (hl : L∈Icc U.Llo U.Lhi) (geom : ActualFlowComparatorGeometry U f w r)
    (parameter : r*|L|≤1)
    (envSmall : actualExcessBudget U*(r^2+r*|L|)≤1/8)
    (shiftSmall : |heightShift T| *(h*r)^2≤1/16)
    (tubeRoom : r*(1+2*U.δ)≤d/2)
    (stageSmall : h*B^2*(r+2*U.δ)≤1/32)
    (source : ξ∈Ioo 0 U.δ) (buffer : ξ≤15*U.δ/16)
    (target : t∈Icc 0 ξ) (mesh : ξ-t≤5*(h*r^2))
    (room : ‖shiftedFlowInput T f w r h (ξ,L)‖<d/2)
    (aligned : shiftedFlowBase (ρ:=ρ) T f w d r h (ξ,L)=t)
    (law : ∀ y, branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*L)) U.stageRegion w.sign h
      (frame w (shiftedFlowInput T f w r h (ξ,L))) y ↔
        y=frame w (cell T (canonicalDatum ρ) w d (r^2) h (shiftedFlowInput T f w r h (ξ,L),L))) :
    |dividedAlignedResidual (ρ:=ρ) T f w d r h L ξ t+
      outward w*(h*r)^4*FoldResidual.gamma T*FoldResidual.hermite (ξ/r)|≤
      hermiteResidualBudget U B*(h*r)^3*(1+2*(ξ/r))^3*(r^2+r*|L|+(h*r)^2) := by
  let H := h*r
  let x := ξ/r
  let y := t/r
  let g := actualFlowExcess f w r L
  let l := outward w*r*L
  let A := actualExcessBudget U
  let η := A*(r^2+r*|L|)
  let Q := heightShift T
  let TT := oriented T w
  have Hp : 0<H := mul_pos hp rp
  have H1 : H≤1 := (mul_le_mul h1 r1 rp.le zero_le_one).trans_eq (one_mul 1)
  have Ap : 0<A := actual_excess_budget_pos valid
  have B0 := zero_le_one.trans B1
  have hx : x∈Ioo 0 (U.δ/r) := ⟨div_pos source.1 rp,div_lt_div_of_pos_right source.2 rp⟩
  have hy : y∈Icc 0 x := ⟨div_nonneg target.1 rp.le,div_le_div_of_nonneg_right target.2 rp.le⟩
  have hl' : |l|≤1 := by unfold l; rw [abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos rp]; exact parameter
  let M := hermiteSlopeCap U
  have M1 : 1≤M := hermite_slope_cap_one valid
  have smallp : 4*(1+2*x)*η≤M := by
    have e : r*x=ξ := by unfold x; field_simp [rp.ne']
    have b := mul_le_mul_of_nonneg_right source.2.le (show 0≤8*A*(r+|L|) by positivity)
    unfold η
    have id : 4*(1+2*x)*(A*(r^2+r*|L|))=4*A*(r+2*ξ)*(r+|L|) := by
      linear_combination (8*A*(r+|L|))*(congrArg (fun k : ℝ=>k) e)
    rw [id]
    have e : 4*A*(r+2*ξ)*(r+|L|)≤4*A*(1+2*U.δ)*(1+detuningWidth U) := by
      have a : r+2*ξ≤1+2*U.δ := by linarith only [r1,source.2]
      have b : r+|L|≤1+detuningWidth U := by linarith only [r1,detuning_le_width hl]
      have e := mul_le_mul a b (by positivity : 0≤r+|L|) (by have := valid.1.le; positivity : 0≤1+2*U.δ)
      linarith only [mul_le_mul_of_nonneg_left e (show 0≤4*A by positivity)]
    unfold M hermiteSlopeCap
    linarith only [e]
  have ηsmall : η≤1/4 := envSmall.trans (by norm_num)
  have value (u : ℝ) (hu : u∈Icc y x) : |g u|+|l|≤η := by
    apply actual_excess_buffer_bound valid rp hl geom (hy.1.trans hu.1)
    have b := div_le_div_of_nonneg_right buffer rp.le
    change u≤15*(U.δ/r)/16
    calc
      _≤x := hu.2
      _≤(15*U.δ/16)/r := b
      _=_ := by ring
  have Wsmall : |g x+Q*H^2|<1/4 := by
    have v := value x ⟨hy.2,le_rfl⟩
    have e := abs_add_le (g x) (Q*H^2)
    rw [abs_mul,abs_of_nonneg (sq_nonneg H)] at e
    linarith only [e,v,envSmall,shiftSmall,abs_nonneg l]
  have small : H*B^2*(1+2*x)≤1/32 := by
    have b : r*x=ξ := by unfold x; field_simp [rp.ne']
    have e := mul_le_mul_of_nonneg_left source.2.le (show 0≤2*h*B^2 by positivity)
    have id : H*B^2*(1+2*x)=h*B^2*(r+2*ξ) := by
      unfold H; linear_combination (2*h*B^2)*b
    rw [id]
    nlinarith only [e,stageSmall]
  have ord' : orderTwo TT := by cases w <;> first | exact ord | exact (Cubic.inverse_coordinates ord).1
  have rows' : A06.RowBound TT.1 B := by cases w <;> assumption
  have wt' : ∑ i, |TT.2.1 i|≤B := by cases w <;> exact weights
  have coeff : FoldResidual.shift TT=Q ∧ FoldResidual.gamma TT= -outward w*FoldResidual.gamma T := by
    obtain ⟨a,_,b⟩ := FoldResidual.inverse_coefficients ord
    cases w with
    | attracting => exact ⟨rfl,by simp [TT,oriented,outward]⟩
    | repelling => exact ⟨a,by simpa [TT,oriented,outward] using b⟩
  let O := A06.out TT 0 l (-H,x,g x+Q*H^2)
  have physical := actual_shifted_inner_branch (ρ:=ρ) (T:=T) valid rp r1 hp B1 region rows' hl'
    (Ioo_subset_Icc_self source) room tubeRoom small Wsmall law
  change cell T (canonicalDatum ρ) w d (r^2) h (shiftedFlowInput T f w r h (ξ,L),L)=(r*O.1,r^2*O.2) at physical
  have tar : O.1=y := by
    unfold shiftedFlowBase at aligned
    rw [physical] at aligned
    change r*O.1=t at aligned
    apply (eq_div_iff rp.ne').mpr
    linarith only [aligned]
  have mesh' : x-y≤5*H := by
    change ξ/r-t/r≤5*(h*r)
    rw [←sub_div]
    apply (div_le_iff₀ rp).mpr
    nlinarith only [mesh]
  have Taylor := actual_excess_segment_taylor valid rp hl geom hx hy ηsmall M1 smallp value
  have inner := hermite_residual_from_taylor ord' B1 rows' wt' Hp H1 hx.1 hy mesh' hl' ηsmall M1 smallp small
    (by rw [coeff.1]; exact Wsmall) value (by rw [coeff.1]; exact tar) Taylor
  rw [coeff.1,coeff.2] at inner
  change |O.2-A05.graph 0 (g y+Q*H^2) y-H^4*(-outward w*FoldResidual.gamma T)*FoldResidual.hermite x|≤_ at inner
  have read : A05.graph 0 (g y+Q*H^2) y=shiftedFlowHeight T f w r h (t,L)/r^2 :=
    shifted_height_inner_readback rp
  have residual : dividedAlignedResidual (ρ:=ρ) T f w d r h L ξ t =
      O.2-A05.graph 0 (g y+Q*H^2) y := by
    rw [read,dividedAlignedResidual,physical]
    dsimp only
    field_simp [rp.ne']
  rw [residual]
  have est : |O.2-A05.graph 0 (g y+Q*H^2) y+
      outward w*H^4*FoldResidual.gamma T*FoldResidual.hermite x|≤
      70000*B^7*M^2*H^3*(1+2*x)^3*(η+H^2) := by
    convert inner using 1
    congr 1
    ring
  apply est.trans
  unfold hermiteResidualBudget
  change _≤70000*B^7*M^2*(A+1)*H^3*(1+2*x)^3*(r^2+r*|L|+H^2)
  have b : η+H^2≤(A+1)*(r^2+r*|L|+H^2) := by
    unfold η
    nlinarith only [sq_nonneg r,mul_nonneg rp.le (abs_nonneg L),mul_nonneg Ap.le (sq_nonneg H)]
  exact (mul_le_mul_of_nonneg_left b (show 0≤70000*B^7*M^2*H^3*(1+2*x)^3 by have := hx.1.le; positivity)).trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
