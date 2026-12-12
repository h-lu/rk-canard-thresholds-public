module
public import RKPilot.GeneralTableau.MatchedCommonHermiteMixedStage
import all RKPilot.FoldResidualStages
import all RKPilot.CoupledFoldStages

/-! R34. Exact division of the selected shifted RK stage equation,
before taking the fixed-positive-radius step to zero. The input
contains the true affine detuning and the unshifted excess.
No small-radius datum or Hermite approximation is used. -/
@[expose] public section
namespace RKPilot.SmallStep.FoldResidual
open Set Filter Metric A06
open scoped ContDiff Topology BigOperators
noncomputable section

variable {n : ℕ}

/-- (affine detuning, signed step, outward inner radius, actual excess). -/
abbrev FixedRadiusStageInput := ℝ×Params

def fixedRadiusShiftedInput (T : Table n) (p : FixedRadiusStageInput) : ℝ×Params :=
  (p.1,p.2.1,p.2.2.1,p.2.2.2+shift T*p.2.1^2)

def fixedRadiusStageDomain (T : Table n) (B : ℝ) (p : FixedRadiusStageInput) : Prop :=
  |p.1|<1 ∧ (fixedRadiusShiftedInput T p).2∈domain B 0

def fixedRadiusFast (p : FixedRadiusStageInput) : ℝ := 1/2-p.2.2.2

def fixedRadiusAccel (p : FixedRadiusStageInput) : ℝ := p.1-2*p.2.2.1*p.2.2.2

def fixedRadiusStageMode (T : Table n) (p : FixedRadiusStageInput) : Vec n :=
  let q := fixedRadiusShiftedInput T p
  let S := selected T.1 0 q.1 q.2
  fun i=>p.2.2.2-excess q.2.2.2 S i

/-- The polynomial higher term in the literal shifted stage-mode equation. -/
def fixedRadiusHigher (T : Table n) (a v : ℝ) (D : Vec n) : Vec n :=
  let A := row T.1
  let c := T.2.2
  (a^2-1/4) • (c*c)+v • A c+(2*a) • (c*A D)+A D*A D-A (A D)

/-- First divided rate D/t, defined without division by t by
the literal coupled stage equation. -/
def fixedRadiusStageFirst (T : Table n) (p : FixedRadiusStageInput) : Vec n :=
  let t := p.2.1
  let D := fixedRadiusStageMode T p
  fixedRadiusAccel p • T.2.2+t • mode T+(2*p.2.2.1) • row T.1 D+
    t • fixedRadiusHigher T (fixedRadiusFast p) p.2.2.2 D

/-- Second divided rate (D-t d c)/t². Its definition is
regular also at t=0, for the same selected rows. -/
def fixedRadiusStageSecond (T : Table n) (p : FixedRadiusStageInput) : Vec n :=
  mode T+(2*p.2.2.1) • row T.1 (fixedRadiusStageFirst T p)+
    fixedRadiusHigher T (fixedRadiusFast p) p.2.2.2 (fixedRadiusStageMode T p)

def fixedRadiusMeanTwo (T : Table n) (p : FixedRadiusStageInput) : ℝ :=
  mean T (fixedRadiusStageSecond T p)

def fixedRadiusRowMeanOne (T : Table n) (p : FixedRadiusStageInput) : ℝ :=
  mean T (row T.1 (fixedRadiusStageFirst T p))

def fixedRadiusMeanOne (T : Table n) (p : FixedRadiusStageInput) : ℝ :=
  fixedRadiusAccel p/2+p.2.1*fixedRadiusMeanTwo T p

def fixedRadiusBaseRate (T : Table n) (p : FixedRadiusStageInput) : ℝ :=
  fixedRadiusFast p+p.2.1*fixedRadiusMeanOne T p

def fixedRadiusOutput (T : Table n) (p : FixedRadiusStageInput) : Plane :=
  let q := fixedRadiusShiftedInput T p
  out T 0 q.1 q.2

theorem fixed_radius_stage_mode_equation {T : Table n} {B : ℝ} {p : FixedRadiusStageInput}
    (o : orderTwo T) (B0 : 0≤B) (rows : RowBound T.1 B)
    (dom : fixedRadiusStageDomain T B p) :
    let D := fixedRadiusStageMode T p
    D=(p.2.1*fixedRadiusAccel p) • T.2.2+p.2.1^2 • mode T+
      (p.2.1*(2*p.2.2.1)) • row T.1 D+
      p.2.1^2 • fixedRadiusHigher T (fixedRadiusFast p) p.2.2.2 D := by
  have f := (selected_spec B0 rows dom.1.le dom.2).2.1
  have e := (stage_equation (T:=T) o f).2
  simpa only [fixedRadiusShiftedInput, fixedRadiusStageMode, fixedRadiusAccel, fixedRadiusFast, fixedRadiusHigher, higher, add_zero] using e

theorem fixed_radius_stage_division {T : Table n} {B : ℝ} {p : FixedRadiusStageInput}
    (o : orderTwo T) (B0 : 0≤B) (rows : RowBound T.1 B)
    (dom : fixedRadiusStageDomain T B p) :
    fixedRadiusStageMode T p=p.2.1 • fixedRadiusStageFirst T p ∧
    fixedRadiusStageFirst T p=fixedRadiusAccel p • T.2.2+
      p.2.1 • fixedRadiusStageSecond T p := by
  let t := p.2.1
  have eq := fixed_radius_stage_mode_equation o B0 rows dom
  have first : fixedRadiusStageMode T p=t • fixedRadiusStageFirst T p := by
    calc
      _=(p.2.1*fixedRadiusAccel p) • T.2.2+p.2.1^2 • mode T+
        (p.2.1*(2*p.2.2.1)) • row T.1 (fixedRadiusStageMode T p)+
        p.2.1^2 • fixedRadiusHigher T (fixedRadiusFast p) p.2.2.2 (fixedRadiusStageMode T p) := eq
      _=_ := by
        ext i
        simp only [fixedRadiusStageFirst,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        unfold t
        ring
  refine ⟨first,?_⟩
  have e : row T.1 (fixedRadiusStageMode T p)=t • row T.1 (fixedRadiusStageFirst T p) := by
    rw [first,map_smul]
  calc
    fixedRadiusStageFirst T p=fixedRadiusAccel p • T.2.2+t • mode T+
        (2*p.2.2.1) • row T.1 (fixedRadiusStageMode T p)+
        t • fixedRadiusHigher T (fixedRadiusFast p) p.2.2.2 (fixedRadiusStageMode T p) := rfl
    _=_ := by
      rw [e]
      ext i
      simp only [fixedRadiusStageSecond,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      unfold t
      ring

/-- Exact output expansion with regular divided rates. Both identities
refer to the selected shifted RK output, including its true input shift. -/
theorem fixed_radius_factored_output {T : Table n} {B : ℝ} {p : FixedRadiusStageInput}
    (o : orderTwo T) (B0 : 0≤B) (rows : RowBound T.1 B)
    (dom : fixedRadiusStageDomain T B p) :
    (fixedRadiusOutput T p).1=p.2.2.1+p.2.1*fixedRadiusBaseRate T p ∧
    (fixedRadiusOutput T p).2=A05.graph 0 (p.2.2.2+shift T*p.2.1^2) p.2.2.1+
      p.2.1*(p.2.2.1-p.1)+p.2.1^2*(fixedRadiusFast p/2)+
      p.2.1^3*fixedRadiusRowMeanOne T p := by
  let t := p.2.1
  let x := p.2.2.1
  let v := p.2.2.2
  let D := fixedRadiusStageMode T p
  have f := (selected_spec B0 rows dom.1.le dom.2).2.1
  have first := (stage_equation (T:=T) o f).1
  have out := output_equations (T:=T) o first
  change (fixedRadiusOutput T p).1=x+t*(fixedRadiusFast p+mean T D) ∧
    (fixedRadiusOutput T p).2=A05.graph 0 (v+shift T*t^2) x+t*(x+0/2-p.1)+
      t^2*(fixedRadiusFast p/2+mean T (row T.1 D)) at out
  obtain ⟨d1,d2⟩ := fixed_radius_stage_division o B0 rows dom
  have mean1 : mean T D=t*fixedRadiusMeanOne T p := by
    change mean T (fixedRadiusStageMode T p)=_
    rw [d1,map_smul,d2,map_add,map_smul,map_smul,mean_nodes o]
    simp only [smul_eq_mul]
    unfold fixedRadiusMeanOne fixedRadiusMeanTwo
    ring
  have row1 : mean T (row T.1 D)=t*fixedRadiusRowMeanOne T p := by
    change mean T (row T.1 (fixedRadiusStageMode T p))=_
    rw [d1,map_smul,map_smul]
    rfl
  refine ⟨out.1.trans ?_,out.2.trans ?_⟩
  · rw [mean1]; rfl
  · rw [row1]; ring

theorem fixed_radius_stage_mode_regular {T : Table n} {B : ℝ} {p : FixedRadiusStageInput}
    (B0 : 0≤B) (rows : RowBound T.1 B) (dom : fixedRadiusStageDomain T B p) :
    ContDiffAt ℝ ω (fixedRadiusStageMode T) p := by
  let q := fixedRadiusShiftedInput T
  let S := fun z=>selected T.1 0 (q z).1 (q z).2
  have qr : ContDiff ℝ ω q := by unfold q fixedRadiusShiftedInput; fun_prop
  have sr0 : ContDiffAt ℝ ω (fun z : ℝ×Params=>selected T.1 0 z.1 z.2) (q p) :=
    selected_joint_detuning_smooth (p:=q p) (k:=0) B0 rows dom.1 dom.2
  have sr : ContDiffAt ℝ ω S p := sr0.comp p qr.contDiffAt
  have eq : fixedRadiusStageMode T=fun z=>(S z).1*(S z).1-(S z).2-(shift T*z.2.1^2) • (1:Vec n) := by
    funext z i
    unfold fixedRadiusStageMode S q fixedRadiusShiftedInput excess
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    ring
  rw [eq]
  exact (sr.fst.mul sr.fst).sub sr.snd |>.sub
    (show ContDiffAt ℝ ω (fun z : FixedRadiusStageInput=>(shift T*z.2.1^2) • (1:Vec n)) p by fun_prop)

theorem fixed_radius_divided_stage_regular {T : Table n} {B : ℝ} {p : FixedRadiusStageInput}
    (B0 : 0≤B) (rows : RowBound T.1 B) (dom : fixedRadiusStageDomain T B p) :
    ContDiffAt ℝ ω (fixedRadiusStageFirst T) p ∧
    ContDiffAt ℝ ω (fixedRadiusStageSecond T) p := by
  have dr := fixed_radius_stage_mode_regular B0 rows dom
  have drow : ContDiffAt ℝ ω (fun z=>row T.1 (fixedRadiusStageMode T z)) p :=
    (row T.1).contDiff.contDiffAt.comp p dr
  have drowrow : ContDiffAt ℝ ω (fun z=>row T.1 (row T.1 (fixedRadiusStageMode T z))) p :=
    (row T.1).contDiff.contDiffAt.comp p drow
  have higherReg : ContDiffAt ℝ ω (fun z=>fixedRadiusHigher T (fixedRadiusFast z) z.2.2.2
      (fixedRadiusStageMode T z)) p := by
    unfold fixedRadiusHigher fixedRadiusFast
    dsimp only
    fun_prop
  have first : ContDiffAt ℝ ω (fixedRadiusStageFirst T) p := by
    unfold fixedRadiusStageFirst fixedRadiusAccel
    dsimp only
    fun_prop
  have firstRow : ContDiffAt ℝ ω (fun z=>row T.1 (fixedRadiusStageFirst T z)) p :=
    (row T.1).contDiff.contDiffAt.comp p first
  refine ⟨first,?_⟩
  unfold fixedRadiusStageSecond
  fun_prop

/-- Rational tangent columns of a true fold comparator at given
x,v,ell. The positive divisor is its actual inward speed. -/
def fixedRadiusSlope (p : FixedRadiusStageInput) : ℝ :=
  (p.2.2.1-p.1)/fixedRadiusFast p

def fixedRadiusCurvature (p : FixedRadiusStageInput) : ℝ :=
  (1-(2*p.2.2.1-fixedRadiusSlope p)*fixedRadiusSlope p)/fixedRadiusFast p

def fixedRadiusThird (p : FixedRadiusStageInput) : ℝ :=
  (-(2-fixedRadiusCurvature p)*fixedRadiusSlope p-
    2*(2*p.2.2.1-fixedRadiusSlope p)*fixedRadiusCurvature p)/fixedRadiusFast p

/-- Division-free cubic residual rate. The last slot is the true
third Taylor chord of the comparator on the common-target segment.
In the zero-step column that slot is Y'''/6. -/
def fixedRadiusResidualRate (T : Table n) (q : FixedRadiusStageInput×ℝ) : ℝ :=
  let p := q.1
  fixedRadiusRowMeanOne T p-fixedRadiusSlope p*fixedRadiusMeanTwo T p-
    fixedRadiusCurvature p*fixedRadiusMeanOne T p*
      (fixedRadiusFast p+p.2.1*fixedRadiusMeanOne T p/2)-
    q.2*(fixedRadiusBaseRate T p)^3

theorem fixed_radius_residual_rate_regular {T : Table n} {B : ℝ} {q : FixedRadiusStageInput×ℝ}
    (B0 : 0≤B) (rows : RowBound T.1 B) (dom : fixedRadiusStageDomain T B q.1)
    (an : fixedRadiusFast q.1≠0) :
    ContDiffAt ℝ ω (fixedRadiusResidualRate T) q := by
  obtain ⟨df,ds⟩ := fixed_radius_divided_stage_regular B0 rows dom
  have r1 : ContDiffAt ℝ ω (fixedRadiusRowMeanOne T) q.1 :=
    ((mean T).contDiff.contDiffAt.comp q.1 ((row T.1).contDiff.contDiffAt.comp q.1 df))
  have r2 : ContDiffAt ℝ ω (fixedRadiusMeanTwo T) q.1 :=
    (mean T).contDiff.contDiffAt.comp q.1 ds
  have r1' := r1.comp q (contDiffAt_fst : ContDiffAt ℝ ω Prod.fst q)
  have r2' := r2.comp q (contDiffAt_fst : ContDiffAt ℝ ω Prod.fst q)
  have ar : (1/2-q.1.2.2.2)≠0 := an
  have sl : ContDiffAt ℝ ω (fun z : FixedRadiusStageInput×ℝ=>fixedRadiusSlope z.1) q := by
    unfold fixedRadiusSlope fixedRadiusFast
    fun_prop
  have cu : ContDiffAt ℝ ω (fun z : FixedRadiusStageInput×ℝ=>fixedRadiusCurvature z.1) q := by
    unfold fixedRadiusCurvature fixedRadiusFast
    fun_prop
  have m1 : ContDiffAt ℝ ω (fun z : FixedRadiusStageInput×ℝ=>fixedRadiusMeanOne T z.1) q := by
    unfold fixedRadiusMeanOne fixedRadiusAccel
    fun_prop
  have ba : ContDiffAt ℝ ω (fun z : FixedRadiusStageInput×ℝ=>fixedRadiusBaseRate T z.1) q := by
    unfold fixedRadiusBaseRate fixedRadiusFast
    fun_prop
  unfold fixedRadiusResidualRate fixedRadiusFast
  dsimp only
  fun_prop

/-- The exact scalar division on a true flow comparator segment.
Tangency cancels the zero-, first- and second-order terms, with
no truncation or replacement of the implicit step. -/
theorem fixed_radius_residual_factor {T : Table n} {B : ℝ} {p : FixedRadiusStageInput}
    {Yx Yy y C : ℝ} (o : orderTwo T) (B0 : 0≤B) (rows : RowBound T.1 B)
    (dom : fixedRadiusStageDomain T B p)
    (graph : Yx=A05.graph 0 p.2.2.2 p.2.2.1)
    (target : y=(fixedRadiusOutput T p).1)
    (tan : fixedRadiusFast p*fixedRadiusSlope p=p.2.2.1-p.1)
    (curv : fixedRadiusFast p=fixedRadiusSlope p*fixedRadiusAccel p+
      fixedRadiusCurvature p*(fixedRadiusFast p)^2)
    (chord : Yy=Yx+fixedRadiusSlope p*(y-p.2.2.1)+
      fixedRadiusCurvature p*(y-p.2.2.1)^2/2+C*(y-p.2.2.1)^3) :
    (fixedRadiusOutput T p).2-Yy-shift T*p.2.1^2=
      p.2.1^3*fixedRadiusResidualRate T (p,C) := by
  let t := p.2.1
  let a := fixedRadiusFast p
  let d := fixedRadiusAccel p
  let b := fixedRadiusCurvature p
  let slope := fixedRadiusSlope p
  let Y₂ := fixedRadiusMeanTwo T p
  let P₁ := fixedRadiusRowMeanOne T p
  let Y₁ := fixedRadiusMeanOne T p
  let A := fixedRadiusBaseRate T p
  have bout := fixed_radius_factored_output o B0 rows dom
  have dx : y-p.2.2.1=t*A := by rw [target,bout.1]; ring
  have shiftEq : A05.graph 0 (p.2.2.2+shift T*t^2) p.2.2.1=Yx+shift T*t^2 := by
    rw [graph]
    unfold A05.graph
    ring
  rw [bout.2,shiftEq,chord,dx]
  change _=t^3*(P₁-slope*Y₂-b*Y₁*(a+t*Y₁/2)-C*A^3)
  have one : Y₁=d/2+t*Y₂ := rfl
  have base : A=a+t*Y₁ := rfl
  have e1 : a*slope=p.2.2.1-p.1 := tan
  have e2 : a=slope*d+b*a^2 := curv
  rw [base,one]
  linear_combination (-t)*e1+(t^2/2)*e2

/-- Literal zero-step coefficient of the normalized rate. This
contains all actual flow-height and detuning contributions. -/
def fixedRadiusCubic (T : Table n) (p : FixedRadiusStageInput) : ℝ :=
  fixedRadiusResidualRate T ((p.1,0,p.2.2.1,p.2.2.2),fixedRadiusThird p/6)

theorem fixed_radius_zero_stage_columns {T : Table n} {B : ℝ} {p : FixedRadiusStageInput}
    (o : orderTwo T) (B0 : 0≤B) (rows : RowBound T.1 B)
    (dom : fixedRadiusStageDomain T B (p.1,0,p.2.2.1,p.2.2.2)) :
    let z : FixedRadiusStageInput := (p.1,0,p.2.2.1,p.2.2.2)
    let a := fixedRadiusFast p
    let d := fixedRadiusAccel p
    fixedRadiusStageMode T z=0 ∧ fixedRadiusStageFirst T z=d • T.2.2 ∧
    fixedRadiusStageSecond T z=mode T+(2*p.2.2.1*d+p.2.2.2) • row T.1 T.2.2+
      (a^2-1/4) • (T.2.2*T.2.2) := by
  let z : FixedRadiusStageInput := (p.1,0,p.2.2.1,p.2.2.2)
  have D : fixedRadiusStageMode T z=0 := by
    have e := fixed_radius_stage_mode_equation o B0 rows dom
    simpa [z] using e
  have d1 : fixedRadiusStageFirst T z=fixedRadiusAccel p • T.2.2 := by
    unfold fixedRadiusStageFirst
    rw [D]
    simp [z, fixedRadiusAccel]
  refine ⟨D,d1,?_⟩
  unfold fixedRadiusStageSecond fixedRadiusHigher
  rw [D,d1]
  simp only [map_zero,mul_zero,smul_zero,add_zero,sub_zero,map_smul,smul_smul]
  rw [add_smul]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  unfold fixedRadiusFast
  ring

theorem fixed_radius_cubic_formula {T : Table n} {B : ℝ} {p : FixedRadiusStageInput}
    (o : orderTwo T) (B0 : 0≤B) (rows : RowBound T.1 B)
    (dom : fixedRadiusStageDomain T B (p.1,0,p.2.2.1,p.2.2.2)) :
    let a := fixedRadiusFast p
    let d := fixedRadiusAccel p
    let x := p.2.2.1
    let v := p.2.2.2
    let mu0 := Cubic.beta T+1/6
    let eta0 := 2*Cubic.alpha T+1/3
    fixedRadiusCubic T p=d*mu0-fixedRadiusSlope p*((2*x*d+v)*mu0+(a^2-1/4)*eta0)-
      fixedRadiusCurvature p*d*a/2-fixedRadiusThird p*a^3/6 := by
  let z : FixedRadiusStageInput := (p.1,0,p.2.2.1,p.2.2.2)
  obtain ⟨_,d1,d2⟩ := fixed_radius_zero_stage_columns o B0 rows dom
  have mu : mean T (row T.1 T.2.2)=Cubic.beta T+1/6 := by
    unfold Cubic.beta
    rw [mean_apply]
    simp only [row_apply]
    ring
  have eta : mean T (T.2.2*T.2.2)=2*Cubic.alpha T+1/3 := by
    unfold Cubic.alpha
    rw [mean_apply]
    simp only [Pi.mul_apply,sq]
    ring
  have d1m : mean T (row T.1 (fixedRadiusStageFirst T z))=fixedRadiusAccel p*(Cubic.beta T+1/6) := by
    rw [d1,map_smul,map_smul,smul_eq_mul,mu]
  have d2m : mean T (fixedRadiusStageSecond T z)=
      (2*p.2.2.1*fixedRadiusAccel p+p.2.2.2)*(Cubic.beta T+1/6)+
        (fixedRadiusFast p^2-1/4)*(2*Cubic.alpha T+1/3) := by
    rw [d2,map_add,map_add,map_smul,map_smul,mean_mode o,zero_add,smul_eq_mul,smul_eq_mul,mu,eta]
  change fixedRadiusResidualRate T (z,fixedRadiusThird p/6)=_
  unfold fixedRadiusResidualRate fixedRadiusRowMeanOne fixedRadiusMeanTwo fixedRadiusBaseRate
  dsimp only
  change mean T (row T.1 (fixedRadiusStageFirst T z))-
    fixedRadiusSlope p*mean T (fixedRadiusStageSecond T z)-
    fixedRadiusCurvature p*(fixedRadiusAccel p/2+0*fixedRadiusMeanTwo T z)*
      (fixedRadiusFast p+0*(fixedRadiusAccel p/2+0*fixedRadiusMeanTwo T z)/2)-
    (fixedRadiusThird p/6)*(fixedRadiusFast p+0*fixedRadiusMeanOne T z)^3=_
  rw [d1m,d2m]
  ring

end
end RKPilot.SmallStep.FoldResidual
