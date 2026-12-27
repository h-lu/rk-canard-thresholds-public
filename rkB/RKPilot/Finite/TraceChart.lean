module
public import RKPilot.Finite.TraceFrame

/-! Differentiation of the original affine step followed by the physical chart change. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Frame
variable (r : Frame) {a : Data} {s : Source} {X : Plane} {p x k z : ℝ}

def read (X : Plane) : Plane := ((u-X.1)*r.w.sign/width,(X.2-prey X.1)/r.η)
def push (X V : Plane) : Plane := (-V.1*r.w.sign/width,(V.2-2*(u-X.1)*V.1)/r.η)
def step (a : Data) := r.read (r.endpoint a)
def raw (s : Source) : Plane :=
  (progress r.w r.η s.2.1 s.2.2,
    response (sourceU r.w s.2.1) * rawNumer r.w r.η s.1 s.2.1 s.2.2)
def turn (s : Source) := Circle.velocity r.w r.η s.1 s.2

theorem read_base (s : Source) : r.read (r.base s) = s.2 := by
  have h := r.positive.ne'
  ext
  · simp only [read,base,sourceU,sub_sub_cancel]
    rw [mul_comm _ r.w.sign,← mul_assoc,← mul_assoc,sign_sq]
    unfold width; ring
  simp [read,base,h]

theorem base_read (p : ℝ) (X : Plane) : r.base (p,r.read X) = X := by
  have e : sourceU r.w (r.read X).1 = X.1 := by
    simp only [sourceU,read,width]
    cases r.w <;> simp only [Wing.sign] <;> ring
  ext <;> simp [base,e]
  change prey X.1+r.η*((X.2-prey X.1)/r.η)=X.2
  rw [mul_div_cancel₀ _ r.positive.ne',add_sub_cancel]

theorem push_base (s : Source) (h : 0 < (r.base s).1) :
    r.push (r.base s) (r.physical s (r.base s)) = r.raw s := by
  have n := r.positive
  let X := sourceU r.w s.2.1
  have e : r.w.sign * (u-X) = -distU s.2.1 := by
    unfold X
    rw [source_eq,sub_add_cancel_left,mul_neg,← mul_assoc,sign_sq,one_mul]
  have b := tilt_eq r.w r.η s.1 s.2.1 h
  ext
  · simp only [push,base,physical,dynamics,raw,progress,Prod.smul_fst,smul_eq_mul,sub_add_cancel_left]
    cases r.w <;> simp only [Wing.sign] <;> ring
  simp only [push,base,physical,dynamics,raw,rawNumer,Prod.smul_snd,Prod.smul_fst,
    smul_eq_mul,sub_add_cancel_left]
  unfold X at e
  rw [div_eq_iff n.ne']
  linear_combination -r.η * (prey (sourceU r.w s.2.1)+r.η*s.2.2) * b +
    2 * r.η * response (sourceU r.w s.2.1) * s.2.2 * e

theorem raw_agree (h : s.2.1 ∈ Circle.plateau) : r.raw s = r.turn s := by
  have u := Circle.on_plateau h
  have b := localX_eq (Circle.plateau_ramp h)
  simp only [raw,turn,Circle.velocity,Finite.base,progress,vertical_eq,active,unused,
    b,u,one_mul,sub_self,zero_mul,add_zero]
  congr 1
  ring

theorem endpoint_zero (s : Source) : r.endpoint (0,s) = r.base s := by simp [endpoint,endPoint]
theorem step_zero (s : Source) : r.step (0,s) = s.2 := by rw [step,r.endpoint_zero,r.read_base]

theorem endpoint_eq (a : Data) :
    r.endpoint a =
      (RK.stageU r.w r.η a.1 (distU a.2.2.1) (RK.mean r.w r.T r.η a.2.1 a.1
        (distU a.2.2.1) a.2.2.2).1,
       RK.stageY r.w r.η a.1 (distU a.2.2.1) a.2.2.2 (RK.mean r.w r.T r.η a.2.1 a.1
        (distU a.2.2.1) a.2.2.2).2) := by
  unfold endpoint endPoint avg avgRate
  rw [r.avg_eq]
  have m : (orient r.T r.w).2.1 = r.T.2.1 := by cases r.w <;> rfl
  rw [m]
  ext <;> simp only [base,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,rescale,RK.mean,RK.stageU,RK.stageY,source_eq,RK.startU,solved,args,RK.stages,
    RK.input] <;> ring

theorem step_eq (hk : k ∈ stepRange) (p : ℝ) (X : Plane) :
    r.step (k,p,X) = (r.setup hk).discrete p X := by
  rw [step,r.endpoint_eq]
  let v := RK.mean r.w r.T r.η p k (distU X.1) X.2
  change r.read (RK.stageU r.w r.η k (distU X.1) v.1,RK.stageY r.w r.η k (distU X.1) X.2 v.2) =
    (X.1+k*(r.η*v.1/width),RK.excess r.η k (distU X.1) X.2 v.1 v.2)
  ext
  · simp only [read,RK.stageU,RK.startU,distU,width]
    generalize v = V
    cases r.w <;> simp only [Wing.sign] <;> ring
  have h := r.positive
  simp only [read,RK.stageU,RK.stageY,RK.startU,RK.excess,prey_eq,add_sub_cancel_left]
  rw [div_eq_iff h.ne']
  generalize v = V
  cases r.w <;> simp only [Wing.sign] <;> ring

theorem read_smooth : ContDiff ℝ 2 r.read := by unfold read prey; fun_prop
theorem step_smooth (h : r.domain a) : ContDiffAt ℝ 2 r.step a :=
  r.read_smooth.contDiffAt.comp _ (r.endpoint_smooth h)

theorem read_deriv {g : ℝ → Plane} {v : Plane} (d : HasDerivAt g v k) :
    HasDerivAt (fun t => r.read (g t)) (r.push (g k) v) k := by
  have a := first_deriv d
  have b := second_deriv d
  exact (((a.const_sub u).mul_const _).div_const width).prodMk
    ((b.sub ((prey_deriv _).comp k a)).div_const r.η)

end Frame

end Trace

end
end RKPilot.Physical.Finite
