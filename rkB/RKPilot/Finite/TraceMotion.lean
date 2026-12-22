module
public import RKPilot.Finite.TraceChart

/-! Motion defect after the nonlinear physical chart change. The field is always evaluated at the output. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

def atOutput (V : Source → Plane) (f : Data → Plane) (a : Data) := V (a.2.1,f a)
def errorRate (V : Source → Plane) (f : Data → Plane) (a : Data) := dt f a - atOutput V f a

structure Motion (V : Source → Plane) (f : Data → Plane) (s : Source) (E : Plane) : Prop where
  velocity : ContDiffAt ℝ 2 V s
  smooth : ContDiffAt ℝ 2 f (0,s)
  start : ∀ᶠ x in 𝓝 s, f (0,x) = x.2 ∧ dt f (0,x) = V x
  limit : Tendsto (fun a : Data => (a.1^2)⁻¹ • errorRate V f a) (near (𝓝 s)) (𝓝 E)

namespace Frame
variable (r : Frame) {a : Data} {s : Source}

def trees (s : Source) := tree (r.physical s) (r.base s) r.δ
def projected (s : Source) := r.push (r.base s) (r.trees s)

theorem raw_smooth (h : 0 < (r.base s).1) : ContDiffAt ℝ 2 r.raw s := by
  have d := (add_pos (by norm_num [b] : 0 < b) h).ne'
  unfold raw progress response rawNumer tilt distU prey sourceU
  fun_prop (disch := first | exact h.ne' | exact d)

theorem endpoint_dt (h : r.domain a) :
    HasDerivAt (fun t => r.endpoint (t,a.2))
      (r.avg a + a.1 • dt r.avg a) a.1 := by
  apply (((hasDerivAt_id' a.1).smul (time_deriv (r.avg_smooth h)
    (by decide))).const_add (r.base a.2)).congr_deriv
  rw [one_smul,add_comm]

theorem step_dt (h : r.domain a) : dt r.step a =
    r.push (r.endpoint a) (r.avg a + a.1 • dt r.avg a) :=
  (r.read_deriv (r.endpoint_dt h)).deriv

theorem step_dt_zero (h : r.domain (0,s)) : dt r.step (0,s) = r.raw s := by
  have b : r.avg (0,s) = r.physical s (r.base s) := ((r.system h).mean_jet r.moments).value
  rw [r.step_dt h,zero_smul,add_zero,b,r.endpoint_zero,r.push_base s (r.base_pos h)]

theorem push_output (h : 0 < (r.endpoint a).1) :
    r.push (r.endpoint a) (r.result a) = atOutput r.raw r.step a := by
  have m : r.base (a.2.1,r.step a) = r.endpoint a := r.base_read ..
  have b := r.push_base (a.2.1,r.step a) (by rw [m]; exact h)
  rw [m] at b
  exact b

theorem raw_error (h : r.domain a) (hp : 0 < (r.endpoint a).1) :
    (a.1^2)⁻¹ • errorRate r.raw r.step a =
      r.push (r.endpoint a) ((a.1^2)⁻¹ • defect r.avg r.result a) := by
  rw [errorRate,r.step_dt h,← r.push_output hp]
  ext <;> simp [push,defect] <;> ring

theorem raw_motion (h : r.domain (0,s)) :
    Motion r.raw r.step s (3 • r.projected s) := by
  refine ⟨r.raw_smooth (r.base_pos h),r.step_smooth h,?_,?_⟩
  · have c : Continuous (fun s : Source => ((0:ℝ),s)) := by fun_prop
    filter_upwards [c.continuousAt.eventually (r.domain_near h)] with q hq
    exact ⟨r.step_zero _,r.step_dt_zero hq⟩
  have c : Continuous (fun p : Plane × Plane => r.push p.1 p.2) := by unfold push; fun_prop
  have u : Tendsto r.endpoint (near (𝓝 s)) (𝓝 (r.base s)) := by
    rw [← r.endpoint_zero s]
    exact (r.endpoint_smooth h).continuousAt.tendsto.comp tends_input
  have b : Tendsto _ (near (𝓝 s)) (𝓝 (r.push (r.base s) (3 • r.trees s))) :=
    c.continuousAt.tendsto.comp (u.prodMk_nhds (r.physical_limit h))
  rw [show r.push (r.base s) (3 • r.trees s) = 3 • r.projected s by
    have m (x : Plane) : 3 • x = x+x+x := by rw [show 3 = 2+1 by rfl,add_smul,one_smul,two_smul]
    ext <;> simp [projected,m,push] <;> ring] at b
  apply b.congr'
  have p : Tendsto (fun a => (r.endpoint a).1) (near (𝓝 s)) (𝓝 (r.base s).1) :=
    continuous_fst.continuousAt.tendsto.comp u
  filter_upwards [tends_input.eventually (r.domain_near h),p.eventually (lt_mem_nhds
    (r.base_pos h))] with a ha hp
  exact (r.raw_error ha hp).symm

end Frame

end Trace

end
end RKPilot.Physical.Finite
