module
public import RKPilot.Finite.TraceField

/-! Scalar expressions for the two tree inputs and the normal acceleration along a physical graph. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Field
variable {U η p z x : ℝ} {w : Wing} {X : Plane}

def point (η U z : ℝ) : Plane := (U,prey U + η*z)
def speed (U z : ℝ) := response U*z
def theta (η p U : ℝ) := 9/20 * (U-u) / U + η*p
def grad (η p U z : ℝ) := -theta η p U * (prey U+η*z) / z
def tr (η p U z : ℝ) := dx (point η U z) + gy η p U
def bend (η p U z : ℝ) := normal (grad η p U z) (act η p (point η U z) (1,grad η p U z))
def curv (η p U z : ℝ) := normal (grad η p U z) (quad η p (point η U z) (1,grad η p U z))
def accel (η p U z : ℝ) := -speed U z * bend η p U z
def fan (η p U z : ℝ) := width * speed U z * curv η p U z
def stem (η p U z : ℝ) := -width / η * bend η p U z * tr η p U z
def force (η p U z δ : ℝ) := δ * stem η p U z + fan η p U z/48

theorem theta_eq (h : 0 < U) (η p : ℝ) : response U * theta η p U = chartAttack η p * response U-m := by
  have hb := add_pos (by norm_num [b] : 0 < b) h
  unfold response theta chartAttack
  field_simp
  unfold b u m
  ring

theorem tilt_theta (w : Wing) (η p x : ℝ) :
    tilt w η p x = w.sign*theta η p (sourceU w x) := by
  have e : w.sign * (sourceU w x-u) = distU x := by
    rw [source_eq,add_sub_cancel_left,← mul_assoc,sign_sq,one_mul]
  unfold tilt theta
  rw [← e]
  ring

theorem point_velocity (hu : 0 < U) (hz : 0 < z) (η p : ℝ) :
    dynamics η p (point η U z) = (-η*speed U z) • ((1,grad η p U z) : Plane) := by
  ext
  · simp [dynamics,point,speed]; ring
  simp only [dynamics,point,Prod.smul_snd,smul_eq_mul,speed,grad,← theta_eq hu]
  field_simp

theorem grad_eq (w : Wing) (he : η ∈ slowBox) (p x : ℝ) (hz : 0 < z) :
    grad η p (sourceU w x) z =
      df (sourceU w x)-η*rawRate w η p x z*w.sign/width := by
  have e : distU x * w.sign = sourceU w x-u := by rw [source_eq,add_sub_cancel_left,mul_comm]
  have hh := slow_pos he
  unfold rawRate rawNumer grad df
  rw [tilt_theta]
  have hw := sign_sq w
  unfold width
  field_simp
  linear_combination -2*z * e + (prey (sourceU w x)+η*z) * theta η p (sourceU w x) * hw

theorem trace_mul (η p : ℝ) (X Y : Plane) (s : ℝ) (h : Y.2 = s*Y.1) :
    normal s (act η p X (act η p X Y)) =
      normal s (act η p X Y)*(dx X + gy η p X.1) := by
  simp only [normal,act,h]
  ring

theorem act_scale (η p : ℝ) (X Y : Plane) (s : ℝ) : act η p X (s • Y) = s • act η p X Y := by
  ext <;> simp [act] <;> ring

theorem quad_scale (η p : ℝ) (X Y : Plane) (s : ℝ) :
    quad η p X (s • Y) = s^2 • quad η p X Y := by
  ext <;> simp [quad] <;> ring

theorem scalar_normal (s c : ℝ) (X : Plane) : normal s (c • X) = c * normal s X := by
  simp [normal]; ring

theorem tree_normal (hu : 0 < U) (hz : 0 < z) (η p : ℝ) (w : Wing) (δ : ℝ) :
    normal (grad η p U z) (tree (oriented w.sign η p) (point η U z) δ) =
      w.sign*(δ*((-η*speed U z)*bend η p U z*tr η p U z) +
        (1/48)*((-η*speed U z)^2*curv η p U z)) := by
  let Y : Plane := (1,grad η p U z)
  have hy : Y.2 = grad η p U z * Y.1 := (mul_one _).symm
  have h : 0 < (point η U z).1 := hu
  have v : oriented w.sign η p (point η U z) = (w.sign*(-η*speed U z)) • Y := by
    rw [oriented,point_velocity hu hz,smul_smul]
  have add (X Y : Plane) (t : ℝ) : normal t (X+Y) = normal t X + normal t Y := by
    simp [normal]; ring
  rw [tree,chain,bush,hessian_eq h,jacobian_eq h,jacobian_eq h,v,act_scale,act_scale,act_scale,
    quad_scale,add]
  simp only [scalar_normal,trace_mul η p _ _ _ hy]
  change δ*(w.sign*(w.sign*(w.sign*(-η*speed U z)*(bend η p U z*tr η p U z)))) +
      1/48*(w.sign*((w.sign*(-η*speed U z))^2*curv η p U z)) = _
  cases w <;> simp only [Wing.sign] <;> ring

end Field

end Trace

end
end RKPilot.Physical.Finite
