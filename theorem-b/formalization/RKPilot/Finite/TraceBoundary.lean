module
public import RKPilot.Finite.TraceAcceleration

/-! The bushy input is the inhomogeneous derivative of the same boundary term on both wings. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Field
variable {U η p z x : ℝ} {w : Wing} {X : Plane}

theorem oriented_one (η p : ℝ) : oriented 1 η p = dynamics η p := by
  funext X
  exact one_smul _ _

theorem dyn_jac (h : 0 < X.1) (η p : ℝ) (Y : Plane) :
    jacobian (dynamics η p) X Y = act η p X Y := by
  simpa [oriented_one] using jacobian_eq h 1 η p Y

theorem dyn_hess (h : 0 < X.1) (η p : ℝ) (Y : Plane) :
    hessian (dynamics η p) X Y Y = quad η p X Y := by
  simpa [oriented_one] using hessian_eq h 1 η p Y

theorem speed_pos (h : 0 < U) (e : 0 < z) : 0 < speed U z :=
  mul_pos (div_pos h (add_pos (by norm_num [b]) h)) e

theorem speed_ne (he : η ∈ slowBox) (p : ℝ) (h : 0 < U) (e : 0 < z) :
    (dynamics η p (point η U z)).1 ≠ 0 := by
  rw [point_velocity h e]
  simpa only [Prod.smul_fst,smul_eq_mul,mul_one] using
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (slow_pos he)) (speed_pos h e)).ne

theorem tangent_point (he : η ∈ slowBox) (p : ℝ) (h : 0 < U) (e : 0 < z) :
    tangent (dynamics η p (point η U z)) = grad η p U z := by
  apply (div_eq_iff (speed_ne he p h e)).mpr
  rw [point_velocity h e]
  simp [mul_comm]

theorem accel_eq (he : η ∈ slowBox) (p : ℝ) (h : 0 < U) (e : 0 < z) :
    acceleration (dynamics η p) (point η U z) = η * accel η p U z := by
  have a : 0 < (point η U z).1 := h
  rw [acceleration,tangent_point he p h e,second,dyn_jac a,point_velocity h e,act_scale,scalar_normal]
  unfold accel bend
  ring

theorem fan_eq (he : η ∈ slowBox) (p : ℝ) (h : 0 < sourceU w x) (e : 0 < z) :
    w.sign/progress w η x z * normal (tangent (dynamics η p (point η (sourceU w x) z)))
      (bush (dynamics η p) (point η (sourceU w x) z)) =
      η*(w.sign*fan η p (sourceU w x) z) := by
  have a : 0 < (point η (sourceU w x) z).1 := h
  rw [tangent_point he p h e,bush,dyn_hess a,point_velocity h e,quad_scale,scalar_normal]
  have b := slow_pos he
  have c := speed_pos h e
  rw [show progress w η x z = η*speed (sourceU w x) z/width by unfold progress speed; ring]
  unfold fan curv width
  field_simp

theorem damping_eq (he : η ∈ slowBox) (p : ℝ) (h : 0 < sourceU w x) (e : 0 < z) :
    w.sign/progress w η x z * dampingRate (dynamics η p) (point η (sourceU w x) z) =
      -rawA w η p x z z := by
  have a : 0 < (point η (sourceU w x) z).1 := h
  rw [dampingRate,tangent_point he p h e,dyn_jac a]
  simp only [normal,act,point,mul_zero,mul_one,zero_add,zero_sub,gy,grad,
    ← theta_eq h,rawA,tilt_theta,progress]
  have u := slow_pos he
  have m : 0 < response (sourceU w x) :=
    div_pos h (add_pos (by norm_num [b]) h)
  unfold width
  field_simp
  ring

variable {s : Set ℝ} {Z : ℝ → ℝ}

theorem point_deriv (he : η ∈ slowBox) (h : 0 < sourceU w x) (e : 0 < Z x)
    (d : HasDerivWithinAt Z (rawRate w η p x (Z x)) s x) :
    HasDerivWithinAt (fun t => point η (sourceU w t) (Z t))
      ((w.sign/progress w η x (Z x)) • dynamics η p (point η (sourceU w x) (Z x))) s x := by
  have v := (source_deriv w x).hasDerivWithinAt (s := s)
  have u := (prey_deriv (sourceU w x)).comp_hasDerivWithinAt _ v
  apply (v.prodMk (u.add (d.const_mul η))).congr_deriv
  have a := slow_pos he
  have b := speed_pos h e
  have i : w.sign/progress w η x (Z x)*(-η*speed (sourceU w x) (Z x)) = -(w.sign*width) := by
    rw [show progress w η x (Z x) = η*speed (sourceU w x) (Z x)/width by
      unfold progress speed; ring]
    unfold width
    field_simp
  rw [point_velocity h e,smul_smul,i,grad_eq w he p x e]
  ext
  · simp
  simp only [Prod.smul_snd,smul_eq_mul,df]
  unfold width
  cases w <;> simp only [Wing.sign] <;> ring

theorem accel_deriv (he : η ∈ slowBox) (hx : x ∈ s)
    (h : ∀ t ∈ s, 0 < sourceU w t) (e : ∀ t ∈ s, 0 < Z t)
    (d : HasDerivWithinAt Z (rawRate w η p x (Z x)) s x) :
    HasDerivWithinAt (fun t => accel η p (sourceU w t) (Z t))
      (-rawA w η p x (Z x) (Z x)*accel η p (sourceU w x) (Z x) +
        w.sign*fan η p (sourceU w x) (Z x)) s x := by
  let F := dynamics η p
  let X := fun t => point η (sourceU w t) (Z t)
  have a := h x hx
  have b := e x hx
  have u : ContDiffAt ℝ 2 F (X x) := by
    simpa [oriented_one,F] using smooth (X := X x) a 1 η p
  have g := acceleration_deriv u (speed_ne he p a b) (point_deriv he a b d)
  have c (t) (ht : t ∈ s) : accel η p (sourceU w t) (Z t) = acceleration F (X t)/η := by
    rw [show acceleration F (X t) = _ from accel_eq he p (h t ht) (e t ht),
      mul_div_cancel_left₀ _ (slow_pos he).ne']
  apply ((g.div_const η).congr c (c x hx)).congr_deriv
  dsimp only [F,X]
  rw [mul_add,← mul_assoc,fan_eq he p a b,damping_eq he p a b,accel_eq he p a b]
  have i := slow_pos he
  field_simp
  ring

end Field

end Trace

end
end RKPilot.Physical.Finite
