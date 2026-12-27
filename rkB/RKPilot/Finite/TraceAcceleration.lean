module
public import RKPilot.Finite.TraceProjection
public import RKPilot.Finite.PhysicalColumns

/-! A normal acceleration identity for arbitrary C² planar fields on a parametrized arc. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

def tangent (v : Plane) := v.2/v.1
def second (V : Plane → Plane) (X : Plane) := jacobian V X (V X)
def acceleration (V : Plane → Plane) (X : Plane) := normal (tangent (V X)) (second V X)
def dampingRate (V : Plane → Plane) (X : Plane) :=
  normal (tangent (V X)) (jacobian V X (0,1))

theorem chain_rule {v : Plane} (h : v.1 ≠ 0) (L : Lin) :
    normal (tangent v) (L (L v)) =
      ((L v).1/v.1 + normal (tangent v) (L (0,1)))*normal (tangent v) (L v) := by
  have dec : L v = ((L v).1/v.1) • v + normal (tangent v) (L v) • ((0,1) : Plane) := by
    ext <;> simp [normal,tangent,h]
    ring
  have e : L (L v) = ((L v).1/v.1) • L v + normal (tangent v) (L v) • L (0,1) := by
    nth_rw 1 [dec]
    simp only [map_add,map_smul]
  rw [e]
  simp only [normal,Prod.snd_add,Prod.fst_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

variable {V : Plane → Plane} {f : ℝ → Plane} {x k : ℝ} {s : Set ℝ}

theorem tangent_deriv {v : Plane} (d : HasDerivWithinAt f (k • v) s x) (a : (f x).1 ≠ 0) :
    HasDerivWithinAt (fun t => tangent (f t)) (k*normal (tangent (f x)) v/(f x).1) s x := by
  apply ((Scan.second_within d).fun_div (Scan.first_within d) a).congr_deriv
  simp only [normal,tangent,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp

theorem acceleration_deriv (h : ContDiffAt ℝ 2 V (f x)) (v : (V (f x)).1 ≠ 0)
    (d : HasDerivWithinAt f (k • V (f x)) s x) :
    HasDerivWithinAt (fun t => acceleration V (f t))
      (k*(normal (tangent (V (f x))) (bush V (f x)) +
        dampingRate V (f x)*acceleration V (f x))) s x := by
  have v' : HasDerivWithinAt (fun t => V (f t)) (k • second V (f x)) s x := by
    have i := (h.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivWithinAt _ d
    rw [map_smul] at i
    exact i
  have j : ContDiffAt ℝ 1 (jacobian V) (f x) := h.fderiv_right (by decide)
  have a := (j.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivWithinAt _ d
  have c : HasDerivWithinAt (fun t => second V (f t)) (k • bush V (f x) + k • chain V (f x)) s x := by
    have b := a.clm_apply v'
    simp only [Function.comp_apply,map_smul,smul_apply] at b
    exact b
  have u := tangent_deriv v' v
  apply ((Scan.second_within c).sub (u.mul (Scan.first_within c))).congr_deriv
  have e := chain_rule v (jacobian V (f x))
  change normal _ (chain V (f x)) =
    ((second V (f x)).1/(V (f x)).1 + dampingRate V (f x))*acceleration V (f x) at e
  have i : k * (normal (tangent (V (f x))) (bush V (f x)) + normal (tangent (V (f x))) (chain V (f x))) -
      k*acceleration V (f x)/(V (f x)).1*(second V (f x)).1 =
      k*(normal (tangent (V (f x))) (bush V (f x)) + dampingRate V (f x)*acceleration V (f x)) := by
    rw [e]
    ring
  refine Eq.trans ?_ i
  simp only [normal,acceleration,Prod.snd_add,Prod.fst_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

end Trace

end
end RKPilot.Physical.Finite
