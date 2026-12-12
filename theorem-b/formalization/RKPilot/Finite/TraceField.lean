module
public import RKPilot.Finite.TraceColumns

/-! The first and second derivatives of the unmodified affine-coordinate vector field. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Field
def dp (U : ℝ) := b/(b+U)^2
def ddp (U : ℝ) := -2*b/(b+U)^3
def df (U : ℝ) := 2*(u-U)
def dx (X : Plane) := dp X.1*(prey X.1-X.2)+response X.1*df X.1
def gx (η p : ℝ) (X : Plane) := η*chartAttack η p*dp X.1*X.2
def gy (η p U : ℝ) := η*(chartAttack η p*response U-m)
def dxx (X : Plane) :=
  ddp X.1*(prey X.1-X.2)+2*dp X.1*df X.1-2*response X.1
def act (η p : ℝ) (X Y : Plane) : Plane :=
  (dx X*Y.1 - response X.1*Y.2,gx η p X*Y.1 + gy η p X.1*Y.2)
def quad (η p : ℝ) (X Y : Plane) : Plane :=
  (dxx X*Y.1^2-2*dp X.1*Y.1*Y.2,
    η*chartAttack η p*(ddp X.1*X.2*Y.1^2+2*dp X.1*Y.1*Y.2))

variable {U η p j : ℝ} {X : Plane}

theorem resp_deriv (h : 0 < U) : HasDerivAt response (dp U) U := by
  have a := add_pos (by norm_num [b] : 0 < b) h
  unfold response dp
  convert (hasDerivAt_id' U).fun_div ((hasDerivAt_id' U).const_add b) a.ne' using 1
  ring

theorem dp_deriv (h : 0 < U) : HasDerivAt dp (ddp U) U := by
  have a := add_pos (by norm_num [b] : 0 < b) h
  apply ((hasDerivAt_const U b).fun_div (((hasDerivAt_id' U).const_add b).pow 2)
    (pow_ne_zero 2 a.ne')).congr_deriv
  simp only [ddp,Pi.pow_apply,Nat.cast_ofNat]
  field_simp
  ring

theorem df_deriv (U : ℝ) : HasDerivAt df (-2) U := by
  simpa only [mul_neg_one] using! ((hasDerivAt_id' U).const_sub u).const_mul 2

theorem drift_deriv {f : ℝ → Plane} {t : ℝ} {Y : Plane} (h : 0 < (f t).1)
    (e : HasDerivAt f Y t) (η p : ℝ) :
    HasDerivAt (fun u => dynamics η p (f u)) (act η p (f t) Y) t := by
  have d := (resp_deriv h).comp t (first_deriv e)
  have b := (prey_deriv (f t).1).comp t (first_deriv e)
  have v := (d.mul (b.sub (second_deriv e))).prodMk
    ((((d.const_mul (chartAttack η p)).sub_const m).const_mul η).mul (second_deriv e))
  apply v.congr_deriv
  ext <;> simp only [Function.comp_apply,act,dx,gx,gy,df,Pi.sub_apply] <;> ring

theorem act_deriv {f : ℝ → Plane} {t : ℝ} {Y : Plane} (h : 0 < (f t).1)
    (e : HasDerivAt f Y t) (η p : ℝ) :
    HasDerivAt (fun u => act η p (f u) Y) (quad η p (f t) Y) t := by
  have a := first_deriv e
  have b := second_deriv e
  have d := (resp_deriv h).comp t a
  have d' := (dp_deriv h).comp t a
  have n := (prey_deriv (f t).1).comp t a
  have n' := (df_deriv (f t).1).comp t a
  have m₁ := (d'.mul (n.sub b)).add (d.mul n')
  have m₂ := (d'.const_mul (η*chartAttack η p)).mul b
  have m₃ := ((d.const_mul (chartAttack η p)).sub_const m).const_mul η
  have v := ((m₁.mul_const Y.1).sub (d.mul_const Y.2)).prodMk
    ((m₂.mul_const Y.1).add (m₃.mul_const Y.2))
  apply v.congr_deriv
  ext <;> simp only [Function.comp_apply,quad,dxx,df,Pi.sub_apply] <;> ring

def oriented (j η p : ℝ) (X : Plane) := j • dynamics η p X

theorem smooth (h : 0 < X.1) (j η p : ℝ) : ContDiffAt ℝ 2 (oriented j η p) X := by
  have a := add_pos (by norm_num [b] : 0 < b) h
  unfold oriented dynamics response prey
  fun_prop (disch := exact a.ne')

theorem straight (X Y : Plane) : HasDerivAt (fun t : ℝ => X+t • Y) Y 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const Y).const_add X

theorem jacobian_eq (h : 0 < X.1) (j η p : ℝ) (Y : Plane) :
    jacobian (oriented j η p) X Y = j • act η p X Y := by
  let f := fun t : ℝ => X+t • Y
  have e : f 0 = X := by simp [f]
  have a : 0 < (f 0).1 := by rw [e]; exact h
  have i := ((smooth a j η p).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _
    (straight X Y)
  have k := (drift_deriv a (straight X Y) η p).const_smul j
  have u := i.unique k
  rwa [e] at u

theorem hessian_eq (h : 0 < X.1) (j η p : ℝ) (Y : Plane) :
    hessian (oriented j η p) X Y Y = j • quad η p X Y := by
  let f := fun t : ℝ => X+t • Y
  have e : f 0 = X := by simp [f]
  have a : 0 < (f 0).1 := by rw [e]; exact h
  have d : ContDiffAt ℝ 1 (jacobian (oriented j η p)) (f 0) :=
    (smooth a j η p).fderiv_right (by decide)
  have i := (d.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ (straight X Y)
  have b : HasDerivAt (fun t => jacobian (oriented j η p) (f t) Y)
      (hessian (oriented j η p) (f 0) Y Y) 0 := by
    simpa using! i.clm_apply (hasDerivAt_const 0 Y)
  have k := (act_deriv a (straight X Y) η p).const_smul j
  have v : ∀ᶠ t in 𝓝 (0:ℝ), 0 < (f t).1 :=
    (straight X Y).continuousAt.fst.eventually (lt_mem_nhds a)
  have u := b.unique (k.congr_of_eventuallyEq (v.mono fun _ ht => jacobian_eq ht j η p Y))
  rwa [e] at u

end Field

end Trace

end
end RKPilot.Physical.Finite
