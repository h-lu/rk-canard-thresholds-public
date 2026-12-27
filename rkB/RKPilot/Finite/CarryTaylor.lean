module
public import RKPilot.Finite.CarryField

/-! Taylor bounds with a uniform cubic remainder on a physical flight. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Carry
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff
variable {w : Wing} {T : Method} {η k D d f p z : ℝ}

open Trace
variable {X Y : Plane} {V : Plane → Plane}


theorem path_bound {F G : ℝ → Plane} {C t : ℝ}
    (d : ∀ s ∈ Icc 0 k, HasDerivWithinAt F (G s) (Icc 0 k) s)
    (h : ∀ s ∈ Icc 0 k, ‖G s‖ ≤ C) (ht : t ∈ Icc 0 k) :
    ‖F t-F 0‖ ≤ C*t := by
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] using
    (convex_Icc (0:ℝ) k).norm_image_sub_le_of_norm_hasDerivWithin_le d h (left_mem_Icc.mpr
      (ht.1.trans ht.2)) ht

def quadratic (V : Plane → Plane) (X : Plane) (t : ℝ) :=
  X + t • V X + (t^2/2) • jacobian V X (V X)

namespace Rough
variable (v : Rough V)
include v

omit v in
theorem segment {t : ℝ} (a : X ∈ site) (b : Y ∈ site) (h : t ∈ Icc (0:ℝ) 1) :
    X + t • (Y-X) ∈ site := by
  have j := site_convex a b (sub_nonneg.mpr h.2) h.1 (sub_add_cancel 1 t)
  rw [smul_sub,← add_sub_assoc]
  rwa [sub_smul,one_smul,sub_add_eq_add_sub] at j

theorem line_bounds (a : X ∈ site) (b : Y ∈ site) :
    ‖V Y - V X‖ ≤ 100*‖Y-X‖ ∧
      ‖V Y - V X - jacobian V X (Y-X)‖ ≤ 100*‖Y-X‖^2 := by
  let U := Y-X
  let g := fun t : ℝ => X + t • U
  let P := fun t => jacobian V (g t) U
  have g0 : g 0 = X := by simp [g]
  have g1 : g 1 = Y := by simp [g,U]
  have i (t) (h : t ∈ Icc (0:ℝ) 1) : g t ∈ site := segment a b h
  have d (t : ℝ) : HasDerivAt g U t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const U).const_add X
  have j (t) (h : t ∈ Icc (0:ℝ) 1) : HasDerivAt (V ∘ g) (P t) t :=
    ((v.smooth _ (i t h)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (d t)
  have p (t) (h : t ∈ Icc (0:ℝ) 1) : HasDerivAt P (hessian V (g t) U U) t := by
    have m : ContDiffAt ℝ 1 (jacobian V) (g t) := (v.smooth _ (i t h)).fderiv_right (by decide)
    have l := (m.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (d t)
    simpa using! l.clm_apply (hasDerivAt_const t U)
  have e := right_mem_Icc.mpr (zero_le_one' ℝ)
  constructor
  · simpa only [Function.comp_apply,g0,g1,mul_one] using
      path_bound (fun t h => (j t h).hasDerivWithinAt) (fun t h => v.jac (i t h) U) e
  have n (t) (h : t ∈ Icc (0:ℝ) 1) : ‖P t - P 0‖ ≤ 100*‖U‖^2 :=
    (path_bound (fun u hu => (p u hu).hasDerivWithinAt) (fun u hu => v.quad (i u hu) U) h).trans
      (mul_le_of_le_one_right (by positivity) h.2)
  have l (t : ℝ) : HasDerivAt (fun t : ℝ => t • P 0) (P 0) t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const (P 0)
  have r := path_bound (fun t h => ((j t h).sub (l t)).hasDerivWithinAt) n e
  simpa only [Pi.sub_apply,Function.comp_apply,g0,g1,mul_one,zero_smul,one_smul,sub_zero,
    sub_right_comm,P] using r

theorem fly {g : ℝ → Plane} (hk : 0 ≤ k) (f : flight V k g) (a : g 0 = X)
    (b : MapsTo g (Icc 0 k) site) : ‖g k - quadratic V X k‖ ≤ 10^6 * k^3 := by
  have l := left_mem_Icc.mpr hk
  have x : X ∈ site := a ▸ b l
  have u (t) (h : t ∈ Icc 0 k) : ‖g t-X‖ ≤ 10*k := by
    rw [← a]
    exact (path_bound f.2 (fun _ h => v.speed _ (b h)) h).trans
      (mul_le_mul_of_nonneg_left h.2 (by norm_num))
  have e (t) (h : t ∈ Icc 0 k) : ‖V (g t)-V X‖ ≤ 1000*k :=
    (v.line_bounds x (b h)).1.trans (by linarith only [u _ h])
  have j (t : ℝ) : HasDerivAt (fun t : ℝ => X+t • V X) (V X) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (V X)).const_add X
  have m (t) (h : t ∈ Icc 0 k) : ‖g t-X-t • V X‖ ≤ 1000*k^2 := by
    have c := path_bound (fun t h => (f.2 t h).sub (j t).hasDerivWithinAt) e h
    simp only [Pi.sub_apply,a,zero_smul,add_zero,sub_self,sub_zero,← sub_sub] at c
    exact c.trans (by linarith only [mul_le_mul_of_nonneg_left h.2 hk])
  have q (t) (h : t ∈ Icc 0 k) :
      ‖V (g t) - (V X + t • jacobian V X (V X))‖ ≤ 10^6 * k^2 := by
    have y := (v.line_bounds x (b h)).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (u _ h) 2) (by norm_num))
    have z := (v.jac x _).trans (mul_le_mul_of_nonneg_left (m _ h) (by norm_num))
    rw [map_sub,map_smul] at z
    rw [← sub_sub]
    have t := norm_add_le_of_le y z
    rw [sub_add_sub_cancel] at t
    exact t.trans (by linarith only [sq_nonneg k])
  have s (t : ℝ) : HasDerivAt (quadratic V X) (V X + t • jacobian V X (V X)) t := by
    have g : HasDerivAt (fun t : ℝ => t^2/2) t t := by
      apply (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv
      norm_num
    exact (j t).add (g.smul_const _)
  have y := path_bound (fun t h => (f.2 t h).sub (s t).hasDerivWithinAt) q (right_mem_Icc.mpr hk)
  have c : quadratic V X 0 = X := by simp [quadratic]
  rw [Pi.sub_apply,Pi.sub_apply,c,a,sub_self,sub_zero] at y
  exact y.trans_eq (by ring)

end Rough

end Carry

end
end RKPilot.Physical.Finite
