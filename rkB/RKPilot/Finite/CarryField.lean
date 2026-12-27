module
public import RKPilot.Finite.CarryClock

/-! A quantitative second-order comparison in the original affine state coordinates. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Carry
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff
variable {w : Wing} {T : Method} {η k D d f p z : ℝ}

open Trace Trace.Field
variable {X Y : Plane} {V : Plane → Plane}

abbrev site := Icc (18/100:ℝ) (62/100) ×ˢ Icc (3/10:ℝ) (4/10)

theorem site_pos (h : X ∈ site) : 0 < X.1 := lt_of_lt_of_le (by norm_num) h.1.1
theorem site_convex : Convex ℝ site := (convex_Icc ..).prod (convex_Icc ..)

theorem halves (h : ‖Y‖ ≤ 1) : Y.1 ∈ box (-1) 1 ∧ Y.2 ∈ box (-1) 1 := by
  simpa [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le,box,IntervalRat.mem_def] using h

theorem pair_cap {n : ℕ} {X : Plane}
    (a : X.1 ∈ box (-n) n (by linarith [Nat.cast_nonneg (α := ℚ) n])) (b : X.2 ∈ box (-n) n (by linarith [Nat.cast_nonneg (α := ℚ) n])) : ‖X‖ ≤ n := by
  simpa [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le,box,IntervalRat.mem_def] using And.intro a b

structure Rough (V : Plane → Plane) : Prop where
  smooth : ∀ X ∈ site, ContDiffAt ℝ 2 V X
  speed : ∀ X ∈ site, ‖V X‖ ≤ 10
  first : ∀ X ∈ site, ∀ Y : Plane, ‖Y‖ ≤ 1 → ‖jacobian V X Y‖ ≤ 100
  second : ∀ X ∈ site, ∀ Y : Plane, ‖Y‖ ≤ 1 → ‖hessian V X Y Y‖ ≤ 100

theorem rough (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    Rough (oriented w.sign η p) := by
  have e := slow_rat he
  have q := p_rat hp
  have a := sign_mem w
  have x {X : Plane} (h : X ∈ site) : X.1 ∈ box (18/100) (62/100) := by
    have i := h.1; norm_num [box,IntervalRat.mem_def] at i ⊢; exact i
  have y {X : Plane} (h : X ∈ site) : X.2 ∈ box (3/10) (4/10) := by
    have i := h.2; norm_num [box,IntervalRat.mem_def] at i ⊢; exact i
  refine ⟨fun _ h => smooth (site_pos h) _ _ _,?_,?_,?_⟩
  · intro U h
    have u := x h
    have v := y h
    apply pair_cap (n := 10) <;>
      simp only [oriented,dynamics,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,chartAttack,Physical.m,response,
        Physical.b,prey] <;> flow_bound
  · intro U h Y hy
    have u := x h
    have v := y h
    obtain ⟨i,j⟩ := halves hy
    rw [jacobian_eq (site_pos h)]
    apply pair_cap (n := 100) <;>
      simp only [act,dx,dp,df,Physical.u,gx,gy,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,chartAttack,
        Physical.m,response,prey,Physical.b,sq] <;> flow_bound
  intro U h Y hy
  have u := x h
  have v := y h
  obtain ⟨i,j⟩ := halves hy
  rw [hessian_eq (site_pos h)]
  have r : ∀ x : ℝ, x^3=x*x*x := by intro t; ring
  apply pair_cap (n := 100) <;>
    simp only [quad,dxx,dp,ddp,df,Physical.u,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,chartAttack,
      response,prey,Physical.b,sq,r] <;> flow_bound

namespace Rough
variable (v : Rough V)
include v

theorem jac (h : X ∈ site) (Y : Plane) : ‖jacobian V X Y‖ ≤ 100*‖Y‖ := by
  by_cases l : Y = 0
  · simp [l]
  have t := norm_pos_iff.mpr l
  have a := v.first X h (‖Y‖⁻¹ • Y) (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ t.ne'])
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ t,mul_comm] at a
  exact a

theorem quad (h : X ∈ site) (Y : Plane) : ‖hessian V X Y Y‖ ≤ 100*‖Y‖^2 := by
  by_cases l : Y = 0
  · simp [l]
  have t := norm_pos_iff.mpr l
  have a := v.second X h (‖Y‖⁻¹ • Y) (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ t.ne'])
  rw [map_smul,map_smul,smul_apply,smul_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity),← mul_inv,inv_mul_le_iff₀ (by positivity),mul_comm] at a
  exact a.trans_eq (by rw [sq])

end Rough

end Carry

end
end RKPilot.Physical.Finite
