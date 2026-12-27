module
public import RKPilot.Finite.TinyDerivative

/-! Absorb the linear term on a short interval and verify the corrected graph comparison for every remaining positive step. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

namespace Focus
open Pack (Book Key)
open Pack.Certificate

namespace Tiny
open Carry (central extended tip sharp origin)
open Trace (selected)

open Flight
attribute [local irreducible] Data.trial

variable {k : ℝ}

theorem Anchor.cubic_bound (a : Anchor) (h : k ∈ Ioc 0 splitStep) :
    |a.error k| ≤ 1/10^55*k^3*a.W := by
  have i : Icc 0 k ⊆ Icc 0 splitStep := Icc_subset_Icc_right h.2
  have j : (0:ℝ) ∈ Icc 0 k := left_mem_Icc.mpr h.1.le
  have d (x : ℝ) (hx : x ∈ Icc 0 k) :
      HasDerivWithinAt a.error (a.errRate x) (Icc 0 k) x :=
    (a.derivative (i hx)).hasDerivWithinAt
  obtain ⟨x,hx,m⟩ := isCompact_Icc.exists_isMaxOn ⟨0,j⟩ (HasDerivWithinAt.continuousOn d).abs
  let c := a.W/10^159*k^2 + 10^11*|a.error x|
  have l := a.W_pos
  have b (y : ℝ) (hy : y ∈ Icc 0 k) : ‖a.errRate y‖ ≤ c :=
    (a.estimate (i hy)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1 hy.2 2) (by positivity))
      (mul_le_mul_of_nonneg_left (m hy) (by norm_num)))
  have t := (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le d b j hx
  rw [a.error_zero,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx.1] at t
  have u := t.trans (mul_le_mul_of_nonneg_left hx.2 (by unfold c; positivity))
  have v := mul_le_mul_of_nonneg_left h.2 (abs_nonneg (a.error x))
  unfold splitStep at v
  unfold c at u
  refine (show |a.error k| ≤ |a.error x| from m (right_mem_Icc.mpr h.1.le)).trans ?_
  linarith only [v,u,mul_nonneg (pow_nonneg h.1.le 3) l.le]

variable {q d t y : ℝ}
theorem certified (s : Scan.Slice q d t y) (m : Model (lift q d t) y k)
    (h : k ∈ Ioc 0 splitStep) : Carry.Corrected m (shift q d t y k) (patched q d t y k) := by
  have i := shift_le s (unit h)
  refine ⟨i.trans (small h),i,patched_equal q d t k s.arg,
    fun w _ => patched_close w s h,fun w _ a _ b => patched_lip w s h a b,?_⟩
  intro w D a
  let u : Anchor := ⟨w,q,d,t,y,D,s,a⟩
  have b := u.cubic_bound h
  rw [u.read_error h] at b
  exact b

theorem value (s : Scan.Slice q d t y) (h : k ∈ stepRange) :
    |normalized q d t y (zStep y k)-trial q d t y (zStep y k)| ≤ 1/10^16 := by
  rcases le_total splitStep k with i|i
  · exact positive s h i
  let m := Model.lifted s.gain_mem s.chain_mem s.moment_mem s.arg h
  exact corrected s m (certified s m ⟨h.1,i⟩)

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite
