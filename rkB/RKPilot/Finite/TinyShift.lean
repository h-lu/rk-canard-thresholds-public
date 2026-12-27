module
public import RKPilot.Finite.TinyWeight

/-! Holomorphic step shifts of the trial price and surface vanish to second order, uniformly in distance. -/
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
variable {q d t y k D X Y : ℂ} {w : Wing}

def addP (q d t y k : ℂ) := ladder q d t y k-ladder q d t y 0
def addZ (w : Wing) (q d t y k D : ℂ) := graph w q d t y k D-graph w q d t y 0 D

theorem graph_flat (w : Wing) (q d t y D : ℂ) :
    HasDerivAt (fun k => graph w q d t y k D) 0 0 := by
  have scale (H : Data ℂ → ℂ → ℂ → ℂ)
      (a : HasDerivAt (fun z => H ((setting q d t).scheme.sweep z) (axis w D) (slow y)) 0 0) :
      HasDerivAt (fun k : ℂ => (81/200:ℂ)*H ((setting q d t).scheme.sweep (u*k))
        (axis w D) (slow y)) 0 0 := by
    have m : HasDerivAt (fun k : ℂ => (u:ℂ)*k) u 0 := by
      simpa using (hasDerivAt_id' (0:ℂ)).const_mul (u:ℂ)
    have b := a.comp_of_eq 0 m (by simp)
    simpa only [Function.comp_def, zero_mul, mul_zero] using! b.const_mul (81/200:ℂ)
  unfold graph sheet Flight.scheme spec
  exact scale Data.height (((scheme_order (setting q d t)).derivatives (axis w D) (slow y)).1)

set_option maxRecDepth 5000 in
theorem ladder_flat (q d t y : ℂ) : HasDerivAt (ladder q d t y) 0 0 := by
  have scale (C : Data ℂ → ℂ → ℂ)
      (a : HasDerivAt (fun z => C ((setting q d t).scheme.sweep z) (rho*y)) 0 0) :
      HasDerivAt (fun k : ℂ => cp*C ((setting q d t).scheme.sweep (u*k)) (rho*y)/(rho*y)) 0 0 := by
    have m : HasDerivAt (fun k : ℂ => (u:ℂ)*k) u 0 := by
      simpa using (hasDerivAt_id' (0:ℂ)).const_mul (u:ℂ)
    have b := a.comp_of_eq 0 m (by simp)
    simpa only [Function.comp_def, zero_mul, mul_zero, zero_div] using!
      (b.const_mul (cp:ℂ)).div_const ((rho:ℂ)*y)
  unfold ladder candidate rate high
  exact scale Data.column (((scheme_order (setting q d t)).derivatives 0 (rho*y)).2)

theorem addP_flat (q d t y : ℂ) : HasDerivAt (addP q d t y) 0 0 :=
  (ladder_flat q d t y).sub_const _

theorem addZ_flat (w : Wing) (q d t y D : ℂ) :
    HasDerivAt (fun k => addZ w q d t y k D) 0 0 := (graph_flat w q d t y D).sub_const _

@[simp] theorem addP_zero (q d t y : ℂ) : addP q d t y 0 = 0 := sub_self _
@[simp] theorem addZ_zero (w : Wing) (q d t y D : ℂ) : addZ w q d t y 0 D = 0 := sub_self _

theorem addP_diff (a : Panel q d t y) : Differentiable ℂ (addP q d t y) := by
  intro i
  unfold addP
  exact (ladder_diff (k := fun r => r) (i := i) t (differentiableAt_const q)
    (differentiableAt_const d) (differentiableAt_const y) differentiableAt_id a.nz).sub_const _

theorem addZ_diff (w : Wing) (q d t y D : ℂ) :
    Differentiable ℂ (fun k => addZ w q d t y k D) := by
  intro i
  unfold addZ
  exact (graph_diff (k := fun r => r) (i := i) w t (differentiableAt_const q)
    (differentiableAt_const d) (differentiableAt_const y) differentiableAt_id
    (differentiableAt_const D)).sub_const _

theorem addZ_move (w : Wing) (q d t y k : ℂ) : Differentiable ℂ (addZ w q d t y k) := fun _ =>
  (graph_diff w t (differentiableAt_const _) (differentiableAt_const _)
    (differentiableAt_const _) (differentiableAt_const _) differentiableAt_id).sub
  (graph_diff w t (differentiableAt_const _) (differentiableAt_const _)
    (differentiableAt_const _) (differentiableAt_const _) differentiableAt_id)

theorem addP_le (a : Panel q d t y) (h : ‖k‖ ≤ 1) : ‖addP q d t y k‖ ≤ ‖k‖^2 := by
  have j (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖ladder q d t y z-pCenter‖ ≤ 1/10^5 :=
    a.attack (show ‖(u:ℂ)*z‖ ≤ 1 by rw [norm_mul]; norm_num [u]; linarith)
  rw [← one_mul (‖k‖^2)]
  refine Cauchy.quadratic (addP_diff a).differentiableOn (by norm_num) (addP_zero ..)
    (addP_flat ..) ?_ h
  intro z hz
  unfold addP
  refine (norm_sub_le_norm_sub_add_norm_sub _ (pCenter:ℂ) _).trans ?_
  rw [norm_sub_rev _ (ladder q d t y 0)]
  exact (add_le_add (j z hz.le) (j 0 (by simp))).trans (by norm_num)

theorem addZ_le (w : Wing) (a : Panel q d t y) (h : ‖k‖ ≤ 1) (j : ‖D‖ ≤ 3/50) :
    ‖addZ w q d t y k D‖ ≤ ‖k‖^2 := by
  rw [← one_mul (‖k‖^2)]
  refine Cauchy.quadratic (addZ_diff w q d t y D).differentiableOn (by norm_num)
    (addZ_zero ..) (addZ_flat ..) ?_ h
  intro z hz
  exact (norm_sub_le ..).trans ((add_le_add (graph_cap w a (hz.le.trans (by norm_num)) j)
    (graph_cap w a (by norm_num) j)).trans (by norm_num))

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite
