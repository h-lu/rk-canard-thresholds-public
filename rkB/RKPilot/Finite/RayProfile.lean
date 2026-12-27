module
public import RKPilot.Finite.RaySurface

/-! The trial graph and its small attack perturbations satisfy the fixed-target transfer requirements. -/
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

open Motion Scan
open scoped Matrix.Norms.Elementwise
namespace Ray
variable {x v : Point} {t : ℝ} {w : Wing} (l : Ray t x v)

open Motion.Road
variable {p : ℝ → ℝ} (h : Lane.Path p)
attribute [local irreducible] Data.trial surface offer

include l h

theorem mild (a : |deriv p 0-deriv (P t x v) 0| ≤ 2/10^110)
    (b : deriv (deriv p) 0 = deriv (deriv (P t x v)) 0) (w : Wing) :
    (l.lane.road h w).Mild := by
  refine ⟨?_,l.entry_bound w,?_,l.eta_bound,?_,?_⟩
  · change 1/160 ≤ step (keep x v 0)
    rw [keep_zero]; exact l.band_k.1
  · intro i
    exact (Motion.Bound.const (weights i) (show ‖weights i‖ ≤ 1 by
      fin_cases i <;> norm_num [weights,Matrix.cons_val])).widen le_rfl (by norm_num) (by norm_num)
  · refine ⟨h.smooth,?_,?_,?_⟩
    · simpa only [Complex.norm_real] using! room_p (h.inside 0)
    · change ‖deriv p 0‖ ≤ 1
      have g := abs_le.mp l.P_bounds.1
      rw [Real.norm_eq_abs,abs_le]
      rw [abs_le] at a
      constructor <;> linarith only [a.1,a.2,g.1,g.2]
    change ‖deriv (deriv p) 0‖ ≤ 1
    rw [b,Real.norm_eq_abs]; exact l.P_bounds.2.trans (by norm_num)
  apply copy l.time_bounds
  filter_upwards [l.near] with r hr
  change step (keep x v r) = step (point x v r)
  rw [hr]

omit h in
theorem raw_zero (p : ℝ → ℝ) (h : Lane.Path p) (w : Wing) (b z : ℝ) :
    Motion.residual (l.lane.road h w).raw (S t x v w) (Motion.base b,z) =
    rawGap w x.1.1 x.2.1 t x.1.2 (step x) (p 0) b z := by
  simp only [Motion.residual,Road.raw,Lane.road,Motion.base,lane,keep_zero,place,
    Finite.position,Model.setup,Circle.Setup.rise,Circle.Setup.travel,rawGap,Flight.actual,S,
    point_zero,duration_zero]

theorem normal (a : |p 0 - P t x v 0| ≤ Lane.move)
    (b : |deriv p 0-deriv (P t x v) 0| ≤ 2/10^110)
    (c : deriv (deriv p) 0 = deriv (deriv (P t x v)) 0) (w : Wing) :
    (l.lane.road h w).Profile (S t x v w) := by
  have m : centralPath (S t x v w) = surface w x.1.1 x.2.1 t x.1.2 (step x) :=
    funext (S_zero t x v w)
  refine ⟨l.mild h b c w,fun D _ => l.trial_smooth w D,?_,?_,fun _ => l.side_bound w,
    fun _ => l.first_bound w,fun _ => l.second_bound w,?_⟩
  · rw [m]; exact surface_inside w l.valid l.legal
  · intro r hr s hs
    rw [m]
    exact (surface_lip w l.valid l.legal hr hs).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  intro r hr
  rw [m,l.raw_zero]
  have u := raw_estimate w l.valid l.legal (h.inside 0) hr (surface_inside w l.valid l.legal hr)
  rw [sub_self,abs_zero,mul_zero,zero_add] at u
  refine u.trans ?_
  rw [P_zero] at a
  change _ ≤ 1/10^175*step (keep x v 0)*Carry.sharp (eta (keep x v 0).1.2) r
  rw [keep_zero]
  have g := Carry.sharp_min (slow_mem l.valid.arg) r
  unfold Lane.move at a
  linarith only [mul_le_mul_of_nonneg_left a l.legal.1,
    mul_le_mul_of_nonneg_left g l.legal.1,l.legal.1]
end Ray


end Focus

end Inner

end
end RKPilot.Physical.Finite
