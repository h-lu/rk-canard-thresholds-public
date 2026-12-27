module
public import RKPilot.Finite.RayTests

/-! The two derivative estimates for the actual matching attack chosen by the original RK section problem. -/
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

include l

theorem tests : l.lane.Trial (P t x v) (S t x v) := by
  refine ⟨l.P_smooth,?_,common ..,fun _ h => l.normal h,
    fun _ h _ i u w => l.check_first h w i u,fun _ h _ _ i e u w => l.check_second h w i e u⟩
  intro w
  have e : Road.centralPath (S t x v w) = surface w x.1.1 x.2.1 t x.1.2 (step x) :=
    funext (S_zero t x v w)
  rw [e,P_zero]
  simp only [lane,place,keep_zero]
  exact comparison w l.valid l.model

def attackError (t : ℝ) (x : Point) :=
  cp*Lh (Physical.lift x.1.1 x.2.1 t) x.1.2 (step x) -
    offer x.1.1 x.2.1 t x.1.2 (step x)

theorem attack_jet :
    Jet (path (attackError t) x v) (l.lane.chosen 0-P t x v 0)
      (deriv l.lane.chosen 0-deriv (P t x v) 0)
      (deriv (deriv l.lane.chosen) 0-deriv (deriv (P t x v)) 0) := by
  refine ((Jet.of_smooth l.lane.smooth_root).sub (Jet.of_smooth l.P_smooth)).congr ?_
  filter_upwards [l.chosen] with r hr
  simp only [hr, path, attackError, P, duration, point]

theorem attack_bounds :
    ContDiffAt ℝ 2 (path (attackError t) x v) 0 ∧
    |path (attackError t) x v 0| ≤ 3/10^189 ∧
    |deriv (path (attackError t) x v) 0| ≤ 2/10^110 ∧
    |deriv (deriv (path (attackError t) x v)) 0| ≤ 2/10^36 := by
  rw [l.attack_jet.value,l.attack_jet.first.deriv,l.attack_jet.second.deriv]
  exact ⟨l.attack_jet.smooth,l.tests.value,l.tests.tangent,l.tests.curvature⟩
end Ray


end Focus

end Inner

end
end RKPilot.Physical.Finite
