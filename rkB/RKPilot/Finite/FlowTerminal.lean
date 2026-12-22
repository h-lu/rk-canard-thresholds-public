module
public import RKPilot.Finite.FlowPeriodic
public import RKPilot.Finite.LastSensitivity

/-! Smooth dependence along the unswitched physical arc through the first section. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Shooting
open Operator
variable {w : Wing} {η p z u v x : ℝ}

def segment (t : ℝ) := handoff + (-handoff)*t
def lastSystem (w : Wing) (a : Plane × ℝ × ℝ) :=
  -handoff * rawRate w a.1.1 a.1.2 (segment a.2.1) a.2.2

theorem segment_maps : MapsTo segment (Icc 0 1) lastArc := by
  intro t ht
  unfold segment handoff
  constructor <;> try unfold handoff
  all_goals linarith [ht.1,ht.2]

theorem outgoing_sol (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    {G : Plane → ℝ} (e : G (η,p) = incident w η p handoff) :
    Sol (lastSystem w) G (η,p) (outgoing w η p ∘ segment) := by
  have s := outgoing_spec w he hp
  refine ⟨by simpa [segment,e] using s.2.2,?_⟩
  intro t ht
  have d : HasDerivAt segment (-handoff) t := by
    simpa only [mul_one,segment] using! ((hasDerivAt_id' t).const_mul (-handoff)).const_add handoff
  exact (s.1 _ (segment_maps ht)).scomp t d.hasDerivWithinAt segment_maps

theorem last_smooth (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 (lastSystem w) ((η,p),t,(outgoing w η p ∘ segment) t) := by
  intro t ht
  have a := (last_pos w (segment_maps ht)).ne'
  have b := (mul_pos (slow_pos he) (last_height ((outgoing_spec w he hp).2.1
    (segment_maps ht)))).ne'
  unfold lastSystem rawRate rawNumer tilt sourceU prey distU segment
  fun_prop (disch := first | exact a | exact b)

theorem excess_germ (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    ∃ f : Plane → ℝ, ContDiffAt ℝ 2 f (η,p) ∧
      ∀ᶠ q in 𝓝 (η,p), q.1 ∈ slowBox → q.2 ∈ pBox → f q = finalExcess w q.1 q.2 := by
  obtain ⟨G,c,s⟩ := incident_germ w he hp handoff_turn
  have ht : (1:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have sol := outgoing_sol w he hp (s.self_of_nhds he hp)
  refine ⟨fun q => shoot (lastSystem w) G q 1,shoot_smooth c sol (last_smooth w he hp) ht,?_⟩
  filter_upwards [s] with q hq
  intro he' hp'
  have e := (outgoing_sol w he' hp' (hq he' hp')).chosen (last_smooth w he' hp') ht
  simpa [Function.comp_apply,segment,finalExcess] using e

theorem split_germ (he : η ∈ slowBox) (hp : p ∈ pBox) :
    ∃ f : Plane → ℝ, ContDiffAt ℝ 2 f (η,p) ∧
      ∀ᶠ q in 𝓝 (η,p), q.1 ∈ slowBox → q.2 ∈ pBox → f q = sectionDiff q.1 q.2 := by
  obtain ⟨R,cR,hR⟩ := excess_germ .repelling he hp
  obtain ⟨A,cA,hA⟩ := excess_germ .attracting he hp
  refine ⟨fun x => R x-A x,cR.sub cA,?_⟩
  filter_upwards [hR,hA] with q r a
  exact fun he' hp' => congrArg₂ (· - ·) (r he' hp') (a he' hp')

end Shooting

end
end RKPilot.Physical.Finite
