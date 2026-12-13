module
public import RKPilot.Finite.FlightResidual

/-! Holomorphic perturbations in the physical controls and both section coordinates. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner.Flight
open Series

attribute [local irreducible] Data.trial
variable {w : Wing} {q d y k p D z : ℂ → ℂ} {t i : ℂ}

theorem ladder_diff (t : ℂ) (h : DifferentiableAt ℂ q i) (l : DifferentiableAt ℂ d i)
    (m : DifferentiableAt ℂ y i) (b : DifferentiableAt ℂ k i) (u : y i ≠ 0) :
    DifferentiableAt ℂ (fun r => ladder (q r) (d r) t (y r) (k r)) i := by
  exact ((Focus.rate_diff t h l m (b.const_mul (Physical.u:ℂ))).const_mul (cp:ℂ)).div
    (m.const_mul _) (mul_ne_zero (by norm_num [Focus.rho]) u)

theorem graph_diff (w : Wing) (t : ℂ) (h : DifferentiableAt ℂ q i) (l : DifferentiableAt ℂ d i)
    (m : DifferentiableAt ℂ y i) (b : DifferentiableAt ℂ k i) (u : DifferentiableAt ℂ D i) :
    DifferentiableAt ℂ (fun r => graph w (q r) (d r) t (y r) (k r) (D r)) i := by
  exact (Focus.polynomial t h l m (b.const_mul (Physical.u:ℂ))
    (u.const_mul (-(5/3)*(w.sign:ℂ)))).1.const_mul _

structure Ready (q d t y k p D z : ℂ) : Prop where
  panel : Focus.Panel q d t y
  duration : ‖k‖ ≤ 5/2
  attack : ‖p‖ ≤ 1
  position : ‖D‖ ≤ 3/100
  height : ‖z‖ ≤ 7/10

structure Smooth (q d : ℂ → ℂ) (t : ℂ) (y k p D z : ℂ → ℂ) (i : ℂ) : Prop where
  safe : Ready (q i) (d i) t (y i) (k i) (p i) (D i) (z i)
  gain : DifferentiableAt ℂ q i
  chain : DifferentiableAt ℂ d i
  slow : DifferentiableAt ℂ y i
  duration : DifferentiableAt ℂ k i
  attack : DifferentiableAt ℂ p i
  position : DifferentiableAt ℂ D i
  height : DifferentiableAt ℂ z i

theorem Smooth.arc (w : Wing) (a : Smooth q d t y k p D z i) :
    Arc (fun j => inward w (scheme (q j) (d j) t (k j))) (fun j => Flight.slow (y j))
      (fun j => price (Flight.slow (y j)) (p j)) (fun j => chart w (D j) (z j)) i := by
  have s := a.safe
  refine ⟨(room w s.panel.slow s.attack s.position s.height).1,(data s.panel s.duration).direction w,
    a.slow.const_mul _,((a.slow.const_mul _).mul a.attack).div_const _,
    (a.position.const_mul _).prodMk (a.height.const_mul _),?_,?_⟩
  · cases w
    · exact a.duration.const_mul _
    exact (a.duration.const_mul (Physical.u:ℂ)).neg
  intro j l
  have i' := a.gain
  have j' := a.chain
  cases w <;> simp only [inward,inverse,scheme,Focus.spec,Focus.setting,Data.sweep,Knobs.scheme] <;>
    fun_prop

theorem run_diff (w : Wing) (a : ∀ᶠ j in 𝓝 i, Smooth q d t y k p D z j) :
    DifferentiableAt ℂ (fun r => run w (q r) (d r) t (y r) (k r) (p r) (D r) (z r)) i := by
  have u := Arc.step_diff (a.mono fun _ s => s.arc w)
  exact (u.fst.const_mul _).prodMk (u.snd.const_mul _)

theorem residual_diff (w : Wing) (a : ∀ᶠ j in 𝓝 i, Smooth q d t y k p D z j) :
    DifferentiableAt ℂ (fun r => residual w (q r) (d r) t (y r) (k r) (p r) (D r) (z r)) i := by
  have u := run_diff w a
  have s := a.self_of_nhds
  exact u.snd.sub (graph_diff w t s.gain s.chain s.slow s.duration u.fst)
end Inner.Flight


end
end RKPilot.Physical.Finite
