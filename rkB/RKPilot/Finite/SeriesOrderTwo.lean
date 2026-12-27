module
public import RKPilot.Finite.SeriesTranslate

/-! The mean increment and the midpoint identity cancel the linear dependence of the selected graph and attack on step size. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

variable {K : Type} [CommRing K] {p q d : Poly K} {a : Data K} {b : Vector K} {n m : ℕ}

namespace Station
variable (z : Station n a) (u : Nil a)
include u

theorem translateW : High n ((a.rule n).residualW z.trial) := by
  have y := move_high (d := z.half) ((high_right _ (high_left high_S _)).weaken (by decide))
    z.steady.symm.high
  have k : (a.rule n).residualW z.trial =
      move z.half (S*z.F*diff (a.line+z.V) 0-((X+X)*z.F-z.G)) := by
    rw [Rule.residualW,Rule.descent,z.normal u,z.advance_eq u,
      show (a.rule n).divided = diff from rfl,show z.trial.V = z.V from rfl,← z.line_rate,← z.half_twice,
      midpoint (z.nil_half u),map_sub,map_mul,map_mul,map_sub,map_mul,map_add,
      move_S,move_X,show (a.rule n).s = S from rfl]
    have b : S*((a.rule n).h*(a.rule n).pace z.trial) = z.half+z.half := by
      rw [z.half_twice]; exact z.advance_eq u
    rw [show a.line+z.V = z.W from rfl,← z.pace u]
    linear_combination -((a.rule n).pace z.trial)*b
  rwa [k]

theorem equations : Equations n a z.trial :=
  ⟨z.unit,z.translateF u,z.translateG u,z.translateW u⟩

end Station

theorem Nil.still (h : Nil a) (e : a.c+a.c+(a.c+a.c) = 1) (n : ℕ) :
    (a.trial n).V = (a.still.trial n).V ∧ (a.trial n).B = (a.still.trial n).B :=
  ((a.station n e).equations h).recover (a₀ := a.still) rfl rfl rfl

end Series

end
end RKPilot.Physical.Finite
