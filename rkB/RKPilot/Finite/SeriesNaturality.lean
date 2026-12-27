module
public import RKPilot.Finite.SeriesFixed

/-! Changing coefficient rings commutes with the trial. This allows univariate polynomial and complex evaluations to share the same finite recurrence. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra
variable {K L : Type} [CommRing K] [CommRing L] {p q u v : Poly K} {n m : ℕ}

namespace Data
variable (a : Data K) (f : K →+* L) (n : ℕ) (b : Vector K)

set_option maxHeartbeats 1600000 in
theorem push_map : (a.push n b).map (lift f) = (a.map f).push n (b.map (lift f)) := by
  simp [push,rule,map,State.map,Rule.source,Rule.descent,Rule.normal,Rule.mean,Rule.pace,
    Rule.fast,Rule.rem,Rule.advance,Rule.J,Rule.gain,Rule.drift,Rule.W,Rule.gap,Rule.mix,
    Rule.slow,Rule.shift,Rule.line,Rule.half]

theorem solve_map (k : ℕ) : (a.solve n k).map (lift f) = (a.map f).solve n k := by
  induction k with
  | zero => simp [solve,init,State.map]
  | succ k h => rw [solve,solve,push_map,h]

theorem trial_map : (a.trial n).map (lift f) = (a.map f).trial n :=
  a.solve_map f n _

end Data

end Series

end
end RKPilot.Physical.Finite
