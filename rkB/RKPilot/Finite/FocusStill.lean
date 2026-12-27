module
public import RKPilot.Finite.FocusContinuity

/-! At zero step all tableau entries disappear, exactly at every iteration of the series solver. -/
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

private theorem same_push (c : ℝ) (A B : Stage → Stage → ℝ) (n : ℕ) (v : Series.Vector ℝ) :
    (Data.mk c 0 A).push n v = (Data.mk c 0 B).push n v := by
  simp only [Data.push,Rule.source,Rule.descent,Rule.normal,Rule.rem,Rule.fast,Rule.gap,
    Rule.drift,Rule.advance,Rule.gain,Rule.J,Rule.shift,Rule.pace,Rule.mix,Rule.mean,Rule.W,
    Rule.line,Rule.half,Data.rule,Data.map,embed_apply,C_zero,zero_mul]

theorem same_series (c : ℝ) (A B : Stage → Stage → ℝ) (n : ℕ) :
    (Data.mk c 0 A).trial n = (Data.mk c 0 B).trial n := by
  suffices ∀ j, (Data.mk c 0 A).solve n j = (Data.mk c 0 B).solve n j from this _
  intro j
  induction j with
  | zero => rfl
  | succ j e => rw [Data.solve,Data.solve,e,same_push c A B]

theorem same_offer (q d t q' d' t' y : ℝ) :
    offer q d t y 0 = offer q' d' t' y 0 := by
  have e : (realData q d t 0).trial depth = (realData q' d' t' 0).trial depth :=
    same_series (1/4) (tableau q d t) (tableau q' d' t') depth
  have k : (realData q d t 0).column (rho*y) = (realData q' d' t' 0).column (rho*y) := by
    rw [Data.column_eq _ 0, Data.column_eq _ 0, e]
  rw [offer, offer, mul_zero, P0, P0, B, B, k]

end Focus

end Inner

end
end RKPilot.Physical.Finite
