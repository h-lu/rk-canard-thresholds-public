module
public import RKPilot.Finite.InnerDistance

/-! Differences of the intermediate expressions, in the weighted comparison norm. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

variable {a : Knobs} {p q : P} {v w : Vector ℂ} {i : Stage} {r : ℝ}

namespace Gap
variable (g : Gap a v w r)
include g

theorem mix {f k : Stage → P} {m : ℝ} (h : ∀ j, mass (f j-k j) ≤ m) (i : Stage) :
    mass (a.rule.mix f i - a.rule.mix k i) ≤ 103/100*m := by
  have e := g.params.params.mix (f := fun j => f j-k j) h depth i
  simpa only [mass,rule_eq,Rule.mix,mul_sub,Finset.sum_sub_distrib] using e
  where rule_eq : a.rule = a.scheme.rule depth := rfl

theorem pace : mass (a.rule.pace v - a.rule.pace w) ≤ 90*r := by
  have e := g.params.params.mean (f := fun j => v.F j-w.F j) g.fast depth
  rw [show a.rule.pace v-a.rule.pace w =
    a.rule.mean (fun j => v.F j-w.F j) by unfold Rule.pace Rule.mean; ring]
  exact e

theorem advance : mass (a.rule.advance v - a.rule.advance w) ≤ 22/10^5*r := by
  rw [Rule.advance,Rule.advance,← mul_sub,← mul_sub]
  exact (small.mul s (small.mul (g.params.params.h_mass small depth) g.pace)).trans
    (by linarith only [g.nonneg])

theorem move (i : Stage) : mass (a.rule.mix v.F i-a.rule.mix w.F i) ≤ 93*r :=
  (g.mix g.fast i).trans (by linarith only [g.nonneg])

theorem shift (i : Stage) : mass (a.rule.shift v i-a.rule.shift w i) ≤ 22/10^5*r := by
  rw [Rule.shift,Rule.shift,add_sub_add_left_eq_sub,← mul_sub]
  exact (small.mul s (g.move i)).trans (by linarith only [g.nonneg])

theorem top (i : Stage) : mass (a.rule.top v i-a.rule.top w i) ≤ 33/10^5*r := by
  have e := small.add (g.shift i) (small.mul (g.params.params.half small depth) (g.shift i))
  rw [show a.rule.top v i-a.rule.top w i =
    -((a.rule.shift v i-a.rule.shift w i)+a.rule.half*(a.rule.shift v i-a.rule.shift w i)) by
      unfold Rule.top; ring,mass,small.mass_neg]
  exact e.trans (by linarith)

theorem gap (i : Stage) : mass (a.rule.gap v i-a.rule.gap w i) ≤ 21/10*r := by
  rw [Rule.gap,Rule.gap,add_sub_add_comm,← mul_sub,sq_sub_sq]
  exact (small.add (g.mix g.normal i) (small.mul s (small.mul (small.add
    (g.left.move g.params i) (g.right.move g.params i)) (g.move i)))).trans
    (by linarith only [g.nonneg])

theorem slow (i : Stage) : mass (a.rule.slow v i-a.rule.slow w i) ≤ 32/10*r := by
  rw [Rule.slow,Rule.slow,sub_sub_sub_comm,← mul_sub]
  exact (small.sub (small.mul twice (g.fast i)) (g.normal i)).trans (by linarith only [g.nonneg])

theorem factor (i : Stage) : mass (a.rule.factor v i-a.rule.factor w i) ≤ 2/10^4*r := by
  rw [Rule.factor,Rule.factor,add_sub_add_left_eq_sub,← mul_sub,sub_sub_sub_comm,Rule.W,Rule.W,
    add_sub_add_left_eq_sub]
  exact (small.mul s (small.sub g.height (g.mix g.slow i))).trans (by linarith only [g.nonneg])


end Gap

end Inner

end
end RKPilot.Physical.Finite
