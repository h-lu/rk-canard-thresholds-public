module
public import RKPilot.Finite.InnerTail
public import RKPilot.Finite.InnerErrors

/-! Quantitative uniqueness on the unit step circle. A common small error in the cleared equations determines the two scalar components. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

variable {a : Knobs} {p q : P} {v w : Vector ℂ} {i : Stage} {r : ℝ}

namespace Gap
variable (g : Gap a v w r) (lo : Low depth v.V) (large : disk.mass v.V ≤ 55/1000)
    (poly : Short 24 w.V)
include g lo large poly

theorem difference :
    mass (diff v.V (a.rule.advance v)-diff w.V (a.rule.advance w)) ≤
      522500*r+1/10^42 := by
  have u : Tiny (a.rule.advance v) := ⟨g.left.advance g.params⟩
  have t : Tiny (a.rule.advance w) := ⟨g.right.advance g.params⟩
  rw [show diff v.V (a.rule.advance v)-diff w.V (a.rule.advance w) =
      diff (v.V-w.V) (a.rule.advance v) +
        (diff w.V (a.rule.advance v)-diff w.V (a.rule.advance w)) by
    rw [Knobs.diff_sub]; abel]
  exact (small.add (u.sum_tail lo poly) (u.change t poly g.right.graph)).trans
    (by linarith only [g.nonneg,g.advance,g.height,large])

theorem descent :
    mass (a.rule.descent v-a.rule.descent w) ≤ 9/10*r + 1/10^44 := by
  let k := a.rule.half + a.rule.c
  let d := fun b : Vector ℂ => diff b.V (a.rule.advance b)
  let t := a.rule
  have e : t.descent v-t.descent w =
      S*((t.pace v-t.pace w)*(k+d w-t.h*(t.pace v+t.pace w)) + t.pace v*(d v-d w)) := by
    unfold Rule.descent
    rw [show t.divided = diff from rfl,show t.s = S from rfl]
    change S*t.pace v*(k+d v-t.h*t.pace v)-S*t.pace w*(k+d w-t.h*t.pace w) = _
    ring
  rw [show a.rule.descent v-a.rule.descent w = _ from e]
  have u := g.params
  have j : Tiny (a.rule.advance w) := ⟨g.right.advance u⟩
  have b := small.add (small.add (u.params.half small depth) (u.params.c small depth))
    (j.low_diff poly g.right.graph)
  have f := small.mul (u.params.h_mass small depth) (small.add (g.left.pace u) (g.right.pace u))
  have l := small.mul g.pace (small.sub b f)
  have p := small.mul (g.left.pace u) (g.difference lo large poly)
  exact (small.mul s (small.add l p)).trans (by linarith only [g.nonneg])

theorem close (eq : r = distance v w) : r ≤ 3/10^41 := by
  linarith only [eq,g.improve (g.descent lo large poly)]

end Gap

open Pack.Certificate
attribute [local irreducible] Knobs.read Pack.Book.form Data.trial
namespace Knobs.Allowed
variable (u : Allowed a) (x : ‖a.h‖ = 1)
include u x

theorem comparison : distance a.upper (a.lower data) ≤ 3/10^41 := by
  have h := budget.trial u.table.params
  have g := Gap.choice u.table u.table.upper_tidy (u.lower_tidy x)
  exact g.close h.graph h.v (lower_graph _ _ checked) rfl

theorem attack_difference :
    mass (a.upper.B-(a.lower data).B) ≤ 3/10^41 :=
  (Gap.choice u.table u.table.upper_tidy (u.lower_tidy x)).attack.trans (u.comparison x)

theorem height_difference :
    mass (a.upper.V-(a.lower data).V) ≤ 24/10^40 :=
  (Gap.choice u.table u.table.upper_tidy (u.lower_tidy x)).height.trans
    ((mul_le_mul_of_nonneg_left (u.comparison x) (by norm_num)).trans (by norm_num))

end Knobs.Allowed

end Inner

end
end RKPilot.Physical.Finite
