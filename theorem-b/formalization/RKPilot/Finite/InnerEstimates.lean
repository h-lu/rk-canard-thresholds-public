module
public import RKPilot.Finite.InnerTidy

/-! Auxiliary bounds on stage shifts, numerators, and derivatives in the comparison of trial polynomials. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

variable {a : Knobs} {p q : P} {v w : Vector ℂ} {i : Stage} {r : ℝ}

theorem twice : mass (X+X) ≤ 1/80 :=
  (small.add x x).trans (by norm_num)

namespace Tidy
variable (u : a.TableBounds) (h : Tidy a v)
include u h

theorem pace : mass (a.rule.pace v) ≤ 7/10 :=
  u.params.mean h.fast depth

theorem advance : mass (a.rule.advance v) ≤ 17/10^7 :=
  (small.mul s (small.mul (u.params.h_mass small depth) (h.pace u))).trans (by norm_num)

theorem move (i : Stage) : mass (a.rule.mix v.F i) ≤ 73/100 :=
  (u.params.mix h.fast depth i).trans (by norm_num)

theorem shift (i : Stage) : mass (a.rule.shift v i) ≤ 63/10000 :=
  (small.add x (small.mul s (h.move u i))).trans (by norm_num)

theorem lower (i : Stage) : mass (1-a.rule.shift v i) ≤ 101/100 :=
  (small.sub one (h.shift u i)).trans (by norm_num)

theorem top (i : Stage) : mass (a.rule.top v i) ≤ 101/100 :=
  (small.sub (small.sub one (h.shift u i)) (small.mul (u.params.half small depth) (h.shift u i))).trans
    (by norm_num)

theorem top_sub (i : Stage) : mass (a.rule.top v i-1) ≤ 1/100 := by
  rw [Rule.top,sub_right_comm,sub_right_comm 1,sub_self]
  exact (small.sub (small.sub small.mass_zero.le (h.shift u i))
    (small.mul (u.params.half small depth) (h.shift u i))).trans (by norm_num)

theorem height : mass (a.rule.W v) ≤ 57/100 :=
  (small.add (small.add (u.params.half small depth)
    (small.mul (small.add (u.params.half small depth) (u.params.c small depth)) x))
      h.graph).trans (by norm_num)

theorem gap (i : Stage) : mass (a.rule.gap v i) ≤ 12/100 :=
  (small.add (u.params.mix h.normal depth i)
    (small.mul s (small.power (h.move u i) 2))).trans (by norm_num)

omit u in
theorem slow (i : Stage) : mass (a.rule.slow v i) ≤ 12/100 :=
  (small.sub (small.mul twice (h.fast i)) (h.normal i)).trans (by norm_num)

theorem factor_sub (i : Stage) : mass (a.rule.factor v i-1) ≤ 1/10000 := by
  rw [Rule.factor,add_sub_right_comm,sub_right_comm 1,sub_self]
  exact (small.add (small.sub small.mass_zero.le (small.power x 2))
    (small.mul s (small.sub (h.height u) (u.params.mix h.slow depth i)))).trans (by norm_num)

theorem factor (i : Stage) : mass (a.rule.factor v i) ≤ 101/100 := by
  have k := small.add (h.factor_sub u i) one
  rw [sub_add_cancel] at k
  exact k.trans (by norm_num)

theorem product_sub (i : Stage) :
    mass (a.rule.top v i*a.rule.factor v i-1) ≤ 11/1000 := by
  rw [show a.rule.top v i*a.rule.factor v i-1 =
      (a.rule.top v i-1)*a.rule.factor v i+(a.rule.factor v i-1) by ring]
  exact (small.add (small.mul (h.top_sub u i) (h.factor u i))
    (h.factor_sub u i)).trans (by norm_num)

theorem velocity (i : Stage) :
    mass (a.rule.shift v i-v.B*a.rule.top v i) ≤ 18/1000 :=
  (small.sub (h.shift u i) (small.mul h.attack (h.top u i))).trans (by norm_num)

end Tidy

end Inner

end
end RKPilot.Physical.Finite
