module
public import RKPilot.Finite.InnerChanges

/-! Isolation of the common leading term of the three normal rates. The estimates retain the cancellation between the height and the fast component. -/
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

theorem fast_error (i : Stage) :
    mass ((v.F i-w.F i)-(v.V-w.V)) ≤ 36/10*r + 2/10^44 := by
  have u := g.params
  have l := g.left
  have k := g.right
  rw [show (v.F i-w.F i)-(v.V-w.V) =
    (a.rule.residualF v i-a.rule.residualF w i)
    + a.rule.shift v i*(v.F i-w.F i)
    + (a.rule.shift v i-a.rule.shift w i)*w.F i
    + (a.rule.top v i-1)*(v.V-w.V)
    + a.rule.top v i*(a.rule.gap v i-a.rule.gap w i)
    + (a.rule.top v i-a.rule.top w i)*(a.rule.W w+a.rule.gap w i) by
      unfold Rule.residualF Rule.W; ring]
  have e := small.sub (l.smallF i) (k.smallF i)
  have f := small.add e (small.mul (l.shift u i) (g.fast i))
  have m := small.add f (small.mul (g.shift i) (k.fast i))
  have n := small.add m (small.mul (l.top_sub u i) g.height)
  have z := small.add n (small.mul (l.top u i) (g.gap i))
  exact (small.add z (small.mul (g.top i) (small.add (k.height u) (k.gap u i)))).trans
    (by linarith only [g.nonneg])

theorem slow_error (i : Stage) :
    mass ((a.rule.slow v i-a.rule.slow w i)+(v.B-w.B)) ≤ 33/1000*r + 2/10^44 := by
  have u := g.params
  have l := g.left
  have k := g.right
  rw [show (a.rule.slow v i-a.rule.slow w i)+(v.B-w.B) =
    (a.rule.residualG v i-a.rule.residualG w i)
    + a.rule.shift v i*(a.rule.slow v i-a.rule.slow w i)
    + (a.rule.shift v i-a.rule.shift w i)*a.rule.slow w i
    + (a.rule.shift v i-a.rule.shift w i)*a.rule.factor v i
    - (v.B-w.B)*(a.rule.top v i*a.rule.factor v i-1)
    - w.B*(a.rule.top v i-a.rule.top w i)*a.rule.factor v i
    + (a.rule.shift w i-w.B*a.rule.top w i)*(a.rule.factor v i-a.rule.factor w i) by
      unfold Rule.residualG; ring]
  have e := small.sub (l.smallG i) (k.smallG i)
  have f := small.add e (small.mul (l.shift u i) (g.slow i))
  have m := small.add f (small.mul (g.shift i) (k.slow i))
  have n := small.add m (small.mul (g.shift i) (l.factor u i))
  have j := small.sub n (small.mul g.attack (l.product_sub u i))
  have z := small.sub j (small.mul (small.mul k.attack (g.top i)) (l.factor u i))
  exact (small.add z (small.mul (k.velocity u i) (g.factor i))).trans
    (by linarith only [g.nonneg])

theorem normal_error (i : Stage) :
    mass ((v.U i-w.U i)-joint v w) ≤ 8/100*r + 3/10^44 := by
  rw [show (v.U i-w.U i)-joint v w =
    (X+X)*((v.F i-w.F i)-(v.V-w.V)) -
      ((a.rule.slow v i-a.rule.slow w i)+(v.B-w.B)) by
      unfold joint Rule.slow; rw [show a.rule.x = X from rfl]; ring]
  exact (small.sub (small.mul twice (g.fast_error i)) (g.slow_error i)).trans
    (by linarith only [g.nonneg])

theorem mean_error :
    mass ((a.rule.mean v.U-a.rule.mean w.U)-joint v w) ≤ 8/100*r + 3/10^44 := by
  have u : a.rule.c+a.rule.c+(a.rule.c+a.rule.c) = 1 := quarter_down embed a.unit
  rw [show (a.rule.mean v.U-a.rule.mean w.U)-joint v w =
      a.rule.mean (fun j => (v.U j-w.U j)-joint v w) by
    unfold Rule.mean
    linear_combination joint v w * u]
  exact g.params.params.mean (f := fun j => (v.U j-w.U j)-joint v w) g.normal_error depth

theorem control :
    mass (joint v w) ≤ mass (a.rule.descent v-a.rule.descent w) + 8/100*r + 5/10^44 := by
  rw [show joint v w = (a.rule.descent v-a.rule.descent w) -
      (a.rule.residualW v-a.rule.residualW w) -
      ((a.rule.mean v.U-a.rule.mean w.U)-joint v w) by unfold Rule.residualW; ring]
  exact (small.sub (small.sub (le_refl (mass _)) (small.sub g.left.smallW g.right.smallW))
    g.mean_error).trans (by linarith)

theorem improve (e : mass (a.rule.descent v-a.rule.descent w) ≤ 9/10*r + 1/10^44) :
    distance v w ≤ 98/100*r + 6/10^44 := by
  refine max_le (by linarith only [g.control,e]) (max_le (maximum_le.mpr ?_) (maximum_le.mpr ?_))
  · intro i
    have z := small.add (g.fast_error i) g.height
    rw [sub_add_cancel] at z
    change mass (_-_) ≤ _ at z
    linarith only [z,g.nonneg]
  intro i
  have z := small.add (g.normal_error i) g.col
  rw [sub_add_cancel] at z
  change mass (_-_) ≤ _ at z
  linarith only [z,g.nonneg]


end Gap

end Inner

end
end RKPilot.Physical.Finite
