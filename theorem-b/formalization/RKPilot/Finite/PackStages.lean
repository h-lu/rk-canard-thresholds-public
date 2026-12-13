module
public import RKPilot.Finite.PackWeights
public import RKPilot.Finite.PackData

/-! Uniform degree and coefficient bounds for all six stage residuals, including the concrete input. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

open Checked
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem input_def (b : Book) : (Checked.input b).f = Book.form b := rfl

namespace Good
variable {q : Input} (h : Good q)
include h

theorem height : Limit q.height.f 0 4 := by
  rw [Input.height,input_def]
  exact Book.limits h.valid h.charge

theorem a (i : Fin 3) : Limit (q.a i).f 1 12 :=
  (h_bound.mul (h.fast.row i)).up le_rfl (by norm_num)
theorem z (i : Fin 3) : Limit (q.z i).f 1 (7/10) :=
  (h_bound.mul (h.normal.row i)).up le_rfl (by norm_num)
theorem shift (i : Fin 3) : Limit (q.shift i).f (-1) (21/100) :=
  (base_bound.add (s_bound.mul (h.a i))).up le_rfl (by norm_num)
theorem den (i : Fin 3) : Limit (q.den i).f 0 2 :=
  ((Limit.number 1).sub (((h.shift i).times 2).mono (by decide))).up le_rfl (by norm_num)
theorem top (i : Fin 3) : Limit (q.top i).f 0 2 :=
  ((Limit.number 1).sub (((h.shift i).times 3).mono (by decide))).up le_rfl (by norm_num)
theorem delta (i : Fin 3) : Limit (q.delta i).f 1 1 :=
  ((h.z i).add ((s_bound.mul ((h.a i).mul (h.a i))).mono (by decide))).up le_rfl (by norm_num)
theorem gap (i : Fin 3) : Limit (q.gap i).f 1 9 :=
  (((h.height.times 2).mono (by decide)).add (h.delta i)).up le_rfl (by norm_num)
theorem slow (i : Fin 3) : Limit (q.slow i).f 0 1 :=
  ((((x_bound.mul (h.fast.component i)).times 2).mono (by decide)).sub (h.normal.component i)).up
    le_rfl (by norm_num)
theorem factor (i : Fin 3) : Limit (q.factor i).f 0 2 := by
  have u := (h.height.times 8).sub ((x_bound.mul (h.a i)).times 8)
  have v := s_bound.mul ((u.mono (by decide)).add ((h.z i).times 4))
  have t := (Limit.number 1).sub (((x_bound.mul base_bound).times 4).mono (by decide))
  exact (t.add (v.mono (by decide))).up le_rfl (by norm_num)

theorem checkF (i : Fin 3) : Limit (q.checkF i).f 1 (10^5) :=
  (((((h.den i).mul (h.fast.component i)).times 2).mono (by decide)).sub
    ((h.top i).mul (h.gap i))).up le_rfl (by norm_num)

theorem checkG (i : Fin 3) : Limit (q.checkG i).f 1 (10^5) := by
  have u := (((h.shift i).times 2).mono (by decide)).sub (h.B.mul (h.top i))
  exact (((h.den i).mul (h.slow i)).sub (u.mul (h.factor i))).up (by decide) (by norm_num)

theorem nextX : Limit q.nextX.f (-1) (1/4) :=
  (base_bound.add ((s_bound.mul (h_bound.mul h.fast.sum)).times 12)).up le_rfl (by norm_num)

theorem change : Limit q.change.f 1 1 := by
  have u := (h_bound.mul h.normal.sum).times 6
  have v := (s_bound.mul (h_bound.mul (h_bound.mul (h.fast.sum.mul h.fast.sum)))).times 72
  exact (u.add (v.mono (by decide))).up le_rfl (by norm_num)

end Good

namespace Certificate
theorem from_approved {b : Book} {n : ℕ} (a : Book.approved b n = true)
    {r : ℝ} (h : (n:ℝ) ≤ r * Book.quota) : Limit (Checked.input b).f 0 r := by
  rw [input_def]
  exact Book.approved_limits a h
theorem checked : Good data := by
  have g := verifiedW
  rw [Book.approved,Bool.and_eq_true] at g
  refine ⟨g.1,?_,from_approved verifiedB (by norm_num [Book.quota]),
    ⟨from_approved verifiedF0 ?_,from_approved verifiedF1 ?_,
      from_approved verifiedF2 ?_⟩,⟨from_approved verifiedU0 ?_,
      from_approved verifiedU1 ?_,from_approved verifiedU2 ?_⟩⟩
  · have l := of_decide_eq_true g.2
    exact (show (Book.load bookW:ℝ) ≤ 40000000000 by exact_mod_cast l).trans
      (by norm_num [Book.quota])
  all_goals norm_num [Book.quota]
end Certificate

end Pack

end
end RKPilot.Physical.Finite
