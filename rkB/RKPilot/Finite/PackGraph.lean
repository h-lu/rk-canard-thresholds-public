module
public import RKPilot.Finite.PackHorner
public import RKPilot.Finite.PackStages

/-! The seventh polynomial check, with the step's actual horizontal increment. The unfactored formula is recovered before taking absolute values. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

open Checked

namespace Input
variable (q : Input)
def extend (p : Checked) :=
  xmul p + times 12 (move sKey (hmul (sum3 q.f*p)))
def translated : ℕ → Checked
  | 0 => num 0
  | n+1 => input (Book.column q.w (24-n)) + q.extend (translated n)

def checkW := q.translated 25 - q.height - q.change

theorem extend_eq (p : Checked) : (q.extend p).f = q.nextX.f*p.f := by
  simp only [extend,nextX,base,jump,f_xmul,f_times,f_move,f_hmul,f_add,f_mul,f_num]
  push_cast
  ring

theorem translated_eq (v : Book.valid q.w = true) (k : ℕ) (h : k ≤ 25) :
    (q.translated k).f = Book.suffix q.nextX.f (25-k) q.w := by
  induction k with
  | zero => rw [translated,f_num,Nat.cast_zero,Nat.sub_zero,Book.suffix_end v]
  | succ k ih =>
    rw [translated,f_add,input_def,extend_eq,ih (by omega),show 25-k = 24-k+1 by omega,
      Book.suffix_rec,show 25-(k+1) = 24-k by omega]

theorem checkW_eq (v : Book.valid q.w = true) :
    q.checkW.f = substitute q.nextX.f q.height.f - q.height.f - q.change.f := by
  rw [checkW,f_sub,f_sub,q.translated_eq v 25 le_rfl,Nat.sub_self,Book.suffix_zero,height,input_def]

end Input

theorem Good.checkW {q : Input} (h : Good q) : Limit q.checkW.f 1 (10^5) := by
  rw [q.checkW_eq h.valid]
  have u := shifted_height h.valid h.charge h.nextX
  exact (((u.sub h.height).mono (by decide)).sub h.change).up le_rfl (by norm_num)

end Pack

end
end RKPilot.Physical.Finite
