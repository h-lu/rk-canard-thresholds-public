module
public import RKPilot.Finite.FocusSum

/-! Conversion of the integer ledger into absolute estimates, with a prescribed power of the step factored out. -/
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

variable {a : Knobs} {s h : ℂ} {m l : ℕ}

structure Box (a : Knobs) (s : ℂ) : Prop where
  slow : ‖s‖ ≤ 23/10^7
  knobs : ({a with h := 0} : Knobs).Allowed

theorem den_pos (hm : 0 < m) (c : Cell) (l : ℕ) : 0 < den c m l := by
  simp only [den]; positivity

theorem rounded (hm : 0 < m) (c : Cell) (l : ℕ) :
    (num c:ℝ)/den c m l ≤ (charge m l c:ℝ)/quota := by
  have k := den_pos hm c l
  have u : quota*num c < charge m l c*den c m l := by
    rw [← Nat.div_lt_iff_lt_mul k]
    exact Nat.lt_succ_self _
  rw [div_le_div_iff₀ (by exact_mod_cast k) (by norm_num [quota]),mul_comm]
  exact_mod_cast u.le

theorem factored (c : Cell) (m l : ℕ) (y : ℝ) :
    (Book.mag c.2:ℝ) * ((23/10^7)/16)^c.1.1 * (3/10^9)^c.1.2.1 * (2/10^9)^c.1.2.2.1 *
      (2/10^11)^c.1.2.2.2.1 * (6/10^18)^c.1.2.2.2.2 *
      ((1/(m:ℝ))^(Book.degH c.2-l)*y^l/12^(Book.degH c.2)) =
      (num c:ℝ)/den c m l * y^l := by
  rw [show (23/10^7/16:ℝ) = 23/160000000 by norm_num]
  simp only [num,den,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv,mul_inv,mul_pow,
    inv_pow,one_pow]
  ring

namespace Box
variable (u : Box a s)
include u
theorem allowed (t : ‖h‖ ≤ 1) : ({a with h := h} : Knobs).Allowed :=
  ⟨t,u.knobs.gain,u.knobs.moment,u.knobs.middle,u.knobs.chain⟩

theorem cell (hm : 0 < m) (v : ‖h‖ ≤ 1/(m:ℝ)) (c : Cell) (k : l ≤ Book.degH c.2) :
    ‖term a s h c‖ ≤ (charge m l c:ℝ)/quota * ‖h‖^l := by
  have b : ‖(Book.coeff c.2:ℂ)‖ = (Book.mag c.2:ℝ) := by
    unfold Book.coeff; split <;> simp
  simp only [term,norm_mul,b,norm_pow,norm_div,Complex.norm_ofNat]
  rw [div_pow ‖h‖]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rounded hm c l) (by positivity))
  rw [← factored c m l _]
  have j : ‖h‖^Book.degH c.2 ≤ (1/(m:ℝ))^(Book.degH c.2-l)*‖h‖^l := by
    conv_lhs => rw [← Nat.sub_add_cancel k,pow_add]
    gcongr
  have p : ‖a.p‖ ≤ 3/10^9 := u.knobs.gain
  have t : ‖a.t‖ ≤ 2/10^9 := u.knobs.moment
  have r : ‖a.r‖ ≤ 2/10^11 := u.knobs.middle
  have d : ‖a.d‖ ≤ 6/10^18 := u.knobs.chain
  have e := u.slow
  gcongr

theorem amount (hm : 0 < m) (v : ‖h‖ ≤ 1/(m:ℝ)) (L : List Cell)
    (e : ∀ c ∈ L, l ≤ Book.degH c.2) :
    ‖total a s h L‖ ≤ (bill m l L:ℝ)/quota*‖h‖^l := by
  induction L with
  | nil => simp [total,bill]
  | cons c L ih =>
    have i := ih (fun p hp => e p (List.mem_cons_of_mem c hp))
    unfold total bill at *
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add,add_div,add_mul]
    exact (norm_add_le ..).trans (add_le_add (u.cell hm v c (e _ List.mem_cons_self)) i)

theorem initial_error (t : ‖h‖ ≤ 1) :
    ‖low a s h - (3/8)*s‖ ≤ 9/10^12 := by
  rw [initial,add_sub_cancel_left]
  have j := u.amount (by decide : 0 < 1) (by simpa using t) other (l := 0)
    (fun _ _ => Nat.zero_le _)
  refine j.trans ?_
  have k := (show (bill 1 0 other:ℝ) ≤ 9*10^36 by exact_mod_cast basic)
  rw [pow_zero,mul_one,quota]
  push_cast; linarith

end Box

end Focus

end Inner

end
end RKPilot.Physical.Finite
