module
public import RKPilot.Finite.TraceCrude

/-! Cancellation of the common acceleration and transport of the remaining switch derivative. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Transfer
open Higher
variable {w : Wing} {η p x a b : ℝ}

def acc (w : Wing) (η p x : ℝ) := Field.accel η p (sourceU w x) (joined w η p x)
def forcingB (w : Wing) (η p x : ℝ) := K w η p x*(-acc w η p x/48)
def liftedB (C : Column w η p fitted) (x : ℝ) :=
  K w η p x*(C.path x - rampUp x*acc w η p x/48)

theorem same_acc {y : ℝ} (hy : y ∈ yRange) :
    acc .repelling (eta y) (selected y) 0 = acc .attracting (eta y) (selected y) 0 := by
  simp only [acc,sourceU,mul_zero,sub_zero,joined_zero,selected_eq hy]

theorem acc_sol (w : Wing) (m : Match η p) (hx : x ∈ across) :
    HasDerivWithinAt (acc w η p)
      (-pathD w η p x*acc w η p x+w.sign*Field.fan η p (sourceU w x) (joined w η p x)) across x :=
  join_accel w m.slow m.param x hx

theorem bush_deriv (m : Match η p) (C : Column w η p fitted) (hx : x ∈ across) :
    HasDerivWithinAt (liftedB C) (deriv rampUp x * forcingB w η p x) across x := by
  have j := (C.sol x hx).sub (((ramp_d x).hasDerivWithinAt.mul
    (acc_sol w m hx)).div_const 48)
  apply ((K_deriv w m hx).hasDerivWithinAt.mul j).congr_deriv
  simp only [forcingB,pathQ,fitted,sourceTerm,Pi.sub_apply,Pi.mul_apply]
  ring

theorem bush_sign (w : Wing) (m : Match η p) (h : x ∈ actionArc) :
    K w η p x * (η/6144) ≤ forcingB w η p x ∧ forcingB w η p x ≤ K w η p x * η := by
  have n : -(2*η) ≤ acc w η p x ∧ acc w η p x ≤ -(η/128) := accel_range w m h
  unfold forcingB
  constructor <;> apply mul_le_mul_of_nonneg_left _ (K_pos ..).le <;>
    linarith only [n.1,n.2,slow_pos m.slow]

theorem bush_inc (m : Match η p) (C : Column w η p fitted) :
    MonotoneOn (liftedB C) actionArc := by
  intro a ha b hb j
  have i := Icc_subset_Icc ha.1 hb.2
  refine increase j (i.trans action_sub) ?_
  intro x hx
  exact ⟨_,mul_nonneg (ramp_pos x) (le_trans
    (mul_nonneg (K_pos ..).le (div_nonneg (slow_pos m.slow).le (by norm_num)))
    (bush_sign w m (i hx)).1),bush_deriv m C (action_sub (i hx))⟩

theorem bush_start (m : Match η p) (C : Column w η p fitted) :
    |liftedB C riseStart| ≤ upstream η*10^20 := by
  rw [liftedB,ramp_zero le_rfl,zero_mul,zero_div,sub_zero,abs_mul,abs_of_pos (K_pos ..)]
  exact mul_le_mul (K_in w m) (first_bound m C (Or.inl rfl)) (abs_nonneg _)
    (Real.exp_pos _).le

theorem ramp_multiple (c x : ℝ) :
    HasDerivWithinAt (fun t => rampUp t*c) (deriv rampUp x*c) across x :=
  ((ramp_d x).mul_const c).hasDerivWithinAt

theorem bush_upper (m : Match η p) (C : Column w η p fitted) {v : ℝ}
    (h : ∀ x ∈ rise, K w η p x ≤ v) :
    liftedB C 0 ≤ upstream η*10^20 + v*η := by
  have u := front.trans front_last
  have g := integrate_bound u action_sub (fun _ hx => bush_deriv m C (action_sub hx))
    (fun t _ => ramp_multiple (v*η) t) (fun t ht => by
      by_cases j : crest ≤ t
      · rw [ramp_off j,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left ((bush_sign w m ht).2.trans
        (mul_le_mul_of_nonneg_right (h t ⟨ht.1,(le_of_not_ge j)⟩) (slow_pos m.slow).le)) (ramp_pos t))
  rw [ramp_zero le_rfl,ramp_one front_last] at g
  linarith only [g,(abs_le.mp (bush_start m C)).2]

theorem bush_lower (m : Match η p) (C : Column .repelling η p fitted) :
    boost η*η/10^14 - upstream η*10^20 ≤ liftedB C 0 := by
  have u : partL ≤ partR := by norm_num [partL,partR]
  have h := part_subset.trans rise_act
  have g := integrate_bound u (h.trans action_sub)
    (fun t _ => ramp_multiple (boost η*(η/6144)) t) (fun _ hx => bush_deriv m C (action_sub (h hx)))
    (fun t ht => mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (K_part m ht) (div_nonneg (slow_pos m.slow).le (by norm_num))).trans
        (bush_sign .repelling m (h ht)).1) (ramp_pos t))
  have l := h (left_mem_Icc.mpr u)
  have r := h (right_mem_Icc.mpr u)
  have j := bush_inc m C
  have a := j (left_mem_Icc.mpr (front.trans front_last)) l l.1
  have b := j r (right_mem_Icc.mpr (front.trans front_last)) r.2
  have v := mul_pos (show 0 < boost η from Real.exp_pos _) (slow_pos m.slow)
  have i := mul_le_mul_of_nonneg_right ramp_mass v.le
  have n := (abs_le.mp (bush_start m C)).1
  ring_nf at v i g a b n ⊢
  linarith only [v,g,a,b,n,i]

end Transfer

end Trace

end
end RKPilot.Physical.Finite
