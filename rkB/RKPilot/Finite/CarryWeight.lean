module
public import RKPilot.Finite.CarryRates

/-! Two comparison weights. The first is uniform on the whole physical corridor and the second resolves the decay at the fold. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Carry
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff
variable {w : Wing} {T : Method} {η k D d f p z : ℝ}

def full (D : ℝ) := Real.exp (-(3000*min D (1/1000)))
def sharp (η D : ℝ) := Real.exp (9/4*D^2/η-3000*D)

theorem weight_min {x : ℝ} (h : -3 ≤ x) : 1/32 ≤ Real.exp x := by
  have a : -((5:ℕ)*Real.log 2) ≤ x := by norm_num; linarith only [h,Real.log_two_gt_d9]
  refine le_trans ?_ (Real.exp_le_exp.mpr a)
  rw [Trace.exp_pow 5]
  norm_num

theorem full_mem (h : 0 ≤ D) : full D ∈ Icc (1/32) 1 :=
  ⟨weight_min (by linarith only [min_le_right D (1/1000)]),
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by norm_num) (le_min h (by norm_num))))⟩

theorem sharp_min (h : η ∈ slowBox) (D : ℝ) : 1/32 ≤ sharp η D := by
  apply weight_min
  rw [le_sub_iff_add_le,le_div_iff₀ (slow_pos h)]
  have a := mul_le_mul_of_nonneg_left h.2 (slow_pos h).le
  linarith only [sq_nonneg (3/2*D-1000*η),a,slow_pos h]

theorem sharp_zero (η : ℝ) : sharp η 0 = 1 := by simp [sharp]

theorem sharp_in (h : η ∈ slowBox) (l : tip-3/10^6 ≤ D) (a : D ∈ arc) :
    10^240 ≤ sharp η D := by
  have g : 9/4*D^2/η-3000*D ≥ 560 := by
    rw [ge_iff_le,le_sub_iff_add_le,le_div_iff₀ (slow_pos h)]
    have c := mul_le_mul_of_nonneg_left h.2 (show 0 ≤ 560+3000*D by linarith only [a.1])
    unfold tip at l
    linarith only [c,sq_nonneg (D-24/1000),l]
  have e : (800:ℕ)*Real.log 2 ≤ 9/4*D^2/η-3000*D := by norm_num; linarith only [g,Real.log_two_lt_d9]
  refine le_trans ?_ (Real.exp_le_exp.mpr e)
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  have t := pow_le_pow_left₀ (by norm_num) (show (10:ℝ)^3 ≤ 2^10 by norm_num) 80
  rw [← pow_mul,← pow_mul] at t
  exact t

theorem grow_exp {x y v : ℝ} (h : v ≤ y-x) :
    Real.exp x * (1+v) ≤ Real.exp y := by
  rw [show Real.exp y = Real.exp x * Real.exp (y-x) by rw [← Real.exp_add]; ring_nf]
  exact mul_le_mul_of_nonneg_left (by linarith only [h,Real.add_one_le_exp (y-x)]) (Real.exp_pos _).le

structure Budget (η k D d : ℝ) (W : ℝ → ℝ) : Prop extends Link η k D d where
  positive : 0 < W D
  factor : W D * (normal η k D + 40*η*k) ≤ keep η k D ^ 2 * W d

namespace Link
variable (r : Link η k D d)
include r

theorem full_budget : Budget η k D d full := by
  refine ⟨r,Real.exp_pos _,?_⟩
  have g : full D*(1+k*(250*η-6/10*D)) ≤ full d := by
    apply grow_exp
    rcases le_total D (1/1000) with a|a
    · rw [min_eq_left a,min_eq_left (r.fall.le.trans a)]
      obtain ⟨f,_,l,_,e⟩ := r.motion
      rw [e]
      linarith only [mul_le_mul_of_nonneg_left (l a) (mul_pos r.ep r.kp).le,
        mul_pos r.ep r.kp,mul_nonneg r.kp.le r.start.1]
    rw [min_eq_right a]
    have v : 250*η-6/10*D ≤ 0 := by linarith only [a,r.slow.2]
    linarith only [min_le_right d (1/1000),mul_nonpos_of_nonneg_of_nonpos r.kp.le v]
  linarith only [mul_le_mul_of_nonneg_left r.norm_price.1
    (show 0 ≤ full D from (Real.exp_pos _).le),mul_le_mul_of_nonneg_left g (sq_nonneg (keep η k D))]

theorem sharp_budget (h : D ≤ tip) : Budget η k D d (sharp η) := by
  refine ⟨r,Real.exp_pos _,?_⟩
  have g : sharp η D*(1+k*(250*η-82/100*D)) ≤ sharp η d := by
    apply grow_exp
    obtain ⟨f,_,_,v,e⟩ := r.motion
    have i := v h
    have a := mul_le_mul_of_nonneg_left i.1 (mul_pos r.ep r.kp).le
    have b := mul_le_mul_of_nonneg_left i.2 (mul_nonneg r.kp.le r.start.1)
    have t : 9/4*D^2/η-9/4*d^2/η ≤ 9/2*D*k*f := by
      rw [e]
      have u := r.ep
      field_simp
      linarith only [sq_nonneg (η*k*f)]
    linarith only [a,b,t,e,mul_pos r.ep r.kp,mul_nonneg r.kp.le r.start.1]
  linarith only [mul_le_mul_of_nonneg_left (r.norm_price.2 h)
    (show 0 ≤ sharp η D from (Real.exp_pos _).le),mul_le_mul_of_nonneg_left g (sq_nonneg (keep η k D))]

end Link

namespace Budget
variable {W : ℝ → ℝ} (r : Budget η k D d W)
include r

theorem next_pos : 0 < W d := by
  have a := r.factor
  have h := r.toLink
  have g := h.ep
  have b := h.kp
  have v := h.normal_pos
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by have := r.positive; positivity) a)
    (sq_nonneg _)

theorem first : W D * (normal η k D + 40*η*k) ≤ keep η k D * W d :=
  r.factor.trans (mul_le_mul_of_nonneg_right
    (by rw [sq]; exact mul_le_of_le_one_left r.keep_pos.le r.keep_mem.2) r.next_pos.le)

theorem zeroth : W D * (normal η k D + 40*η*k) ≤ W d :=
  r.first.trans (mul_le_of_le_one_left r.next_pos.le r.keep_mem.2)

end Budget

end Carry

end
end RKPilot.Physical.Finite
