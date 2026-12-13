module
public import RKPilot.Finite.FlowRegular
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The admitted step interval, its truncations, and the uniform conversion of the exponential trace estimates. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

variable {y k K h₀ B T d : ℝ}

theorem argument_pos (hy : y ∈ yRange) : 0 < y :=
  lt_of_lt_of_le (by norm_num [yMin]) hy.1

theorem step_cutoff (A : Method) (y : ℝ) (h : h₀ ∈ Ioc (0:ℝ) 1) (c : K ∈ Ioc (0:ℝ) (h₀/u)) :
    stepZeros A y K = stepZeros A y (5/2) ∩ Iic K ∧
      ∀ kb ∈ stepRange, (kb ∈ Ioc 0 K ∧ displacement A y kb = 0) ↔
        kb ≤ K ∧ kb ∈ stepZeros A y (5/2) := by
  have l : K ≤ 5/2 := c.2.trans (by unfold u; linarith [h.2])
  constructor
  · ext x
    exact ⟨fun ⟨a,e⟩ => ⟨⟨⟨a.1,a.2.trans l⟩,e⟩,a.2⟩,
      fun ⟨⟨a,e⟩,b⟩ => ⟨⟨a.1,b⟩,e⟩⟩
  intro kb hk
  exact ⟨fun ⟨a,e⟩ => ⟨a.2,hk,e⟩,fun ⟨b,_,e⟩ => ⟨⟨hk.1,b⟩,e⟩⟩

namespace Trace

def ratio := (2:ℝ)^(-(96200:ℤ))

theorem exp_pow (m : ℕ) :
    Real.exp (-((m:ℝ)*Real.log 2)) = (2:ℝ)^(-(m:ℤ)) := by
  rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),zpow_neg,zpow_natCast]

theorem exp_decay (hy : y ∈ yRange) :
    Real.exp (-(131/1000)/eta y) < (2:ℝ)^(-(96500:ℤ)) := by
  have e := slow_pos (slow_mem hy)
  have l : eta y ≤ (10201/10000)/2^19 := div_le_div_of_nonneg_right hy.2 (by norm_num)
  have n : -(131/1000)/eta y < -((96500:ℝ)*Real.log 2) := by
    apply (div_lt_iff₀ e).mpr
    linarith only [mul_lt_mul_of_pos_right Real.log_two_lt_d9 e,l]
  apply (Real.exp_lt_exp.mpr n).trans_eq
  have h := exp_pow 96500
  norm_cast at h

theorem scale_lower (hy : y ∈ yRange) : (2:ℝ)^(-(45:ℤ)) ≤ (eta y)^2/32 := by
  have e := (slow_mem hy).1
  have m := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2^20) e 2
  norm_num at m ⊢
  linarith only [m]

theorem ratio_strict : ratio < (2:ℝ)^(-(96000:ℤ))*|δ₀| := by
  have e : (2:ℝ)^(-(200:ℤ)) < |δ₀| := by norm_num [δ₀]
  rw [ratio,show -(96200:ℤ) = -96000 + -200 by decide,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact mul_lt_mul_of_pos_left e (by positivity)

theorem ratio_small : ratio < 1/2*|δ₀| := by
  have h : (2:ℝ)^(-(96000:ℤ)) ≤ (2:ℝ)^(-(1:ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by decide)
  rw [zpow_neg_one,inv_eq_one_div] at h
  exact ratio_strict.trans_le (mul_le_mul_of_nonneg_right h (abs_nonneg _))

theorem ratio_bound (hy : y ∈ yRange)
    (b : B < 2^128*Real.exp (-(131/1000)/eta y)) (t : (eta y)^2/32 < T) :
    B / T ≤ ratio := by
  have a := (scale_lower hy).trans_lt t
  refine (div_le_iff₀ (by exact lt_trans (by positivity) a)).mpr ?_
  have u := b.trans (mul_lt_mul_of_pos_left (exp_decay hy) (by positivity))
  have v := mul_le_mul_of_nonneg_left a.le (show 0 ≤ ratio by unfold ratio; positivity)
  refine u.le.trans (le_trans ?_ v)
  rw [ratio,← zpow_natCast (2:ℝ) 128,← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
    ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact zpow_le_zpow_right₀ (by norm_num) (by decide)

theorem negative (hy : y ∈ yRange)
    (b : B < 2^128*Real.exp (-(131/1000)/eta y)) (t : (eta y)^2/32 < T)
    (hd : d ∈ dRange) : B+δ₀*d*T < 0 := by
  have pos : 0 < T := (by positivity : 0 ≤ (eta y)^2/32).trans_lt t
  have m := (div_lt_iff₀ pos).mp ((ratio_bound hy b t).trans_lt ratio_small)
  rw [abs_of_neg (by norm_num [δ₀] : δ₀ < 0)] at m
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hd.1
    (show δ₀ ≤ 0 by norm_num [δ₀])) pos.le
  linarith only [m,h]

end Trace

end
end RKPilot.Physical.Finite
