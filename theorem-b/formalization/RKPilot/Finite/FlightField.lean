module
public import RKPilot.Finite.FlightStep

/-! Uniform estimates for the rational field on the complex stage tube. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner.Flight
open Series

variable {a : Data ℂ} {x y s B C : ℂ} {p q v w : Pair} {X Y : Rates}

theorem denom (h : ‖x‖ ≤ 56/1000) : 94/100 ≤ ‖1-x‖ := by
  have i := norm_sub_norm_le (1:ℂ) x
  rw [norm_one] at i
  linarith

theorem denom_ne (h : ‖x‖ ≤ 56/1000) : 1-x ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (denom h))

theorem top_le (h : ‖x‖ ≤ 56/1000) : ‖top x‖ ≤ 11/10 := by
  refine (norm_sub_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans ?_)
  rw [norm_one,norm_div,Complex.norm_ofNat]
  linarith

theorem gain_le (h : ‖x‖ ≤ 56/1000) : ‖gain x‖ ≤ 6/5 := by
  rw [gain,norm_div,div_le_iff₀ (norm_pos_iff.mpr (denom_ne h))]
  linarith only [top_le h,denom h]

theorem drift_le (h : ‖x‖ ≤ 56/1000) (k : ‖B‖ ≤ 2/100) : ‖drift x B‖ ≤ 1/10 := by
  rw [drift,norm_div,div_le_iff₀ (norm_pos_iff.mpr (denom_ne h))]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul]
  linarith only [mul_le_mul k (top_le h) (norm_nonneg _) (by norm_num),h,denom h]

theorem factor_le (h : Tube p) (k : ‖s‖ ≤ 23/10^7) : ‖factor s p‖ ≤ 11/10 := by
  refine (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans ?_)
  rw [norm_one,norm_pow,norm_mul]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h.x 2,
    mul_le_mul k h.height (norm_nonneg _) (by norm_num)]

theorem velocity_le (h : Tube p) (k : ‖s‖ ≤ 23/10^7) (b : ‖B‖ ≤ 2/100) :
    ‖velocity s B p‖ ≤ 12 := by
  simp only [Prod.norm_def,max_le_iff,velocity,norm_mul,Complex.norm_ofNat]
  exact ⟨(mul_le_mul (gain_le h.x) h.height (norm_nonneg _) (by norm_num)).trans (by norm_num),
    (mul_le_mul (mul_le_mul_of_nonneg_left (drift_le h.x b) (by norm_num : (0:ℝ) ≤ 10))
      (factor_le h k) (norm_nonneg _) (by norm_num)).trans (by norm_num)⟩

theorem mul_delta (x y a b : ℂ) :
    ‖x*a-y*b‖ ≤ ‖x-y‖*‖a‖+‖y‖*‖a-b‖ := by
  have k := norm_add_le ((x-y)*a) (y*(a-b))
  rwa [show (x-y)*a+y*(a-b)=x*a-y*b by ring,norm_mul,norm_mul] at k

theorem gain_delta (h : ‖x‖ ≤ 56/1000) (j : ‖y‖ ≤ 56/1000) :
    ‖gain x-gain y‖ ≤ ‖x-y‖ := by
  have i := denom_ne h
  have k := denom_ne j
  have u : gain x-gain y = -(x-y)/(2*(1-x)*(1-y)) := by
    unfold gain top; field_simp; ring
  rw [u,norm_div,norm_neg,div_le_iff₀ (norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero (by norm_num) i) k)),
    norm_mul,norm_mul,Complex.norm_ofNat]
  exact le_mul_of_one_le_right (norm_nonneg _)
    ((by norm_num : (1:ℝ) ≤ 2*(94/100)*(94/100)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (denom h) (by norm_num)) (denom j)
        (by norm_num) (by positivity)))

theorem drift_delta (h : ‖x‖ ≤ 56/1000) (j : ‖y‖ ≤ 56/1000) (k : ‖B‖ ≤ 2/100) :
    ‖drift x B-drift y C‖ ≤ 3*‖x-y‖+6/5*‖B-C‖ := by
  have i := denom_ne h
  have l := denom_ne j
  have u : drift x B-drift y C =
      (x-y)/((1-x)*(1-y)) - (gain x-gain y)*B - gain y*(B-C) := by
    unfold drift gain; field_simp; ring
  have v : ‖(x-y)/((1-x)*(1-y))‖ ≤ 2*‖x-y‖ := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (mul_ne_zero i l)),norm_mul]
    have m := mul_le_mul (denom h) (denom j) (by norm_num) (norm_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left m (norm_nonneg (x-y)),norm_nonneg (x-y)]
  rw [u]
  refine (norm_sub_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans ?_)
  rw [norm_mul,norm_mul]
  linarith only [v,mul_le_mul (gain_delta h j) k (norm_nonneg _) (norm_nonneg _),
    mul_le_mul_of_nonneg_right (gain_le j) (norm_nonneg (B-C)),norm_nonneg (x-y)]
end Inner.Flight


end
end RKPilot.Physical.Finite
