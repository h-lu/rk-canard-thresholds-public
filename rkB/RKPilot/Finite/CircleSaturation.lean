module
public import RKPilot.Finite.CircleSmooth
public import RKPilot.Finite.CircleLift
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Smooth saturation of the scaled height, exactly the identity on the invariant interval. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

variable {x y z : ℝ}

theorem envelope_smooth (a b c d : ℝ) : ContDiff ℝ 2 (envelope a b c d) := by
  unfold envelope
  rw [opening_eq]
  apply ContDiff.mul <;> apply (Real.smoothTransition.contDiff (n := 2)).comp <;> fun_prop

theorem envelope_on {a b c d : ℝ} (h : a < b) (g : c < d) (hx : x ∈ Icc b c) :
    envelope a b c d x = 1 := by
  rw [envelope,opening_eq,Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr h)).mpr (by linarith [hx.1])),
    Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr g)).mpr (by linarith [hx.2])),mul_one]

theorem envelope_off {a b c d : ℝ} (h : a < b) (g : c < d) (hx : x ≤ a ∨ d ≤ x) :
    envelope a b c d x = 0 := by
  rw [envelope,opening_eq]
  rcases hx with e|e
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr e) (sub_nonneg.mpr h.le)),zero_mul]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr e) (sub_nonneg.mpr g.le)),mul_zero]

def profileZ := envelope (55/1000) (6/100) (54/100) (543/1000)
def saturate (z : ℝ) := 6/100 + ∫ t in (6/100:ℝ)..z, profileZ t

theorem profileZ_smooth : ContDiff ℝ 2 profileZ := envelope_smooth ..

theorem profileZ_mem (x : ℝ) : profileZ x ∈ Icc 0 1 := by
  rw [profileZ,envelope,opening_eq]
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩

theorem sat_deriv (z : ℝ) : HasDerivAt saturate (profileZ z) z := by
  have c := profileZ_smooth.continuous
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt).const_add _

@[fun_prop] theorem sat_smooth : ContDiff ℝ 2 saturate := by
  have eq : deriv saturate = profileZ := funext fun z => (sat_deriv z).deriv
  refine (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun z => (sat_deriv z).differentiableAt,by intro h; exact False.elim (by revert h; decide),?_⟩
  rw [eq]; exact profileZ_smooth.of_le (by decide)

theorem sat_diff (h : x ≤ y) :
    ∃ t ∈ Icc x y, saturate y-saturate x = profileZ t*(y-x) := by
  rcases h.eq_or_lt with rfl|a
  · exact ⟨x,⟨le_rfl,le_rfl⟩,by simp⟩
  obtain ⟨t,ht,e⟩ := exists_deriv_eq_slope saturate a sat_smooth.continuous.continuousOn
    (fun z _ => (sat_deriv z).differentiableAt.differentiableWithinAt)
  rw [(sat_deriv t).deriv,eq_div_iff (sub_pos.mpr a).ne'] at e
  exact ⟨t,Ioo_subset_Icc_self ht,e.symm⟩

theorem sat_span (h : x ≤ y) : 0 ≤ saturate y-saturate x ∧ saturate y-saturate x ≤ y-x := by
  obtain ⟨t,_,e⟩ := sat_diff h
  rw [e]
  exact ⟨mul_nonneg (profileZ_mem t).1 (sub_nonneg.mpr h),
    mul_le_of_le_one_left (sub_nonneg.mpr h) (profileZ_mem t).2⟩

theorem sat_lip (x y : ℝ) : |saturate x-saturate y| ≤ |x-y| := by
  rcases le_total y x with e|e
  · rw [abs_of_nonneg (sat_span e).1,abs_of_nonneg (sub_nonneg.mpr e)]; exact (sat_span e).2
  rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sat_span e).1,abs_of_nonneg (sub_nonneg.mpr e)]
  exact (sat_span e).2

theorem sat_id (hz : z ∈ inside) : saturate z = z := by
  obtain ⟨t,ht,e⟩ := sat_diff hz.1
  have g : profileZ t = 1 := envelope_on (by norm_num) (by norm_num) ⟨ht.1,ht.2.trans hz.2⟩
  have f : saturate (6/100) = 6/100 := by simp [saturate]
  rw [g,f] at e; linarith

theorem sat_low (h : z ≤ 55/1000) : saturate z = saturate (55/1000) := by
  obtain ⟨t,ht,e⟩ := sat_diff h
  have g : profileZ t = 0 := envelope_off (by norm_num) (by norm_num) (.inl ht.2)
  rw [g] at e; linarith

theorem sat_high (h : 543/1000 ≤ z) : saturate z = saturate (543/1000) := by
  obtain ⟨t,ht,e⟩ := sat_diff h
  have g : profileZ t = 0 := envelope_off (by norm_num) (by norm_num) (.inr ht.1)
  rw [g] at e; linarith

theorem sat_tube (z : ℝ) : saturate z ∈ tube := by
  have a := sat_id (z := 6/100) (by constructor <;> norm_num)
  have b := sat_id (z := 54/100) (by constructor <;> norm_num)
  constructor
  · rcases le_or_gt z (55/1000) with h|h
    · rw [sat_low h]; linarith [(sat_span (by norm_num : (55:ℝ)/1000 ≤ 6/100)).2]
    linarith [(sat_span h.le).1,(sat_span (by norm_num : (55:ℝ)/1000 ≤ 6/100)).2]
  · rcases le_or_gt (543/1000) z with h|h
    · rw [sat_high h]; linarith [(sat_span (by norm_num : (54:ℝ)/100 ≤ 543/1000)).2]
    linarith [(sat_span h.le).1,(sat_span (by norm_num : (54:ℝ)/100 ≤ 543/1000)).2]

end Circle

end
end RKPilot.Physical.Finite
