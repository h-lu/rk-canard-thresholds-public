module
public import RKPilot.Finite.TraceAction

/-! Transfer bounds at the actual switch, the upstream point and the entrance to the central interval. -/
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

abbrev partL : ℝ := -512/1000
abbrev partR : ℝ := -511/1000
abbrev part := Icc partL partR
def upstream (η : ℝ) := Real.exp (-(14/100)/η)
def boost (η : ℝ) := Real.exp (-(1329/10000)/η)
def major (η : ℝ) := Real.exp (-(131/1000)/η)

theorem front : riseStart ≤ crest := by norm_num [riseStart,crest]
theorem middle : crest ≤ Higher.inner := by norm_num [crest,Higher.inner]
theorem front_last : crest ≤ 0 := middle.trans inner_lt.le
theorem rise_act : rise ⊆ actionArc := Icc_subset_Icc_right front_last
theorem part_subset : part ⊆ rise := Icc_subset_Icc (by norm_num [partL,riseStart])
  (by norm_num [partR,crest])

theorem K_in (w : Wing) (m : Match η p) : K w η p riseStart ≤ upstream η := by
  refine K_le w m (left_mem_Icc.mpr (front.trans front_last)) ?_
  cases w <;> norm_num [action,term,distU,width,baseSq,u,Wing.sign,riseStart]

theorem K_att (m : Match η p) (h : x ∈ rise) : K .attracting η p x ≤ upstream η := by
  have a : crest ∈ Icc riseStart Higher.inner := ⟨front,middle⟩
  refine ((K_ordered .attracting m) ⟨h.1,h.2.trans middle⟩ a h.2).trans ?_
  refine K_le _ m ⟨front,front_last⟩ ?_
  norm_num [action,term,distU,width,baseSq,u,Wing.sign,crest]

theorem K_rep (m : Match η p) (h : x ∈ rise) : K .repelling η p x ≤ major η := by
  have a : crest ∈ Icc riseStart Higher.inner := ⟨front,middle⟩
  refine ((K_ordered .repelling m) ⟨h.1,h.2.trans middle⟩ a h.2).trans ?_
  refine K_le _ m ⟨front,front_last⟩ ?_
  norm_num [action,term,distU,width,baseSq,u,Wing.sign,crest]

theorem K_part (m : Match η p) (h : x ∈ part) : boost η ≤ K .repelling η p x := by
  have a : partL ∈ rise := part_subset (left_mem_Icc.mpr (by norm_num [partL,partR]))
  have b := part_subset h
  have j := K_ordered .repelling m (show partL ∈ Icc riseStart Higher.inner from ⟨a.1,a.2.trans middle⟩)
    ⟨b.1,b.2.trans middle⟩ h.1
  refine le_trans ?_ j
  refine K_ge _ m (rise_act a) ?_
  norm_num [action,term,distU,width,baseSq,u,Wing.sign,partL]

theorem K_core (w : Wing) (m : Match η p) : K w η p Higher.inner ≤ Real.exp (-500) := by
  have h := core_pos (left_mem_Icc.mpr inner_lt.le)
  have d : -action w (distU Higher.inner)-Higher.inner/5000 ≤ -(1/1000) := by
    cases w <;> norm_num [action,term,distU,width,baseSq,u,Wing.sign,Higher.inner]
  refine (K_le w m h d).trans (Real.exp_le_exp.mpr ?_)
  rw [div_le_iff₀ (slow_pos m.slow)]
  linarith only [m.slow.2]

theorem small_large (he : η ∈ slowBox) :
    upstream η ≤ Real.exp (-500)*boost η := by
  unfold upstream boost
  rw [← Real.exp_add,Real.exp_le_exp]
  have e := slow_pos he
  field_simp
  linarith only [he.2]

theorem boost_le (he : η ∈ slowBox) : boost η ≤ major η :=
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) (slow_pos he).le)

theorem last_le (he : η ∈ slowBox) : Real.exp (-(133/1000)/η) ≤ boost η :=
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) (slow_pos he).le)

theorem tiny : Real.exp (-500) ≤ 1/10^140 := by
  have e : -(500:ℝ) ≤ -((500:ℕ)*Real.log 2) := by
    norm_num
    linarith only [Real.log_two_lt_d9]
  have t := Real.exp_le_exp.mpr e
  rw [exp_pow 500] at t
  rw [zpow_neg,zpow_natCast] at t
  exact t.trans (by rw [one_div,inv_le_inv₀ (by positivity) (by positivity)]
                    rw [show (2:ℝ)^500=(2^10)^50 by rw [← pow_mul]]
                    norm_num)

end Transfer

end Trace

end
end RKPilot.Physical.Finite
