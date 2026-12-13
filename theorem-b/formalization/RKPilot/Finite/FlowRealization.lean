module
public import RKPilot.Finite.FlowReading

/-! Full continuous-flow clause of Physical.realization. The derivative is that of the difference in the original physical heights. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

variable {y L : ℝ}

abbrev window (y : ℝ) := Icc (3/8-radius y) (3/8+radius y)
theorem capture_iff : capture y L ↔ L ∈ window y := by
  unfold capture window
  rw [abs_le,mem_Icc]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem capture_map (hy : y ∈ yRange) :
    MapsTo (fun L => cp * L) (window y) pBox :=
  fun _ h => attack_mem hy (capture_iff.mpr h)

theorem radius_lo (hy : y ∈ yRange) : 1/1000 ≤ radius y := by
  have hv : 1/2 ≤ y := hy.1
  have h : 7/10 ≤ Real.sqrt y := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  unfold radius
  linarith

theorem scale_cp : cp = 243/320 := by norm_num [cp,u]
theorem scale_pos : 0 < cp := by rw [scale_cp]; norm_num

theorem window_order (hy : y ∈ yRange) : 3/8-radius y ≤ 3/8+radius y :=
  by linarith [radius_lo hy]

theorem window_faces (hy : y ∈ yRange) :
    cp * (3/8-radius y) ≤ pCenter - 1/2000 ∧
    pCenter + 1/2000 ≤ cp * (3/8+radius y) := by
  rw [scale_cp]
  unfold pCenter
  constructor <;> linarith [radius_lo hy]

/-- A scaled physical section at fixed y. The public relation remains
quantified over every reading, including all choices of overlap source. -/
structure Section (read : Wing → ℝ → ℝ → Prop) (y : ℝ) where
  height : Wing → ℝ → ℝ
  split : ℝ → ℝ
  unique : ∀ w L, capture y L → ∀ V, read w (attack (eta y) L) V ↔ V = height w L
  units : ∀ L ∈ window y, heightSplit height L = eta y * split L / attack (eta y) L
  slope : ∀ L ∈ window y, ∃ s < (0:ℝ), HasDerivWithinAt split s (window y) L
  lower : 0 < split (3/8-radius y)
  upper : split (3/8+radius y) < 0

namespace Section
variable {read : Wing → ℝ → ℝ → Prop} (S : Section read y)

theorem positive_attack (hy : y ∈ yRange) (h : L ∈ window y) : 0 < attack (eta y) L := by
  rw [← (capture_in_attack_box hy (capture_iff.mpr h)).2]
  exact a_pos (slow_mem hy) (capture_map hy h)

theorem match_iff (hy : y ∈ yRange) :
    matchingAt read y L ↔ L ∈ window y ∧ S.split L = 0 := by
  have hsplit (h : L ∈ window y) :
      S.split L = 0 ↔ S.height .repelling L = S.height .attracting L := by
    have he := slow_pos (slow_mem hy)
    rw [← sub_eq_zero (a := S.height .repelling L) (b := S.height .attracting L)]
    change S.split L = 0 ↔ heightSplit S.height L = 0
    rw [S.units L h,div_eq_zero_iff,mul_eq_zero]
    simp [he.ne',(positive_attack hy h).ne']
  constructor
  · rintro ⟨h,V,hr,ha⟩
    have hm := capture_iff.mp h
    exact ⟨hm,(hsplit hm).mpr (((S.unique _ L h V).mp hr).symm.trans ((S.unique _ L h V).mp ha))⟩
  · rintro ⟨h,hs⟩
    have hc := capture_iff.mpr h
    exact ⟨hc,_,(S.unique _ _ hc _).mpr rfl,(S.unique _ _ hc _).mpr ((hsplit h).mp hs)⟩

theorem decreasing : StrictAntiOn S.split (window y) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc ..) (fun x hx =>
    (S.slope x hx).choose_spec.2.continuousWithinAt) ?_
  intro x hx
  obtain ⟨_,neg,hd⟩ := S.slope x (interior_subset hx)
  rwa [(hd.hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).deriv]

theorem root (S : Section read y) (hy : y ∈ yRange) : ∃! L, matchingAt read y L := by
  have c : ContinuousOn S.split (window y) := fun x hx =>
    (S.slope x hx).choose_spec.2.continuousWithinAt
  obtain ⟨L,hL,h⟩ := intermediate_value_Ioo' (window_order hy) c
    (show 0 ∈ Ioo (S.split (3/8+radius y)) (S.split (3/8-radius y)) from ⟨S.upper,S.lower⟩)
  have hl := Ioo_subset_Icc_self hL
  refine ⟨L,(S.match_iff hy).mpr ⟨hl,h⟩,fun L' h' => ?_⟩
  obtain ⟨hl',eq⟩ := (S.match_iff hy).mp h'
  exact S.decreasing.injOn hl' hl (eq.trans h.symm)

theorem simple (S : Section read y) (hy : y ∈ yRange) (h : matchingAt read y L) :
    simpleReadings read y L := by
  obtain ⟨hl,zero⟩ := (S.match_iff hy).mp h
  obtain ⟨s,hs,hd⟩ := S.slope _ hl
  have he := slow_pos (slow_mem hy)
  have ha := positive_attack hy hl
  have da : HasDerivAt (attack (eta y)) (eta y * cp) L := by
    unfold attack
    simpa only [mul_one] using ((hasDerivAt_id' L).const_mul (eta y * cp)).const_add (27/20)
  have hh := (hd.const_mul (eta y)).fun_div da.hasDerivWithinAt ha.ne'
  simp only [zero,mul_zero,zero_mul,sub_zero] at hh
  exact ⟨S.height,S.unique,_,
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg he hs) ha)
      (sq_pos_of_pos ha),hh.congr S.units (S.units L hl)⟩

theorem realize (S : Section read y) (hy : y ∈ yRange) :
    (∃! L, matchingAt read y L) ∧
      simpleReadings read y (Classical.epsilon (matchingAt read y)) :=
  ⟨S.root hy,S.simple hy (Classical.epsilon_spec (S.root hy).exists)⟩
end Section

def flowSection (hy : y ∈ yRange) :
    Section (fun w a V => flowReading w (eta y) a V) y where
  height := fun w L => flowHeight w (eta y) (cp * L)
  split := fun L => sectionDiff (eta y) (cp * L)
  unique := by
    intro w L h V
    rw [← (capture_in_attack_box hy h).2]
    exact flow_reading_iff w (slow_mem hy) (attack_mem hy h) V
  units := by
    intro L h
    rw [← (capture_in_attack_box hy (capture_iff.mpr h)).2]
    unfold heightSplit flowHeight physicalV sectionDiff
    ring
  slope := by
    intro L h
    obtain ⟨s,neg,hd⟩ := section_deriv (slow_mem hy) (capture_map hy h)
    have dcp : HasDerivAt (fun x => cp*x) cp L := by
      simpa only [mul_one] using (hasDerivAt_id' L).const_mul cp
    exact ⟨s*cp,mul_neg_of_neg_of_pos neg scale_pos,hd.comp L dcp.hasDerivWithinAt (capture_map hy)⟩
  lower := bracket_lo (slow_mem hy) (capture_map hy (left_mem_Icc.mpr (window_order hy)))
    (window_faces hy).1
  upper := bracket_hi (slow_mem hy) (capture_map hy (right_mem_Icc.mpr (window_order hy)))
    (window_faces hy).2

/-- Exactly the first conjunct of `RKPilot.Physical.realization`. -/
theorem flow_realization : ∀ y ∈ yRange, (∃! L, flowMatch y L) ∧
    simpleReadings (fun w a V => flowReading w (eta y) a V) y (Lf y) :=
  fun _ hy => (flowSection hy).realize hy

theorem selected_flow_match (hy : y ∈ yRange) : flowMatch y (Lf y) :=
  Classical.epsilon_spec (flow_realization y hy).1.exists

theorem selected_flow_interior (hy : y ∈ yRange) :
    Lf y ∈ Ioo (3/8-radius y) (3/8+radius y) := by
  let S := flowSection hy
  obtain ⟨hl,h⟩ := (S.match_iff hy).mp (selected_flow_match hy)
  exact ⟨lt_of_le_of_ne hl.1 (fun eq => S.lower.ne (h.symm.trans (congrArg S.split eq.symm))),
    lt_of_le_of_ne hl.2 (fun eq => S.upper.ne ((congrArg S.split eq.symm).trans h))⟩

end
end RKPilot.Physical.Finite
