module
public import RKPilot.Finite.ArcColumn
public import RKPilot.Cell
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Physical charts for both wings. The height used here is z = a v, so that the spatial denominator is independent of the attack. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

open RKPilot.Enclosure LeanCert.Core

macro "flow_bound" : tactic => `(tactic| exact contains (by rk_enclose) (by decide +kernel))

abbrev slowBox := Icc (1/2^20 : ℝ) (1/500000)
abbrev pBox := Icc (2835/10000 : ℝ) (2861/10000)
abbrev fullTurn := Icc (-1:ℝ) 1
abbrev band := Icc (1/20:ℝ) (11/20)
abbrev inside := Icc (6/100:ℝ) (54/100)
abbrev ramp := Icc (-63/100:ℝ) (-6/100)
abbrev handoff : ℝ := -12/100
abbrev lastArc := Icc handoff 0
abbrev lastBand := Icc (2/100:ℝ) (62/100)
abbrev pCenter : ℝ := 729/2560

def distU (x : ℝ) := -(width*x)
def tilt (w : Wing) (η p x : ℝ) :=
  (9/20) * distU x / sourceU w x + w.sign * η * p

/-- In the original chart `sourceU = u + j D`. -/
theorem source_eq (w : Wing) (x : ℝ) : sourceU w x = u + w.sign * distU x := by
  unfold sourceU distU
  ring

theorem sign_sq (w : Wing) : w.sign * w.sign = 1 := by cases w <;> norm_num [Wing.sign]
theorem sign_mem (w : Wing) : w.sign ∈ box (-1) 1 := by
  cases w <;> norm_num [Wing.sign,box,IntervalRat.mem_def]

variable {w : Wing} {x η p z y L : ℝ}

theorem slow_mem (hy : y ∈ yRange) : eta y ∈ slowBox := by
  change 1/2 ≤ y ∧ y ≤ 10201/10000 at hy
  unfold eta
  constructor <;> linarith [hy.1,hy.2]

theorem attack_mem (hy : y ∈ yRange) (hl : capture y L) : cp*L ∈ pBox := by
  have h := (capture_in_attack_box hy hl).1
  norm_num [IntervalRat.mem_def,box,pBox] at h ⊢
  exact h

theorem slow_pos (h : η ∈ slowBox) : 0 < η := lt_of_lt_of_le (by norm_num) h.1
theorem slow_rat (h : η ∈ slowBox) : η ∈ box (1/2^20) (1/500000) := by
  norm_num [box,IntervalRat.mem_def,slowBox,pBox] at h ⊢
  exact h
theorem p_rat (h : p ∈ pBox) : p ∈ box (2835/10000) (2861/10000) := by
  norm_num [box,IntervalRat.mem_def,slowBox,pBox] at h ⊢
  exact h

theorem a_box (he : η ∈ slowBox) (hp : p ∈ pBox) :
    chartAttack η p ∈ box (135/100) (1351/1000) := by
  have e := slow_rat he
  have q := p_rat hp
  unfold chartAttack
  flow_bound

theorem a_mem (he : η ∈ slowBox) (hp : p ∈ pBox) :
    135/100 ≤ chartAttack η p ∧ chartAttack η p ≤ 1351/1000 := by
  have h := a_box he hp
  norm_num [box,IntervalRat.mem_def] at h ⊢
  exact h

theorem a_pos (he : η ∈ slowBox) (hp : p ∈ pBox) :
    0 < chartAttack η p := lt_of_lt_of_le (by norm_num) (a_mem he hp).1

theorem inside_band : inside ⊆ band := Icc_subset_Icc (by norm_num) (by norm_num)
theorem band_last : band ⊆ lastBand := Icc_subset_Icc (by norm_num) (by norm_num)

theorem strip_to_band (he : η ∈ slowBox) (hp : p ∈ pBox) (hz : z ∈ Icc (4/100) (40/100)) :
    chartAttack η p * z ∈ band := by
  obtain ⟨ha,hb⟩ := a_mem he hp
  constructor
  · exact le_trans (by norm_num) (mul_le_mul ha hz.1 (by norm_num) (a_pos he hp).le)
  · exact le_trans (mul_le_mul hb hz.2 (by linarith [hz.1]) (by norm_num)) (by norm_num)

theorem inside_to_strip (he : η ∈ slowBox) (hp : p ∈ pBox) (hz : z ∈ inside) :
    z / chartAttack η p ∈ Icc (4/100) (40/100) := by
  obtain ⟨ha,hb⟩ := a_mem he hp
  exact ⟨(le_div_iff₀ (a_pos he hp)).mpr (by linarith [hz.1]),
    (div_le_iff₀ (a_pos he hp)).mpr (by linarith [hz.2])⟩

theorem response_eq {U : ℝ} (hu : 0 < U) : response U = 1 - b/(b+U) := by
  have hd : 0 < b+U := add_pos (by norm_num [b]) hu
  unfold response
  field_simp
  ring

theorem prey_eq (U : ℝ) : prey U = 9/25 - (U-u)^2 := by
  unfold prey b u
  ring

theorem tilt_eq (w : Wing) (η p x : ℝ) (hu : 0 < sourceU w x) :
    response (sourceU w x) * tilt w η p x =
      w.sign * (chartAttack η p * response (sourceU w x) - m) := by
  have hd : 0 < b+sourceU w x := add_pos (by norm_num [b]) hu
  have hh : w.sign * (sourceU w x-u) = distU x := by
    rw [source_eq,add_sub_cancel_left,← mul_assoc,sign_sq,one_mul]
  unfold tilt response chartAttack
  rw [← hh]
  field_simp
  unfold b m u
  ring

theorem phase_on {x : ℝ} (hx : x ∈ Ico (-1:ℝ) 1) : phase x = x := by
  rw [phase,Int.floor_eq_zero_iff.mpr (show (x+1)/2 ∈ Ico 0 1 from
    ⟨by linarith [hx.1],by linarith [hx.2]⟩)]
  simp

theorem phase_in (x : ℝ) : phase x ∈ Ico (-1:ℝ) 1 := by
  have l := Int.floor_le ((x+1)/2)
  have r := Int.lt_floor_add_one ((x+1)/2)
  unfold phase
  constructor <;> linarith

theorem phase_two (x : ℝ) : phase (x+2) = phase x := by
  unfold phase
  rw [show (x+2+1)/2 = (x+1)/2+1 by ring,Int.floor_add_one]
  push_cast
  ring

def weight (x : ℝ) :=
  Real.smoothTransition ((x-(-63/100))/(6/100)) *
    Real.smoothTransition ((-6/100-x)/(2/100))

theorem opening_eq : opening = Real.smoothTransition := by
  funext s
  by_cases lo : s ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos lo]; simp [opening,lo]
  by_cases hi : 1 ≤ s
  · rw [Real.smoothTransition.one_of_one_le hi]; simp [opening,lo,hi]
  simp [opening,Real.smoothTransition,expNegInvGlue,lo,hi,show ¬ 1-s ≤ 0 by linarith,one_div,neg_div]

theorem chi_eq (x : ℝ) : χ x = weight (phase x) := by
  norm_num [χ,switched,opening_eq,weight]
@[fun_prop] theorem weight_cont : Continuous weight := by
  unfold weight
  fun_prop

theorem weight_mem (x : ℝ) : weight x ∈ Icc 0 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
   (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
     (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩

theorem weight_off (hx : x ≤ -63/100 ∨ -6/100 ≤ x) : weight x = 0 := by
  unfold weight
  rcases hx with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) (by norm_num)),zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) (by norm_num)),mul_zero]

theorem weight_one (hx : overlap x) : weight x = 1 := by
  unfold weight
  have lo : 1 ≤ (x-(-63/100))/(6/100) :=
    (le_div_iff₀ (by norm_num)).mpr (by linarith [hx.1])
  have hi : 1 ≤ (-6/100-x)/(2/100) :=
    (le_div_iff₀ (by norm_num)).mpr (by linarith [hx.2])
  rw [Real.smoothTransition.one_of_one_le lo,Real.smoothTransition.one_of_one_le hi,mul_one]

/-- Extending the local coefficients by constant values off the active arc
keeps all denominators separated, even where the switch is zero. -/
def localX (x : ℝ) := clip (show (-63/100:ℝ) ≤ -6/100 by norm_num) x
@[fun_prop] theorem localX_cont : Continuous localX := clip_cont _
theorem localX_mem (x : ℝ) : localX x ∈ ramp := clip_mem _ _
theorem localX_eq (hx : x ∈ ramp) : localX x = x := clip_id _ hx

theorem distance_box (hx : x ∈ ramp) : distU x ∈ box (228/10000) (24/100) := by
  norm_num [box,IntervalRat.mem_def,distU,width]
  constructor <;> linarith [hx.1,hx.2]

theorem source_box (w : Wing) (hx : x ∈ ramp) : sourceU w x ∈ box (16/100) (64/100) := by
  have hd := distance_box hx
  have hj := sign_mem w
  rw [source_eq]
  unfold u
  flow_bound

theorem source_pos (w : Wing) (hx : x ∈ ramp) : 0 < sourceU w x :=
  lt_of_lt_of_le (by norm_num [box]) (source_box w hx).1

theorem response_box (w : Wing) (hx : x ∈ ramp) :
    response (sourceU w x) ∈ box (44/100) (77/100) := by
  have hu := source_box w hx
  rw [response_eq (source_pos w hx)]
  unfold b
  flow_bound

theorem prey_box (w : Wing) (hx : x ∈ ramp) :
    prey (sourceU w x) ∈ box (3/10) (36/100) := by
  have h := distance_box hx
  have eq : (sourceU w x-u)^2 = distU x * distU x := by
    rw [source_eq,add_sub_cancel_left,sq,mul_mul_mul_comm,sign_sq,one_mul]
  rw [prey_eq,eq]
  flow_bound

theorem band_box (hz : z ∈ band) : z ∈ box (1/20) (11/20) := by
  norm_num [box,IntervalRat.mem_def,slowBox,pBox] at hz ⊢
  exact hz

end
end RKPilot.Physical.Finite
