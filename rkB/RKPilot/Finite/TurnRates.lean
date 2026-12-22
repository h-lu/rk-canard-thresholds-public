module
public import RKPilot.Finite.FlowData

/-! Bounds for the actual completed field. The vertical velocity is affine in the scaled height and the horizontal speed is strictly positive. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

open RKPilot.Enclosure LeanCert.Core

def active (w : Wing) (x : ℝ) := weight x * response (sourceU w (localX x))
def unused (x : ℝ) := 1 - weight x
def intercept (w : Wing) (η p x : ℝ) :=
  weight x * (response (sourceU w (localX x)) * tilt w η p (localX x) *
    prey (sourceU w (localX x))) + unused x * (15/100 * chartAttack η p / 2)
def damping (w : Wing) (η p x : ℝ) :=
  weight x * (response (sourceU w (localX x)) * (2 * distU (localX x) -
    η * tilt w η p (localX x))) + unused x * (1/2)
def vertical (w : Wing) (η p x z : ℝ) := intercept w η p x - damping w η p x * z
def base (w : Wing) (x z : ℝ) := active w x / width * z + unused x * (35/100)
def turnRate (w : Wing) (η p x z : ℝ) := vertical w η p x z / (η * base w x z)
def turnDet (w : Wing) (η p x : ℝ) :=
  intercept w η p x * (active w x / width) + damping w η p x * (unused x * (35/100))
def turnA (w : Wing) (η p x z t : ℝ) :=
  turnDet w η p x / (η * base w x z * base w x t)
def forcing (w : Wing) (η x z : ℝ) :=
  weight x * (response (sourceU w (localX x)) * w.sign *
    (prey (sourceU w (localX x)) + η*z)) + unused x * (15/100/2)
def turnB (w : Wing) (η x z : ℝ) := forcing w η x z / base w x z

variable {w : Wing} {x z t p η : ℝ}

theorem unused_nonneg (x : ℝ) : 0 ≤ unused x := sub_nonneg.mpr (weight_mem x).2

theorem blend_range {a b l r : ℝ} (x : ℝ) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) :
    weight x * a + unused x * b ∈ Icc l r := by
  have hw := (weight_mem x).1
  have hu := unused_nonneg x
  constructor
  · have h := add_le_add (mul_le_mul_of_nonneg_left ha.1 hw) (mul_le_mul_of_nonneg_left hb.1 hu)
    exact le_trans (le_of_eq (by unfold unused; ring)) h
  · have h := add_le_add (mul_le_mul_of_nonneg_left ha.2 hw) (mul_le_mul_of_nonneg_left hb.2 hu)
    exact le_trans h (le_of_eq (by unfold unused; ring))

theorem base_mem (w : Wing) (x : ℝ) (hz : z ∈ band) :
    base w x z ∈ Icc (1/20) (6/5) := by
  have hr := response_box w (localX_mem x)
  have zz := band_box hz
  have h : response (sourceU w (localX x)) / width * z ∈ box (1/20) (6/5) := by
    unfold width
    flow_bound
  norm_num [box,IntervalRat.mem_def] at h
  have h' := blend_range x h (show (35/100:ℝ) ∈ Icc (1/20) (6/5) by constructor <;> norm_num)
  convert h' using 1
  unfold base active
  ring

theorem base_pos (w : Wing) (x : ℝ) (hz : z ∈ band) :
    0 < base w x z := lt_of_lt_of_le (by norm_num) (base_mem w x hz).1

theorem tilt_mem (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hx : x ∈ ramp) :
    tilt w η p x ∈ box (16/1000) (7/10) := by
  have hu := source_box w hx
  have hd := distance_box hx
  have hw := sign_mem w
  have ee := slow_rat he
  have pp := p_rat hp
  unfold tilt
  flow_bound

theorem intercept_pos (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (x : ℝ) :
    2/1000 ≤ intercept w η p x := by
  have hx := localX_mem x
  have hr := response_box w hx
  have ht := tilt_mem w he hp hx
  have hf := prey_box w hx
  have h : response (sourceU w (localX x)) * tilt w η p (localX x) *
      prey (sourceU w (localX x)) ∈ box (2/1000) 1 := by flow_bound
  have ha := a_mem he hp
  norm_num [box,IntervalRat.mem_def] at h
  have HH := blend_range x h (show 15/100 * chartAttack η p / 2 ∈ Icc (1/500) 1 by
    constructor <;> linarith [ha.1,ha.2])
  norm_num
  exact HH.1

theorem damping_pos (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (x : ℝ) :
    19/1000 ≤ damping w η p x := by
  have hx := localX_mem x
  have hr := response_box w hx
  have ht := tilt_mem w he hp hx
  have hd := distance_box hx
  have ee := slow_rat he
  have h : response (sourceU w (localX x)) * (2 * distU (localX x) -
      η * tilt w η p (localX x)) ∈ box (19/1000) 1 := by flow_bound
  norm_num [box,IntervalRat.mem_def] at h
  exact (blend_range x h (show (1/2:ℝ) ∈ Icc (19/1000) 1 by constructor <;> norm_num)).1

theorem det_pos (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (x : ℝ) :
    2/1000 ≤ turnDet w η p x := by
  have hw := (weight_mem x).1
  have hu := unused_nonneg x
  have hr : 44/100 ≤ response (sourceU w (localX x)) := by
    have h := (response_box w (localX_mem x)).1
    norm_num [box] at h ⊢
    exact h
  have h1 := mul_le_mul (intercept_pos w he hp x) (mul_le_mul_of_nonneg_left hr hw)
    (by positivity) (by linarith [intercept_pos w he hp x])
  have h2 := mul_le_mul_of_nonneg_right (damping_pos w he hp x) hu
  unfold turnDet active width
  unfold unused at *
  linarith only [h1,h2,hw,hu]

theorem forcing_bound (w : Wing) (he : η ∈ slowBox) (x : ℝ) (hz : z ∈ band) :
    |forcing w η x z| ≤ 3/10 := by
  have hx := localX_mem x
  have hr := response_box w hx
  have hf := prey_box w hx
  have hw := sign_mem w
  have ee := slow_rat he
  have zz := band_box hz
  have h : response (sourceU w (localX x)) * w.sign *
      (prey (sourceU w (localX x)) + η*z) ∈ box (-3/10) (3/10) := by flow_bound
  norm_num [box,IntervalRat.mem_def] at h
  rw [abs_le]
  exact blend_range x h (show (15/100/2:ℝ) ∈ Icc _ _ by constructor <;> norm_num)

theorem turn_margin (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (x : ℝ)
    (hz : z ∈ band) (ht : t ∈ band) :
    0 < turnA w η p x z t ∧ |turnB w η x t| ≤ 1/200 * turnA w η p x z t := by
  have hv := base_pos w x hz
  have hw := base_pos w x ht
  have pos := slow_pos he
  have hd : 0 < turnDet w η p x := lt_of_lt_of_le (by norm_num) (det_pos w he hp x)
  unfold turnA turnB
  refine ⟨by positivity,?_⟩
  rw [abs_div,abs_of_pos hw]
  have h := mul_le_mul (forcing_bound w he x ht)
    (mul_le_mul he.2 (base_mem w x hz).2 hv.le (by norm_num)) (by positivity) (by norm_num)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← mul_assoc, mul_comm _ (η*base w x z), mul_assoc,div_mul_cancel₀ _ hw.ne',mul_comm]
  linarith only [h,det_pos w he hp x]

/-- Recenter the raw numerator before testing the two faces. -/
def leading (U : ℝ) := 9/40 * prey U / U
def rawNumer (w : Wing) (η p x z : ℝ) :=
  tilt w η p x * (prey (sourceU w x) + η*z) - 2 * distU x * z

theorem recenter (w : Wing) (η p x z : ℝ) :
    rawNumer w η p x z =
      2*distU x * (leading (sourceU w x) - z) +
      η * (w.sign * p * prey (sourceU w x) + tilt w η p x * z) := by
  unfold rawNumer leading tilt
  ring

theorem vertical_eq (w : Wing) (η p x z : ℝ) :
    vertical w η p x z =
      weight x * (response (sourceU w (localX x)) * rawNumer w η p (localX x) z) +
      unused x * ((15/100 * chartAttack η p - z) / 2) := by
  unfold vertical intercept damping rawNumer
  ring

end
end RKPilot.Physical.Finite
