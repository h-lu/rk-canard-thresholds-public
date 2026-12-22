module
public import RKPilot.Finite.CircleDamping

/-! Two-point estimates for the coefficients of the completed field in scaled coordinates. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

variable {η p q x y z v : ℝ}

private def sec (w : Wing) (x y : ℝ) :=
  b / ((b+sourceU w x)*(b+sourceU w y))

private theorem sec_mem (w : Wing) (hx : x ∈ ramp) (hy : y ∈ ramp) :
    sec w x y ∈ box 0 (155/100) := by
  have a := source_box w hx
  have c := source_box w hy
  unfold sec b
  flow_bound

private theorem sec_eq (w : Wing) (hx : x ∈ ramp) (hy : y ∈ ramp) :
    response (sourceU w x) - response (sourceU w y) =
      -w.sign*width*sec w x y*(x-y) := by
  have a := add_pos (show 0 < b by norm_num [b]) (source_pos w hx)
  have c := add_pos (show 0 < b by norm_num [b]) (source_pos w hy)
  unfold sec response
  field_simp
  unfold sourceU
  ring

private def cross (w : Wing) (η p x y z : ℝ) :=
  -width*chartAttack η p*sec w x y*(prey (sourceU w x)+η*z) +
    w.sign*(chartAttack η p*response (sourceU w y)-m)*width*(distU x+distU y) +
    2*width*(response (sourceU w y)+distU x*w.sign*sec w x y)*z

theorem rawV_diff (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hx : x ∈ ramp) (hy : y ∈ ramp) (hz : z ∈ tube) :
    |rawV w η p x z - rawV w η p y z| ≤ |x-y| := by
  have b := sec_mem w hx hy
  have c := response_box w hy
  have d := distance_box hx
  have e := distance_box hy
  have f := prey_box w hx
  have a := a_box he hp
  have s := slow_rat he
  have v := tube_box hz
  have j := sign_mem w
  have bound : cross w η p x y z ∈ box (-1) 1 := by unfold cross width m; flow_bound
  have eq : prey (sourceU w x) - prey (sourceU w y) = width*(distU x+distU y)*(x-y) := by
    simp only [prey_eq,source_eq,add_sub_cancel_left,mul_pow,
      show w.sign^2 = 1 from (sq _).trans (sign_sq w),distU]; ring
  have de : distU x-distU y = -width*(x-y) := by unfold distU; ring
  have out : rawV w η p x z - rawV w η p y z = cross w η p x y z*(x-y) := by
    rw [rawV_eq w η p hx,rawV_eq w η p hy,cross]
    linear_combination
      (w.sign*chartAttack η p*(prey (sourceU w x)+η*z)-2*distU x*z)*sec_eq w hx hy +
      w.sign*(chartAttack η p*response (sourceU w y)-m)*eq -
      2*response (sourceU w y)*z*de -
      width*chartAttack η p*sec w x y*(prey (sourceU w x)+η*z)*(x-y) * sign_sq w
  norm_num [box,IntervalRat.mem_def] at bound
  rw [out,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr bound)

theorem local_diff (x y : ℝ) : |localX x-localX y| ≤ |x-y| := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using!
    (clip_lipschitz (show (-63/100:ℝ) ≤ -6/100 by norm_num)).dist_le_mul x y

theorem vertical_diff (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (x y : ℝ)
    (hz : z ∈ tube) : |vertical w η p x z-vertical w η p y z| ≤ 19*|x-y| := by
  have v := (rawV_diff w he hp (localX_mem x) (localX_mem y) hz).trans (local_diff x y)
  have h := gap_bound w he hp (localX_mem y) hz
  have a : |weight x| ≤ 1 := by rw [abs_of_nonneg (weight_mem x).1]; exact (weight_mem x).2
  have id : vertical w η p x z - vertical w η p y z =
      weight x*(rawV w η p (localX x) z-rawV w η p (localX y) z) +
      (weight x-weight y)*gap w η p (localX y) z := by
    rw [vertical_gap,vertical_gap]; unfold gap; ring
  rw [id]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul (weight x),abs_mul (weight x-weight y)]
  exact (add_le_add (mul_le_mul a v (abs_nonneg _) zero_le_one)
    (mul_le_mul (weight_diff x y) h (abs_nonneg _) (by positivity))).trans
    (by linarith [abs_nonneg (x-y)])

theorem vertical_on (w : Wing) (η p z : ℝ) (hx : x ∈ plateau) :
    vertical w η p x z = rawV w η p x z := by
  rw [vertical_gap,on_plateau hx,localX_eq (plateau_ramp hx),one_mul,gap]
  ring

theorem vertical_diff_on (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hx : x ∈ plateau) (hy : y ∈ plateau) (hz : z ∈ tube) :
    |vertical w η p x z-vertical w η p y z| ≤ |x-y| := by
  rw [vertical_on w η p z hx,vertical_on w η p z hy]
  exact rawV_diff w he hp (plateau_ramp hx) (plateau_ramp hy) hz

theorem base_horizontal (w : Wing) (x y : ℝ) (hz : z ∈ tube) :
    |base w x z - base w y z| ≤ 90 * |x-y| := by
  have a := response_box w (localX_mem y)
  have t := tube_box hz
  have s := sec_mem w (localX_mem x) (localX_mem y)
  have j := sign_mem w
  have u : weight x ∈ box 0 1 := by
    norm_num [box,IntervalRat.mem_def]; exact weight_mem x
  let L := -(weight x)*w.sign*sec w (localX x) (localX y)*z
  let R := response (sourceU w (localX y))/width*z-35/100
  have l : L ∈ box (-1) 1 := by unfold L; flow_bound
  have r : R ∈ box (-8/10) (8/10) := by unfold R width; flow_bound
  have id : base w x z - base w y z = L*(localX x-localX y) + R*(weight x-weight y) := by
    unfold base active unused L R
    have e := sec_eq w (localX_mem x) (localX_mem y)
    unfold width at e ⊢
    linear_combination (weight x*z/(19/50))*e
  norm_num [box,IntervalRat.mem_def] at l r
  rw [id]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul L,abs_mul R]
  exact (add_le_add (mul_le_mul (abs_le.mpr l) (local_diff x y) (abs_nonneg _) zero_le_one)
    (mul_le_mul (abs_le.mpr r) (weight_diff x y) (abs_nonneg _) (by norm_num))).trans
      (by linarith [abs_nonneg (x-y)])

theorem base_vertical (w : Wing) (x z v : ℝ) :
    |base w x z-base w x v| ≤ 203/100*|z-v| := by
  have a := response_box w (localX_mem x)
  have u : weight x ∈ box 0 1 := by
    norm_num [box,IntervalRat.mem_def]; exact weight_mem x
  have b : active w x / width ∈ box (-203/100) (203/100) := by
    unfold active width; flow_bound
  norm_num [box,IntervalRat.mem_def] at b
  rw [base,base,add_sub_add_right_eq_sub,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr b) (abs_nonneg _)

theorem base_diff (w : Wing) (x y z : ℝ) (hv : v ∈ tube) :
    |base w x z - base w y v| ≤ 90*|x-y|+203/100*|z-v| := by
  rw [add_comm]
  exact (abs_sub_le _ (base w x v) _).trans (add_le_add (base_vertical ..) (base_horizontal w x y hv))

end Circle

end
end RKPilot.Physical.Finite
