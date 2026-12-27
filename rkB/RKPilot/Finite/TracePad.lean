module
public import RKPilot.Finite.TraceError

/-! A vanishing polynomial barrier on the last arc localizes the matching attack to third order. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Higher
open RKPilot.Enclosure LeanCert.Core
variable {U η p z x : ℝ} {w : Wing}

def pad (D : ℝ) := (25*D)^26
def padD (D : ℝ) := 650*(25*D)^25

theorem pad_deriv (x : ℝ) :
    HasDerivAt (fun t => pad (distU t)) (-width * padD (distU x)) x := by
  have d : HasDerivAt distU (-width) x := by
    unfold distU
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul width).fun_neg
  apply (((d.const_mul 25).pow 26)).congr_deriv
  unfold padD
  norm_num
  ring

theorem drift_pad {D N : ℝ} (hd : 0 ≤ D) (hm : D ≤ 46/1000)
    (hn : N ≤ 4) (he : η ∈ slowBox) (hz : z ∈ lastBand) :
    N * pad D + z * padD D - (2*D/η)*pad D ≤ η^3 := by
  have ep := slow_pos he
  have h₁ : 0 ≤ pad D := by unfold pad; positivity
  have h₂ : 0 ≤ padD D := by unfold padD; positivity
  rcases le_total D (1/200) with h | h
  · have b : pad D ≤ pad (1/200) := by unfold pad; gcongr
    have c : padD D ≤ padD (1/200) := by unfold padD; gcongr
    have u : 0 ≤ (2*D/η)*pad D := mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hd) ep.le) h₁
    have t := mul_le_mul hn b h₁ (by norm_num)
    have t' := mul_le_mul hz.2 c h₂ (by norm_num)
    refine ((sub_le_self _ u).trans (add_le_add t t')).trans ?_
    exact le_trans (by norm_num [pad,padD]) (pow_le_pow_left₀ (by norm_num) he.1 3)
  have d : 25 ≤ 2*D/η*D := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ep]
    nlinarith only [he.2,h,sq_nonneg (D-1/200)]
  have k : N*D + z*26 ≤ (2*D/η)*D :=
    le_trans (by linarith [mul_le_mul_of_nonneg_right hn hd,hz.2] : N*D+z*26 ≤ 25) d
  have b := mul_le_mul_of_nonneg_right k (show 0 ≤ 25*(25*D)^25 by positivity)
  unfold pad padD
  rw [show (25*D)^26 = (25*D)^25*(25*D) by rfl]
  linarith only [b,(pow_pos ep 3).le]

theorem pad_step (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    {s : ℝ} (hs : |s| = 1) (h : 10000*η^3 ≤ s*w.sign*(p-centerP η))
    (hx : x ∈ lastArc) (e : s*deviation w η p x + pad (distU x) = 0) :
    0 < s*rate w η p x + -width*padD (distU x) := by
  have a := last_distance hx
  have i := linear_mem w he hp (last_sub hx)
  norm_num [box,IntervalRat.mem_def] at a i
  have z := join_high w he hp (last_sub hx)
  have d := drift_pad a.1 (by linarith [a.2]) i.2 he z
  have v := key_sign w he hs h hx
  have gt : 0 < s*residue w η p x -
      ((linear w η p x - 2*distU x/η)*pad (distU x) + joined w η p x*padD (distU x)) := by
    linarith only [d,v]
  have k := last_height z
  have m := mul_pos (div_pos (by norm_num [width] : 0 < width) k) gt
  refine m.trans_eq ?_
  have aux : width / joined w η p x * (joined w η p x * padD (distU x)) =
      width * padD (distU x) := by rw [← mul_assoc,div_mul_cancel₀ _ k.ne']
  rw [mul_sub,mul_add,aux]
  unfold rate
  linear_combination - (width / joined w η p x) * (linear w η p x - 2*distU x/η) * e

theorem initial_error (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hx : x ∈ across) :
    |deviation w η p x| ≤ 1 := by
  have z := join_high w he hp hx
  have a := (global_terms w he hx).1
  norm_num [box,IntervalRat.mem_def] at a
  rw [deviation,approx,abs_le]
  constructor <;> linarith only [a.1,a.2,z.1,z.2]

theorem section_test (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    {s : ℝ} (hs : |s| = 1) (h : 10000*η^3 ≤ s*w.sign*(p-centerP η)) :
    0 < s*(finalExcess w η p-centerZ η u) := by
  let g := fun x => s*deviation w η p x+pad (distU x)
  let v := fun x => s*rate w η p x + -width*padD (distU x)
  have d : Solves handoff 0 (fun x _ => v x) g := fun x hx =>
    (((deviation_deriv w he hp (last_sub hx)).mono last_sub).const_mul s).add
      (pad_deriv x).hasDerivWithinAt
  have q (x) (hx : x ∈ lastArc) : g x = 0 → 0 < v x := pad_step w he hp hs h hx
  have b : 0 ≤ g handoff := by
    have a : |s*deviation w η p handoff| ≤ 1 := by
      rw [abs_mul,hs,one_mul]
      exact initial_error w he hp across_handoff
    have m : 1 ≤ pad (distU handoff) := by norm_num [pad,distU,width,handoff]
    unfold g
    exact neg_le_iff_add_nonneg.mp ((neg_le_neg m).trans (abs_le.mp a).1)
  have i := d.lower (g := fun _ => 0) (g' := fun _ => 0)
    (fun t _ => (hasDerivAt_const _ _).hasDerivWithinAt) b
    (fun t ht => q t (Ico_subset_Icc_self ht))
  have ht := right_mem_Icc.mpr last_order.le
  have m := strict_end last_order i (d 0 ht) (q _ ht)
  simpa [g,deviation,joined_zero,approx,sourceU,distU,pad] using m

theorem pin (he : η ∈ slowBox) (hp : p ∈ pBox)
    (e : finalExcess .repelling η p = finalExcess .attracting η p) :
    |p-centerP η| ≤ 10000*η^3 := by
  rw [abs_le]
  constructor
  · by_contra! bad
    have a := section_test .repelling he hp (s := 1) (by norm_num)
      (by simp only [Wing.sign]; linarith only [bad])
    have b := section_test .attracting he hp (s := -1) (by norm_num)
      (by simp only [Wing.sign]; linarith only [bad])
    linarith only [e,a,b]
  by_contra! bad
  have a := section_test .repelling he hp (s := -1) (by norm_num)
    (by simp only [Wing.sign]; linarith only [bad])
  have b := section_test .attracting he hp (s := 1) (by norm_num)
    (by simp only [Wing.sign]; linarith only [bad])
  linarith only [e,a,b]

end Higher

end Trace

end
end RKPilot.Physical.Finite
