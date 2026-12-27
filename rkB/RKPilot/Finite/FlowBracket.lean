module
public import RKPilot.Finite.FlowTrial

/-! A degree-six barrier carries the signed trial test from the incident strip to the actual section. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

open RKPilot.Enclosure LeanCert.Core
variable {x z η p s : ℝ}

private def pad (D : ℝ) := 10^8 * D^6
private def padD (D : ℝ) := 6 * 10^8 * D^5

private theorem pad_deriv (x : ℝ) :
    HasDerivAt (fun t => pad (distU t)) (- width * padD (distU x)) x := by
  have hd : HasDerivAt distU (-width) x := by
    unfold distU
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul width).fun_neg
  unfold pad
  convert (hd.pow 6).const_mul (10^8) using 1
  unfold padD
  ring

private theorem pad_bound {D N : ℝ} (hd : 0 ≤ D) (hm : D ≤ 46/1000)
    (hn : N ≤ 2) (he : η ∈ slowBox) (hz : z ∈ lastBand) :
    N * pad D + z * padD D - (2*D/η)*pad D < 1/10000 := by
  have ep := slow_pos he
  have h₁ : 0 ≤ pad D := by unfold pad; positivity
  have h₂ : 0 ≤ padD D := by unfold padD; positivity
  rcases le_total D (2/1000) with h | h
  · have b : pad D ≤ pad (2/1000) := by unfold pad; gcongr
    have c : padD D ≤ padD (2/1000) := by unfold padD; gcongr
    have u : 0 ≤ (2*D/η)*pad D := mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hd) ep.le) h₁
    have t := mul_le_mul hn b h₁ (by norm_num)
    have t' := mul_le_mul hz.2 c h₂ (by norm_num)
    exact lt_of_le_of_lt ((sub_le_self _ u).trans (add_le_add t t')) (by norm_num [pad,padD])
  · have d : 4 ≤ 2*D/η*D := by
      rw [div_mul_eq_mul_div,le_div_iff₀ ep]
      nlinarith [he.2]
    have bound : N * D + z * 6 ≤ (2*D/η)*D :=
      le_trans (by linarith [mul_le_mul_of_nonneg_right hn hd,hz.2] : N * D + z * 6 ≤ 4) d
    have term := mul_le_mul_of_nonneg_right bound (show 0 ≤ 10^8*D^5 by positivity)
    unfold pad padD
    linarith only [term]

theorem test_sign (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hs : |s| = 1)
    (hside : 1/2000 ≤ s * (w.sign * (p-pCenter))) (hx : x ∈ lastArc) :
    1/10000 < s * trialResidual w η p x := by
  have h := trial_error w he hp hx
  have h' : |s * trialError w η p x| ≤ 1/20000 := by rw [abs_mul,hs,one_mul];exact h
  have hf := last_prey w hx
  norm_num [box,IntervalRat.mem_def] at hf
  have h0 : 0 ≤ s * (w.sign * (p-pCenter)) := le_trans (by norm_num) hside
  unfold trialResidual
  linarith only [(abs_le.mp h').1,mul_le_mul hside hf.1 (by norm_num) h0]

private theorem test_barrier (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hs : |s| = 1)
    (hside : 1/2000 ≤ s * (w.sign * (p-pCenter))) (hx : x ∈ lastArc) (hz : z ∈ lastBand)
    (eq : s * (z - trial η (sourceU w x)) + pad (distU x) = 0) :
    0 < s * (rawRate w η p x z - trialD η (sourceU w x) * (-(w.sign*width))) +
      -width * padD (distU x) := by
  rw [raw_trial w he p hx hz]
  have h := last_distance hx
  have h' := normal_range w he hp hx
  norm_num [box,IntervalRat.mem_def] at h h'
  have b := pad_bound h.1 (by linarith [h.2]) h'.2 he hz
  have c := test_sign w he hp hs hside hx
  have gt : 0 < s * trialResidual w η p x -
      ((normalTerm w η p x - 2*distU x/η) * pad (distU x) + z * padD (distU x)) := by
    linarith only [b,c]
  have d := mul_pos (show 0 < width / z from div_pos (by norm_num [width]) (last_height hz)) gt
  refine d.trans_eq ?_
  have zz := last_height hz
  have aux : width / z * (z * padD (distU x)) = width * padD (distU x) := by
    rw [← mul_assoc,div_mul_cancel₀ _ zz.ne']
  rw [mul_sub,mul_add,aux]
  linear_combination - (width / z) * (normalTerm w η p x - 2*distU x/η) * eq

/-- Both wings are compared to exactly the same number at U=u. -/
theorem terminal_test (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hs : |s| = 1)
    (hside : 1/2000 ≤ s * (w.sign * (p-pCenter))) :
    0 < s * (finalExcess w η p - trial η u) := by
  obtain ⟨hv,mv,_⟩ := outgoing_spec w he hp
  let v := outgoing w η p
  let gap := fun x => s*(v x - trial η (sourceU w x)) + pad (distU x)
  let rate := fun x => s * (rawRate w η p x (v x) -
    trialD η (sourceU w x) * (-(w.sign*width))) + -width * padD (distU x)
  have hd : Solves handoff 0 (fun x _ => rate x) gap := fun x hx =>
    (((hv x hx).sub (trial_phase w η hx).hasDerivWithinAt).const_mul s).add
      (pad_deriv x).hasDerivWithinAt
  have dg (x) (hx : x ∈ lastArc) : gap x = 0 → 0 < rate x :=
    test_barrier w he hp hs hside hx (mv hx)
  have h0 : 0 ≤ gap handoff := by
    have h := trial_range w he (left_mem_Icc.mpr last_order.le)
    have hz : v handoff ∈ lastBand := mv (left_mem_Icc.mpr last_order.le)
    have hdif : |s*(v handoff - trial η (sourceU w handoff))| ≤ 7/10 := by
      rw [abs_mul,hs,one_mul,abs_le]
      constructor <;> linarith [h.1,h.2,hz.1,hz.2]
    have hpad : 7/10 ≤ pad (distU handoff) := by norm_num [pad,distU,handoff,width]
    unfold gap
    exact neg_le_iff_add_nonneg.mp ((neg_le_neg hpad).trans (abs_le.mp hdif).1)
  have hn := hd.lower (g:=fun _ => 0) (g':=fun _ => 0)
    (fun t _ => (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt) h0
    (fun t ht => dg t (Ico_subset_Icc_self ht))
  have hz := right_mem_Icc.mpr last_order.le
  have pos := strict_end last_order hn (hd 0 hz) (dg _ hz)
  simpa only [gap,sourceU,distU,pad,mul_zero,sub_zero,neg_zero,zero_pow (by decide : 6 ≠ 0),
    add_zero,v,finalExcess] using pos

theorem bracket_lo (he : η ∈ slowBox) (hp : p ∈ pBox) (hl : p ≤ pCenter - 1/2000) :
    0 < sectionDiff η p := by
  have left := terminal_test .repelling he hp (s:=1) (by norm_num)
    (by norm_num [Wing.sign];linarith)
  have right := terminal_test .attracting he hp (s:=-1) (by norm_num)
    (by norm_num [Wing.sign];linarith)
  unfold sectionDiff
  linarith

theorem bracket_hi (he : η ∈ slowBox) (hp : p ∈ pBox) (hl : pCenter + 1/2000 ≤ p) :
    sectionDiff η p < 0 := by
  have left := terminal_test .repelling he hp (s:=-1) (by norm_num)
    (by norm_num [Wing.sign];linarith)
  have right := terminal_test .attracting he hp (s:=1) (by norm_num)
    (by norm_num [Wing.sign];linarith)
  unfold sectionDiff
  linarith

end
end RKPilot.Physical.Finite
