module
public import RKPilot.Finite.TraceBoundary

/-! The true final flow arc stays in the open tube used by the RK chart. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open RKPilot.Enclosure LeanCert.Core
variable {w : Wing} {x η p z : ℝ}

private abbrev late : ℝ := -1/1000
private theorem early_faces (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hx : x ∈ Ico handoff late) :
    0 < rawRate w η p x (6/100) ∧ rawRate w η p x (54/100) < 0 := by
  have hl : x ∈ lastArc := ⟨hx.1,hx.2.le.trans (by norm_num [late])⟩
  have hu := last_leading w hl
  have hd : 38/100000 ≤ distU x := by
    unfold distU width
    linarith [show x < -1/1000 from hx.2]
  norm_num [box,IntervalRat.mem_def] at hu
  have h (z : ℝ) (hz : z ∈ lastBand) :=
    mul_le_mul_of_nonneg_left (raw_forcing w he hp hl hz) (slow_pos he).le
  have e := he.2
  have ep := slow_pos he
  unfold rawRate
  rw [recenter,recenter]
  refine ⟨div_pos (mul_pos (by norm_num [width]) ?_) (by positivity),
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num [width]) ?_) (by positivity)⟩
  · have b := h (6/100) (by constructor <;> norm_num)
    rw [← abs_of_pos ep,← abs_mul,abs_of_pos ep] at b
    linarith only [e,(abs_le.mp b).1,mul_le_mul hd (sub_le_sub_right hu.1 (6/100))
      (by norm_num) (by linarith)]
  · have b := h (54/100) (by constructor <;> norm_num)
    rw [← abs_of_pos ep,← abs_mul,abs_of_pos ep] at b
    linarith only [e,(abs_le.mp b).2,mul_le_mul hd (sub_le_sub_left hu.2 (54/100))
      (by norm_num) (by linarith)]

private def floorZ (x : ℝ) := 6/100 - 3*(x-late)
private def ceilZ (x : ℝ) := 54/100 + 3*(x-late)

private theorem late_faces (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hx : x ∈ Ico late 0) :
    floorZ x ∈ lastBand ∧ ceilZ x ∈ lastBand ∧
    -3 < rawRate w η p x (floorZ x) ∧ rawRate w η p x (ceilZ x) < 3 := by
  have hl : x ∈ lastArc := ⟨le_trans (by norm_num [handoff,late]) hx.1,hx.2.le⟩
  have lo : floorZ x ∈ Icc (57/1000) (6/100) := by
    unfold floorZ late
    constructor <;> linarith [show (-1:ℝ)/1000 ≤ x from hx.1,hx.2]
  have hi : ceilZ x ∈ Icc (54/100) (543/1000) := by
    unfold ceilZ late
    constructor <;> linarith [show (-1:ℝ)/1000 ≤ x from hx.1,hx.2]
  have hlo : floorZ x ∈ lastBand := Icc_subset_Icc (by norm_num) (by norm_num) lo
  have hhi : ceilZ x ∈ lastBand := Icc_subset_Icc (by norm_num) (by norm_num) hi
  have hu := last_leading w hl
  norm_num [box,IntervalRat.mem_def] at hu
  have hd : 0 ≤ distU x := by unfold distU width; linarith [hx.2]
  have ep := slow_pos he
  have l := mul_le_mul_of_nonneg_left (abs_le.mp (raw_forcing w he hp hl hlo)).1 ep.le
  have r := mul_le_mul_of_nonneg_left (abs_le.mp (raw_forcing w he hp hl hhi)).2 ep.le
  refine ⟨hlo,hhi,?_⟩
  unfold rawRate
  rw [recenter,recenter,lt_div_iff₀ (mul_pos ep (last_height hlo)),
    div_lt_iff₀ (mul_pos ep (last_height hhi))]
  unfold width
  constructor
  · linarith only [ep,l,mul_le_mul_of_nonneg_left lo.1 ep.le,
      mul_nonneg hd (sub_nonneg.mpr (show floorZ x ≤ leading (sourceU w x) by linarith [lo.2,hu.1]))]
  · linarith only [ep,r,mul_le_mul_of_nonneg_left hi.1 ep.le,
      mul_nonpos_of_nonneg_of_nonpos hd
        (sub_nonpos.mpr (show leading (sourceU w x) ≤ ceilZ x by linarith [hi.1,hu.2]))]

theorem outgoing_open (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    MapsTo (outgoing w η p) lastArc (interior Circle.tube) := by
  obtain ⟨hv,_,a⟩ := outgoing_spec w he hp
  have b : outgoing w η p handoff ∈ inside := a.symm ▸ (incident_spec w he hp).2 handoff_turn
  have hearly := (hv.restrict le_rfl (show late ≤ 0 by norm_num [late])).trap b
    (fun _ ht => early_faces w he hp ht)
  have hf := hearly (right_mem_Icc.mpr (by norm_num [handoff,late]))
  have dl (x : ℝ) : HasDerivAt floorZ (-3) x := by
    unfold floorZ
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const late).const_mul (3:ℝ)).const_sub (6/100)
  have du (x : ℝ) : HasDerivAt ceilZ 3 x := by
    unfold ceilZ
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const late).const_mul (3:ℝ)).const_add (54/100)
  have hr := hv.restrict (c:=late) (by norm_num [handoff,late]) le_rfl
  have lo := hr.lower (g:=floorZ) (g':=fun _ => -3) (fun t _ => (dl t).hasDerivWithinAt)
    (by simpa only [floorZ,sub_self,mul_zero,sub_zero] using hf.1) (by
      intro t ht e
      obtain ⟨_,_,h,_⟩ := late_faces w he hp ht
      simpa only [e] using h)
  have hi := hr.upper (g:=ceilZ) (g':=fun _ => 3) (fun t _ => (du t).hasDerivWithinAt)
    (by simpa only [ceilZ,sub_self,mul_zero,add_zero] using hf.2) (by
      intro t ht e
      obtain ⟨_,_,_,h⟩ := late_faces w he hp ht
      simpa only [e] using h)
  intro t ht
  rcases le_total t late with h | h
  · exact inside_open (hearly ⟨ht.1,h⟩)
  have hh : t ∈ Icc late 0 := ⟨h,ht.2⟩
  have h1 := lo t hh
  have h2 := hi t hh
  unfold floorZ ceilZ late at *
  rw [Circle.tube,interior_Icc]
  constructor <;> linarith [ht.2]

end Trace

end
end RKPilot.Physical.Finite
