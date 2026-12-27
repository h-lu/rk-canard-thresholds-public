module
public import RKPilot.Finite.LastEquation

/-! The physical arcs up to the fold, with moving barriers on the last short interval. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

open RKPilot.Enclosure LeanCert.Core
variable {w : Wing} {x η p z : ℝ}

private abbrev late : ℝ := -1/200
private abbrev safe := Icc (4/100:ℝ) (60/100)
private theorem safe_sub : safe ⊆ lastBand := Icc_subset_Icc (by norm_num) (by norm_num)
theorem last_order : handoff < 0 := by norm_num [handoff]
theorem handoff_overlap : overlap handoff := by constructor <;> norm_num [handoff]
theorem handoff_turn : handoff ∈ fullTurn := by constructor <;> norm_num [handoff]

private theorem early_faces (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hx : x ∈ Ico handoff late) :
    0 < rawRate w η p x (4/100) ∧ rawRate w η p x (60/100) < 0 := by
  have hl : x ∈ lastArc := ⟨hx.1,hx.2.le.trans (by norm_num [late])⟩
  have hu := last_leading w hl
  have hd : 19/10000 ≤ distU x := by
    unfold distU width
    linarith [show x < -1/200 from hx.2]
  norm_num [box,IntervalRat.mem_def] at hu
  have h (z : ℝ) (hz : z ∈ lastBand) :=
    mul_le_mul_of_nonneg_left (raw_forcing w he hp hl hz) (slow_pos he).le
  have e := he.2
  have ep := slow_pos he
  unfold rawRate
  rw [recenter,recenter]
  refine ⟨div_pos (mul_pos (by norm_num [width]) ?_) (by positivity),
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num [width]) ?_) (by positivity)⟩
  · have b := h (4/100) (by constructor <;> norm_num)
    rw [← abs_of_pos ep,← abs_mul,abs_of_pos ep] at b
    linarith only [e,(abs_le.mp b).1,mul_le_mul hd (sub_le_sub_right hu.1 (4/100))
      (by norm_num) (by linarith)]
  · have b := h (60/100) (by constructor <;> norm_num)
    rw [← abs_of_pos ep,← abs_mul,abs_of_pos ep] at b
    linarith only [e,(abs_le.mp b).2,mul_le_mul hd (sub_le_sub_left hu.2 (60/100))
      (by norm_num) (by linarith)]

private def floorZ (x : ℝ) := 4/100 - 3*(x-late)
private def ceilZ (x : ℝ) := 60/100 + 3*(x-late)

private theorem late_faces (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hx : x ∈ Ico late 0) :
    floorZ x ∈ lastBand ∧ ceilZ x ∈ lastBand ∧
    -3 < rawRate w η p x (floorZ x) ∧ rawRate w η p x (ceilZ x) < 3 := by
  have hl : x ∈ lastArc := ⟨le_trans (by norm_num [handoff,late]) hx.1,hx.2.le⟩
  have lo : floorZ x ∈ Icc (25/1000) (4/100) := by
    unfold floorZ late
    constructor <;> linarith [show (-1:ℝ)/200 ≤ x from hx.1,hx.2]
  have hi : ceilZ x ∈ Icc (60/100) (62/100) := by
    unfold ceilZ late
    constructor <;> linarith [show (-1:ℝ)/200 ≤ x from hx.1,hx.2]
  have hlo : floorZ x ∈ lastBand := Icc_subset_Icc (by norm_num) (by norm_num) lo
  have hhi : ceilZ x ∈ lastBand := Icc_subset_Icc_left (by norm_num) hi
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

private theorem keep {v : ℝ → ℝ} (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hv : Solves handoff 0 (clampField (rawRate w η p)
      (show (2:ℝ)/100 ≤ 62/100 by norm_num)) v) (h0 : v handoff ∈ band) :
    MapsTo v lastArc lastBand := by
  have hle : late ≤ 0 := by norm_num [late]
  have hearly : MapsTo v (Icc handoff late) safe := by
    refine (hv.restrict le_rfl hle).trap (Icc_subset_Icc (by norm_num) (by norm_num) h0)
      fun t ht => ?_
    simp only [clampField,clip_id _ (safe_sub (left_mem_Icc.mpr (by norm_num))),
      clip_id _ (safe_sub (right_mem_Icc.mpr (by norm_num)))]
    exact early_faces w he hp ht
  have hf := hearly (right_mem_Icc.mpr (by norm_num [handoff,late]))
  have dl (x : ℝ) : HasDerivAt floorZ (-3) x := by
    unfold floorZ
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const late).const_mul (3:ℝ)).const_sub (4/100)
  have du (x : ℝ) : HasDerivAt ceilZ 3 x := by
    unfold ceilZ
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const late).const_mul (3:ℝ)).const_add (60/100)
  have hr := hv.restrict (c:=late) (by norm_num [handoff,late]) le_rfl
  have lo := hr.lower (g:=floorZ) (g':=fun _ => -3) (fun t _ => (dl t).hasDerivWithinAt)
    (by simpa only [floorZ,sub_self,mul_zero,sub_zero] using hf.1) (by
      intro t ht e
      obtain ⟨hz,_,h,_⟩ := late_faces w he hp ht
      simpa only [clampField,e,clip_id _ hz] using h)
  have hi := hr.upper (g:=ceilZ) (g':=fun _ => 3) (fun t _ => (du t).hasDerivWithinAt)
    (by simpa only [ceilZ,sub_self,mul_zero,add_zero] using hf.2) (by
      intro t ht e
      obtain ⟨_,hz,_,h⟩ := late_faces w he hp ht
      simpa only [clampField,e,clip_id _ hz] using h)
  intro t ht
  rcases le_total t late with h | h
  · exact safe_sub (hearly ⟨ht.1,h⟩)
  have hh : t ∈ Icc late 0 := ⟨h,ht.2⟩
  have h1 := lo t hh
  have h2 := hi t hh
  unfold floorZ ceilZ late at *
  constructor <;> linarith [ht.2]

theorem last_solution (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    ∃ v, Solves handoff 0 (rawRate w η p) v ∧ MapsTo v lastArc lastBand ∧
      v handoff = incident w η p handoff := by
  obtain ⟨_,hk⟩ := (lastODE w he).lipschitz hp
  obtain ⟨u,_,su⟩ := strip_ivp last_order.le (by norm_num)
    (raw_field_cont w he p) hk
  have h0 := (incident_spec w he hp).1.maps handoff_turn
  obtain ⟨eq,hv⟩ := su _ (band_last h0)
  have m := keep he hp hv (by rw [eq]; exact h0)
  exact ⟨_,hv.unclip m,m,eq⟩

def outgoing (w : Wing) (η p : ℝ) :=
  Classical.epsilon fun v => Solves handoff 0 (rawRate w η p) v ∧ MapsTo v lastArc lastBand ∧
    v handoff = incident w η p handoff

theorem outgoing_spec (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    Solves handoff 0 (rawRate w η p) (outgoing w η p) ∧
    MapsTo (outgoing w η p) lastArc lastBand ∧ outgoing w η p handoff = incident w η p handoff :=
  Classical.epsilon_spec (last_solution w he hp)

theorem outgoing_arc (w : Wing) (he : η ∈ slowBox) :
    GraphArc (lastODE w he) (outgoing w η) := by
  have hs := fun p (hp : p ∈ pBox) => (outgoing_spec w he hp).1
  have hm := fun p (hp : p ∈ pBox) => (outgoing_spec w he hp).2.1
  refine ⟨last_order,hs,hm,(lastODE w he).joint isCompact_Icc hs hm (C:=1/200) ?_
    (raw_normal_cont w he)⟩
  refine LipschitzOnWith.of_dist_le_mul fun q hq p hp => ?_
  rw [(outgoing_spec w he hq).2.2,(outgoing_spec w he hp).2.2]
  exact (incident_lipschitz w he handoff_turn).dist_le_mul _ hq _ hp

end
end RKPilot.Physical.Finite
