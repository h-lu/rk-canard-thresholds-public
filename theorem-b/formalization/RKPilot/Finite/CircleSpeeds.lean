module
public import RKPilot.Finite.CircleRK

/-! Trapping on the step window and sharpened speed bounds wherever the source weight changes. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

variable {w : Wing} {η p x z : ℝ}

def capSpeed (x : ℝ) := if x ≤ -11/100 then (141:ℝ)/1000 else 3/100
theorem capSpeed_pos (x : ℝ) : 0 < capSpeed x := by unfold capSpeed; split <;> norm_num

theorem window_speed (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hx : x ∈ window) {y : ℝ} (hxy : |y-x| ≤ 6/10^6) (hz : z ∈ tube) :
    |vertical w η p y z| ≤ capSpeed x := by
  have a := abs_le.mp hxy
  have hy : y ∈ plateau := by constructor <;> linarith [hx.1,hx.2,a.1,a.2]
  have h := plateau_ramp hy
  have hu : sourceU w y ∈ box (194/1000) (606/1000) := by
    have j := sign_mem w
    have d : distU y ∈ box 0 (206/1000) := by
      norm_num [box,IntervalRat.mem_def,distU,width]
      constructor <;> linarith [hy.2,hx.1,a.1]
    rw [source_eq]; unfold u; flow_bound
  have r : response (sourceU w y) ∈ box (49/100) (753/1000) := by
    rw [response_eq (source_pos w h)]; unfold b; flow_bound
  have f : prey (sourceU w y) ∈ box (31/100) (36/100) := by
    have d : distU y ∈ box 0 (206/1000) := by
      norm_num [box,IntervalRat.mem_def,distU,width]
      constructor <;> linarith [hy.2,hx.1,a.1]
    rw [prey_eq,source_eq,add_sub_cancel_left,sq,mul_mul_mul_comm,sign_sq,one_mul]
    flow_bound
  have v := tube_box hz
  have t := tilt_mem w he hp h
  have k := sign_mem w
  have e := slow_rat he
  have q := p_rat hp
  rw [vertical_on w η p z hy]
  unfold capSpeed
  split
  · have d : distU y ∈ box 0 (206/1000) := by
      norm_num [box,IntervalRat.mem_def,distU,width]
      constructor <;> linarith [hy.2,hx.1,a.1]
    have g : rawV w η p y z ∈ box (-141/1000) (141/1000) := by
      rw [rawV,recenter]; unfold leading; flow_bound
    norm_num [box,IntervalRat.mem_def] at g; exact abs_le.mpr g
  · have d : distU y ∈ box 0 (42/1000) := by
      norm_num [box,IntervalRat.mem_def,distU,width]
      constructor <;> linarith [hy.2,a.1]
    have g : rawV w η p y z ∈ box (-3/100) (3/100) := by
      rw [rawV,recenter]; unfold leading; flow_bound
    norm_num [box,IntervalRat.mem_def] at g; exact abs_le.mpr g

namespace Setup
variable (r : Setup) {X : Plane}

theorem active_value (hp : p ∈ pBox) (hx : x ∈ window) (hz : z ∈ tube) :
    |(r.data hp (window_arc hx) hz).value| ≤ capSpeed x := by
  let a := r.data hp (window_arc hx) hz
  have b := a.B_mem
  have c := a.P_mem
  have h := a.h_mem
  have e := a.η_mem
  have s := a.remZ_mem
  have t : a.z ∈ box (5/100) (545/1000) := tube_box hz
  unfold capSpeed
  split
  · have d := a.D_mem
    have g : a.value ∈ box (-141/1000) (141/1000) := by
      rw [a.value_eq]; flow_bound
    norm_num [box,IntervalRat.mem_def] at g; exact abs_le.mpr g
  · have d : a.D ∈ box 0 (42/1000) := by
      change distU x ∈ _
      norm_num [box,IntervalRat.mem_def,distU,width]
      constructor <;> linarith [hx.2]
    have g : a.value ∈ box (-3/100) (3/100) := by
      rw [a.value_eq]; flow_bound
    norm_num [box,IntervalRat.mem_def] at g; exact abs_le.mpr g

theorem speed_D (hx : x ∈ window) : 36/1000 ≤ distU x := by
  unfold distU width; linarith [hx.2]

theorem trap_discrete (hp : p ∈ pBox) (hx : X.1 ∈ window) (hz : X.2 ∈ tube)
    {l h : ℝ} (hl : l ≤ 6/100) (hh : 54/100 ≤ h) (hm : X.2 ∈ Icc l h) :
    (r.discrete p X).2 ∈ Icc l h := by
  let a := r.data hp (window_arc hx) hz
  let L := 2*a.D*a.P*a.B
  have d : a.D ∈ box (36/1000) (2055/10000) := by
    exact ⟨by norm_num [box]; exact le_trans (by norm_num) (speed_D hx),a.D_mem.2⟩
  have b := a.B_mem
  have c := a.P_mem
  have e := a.η_mem
  have s := a.remZ_mem
  have lB : L ∈ box (19/1000) (32/100) := by unfold L; flow_bound
  have g : r.η*a.remZ ∈ box (-12/10^6) (12/10^6) := by flow_bound
  have u := a.h_mem
  norm_num [box,IntervalRat.mem_def] at lB g u
  have non : 0 ≤ 1-r.k*L := by
    have v := mul_le_mul_of_nonneg_left lB.2 r.kpos.le
    linarith [r.step.2]
  have eq : (r.discrete p X).2 = (1-r.k*L)*X.2 + r.k*(L*a.h+r.η*a.remZ) := by
    rw [r.discrete_snd hp (window_arc hx) hz]
    change X.2 + r.k*a.value = _
    rw [a.value_eq]
    change X.2 + r.k*(-2*a.D*a.P*a.B*(X.2-a.h)+r.η*a.remZ) = _
    unfold L; ring
  rw [eq]
  have lo : L*l ≤ L*a.h+r.η*a.remZ := by
    linarith only [g.1,mul_le_mul lB.1 (show 5/100 ≤ a.h-l by linarith [u.1]) (by norm_num)
      (by linarith [lB.1])]
  have hi : L*a.h+r.η*a.remZ ≤ L*h := by
    linarith only [g.2,mul_le_mul lB.1 (show 12/100 ≤ h-a.h by linarith [u.2]) (by norm_num)
      (by linarith [lB.1])]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hm.1 non,mul_le_mul_of_nonneg_left lo r.kpos.le]
  · linarith only [mul_le_mul_of_nonneg_left hm.2 non,mul_le_mul_of_nonneg_left hi r.kpos.le]

theorem discrete_z (hp : p ∈ pBox) (hx : X.1 ∈ window) (hz : X.2 ∈ tube) :
    |(r.discrete p X).2-X.2| ≤ r.k * capSpeed X.1 := by
  rw [r.discrete_snd hp (window_arc hx) hz,add_sub_cancel_left,abs_mul,abs_of_pos r.kpos]
  exact mul_le_mul_of_nonneg_left (r.active_value hp hx hz) r.kpos.le

theorem exact_z (hp : p ∈ pBox) (hx : X.1 ∈ window) (hz : X.2 ∈ tube) :
    |(r.exactFlow p X).2-X.2| ≤ r.k * capSpeed X.1 := by
  have j := journey r.w r.slow hp r.step hz
  have g := displacement_bound (k := r.k) (f := fun t => (path r.w r.η p r.k X t).2)
    (v := fun t => vertical r.w r.η p (path r.w r.η p r.k X t).1 (path r.w r.η p r.k X t).2)
    (fun _ ht => flight_z j.law ht) (fun _ ht =>
      window_speed r.w r.slow hp hx (j.short r.slow r.step ht) (j.stays _ ht))
    (right_mem_Icc.mpr r.kpos.le)
  rw [j.start,mul_comm] at g; exact g

end Setup

end Circle

end
end RKPilot.Physical.Finite
