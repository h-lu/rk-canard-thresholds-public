module
public import RKPilot.Finite.CircleSpeeds

/-! RK secants in the phase, scaled height and attack variables, before switching. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

namespace Setup
variable (r : Setup) {x y z v p q : ℝ} {X Y : Plane}

private theorem chord_out (hp : p ∈ pBox) (hq : q ∈ pBox)
    (hx : x ∈ rawArc) (hy : y ∈ rawArc) (hz : z ∈ tube) (hv : v ∈ tube)
    {s : ℝ} (hs : s ≠ 0) :
    let c : RK.Chord r.w r.T r.η r.k := ⟨r.data hq hy hv,r.data hp hx hz,s,hs⟩
    inc (x,z) (r.discrete p (x,z)) - inc (y,v) (r.discrete q (y,v)) =
      r.k*(r.η/width*c.Fi)*s ∧
    (r.discrete p (x,z)).2 - (r.discrete q (y,v)).2 = (c.z + r.k*c.V)*s := by
  intro c
  have e : c.q ≠ 0 := hs
  constructor
  · rw [r.discrete_fst hp hx hz,r.discrete_fst hq hy hv,c.Fi_eq]
    change r.k*(r.η*c.t.Fi/width) - r.k*(r.η*c.r.Fi/width) =
      r.k*(r.η/width*((c.t.Fi-c.r.Fi)/c.q))*c.q
    unfold width
    field_simp
  · rw [(r.data_next hp hx hz).1,(r.data_next hq hy hv).1,← c.next_eq,div_mul_cancel₀ _ e]

theorem discrete_x_diff (hp : p ∈ pBox) (hx : x ∈ rawArc) (hy : y ∈ rawArc)
    (hz : z ∈ tube) :
    |inc (x,z) (r.discrete p (x,z)) - inc (y,z) (r.discrete p (y,z))| ≤
        r.k*(24/10^6*|x-y|) ∧
    |(r.discrete p (x,z)).2 - (r.discrete p (y,z)).2| ≤ r.k*(3*|x-y|) := by
  by_cases a : x = y
  · simp [a]
  have u : distU x-distU y = -width*(x-y) := by unfold distU; ring
  have h : distU x-distU y ≠ 0 := by
    rw [u]; exact mul_ne_zero (by norm_num [width]) (sub_ne_zero.mpr a)
  let c : RK.Chord r.w r.T r.η r.k :=
    ⟨r.data hp hy hz,r.data hp hx hz,distU x-distU y,h⟩
  have d : c.D = 1 := div_self h
  have z₀ : c.z = 0 := by change (z-z)/_ = _; simp
  have p₀ : c.p = 0 := by change (p-p)/_ = _; simp
  have small : c.Small := by constructor <;> norm_num [d,z₀,p₀,box,IntervalRat.mem_def]
  have g := r.chord_out hp hp hx hy hz hz h
  rw [g.1,g.2,z₀,zero_add]
  change |r.k * (r.η/width*c.Fi)*(distU x-distU y)| ≤ _ ∧ |r.k*c.V*(distU x-distU y)| ≤ _
  rw [u,abs_mul,abs_mul (-width),abs_neg,
    abs_of_pos (show 0 < width by norm_num [width]),abs_mul r.k,abs_of_pos r.kpos]
  have f := small.Fi_bound
  have m := small.V_bound
  norm_num [box,IntervalRat.mem_def] at f m
  constructor
  · rw [abs_mul,abs_div,abs_of_pos (show 0 < width by norm_num [width]),abs_of_pos r.epos]
    have e' := mul_le_mul r.slow.2 (abs_le.mpr f) (abs_nonneg _) (by norm_num)
    have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e' (abs_nonneg (x-y))) r.kpos.le
    unfold width; linarith only [k]
  · rw [abs_mul,abs_mul r.k,abs_of_pos r.kpos,abs_mul,abs_neg,abs_of_pos
      (show 0 < width by norm_num [width])]
    have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (abs_le.mpr m)
      (abs_nonneg (x-y))) r.kpos.le
    unfold width
    linarith only [k,mul_nonneg r.kpos.le (abs_nonneg (x-y))]

theorem discrete_z_diff (hp : p ∈ pBox) (hx : x ∈ window) (hz : z ∈ tube) (hv : v ∈ tube) :
    |inc (x,z) (r.discrete p (x,z)) - inc (x,v) (r.discrete p (x,v))| ≤
        r.k*(42/10^7*|z-v|) ∧
    |(r.discrete p (x,z)).2 - (r.discrete p (x,v)).2| ≤ (1-25/1000*r.k)*|z-v| := by
  by_cases a : z = v
  · simp [a]
  have h := sub_ne_zero.mpr a
  let c : RK.Chord r.w r.T r.η r.k :=
    ⟨r.data hp (window_arc hx) hv,r.data hp (window_arc hx) hz,z-v,h⟩
  have d : c.D = 0 := by change (distU x-distU x)/_ = _; simp
  have z₀ : c.z = 1 := div_self h
  have p₀ : c.p = 0 := by change (p-p)/_ = _; simp
  have small : c.Small := by constructor <;> norm_num [d,z₀,p₀,box,IntervalRat.mem_def]
  have g := r.chord_out hp hp (window_arc hx) (window_arc hx) hz hv h
  rw [g.1,g.2,z₀,abs_mul,abs_mul r.k,abs_of_pos r.kpos,abs_mul (1+_)]
  constructor
  · have e := c.r.η_mem
    have f := small.Fi_vertical d
    have b : r.η/width*c.Fi ∈ box (-42/10^7) (42/10^7) := by unfold width; flow_bound
    norm_num [box,IntervalRat.mem_def] at b
    rw [mul_assoc,show (42:ℝ)/10^7 = 21/5000000 by norm_num]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (abs_le.mpr b) (abs_nonneg _)) r.kpos.le
  · obtain ⟨hl,_,hr⟩ := small.vertical d z₀
    have up := mul_le_mul_of_nonneg_left (hr (speed_D hx)) r.kpos.le
    have lo := mul_le_mul_of_nonneg_left hl r.kpos.le
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith only [up,lo,r.step.2,r.kpos]

theorem discrete_p_diff (hp : p ∈ pBox) (hq : q ∈ pBox) (hx : x ∈ rawArc) (hz : z ∈ tube) :
    |inc (x,z) (r.discrete p (x,z)) - inc (x,z) (r.discrete q (x,z))| ≤
        r.k*(6/10^6*(r.η*|p-q|)) ∧
    |(r.discrete p (x,z)).2 - (r.discrete q (x,z)).2| ≤ r.k*(31/100*(r.η*|p-q|)) := by
  by_cases a : p = q
  · simp [a]
  have h := sub_ne_zero.mpr a
  let c : RK.Chord r.w r.T r.η r.k :=
    ⟨r.data hq hx hz,r.data hp hx hz,p-q,h⟩
  have e : c.Attack := ⟨by change (distU x-distU x)/_ = _; simp,
    by change (z-z)/_ = _; simp,div_self h⟩
  have g := r.chord_out hp hq hx hx hz hz h
  rw [g.1,g.2,e.ver,zero_add,abs_mul,abs_mul r.k,abs_of_pos r.kpos]
  constructor
  · rw [abs_mul,abs_div,abs_of_pos (show 0 < width by norm_num [width]),abs_of_pos r.epos]
    have b := mul_le_mul r.slow.2 e.Fi_mem (abs_nonneg _) (by norm_num)
    have m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b (abs_nonneg (p-q))) r.kpos.le
    unfold width
    linarith only [m,mul_nonneg r.kpos.le (mul_nonneg r.epos.le (abs_nonneg (p-q)))]
  · have b : |c.V| ≤ 31/100*r.η := by
      have j : |r.w.sign| = 1 := by cases r.w <;> norm_num [Wing.sign]
      have u := e.V_mem
      have a := abs_le.mpr (show -(r.η*(31/100)) ≤ r.w.sign*c.V ∧
          r.w.sign*c.V ≤ r.η*(31/100) from ⟨by linarith [u.1,r.epos],u.2⟩)
      rw [abs_mul,j,one_mul,mul_comm r.η] at a
      exact a
    rw [abs_mul,abs_mul r.k,abs_of_pos r.kpos,mul_assoc,← mul_assoc (31/100)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b (abs_nonneg _)) r.kpos.le

end Setup

end Circle

end
end RKPilot.Physical.Finite
