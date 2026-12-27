module
public import RKPilot.Finite.CarryInlet

/-! The actual flow graph on the positive-distance arc, its slopes and its endpoint in the first-section chart. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Carry
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff
variable {w : Wing} {T : Method} {η k D d f p z : ℝ}

open Trace Trace.Higher Circle

def origin (w : Wing) (η p D : ℝ) := joined w η p (angle D)
variable {x y : ℝ} {r : Setup}

theorem arc_angle (h : D ∈ arc) : angle D ∈ actionArc := by
  unfold angle width
  constructor
  · unfold riseStart; linarith only [h.2]
  linarith only [h.1]

theorem origin_zero (w : Wing) (η p : ℝ) : origin w η p 0 = finalExcess w η p := by
  rw [origin,angle,neg_zero,zero_div,joined_zero]

theorem origin_mem (w : Wing) (m : Match η p) (h : D ∈ arc) : origin w η p D ∈ inside := by
  have i := z_bound w m (arc_angle h)
  norm_num [box,IntervalRat.mem_def] at i
  unfold origin
  constructor <;> linarith only [i.1,i.2]

theorem raw_bound (w : Wing) (m : Match η p) (h : x ∈ actionArc) :
    |rawRate w η p x (joined w η p x)| ≤ 1 := by
  have k := sigma_bound w m h
  have j := slow_rat m.slow
  have l := (global_boxes w (action_sub h)).2.1
  have a : radial η p (sourceU w x) (joined w η p x) ∈ box (-21/10) 1 := by
    rw [sigma_eq m.slow]
    flow_bound
  have e : rawRate w η p x (joined w η p x) =
      -w.sign*width*radial η p (sourceU w x) (joined w η p x) := by
    rw [radial,Field.grad_eq w m.slow p x (last_height (join_high w m.slow m.param (action_sub h)))]
    have c := slow_pos m.slow
    unfold width
    cases w <;> simp only [Wing.sign] <;> field_simp <;> ring
  rw [e]
  have q := sign_mem w
  have t : -w.sign*width*radial η p (sourceU w x) (joined w η p x) ∈ box (-1) 1 := by
    unfold width; flow_bound
  norm_num [box,IntervalRat.mem_def] at t
  rw [abs_le]; constructor <;> linarith only [t.1,t.2]

theorem join_lip (w : Wing) (m : Match η p) (a : x ∈ actionArc) (b : y ∈ actionArc) :
    |joined w η p x-joined w η p y| ≤ |x-y| := by
  have e := (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t h => (join_sol w m.slow m.param t (action_sub h)).mono action_sub)
    (fun _ h => raw_bound w m h) b a
  simpa only [Real.norm_eq_abs,one_mul] using e

theorem origin_lip (w : Wing) (m : Match η p) (a : D ∈ arc) (b : d ∈ arc) :
    |origin w η p D-origin w η p d| ≤ 3*|D-d| := by
  refine (join_lip w m (arc_angle a) (arc_angle b)).trans ?_
  rw [angle,angle,← sub_div,← neg_sub',abs_div,abs_neg,abs_of_pos (by norm_num [width] : 0 < width)]
  unfold width
  linarith only [abs_nonneg (D-d)]

theorem inlet_start (t : Two r) (m : Match r.η p) {q : ℝ} (hq : q ∈ pBox)
    (h : |q-p| ≤ r.k^2) (i : D ∈ entranceBand) :
    |r.entry q D - origin r.w r.η p D| ≤ 10^19 * r.k^2 := by
  have v := wide_plateau (entranceBand_sub i)
  have a : origin r.w r.η p D = periodic r.w r.η p (angle D) := by
    rw [origin,join_overlap r.w m.slow m.param v,periodic,repeatTurn,window_phase (overlap_window v)]
  rw [a,Setup.entry]
  refine (abs_sub_le _ (r.inlet p (angle D)) _).trans ?_
  rw [abs_sub_comm (r.inlet p (angle D))]
  have c := mul_le_mul r.slow.2 h (abs_nonneg _) (by norm_num)
  linarith only [r.inlet_lip hq m.param (angle D),c,inlet_bound t m.param (angle D),sq_nonneg r.k]

theorem travel_at (r : Setup) (p D z : ℝ) :
    angle (r.travel p D z) = (r.discrete p (angle D,z)).1 ∧
    r.rise p D z = (r.discrete p (angle D,z)).2 := by
  simp only [Setup.discrete,Setup.motion,dist_angle,Setup.travel,Setup.rise,RK.nextD]
  unfold angle
  exact ⟨by ring,trivial⟩

theorem flow_residual (t : Two r) (m : Match r.η p) (i : D ∈ arc) (b : tip-3/10^6 ≤ D) :
    let g := origin r.w r.η p
    |r.rise p D (g D)-g (r.travel p D (g D))| ≤ 10^15*r.k^3 := by
  have a := arc_angle i
  have y : angle D ∈ Icc (-54/100) (-(1/100)) :=
    ⟨a.1,by unfold angle width; unfold tip at b; linarith only [b]⟩
  obtain ⟨f,e⟩ := raw_ride r m.param y
  have j := local_cubic t m.param a e
  have l := e.travel (right_mem_Icc.mpr r.kpos.le)
  have h := e.z (left_mem_Icc.mpr (by linarith))
  have u := discrete_dist r m.param a h
  have k : driftArc (angle D) ⊆ actionArc := Icc_subset_Icc a.1 (by linarith only [y.2])
  dsimp only [origin]
  rw [(travel_at r p D _).1,(travel_at r p D _).2]
  refine (abs_sub_le _ (joined r.w r.η p (f r.k)) _).trans ?_
  rw [abs_sub_comm (joined r.w r.η p (f r.k))]
  linarith only [j.1,j.2,join_lip r.w m (k u) (k l),pow_pos r.kpos 3]

end Carry

end
end RKPilot.Physical.Finite
