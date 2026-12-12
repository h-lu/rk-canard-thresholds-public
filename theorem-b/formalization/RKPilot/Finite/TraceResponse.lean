module
public import RKPilot.Finite.TraceTail

/-! From corrected trajectories to the scaled true reading, then to the true selected attack. No smooth dependence on a positive lower step bound is needed. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

open Circle

def Response (r : Frame) (p c z w : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ hk : k ∈ stepRange,
    |(r.setup hk).terminal (shiftP p c k) - (z + k^2*w)| ≤ ε*k^2

theorem response_of_trials {r : Frame} {p c : ℝ} {Z W A B : ℝ → ℝ}
    (a : PeriodicTrial r p c A B) (b : RawTrial r p c Z W)
    (same : ∀ d ∈ entranceBand, Z (angle d) = A (angle d) ∧ W (angle d) = B (angle d)) :
    Response r p c (Z 0) (W 0) := by
  obtain ⟨L,hL,h⟩ := b.tracks
  intro ε he
  have f : 0 < factor r.η L 0 := Real.exp_pos _
  have e := div_pos he f
  filter_upwards [a.bound e,h _ e,shift_in (p := p)
    (a.law 0 (by constructor <;> norm_num)).valid.1 c] with k u v d
  intro hk
  have t (x : ℝ) (hx : x ∈ entranceBand) :
      |(r.setup hk).entry (shiftP p c k) x-trial Z W k (angle x)| ≤ ε / factor r.η L 0 * (r.setup hk).k^2 := by
    rw [abs_sub_comm,trial,(same x hx).1,(same x hx).2]
    exact u hk (angle x)
  have q := (v hk).terminal hL e (interior_subset d) t
  change |(r.setup hk).terminal (shiftP p c k) - (Z 0 + k^2*W 0)| ≤
    factor r.η L 0*(ε / factor r.η L 0*k^2) at q
  rw [← mul_assoc,mul_div_cancel₀ _ f.ne'] at q
  exact q

def selected (y : ℝ) := cp*Lf y

theorem selected_valid {y : ℝ} (h : y ∈ yRange) : selected y ∈ interior pBox := by
  rw [pBox,interior_Icc]
  have a := capture_map h (left_mem_Icc.mpr (window_order h))
  have b := capture_map h (right_mem_Icc.mpr (window_order h))
  have i := selected_flow_interior h
  exact ⟨a.1.trans_lt (mul_lt_mul_of_pos_left i.1 scale_pos),
    (mul_lt_mul_of_pos_left i.2 scale_pos).trans_le b.2⟩

theorem selected_eq {y : ℝ} (h : y ∈ yRange) :
    finalExcess .repelling (eta y) (selected y) = finalExcess .attracting (eta y) (selected y) :=
  sub_eq_zero.mp (((flowSection h).match_iff h).mp (selected_flow_match h)).2

theorem selected_estimate {T : Method} {y k p : ℝ} (m : Model T y k) (a : p ∈ pBox) :
    eta y*|cp*Lh T y k-p| ≤ 10*|m.split p| := by
  have b := attack_mem m.arg m.selected.1
  have d := m.selected_zero
  rcases lt_trichotomy (cp*Lh T y k) p with u|u|u
  · rw [abs_of_neg (sub_neg.mpr u)]
    linarith only [m.compare b a u,d,neg_abs_le (m.split p)]
  · rw [u,sub_self,abs_zero,mul_zero]; positivity
  rw [abs_of_pos (sub_pos.mpr u)]
  linarith only [m.compare a b u,d,le_abs_self (m.split p)]

theorem trace_of_response {q d t y c z w : ℝ} (hq : q ∈ qRange) (hd : d ∈ dRange)
    (ht : t ∈ tRange) (hy : y ∈ yRange)
    (a : ∀ i, Response (Frame.lifted i hq hd ht hy) (selected y) c z w) :
    Tendsto (fun k => displacement (lift q d t) y k / k^2) (𝓝[>] 0) (𝓝 (eta y*c)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have u : 0 < ε/40 := by positivity
  filter_upwards [first_step,a .attracting _ u,a .repelling _ u,
    shift_in (selected_valid hy) c] with k hk hA hR hp
  let p := shiftP (selected y) c k
  let m := Model.lifted hq hd ht hy hk
  let J := z+k^2*w
  have r : |(m.setup .repelling).terminal p - J| ≤ ε/40*k^2 := hR hk
  have b : |(m.setup .attracting).terminal p - J| ≤ ε/40*k^2 := hA hk
  have g : |m.split p| ≤ ε/40*k^2 + ε/40*k^2 := by
    rw [abs_sub_comm] at b
    exact (abs_sub_le _ J _).trans (add_le_add r b)
  have j := selected_estimate m (p := p) (interior_subset hp)
  have s : displacement (lift q d t) y k/k^2 - eta y*c =
      eta y*(cp*Lh (lift q d t) y k-p)/k^2 := by
    have d₀ := hk.1
    unfold p shiftP selected displacement
    field_simp
    ring
  have i := sq_pos_of_pos hk.1
  rw [Real.dist_eq,s,abs_div,abs_mul,abs_of_pos (slow_pos (slow_mem hy)),abs_of_pos i,div_lt_iff₀ i]
  linarith only [j,g,mul_pos he i]

end Trace

end
end RKPilot.Physical.Finite
