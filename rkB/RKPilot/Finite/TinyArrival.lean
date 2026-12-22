module
public import RKPilot.Finite.FocusPositive

/-! Right-hand convergence of the terminal sheet at every point of the central arc. The limiting attack is held fixed. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

namespace Focus
open Pack (Book Key)
open Pack.Certificate

namespace Tiny
open Carry (central extended tip sharp origin)
open Trace (selected)
variable {q d t y k p D E z : ℝ} {w : Wing}
attribute [local irreducible] Data.trial

open Circle
open Trace (Column Frame across repeatTurn)
open scoped Matrix.Norms.Elementwise

theorem sheet_limit (r : Frame) (hp : p ∈ interior pBox) (a : D ∈ central) :
    ∃ L ≥ 0, ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ hk : k ∈ stepRange,
      |(r.setup hk).sheet p D-origin r.w r.η p D| ≤ L*k^2 := by
  let F := Trace.Family.choose r.slow (interior_subset hp)
  let C := (F.attack r.w).combine (F.bush r.w) (F.tree r.w) 0 r.δ
  obtain ⟨Z,W,f,g,h⟩ := Column.trial_exists r hp C
  have inlet := Column.periodic_trial r hp C
  obtain ⟨L,hL,tracks⟩ := h.tracks
  refine ⟨Trace.factor r.η L D+|W (angle D)|,add_nonneg (Real.exp_pos _).le (abs_nonneg _),?_⟩
  have v := interior_subset hp
  have u : angle D ∈ across := Trace.Higher.action_sub (Carry.arc_angle (Carry.central_sub a))
  have same (x : ℝ) (b : x ∈ entranceBand) :
      Z (angle x) = repeatTurn (incident r.w r.η p) (angle x) ∧
      W (angle x) = repeatTurn C.loop (angle x) := by
    have i := wide_plateau (entranceBand_sub b)
    have j : angle x ∈ Ico Trace.beginRaw (-11/100) :=
      ⟨le_trans (by norm_num [Trace.beginRaw]) i.1.le,i.2⟩
    have l : angle x ∈ across := ⟨j.1,j.2.le.trans (by norm_num)⟩
    rw [f l,g l,Trace.join_overlap r.w r.slow v i,C.coincide r.slow v j,
      Trace.repeat_value C.closed (Trace.turn_across l),
      Trace.repeat_value (incident_spec r.w r.slow v).1.periodic (Trace.turn_across l)]
    exact ⟨rfl,rfl⟩
  filter_upwards [inlet.bound (show (0:ℝ) < 1 by norm_num),tracks 1 (by norm_num)] with k i j
  intro hk
  let P := Trace.shiftP p 0 k
  have e : P = p := by simp [P,Trace.shiftP]
  have hp' : P ∈ pBox := e.symm ▸ v
  have start (x : ℝ) (hx : x ∈ entranceBand) :
      |(r.setup hk).entry P x-Trace.trial Z W k (angle x)| ≤ 1*(r.setup hk).k^2 := by
    rw [abs_sub_comm,Trace.trial,(same x hx).1,(same x hx).2]
    exact i hk (angle x)
  obtain ⟨_,b⟩ := (r.setup hk).covered hp'
  have m := (j hk).late hL (by norm_num) start (b D (Carry.central_sub a))
  change |(r.setup hk).sheet P D-Trace.trial Z W k (angle D)| ≤ Trace.factor r.η L D*(1*k^2) at m
  rw [e,one_mul,Trace.trial,f u] at m
  rw [Carry.origin,add_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add m ?_)
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite
