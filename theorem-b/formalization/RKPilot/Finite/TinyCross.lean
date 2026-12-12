module
public import RKPilot.Finite.TinyMove

/-! Continuation through the physical section by matching the opposite wing. The continued graph obeys the same signed distance equation. -/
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

open Circle (angle dist_angle)
open Trace.Higher (at_selected z_bound)
open RKPilot.Enclosure LeanCert.Core

def other : Wing → Wing
  | .attracting => .repelling
  | .repelling => .attracting

theorem opposite (w : Wing) : (other w).sign = -w.sign := by
  cases w <;> norm_num [Wing.sign,other]

def track (w : Wing) (y D : ℝ) :=
  if D ≤ 0 then origin (other w) (eta y) (selected y) (-D)
  else origin w (eta y) (selected y) D

def rate (w : Wing) (y D z : ℝ) :=
  rawRate w (eta y) (selected y) (angle D) z * (-(1/width))

theorem opposite_rate (w : Wing) (y D z : ℝ) :
    -rate (other w) y (-D) z = rate w y D z := by
  simp only [rate,rawRate,rawNumer,tilt,source_eq,dist_angle,opposite,neg_mul_neg]
  ring

theorem same (w : Wing) (hy : y ∈ yRange) :
    origin (other w) (eta y) (selected y) (-0) = origin w (eta y) (selected y) 0 := by
  rw [neg_zero,Carry.origin_zero,Carry.origin_zero]
  cases w
  · exact Trace.selected_eq hy
  exact (Trace.selected_eq hy).symm

theorem track_right (w : Wing) (hy : y ∈ yRange) (a : 0 ≤ D) :
    track w y D = origin w (eta y) (selected y) D := by
  rcases a.eq_or_lt with e|h
  · subst D; rw [track,ite_eq_left le_rfl,same w hy]
  exact ite_eq_right h.not_ge

theorem origin_sol (w : Wing) (hy : y ∈ yRange) :
    Solves 0 (1/20) (rate w y) (origin w (eta y) (selected y)) := by
  have a (x) : HasDerivAt angle (-(1/width)) x := by
    exact ((hasDerivAt_id' x).neg.div_const width).congr_deriv (neg_div ..)
  have i : MapsTo angle Carry.arc Trace.across := fun _ h =>
    Trace.Higher.action_sub (Carry.arc_angle h)
  intro t ht
  apply ((Trace.join_sol w (slow_mem hy) (at_selected hy).param _ (i ht)).scomp t
    (a t).hasDerivWithinAt i).congr_deriv
  exact mul_comm ..

theorem reflected (w : Wing) (hy : y ∈ yRange) :
    Solves (-(1/20)) 0 (rate w y) (fun t => origin (other w) (eta y) (selected y) (-t)) := by
  have i : MapsTo (fun t : ℝ => -t) (Icc (-(1/20)) 0) Carry.arc :=
    fun _ h => ⟨neg_nonneg.mpr h.2,neg_le.mp (by simpa using h.1)⟩
  intro t ht
  have a := (origin_sol (other w) hy _ (i ht)).scomp t
    (hasDerivAt_id' t).neg.hasDerivWithinAt i
  apply a.congr_deriv
  simp only [smul_eq_mul,neg_mul,one_mul,opposite_rate]

theorem track_sol (w : Wing) (hy : y ∈ yRange) :
    Solves (-(1/20)) (1/20) (rate w y) (track w y) :=
  Solves.paste (by norm_num) (by norm_num) (reflected w hy) (origin_sol w hy) (same w hy)

theorem track_deriv (w : Wing) (hy : y ∈ yRange) (h : D ∈ extended) :
    HasDerivAt (track w y) (rate w y D (track w y D)) D := by
  have i : D ∈ Ioo (-(1/20)) (1/20) :=
    ⟨lt_of_lt_of_le (by norm_num) h.1,lt_of_le_of_lt h.2 (by norm_num [tip])⟩
  exact (track_sol w hy D (Ioo_subset_Icc_self i)).hasDerivAt (Icc_mem_nhds i.1 i.2)

theorem track_bounds (w : Wing) (hy : y ∈ yRange) (h : D ∈ extended) :
    track w y D ∈ Icc (109/1000) (46/100) ∧ |rate w y D (track w y D)| ≤ 3 := by
  have g (w : Wing) (x) (hx : x ∈ Carry.arc) :
      let z := origin w (eta y) (selected y) x
      z ∈ Icc (109/1000) (46/100) ∧ |rate w y x z| ≤ 3 := by
    have a := Carry.arc_angle hx
    have i := z_bound w (at_selected hy) a
    norm_num [box,IntervalRat.mem_def] at i
    refine ⟨by norm_num [origin]; exact i,?_⟩
    rw [rate,abs_mul]
    exact (mul_le_mul_of_nonneg_right (Carry.raw_bound w (at_selected hy) a)
      (abs_nonneg _)).trans (by norm_num [width])
  rcases le_total 0 D with e|e
  · rw [track_right w hy e]
    exact g _ _ (Carry.central_sub ⟨e,h.2⟩)
  rw [track,ite_eq_left e,← opposite_rate,abs_neg]
  exact g _ _ ⟨neg_nonneg.mpr e,by linarith only [h.1]⟩

theorem track_lip (w : Wing) (hy : y ∈ yRange) (a : D ∈ extended) (b : E ∈ extended) :
    |track w y D-track w y E| ≤ 3*|D-E| :=
  (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ i => (track_deriv w hy i).hasDerivWithinAt) (fun _ i => (track_bounds w hy i).2) b a

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite
