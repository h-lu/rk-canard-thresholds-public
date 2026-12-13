module
public import RKPilot.Finite.TinyCross

/-! The corrected trial graph and its endpoint, range and slope tests. Only the cubic step residual remains to be checked. -/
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
variable {q d t y k D E : ℝ} {w : Wing}
attribute [local irreducible] Data.trial

def patched (q d t y k : ℝ) (w : Wing) (D : ℝ) := track w y D + move w q d t y k D

theorem unit (h : k ∈ Ioc 0 splitStep) : |k| ≤ 1 := by
  rw [abs_of_pos h.1]
  exact h.2.trans (by norm_num [splitStep])

theorem small (h : k ∈ Ioc 0 splitStep) : k^2 ≤ 1/1000 :=
  (pow_le_pow_left₀ h.1.le h.2 2).trans (by norm_num [splitStep])

theorem price_cap (s : Scan.Slice q d t y) (h : k ∈ Ioc 0 splitStep) :
    selected y + shift q d t y k ∈ pBox :=
  Carry.selected_shift s.arg ((shift_le s (unit h)).trans (small h))

theorem patched_equal (q d t k : ℝ) (hy : y ∈ yRange) :
    patched q d t y k .repelling 0 = patched q d t y k .attracting 0 := by
  unfold patched move
  rw [track_right _ hy le_rfl,track_right _ hy le_rfl,Carry.origin_zero,Carry.origin_zero,
    Trace.selected_eq hy,contact,contact]

theorem patched_values (w : Wing) (s : Scan.Slice q d t y) (h : k ∈ Ioc 0 splitStep)
    (a : D ∈ extended) : patched q d t y k w D ∈ inside := by
  have j := (track_bounds w s.arg a).1
  have i := abs_le.mp ((move_le w s (unit h) a).trans (small h))
  unfold patched
  constructor <;> linarith only [j.1,j.2,i.1,i.2]

theorem patched_close (w : Wing) (s : Scan.Slice q d t y) (h : k ∈ Ioc 0 splitStep)
    (a : D ∈ central) :
    |patched q d t y k w D-origin w (eta y) (selected y) D| ≤ min (1/25) (k^2) := by
  rw [patched,track_right w s.arg a.1,add_sub_cancel_left]
  have i := move_le w s (unit h) (extended_sub a)
  exact le_min (i.trans ((small h).trans (by norm_num))) i

theorem patched_lip (w : Wing) (s : Scan.Slice q d t y) (h : k ∈ Ioc 0 splitStep)
    (a : D ∈ extended) (b : E ∈ extended) :
    |patched q d t y k w D-patched q d t y k w E| ≤ 5*|D-E| := by
  rw [patched,patched,add_sub_add_comm]
  refine (abs_add_le ..).trans ((add_le_add (track_lip w s.arg a b)
    (move_lip w s (unit h) a b)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (small h) (abs_nonneg (D-E)),abs_nonneg (D-E)]

structure Anchor where
  w : Wing
  q : ℝ
  d : ℝ
  t : ℝ
  y : ℝ
  D : ℝ
  slice : Scan.Slice q d t y
  loc : D ∈ central

namespace Anchor
variable (a : Anchor)
def z := track a.w a.y a.D
def p := selected a.y
def W := sharp (eta a.y) a.D

theorem W_min : 1/32 ≤ a.W := Carry.sharp_min (slow_mem a.slice.arg) _
theorem W_pos : 0 < a.W := lt_of_lt_of_le (by norm_num) a.W_min
theorem z_mem : a.z ∈ Icc (109/1000) (46/100) :=
  (track_bounds a.w a.slice.arg (extended_sub a.loc)).1
theorem p_mem : a.p ∈ pBox := interior_subset (Trace.selected_valid a.slice.arg)
theorem middle : Panel a.q a.d a.t a.y := panel a.slice
theorem zm : |a.z - surface a.w a.q a.d a.t a.y 0 a.D| ≤ a.W*(1/10^179) := by
  rw [z,track_right _ a.slice.arg a.loc.1]
  exact weight a.w a.slice a.loc

end Anchor

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite
