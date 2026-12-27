module
public import RKPilot.Finite.TinyShift

/-! Spatial Lipschitz bound for the step correction, including complex landing points. -/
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
open Flight
attribute [local irreducible] Data.trial
variable {q d t y k D X Y : ℂ} {w : Wing}

theorem addZ_slope (w : Wing) (a : Panel q d t y) (h : ‖k‖ ≤ 1) (b : ‖D‖ ≤ 4/100) :
    ‖deriv (addZ w q d t y k) D‖ ≤ 100*‖k‖^2 := by
  let f := addZ w q d t y k
  have j := addZ_move w q d t y k
  have c : Cauchy.Hol (fun x => f (D+x)) (1/100) :=
    (j.comp (differentiable_const D |>.add differentiable_id)).differentiableOn
  have g : HasDerivAt (fun z : ℂ => D+z) 1 0 := (hasDerivAt_id' _).const_add D
  have m : HasDerivAt (fun x => f (D+x)) (deriv f D) 0 := by
    simpa [Function.comp_def] using ((j (D+0)).hasDerivAt.comp 0 g)
  rw [← m.deriv]
  refine (c.first (b := ‖k‖^2) (by norm_num) ?_).trans_eq (by ring)
  exact fun z hz => addZ_le w a h ((norm_add_le ..).trans (by linarith))

theorem addZ_lip (w : Wing) (a : Panel q d t y) (h : ‖k‖ ≤ 1) (b : ‖X‖ ≤ 4/100)
    (c : ‖Y‖ ≤ 4/100) :
    ‖addZ w q d t y k X-addZ w q d t y k Y‖ ≤ 100*‖k‖^2*‖X-Y‖ :=
  (convex_closedBall (0:ℂ) (4/100)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (addZ_move w q d t y k z).hasDerivAt.hasDerivWithinAt)
    (fun _ j => addZ_slope w a h (Cauchy.disk.mp j)) (Cauchy.disk.mpr c) (Cauchy.disk.mpr b)

section Real
variable {q d t y k D E : ℝ}
def shift (q d t y k : ℝ) := offer q d t y k-offer q d t y 0
def move (w : Wing) (q d t y k D : ℝ) := surface w q d t y k D-surface w q d t y 0 D

theorem addP_real (q d t y k : ℝ) : addP q d t y k = (shift q d t y k:ℂ) := by
  rw [addP,← Complex.ofReal_zero,ladder_real,ladder_real,shift,Complex.ofReal_sub]

theorem addZ_real (w : Wing) (q d t y k D : ℝ) :
    addZ w q d t y k D = (move w q d t y k D:ℂ) := by
  rw [addZ,← Complex.ofReal_zero,graph_real,graph_real,move,Complex.ofReal_sub]

theorem shift_le (s : Scan.Slice q d t y) (h : |k| ≤ 1) : |shift q d t y k| ≤ k^2 := by
  have i := addP_le (panel s) (k := (k:ℂ)) (by simpa using h)
  rwa [addP_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs] at i

theorem move_le (w : Wing) (s : Scan.Slice q d t y) (h : |k| ≤ 1) (b : D ∈ extended) :
    |move w q d t y k D| ≤ k^2 := by
  have i := addZ_le w (panel s) (k := (k:ℂ)) (by simpa using h) ((room_D b).trans (by norm_num))
  rwa [addZ_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs] at i

theorem move_lip (w : Wing) (s : Scan.Slice q d t y) (h : |k| ≤ 1) (b : D ∈ extended)
    (c : E ∈ extended) :
    |move w q d t y k D-move w q d t y k E| ≤ 100*k^2*|D-E| := by
  have i := addZ_lip w (panel s) (k := (k:ℂ)) (by simpa using h) ((room_D b).trans (by norm_num)) ((room_D c).trans (by norm_num))
  simp only [addZ_real,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] at i
  exact i

end Real

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite
