module
public import RKPilot.Finite.FlightAnalytic
public import RKPilot.Finite.MotionApprox

/-! The finite height and attack curves at every admissible real step, including zero. -/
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

open Carry (central extended tip)
open Flight (actual)
variable {q d t y k p D E z : ℝ} {w : Wing}
attribute [local irreducible] Data.trial

theorem small_D (h : D ∈ extended) : |D| ≤ 3/100 := by
  rw [abs_le]
  constructor <;> unfold extended tip at h <;> linarith only [h.1,h.2]

theorem extended_sub : central ⊆ extended := Icc_subset_Icc_left (by norm_num)

theorem room_p (h : p ∈ pBox) : ‖(p:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]; constructor <;> linarith [h.1,h.2]

theorem room_z (h : z ∈ inside) : ‖(z:ℂ)‖ ≤ 7/10 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]; constructor <;> linarith [h.1,h.2]

theorem room_k (h : k ∈ Icc 0 (5/2)) : ‖(k:ℂ)‖ ≤ 5/2 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2

theorem room_D (h : D ∈ extended) : ‖(D:ℂ)‖ ≤ 3/100 := by
  rw [Complex.norm_real,Real.norm_eq_abs]; exact small_D h

theorem contact (q d t y k : ℝ) :
    surface .repelling q d t y k 0 = surface .attracting q d t y k 0 := by simp [surface]

theorem surface_in (w : Wing) (s : Scan.Slice q d t y) (h : k ∈ Icc 0 (5/2)) (a : D ∈ extended) :
    surface w q d t y k D ∈ Icc (14/100) (26/100) := by
  have u := Flight.graph_center w (panel s) (room_k h) ((room_D a).trans (by norm_num))
  rw [Flight.graph_real,show (81/400:ℂ) = ((81/400:ℝ):ℂ) by push_cast; rfl,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_le] at u
  constructor <;> linarith

theorem surface_inside (w : Wing) (s : Scan.Slice q d t y) (h : k ∈ Icc 0 (5/2)) :
    MapsTo (surface w q d t y k) central inside :=
  fun _ a => Icc_subset_Icc (by norm_num) (by norm_num) (surface_in w s h (extended_sub a))

theorem price_inside (s : Scan.Slice q d t y) (h : k ∈ Icc 0 (5/2)) :
    offer q d t y k ∈ pBox := by
  have b := abs_le.mp (price s h)
  unfold pCenter at b
  constructor <;> linarith

theorem axis_dist (w : Wing) (D E : ℂ) :
    ‖Flight.axis w D-Flight.axis w E‖ = 5/3*‖D-E‖ := by
  have i : ‖(w.sign:ℂ)‖ = 1 := by cases w <;> norm_num [Wing.sign]
  rw [Flight.axis,Flight.axis,← mul_sub,norm_mul,norm_mul,norm_neg,norm_div,
    Complex.norm_ofNat,Complex.norm_ofNat,i,mul_one]

theorem surface_lip (w : Wing) (s : Scan.Slice q d t y) (h : k ∈ Icc 0 (5/2))
    (a : D ∈ extended) (b : E ∈ extended) :
    |surface w q d t y k D-surface w q d t y k E| ≤ 3*|D-E| := by
  have m := Flight.sheet_lip (Flight.data (panel s) (room_k h)).toParams (panel s).slow
    ((Flight.axis_le w (room_D a)).trans (by norm_num)) ((Flight.axis_le w (room_D b)).trans
      (by norm_num))
  rw [axis_dist,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at m
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,← Flight.graph_real,
    ← Flight.graph_real,Flight.graph,Flight.graph,← mul_sub,norm_mul,norm_div,
    Complex.norm_ofNat,Complex.norm_ofNat]
  unfold Flight.slow
  linarith only [m,abs_nonneg (D-E)]

theorem domain (w : Wing) (s : Scan.Slice q d t y) (h : k ∈ Icc 0 (5/2))
    (i : p ∈ pBox) (a : D ∈ central) (j : z ∈ inside) :
    RK.Domain w (lift q d t) (eta y) p k D z :=
  RK.domain_of_box (RK.lift_nearby w s.gain_mem s.chain_mem s.moment_mem) (RK.slow_strict s.arg)
    i h (Icc_subset_Icc_right (by norm_num [tip]) a) (Icc_subset_Icc (by norm_num) (by norm_num) j)

end Focus

end Inner

end
end RKPilot.Physical.Finite
