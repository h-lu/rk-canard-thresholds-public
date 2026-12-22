module
public import RKPilot.Finite.FlightBridge

/-! A uniform local defect in the original scaled height, with arbitrary small perturbations of price and height. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner.Flight
open Series

variable {w : Wing} {q d t y k p D z : ℂ}
attribute [local irreducible] Data.trial

def residual (w : Wing) (q d t y k p D z : ℂ) :=
  let X := run w q d t y k p D z
  X.2 - graph w q d t y k X.1

theorem residual_eq (w : Wing) (q d t y k p D z : ℂ) :
    residual w q d t y k p D z =
      81/200*gap (scheme q d t k) (slow y)
        (step (inward w (scheme q d t k)) (slow y) (price (slow y) p) (chart w D z)) := by
  simp only [residual,run,graph,axis_leave,gap,mul_sub]
  rfl

theorem price_ladder (q d t k : ℂ) (h : y ≠ 0) :
    price (slow y) (ladder q d t y k) = (scheme q d t k).column (slow y) := by
  unfold ladder Focus.candidate Focus.rate Focus.high price scheme Focus.spec slow
  have a : (cp:ℂ) ≠ 0 := by norm_num [cp,u]
  have b : (Focus.rho:ℂ) ≠ 0 := by norm_num [Focus.rho]
  field_simp

theorem price_delta (q d t k p : ℂ) (h : y ≠ 0) (b : ‖slow y‖ ≤ 23/10^7) :
    ‖price (slow y) p-(scheme q d t k).column (slow y)‖ ≤
      1/10^5*‖p-ladder q d t y k‖ := by
  rw [← price_ladder _ _ _ _ h,price,price,← sub_div,← mul_sub,norm_div,norm_mul,
    Complex.norm_real,Real.norm_eq_abs]
  norm_num [cp,u]
  linarith only [mul_le_mul_of_nonneg_right b (norm_nonneg (p-ladder q d t y k)),
    norm_nonneg (p-ladder q d t y k)]

theorem gap_input (w : Wing) (q d t y k D z : ℂ) :
    gap (scheme q d t k) (slow y) (chart w D z) = 200/81*(z-graph w q d t y k D) := by
  simp only [gap,chart,graph]
  ring

theorem step_norm (q d t k : ℂ) : ‖(scheme q d t k).h‖ = 2/5*‖k‖ := by
  change ‖(u:ℂ)*k‖ = _
  rw [norm_mul]
  norm_num [u]

theorem graph_center (w : Wing) (a : Focus.Panel q d t y) (h : ‖k‖ ≤ 5/2)
    (j : ‖D‖ ≤ 3/50) : ‖graph w q d t y k D-81/400‖ ≤ 53/1000 := by
  have x : ‖axis w D‖ ≤ 1/10 := by
    have l : ‖(w.sign:ℂ)‖ = 1 := by cases w <;> norm_num [Wing.sign]
    rw [axis,norm_mul,norm_mul,l,norm_neg,norm_div,Complex.norm_ofNat,Complex.norm_ofNat]
    linarith
  have v : Params (scheme q d t k) :=
    a.params (show ‖(scheme q d t k).h‖ ≤ 1 by rw [step_norm]; linarith)
  let T := sheet (scheme q d t k) (slow y) (axis w D)
  change ‖81/200*T-81/400‖ ≤ _
  rw [show 81/200*T-81/400 = 81/200*(T-1/2) by ring,norm_mul,norm_div,
    Complex.norm_ofNat,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (sheet_center v a.slow x)
    (by norm_num : (0:ℝ) ≤ 81/200)).trans (by norm_num)

theorem graph_cap (w : Wing) (a : Focus.Panel q d t y) (h : ‖k‖ ≤ 5/2)
    (j : ‖D‖ ≤ 3/50) : ‖graph w q d t y k D‖ ≤ 26/100 := by
  have u := norm_sub_norm_le (graph w q d t y k D) (81/400)
  rw [norm_div,Complex.norm_ofNat,Complex.norm_ofNat] at u
  linarith only [u,graph_center w a h j]

theorem data (a : Focus.Panel q d t y) (h : ‖k‖ ≤ 5/2) : Valid (scheme q d t k) :=
  valid a (show ‖(scheme q d t k).h‖ ≤ 1 by rw [step_norm]; linarith)

set_option exponentiation.threshold 300 in
theorem defect (w : Wing) (a : Focus.Panel q d t y) (h : ‖k‖ ≤ 5/2)
    (j : ‖p‖ ≤ 1) (c : ‖D‖ ≤ 3/100) (l : ‖z‖ ≤ 7/10) :
    ‖residual w q d t y k p D z‖ ≤
      2*‖z-graph w q d t y k D‖ + ‖k‖*(‖p-ladder q d t y k‖+1/10^254) := by
  have m := room w a.slow j c l
  have v := local_error w (data a h) m.1 (axis_le w c) m.2
  change ‖gap (scheme q d t k) (slow y) (step _ (slow y) (price (slow y) p) _)‖ ≤
    2*‖gap (scheme q d t k) (slow y) (chart w D z)‖ + ‖(scheme q d t k).h‖*
      (12*‖price (slow y) p-(scheme q d t k).column (slow y)‖+2/10^255) at v
  rw [gap_input,norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_ofNat,step_norm] at v
  rw [residual_eq,norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_ofNat]
  linarith only [v,mul_le_mul_of_nonneg_left (price_delta q d t k p a.nz a.slow) (norm_nonneg k),
    mul_nonneg (norm_nonneg k) (norm_nonneg (p-ladder q d t y k)),norm_nonneg k]
end Inner.Flight


end
end RKPilot.Physical.Finite
