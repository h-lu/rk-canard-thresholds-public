module
public import RKPilot.Finite.FocusPhysical

/-! Uniform comparison to the selected step root before subtracting the flow reading. -/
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

open Carry (central tip)
open Flight (actual)
variable {q d t y k p D z : ℝ} {w : Wing}

def rawGap (w : Wing) (q d t y k p D z : ℝ) :=
  let u := actual w q d t y k p D z
  u.2 - surface w q d t y k u.1

theorem rawGap_real (h : RK.Domain w (lift q d t) (eta y) p k D z) (c : |D| ≤ 3/100)
    (b : Params (Flight.inward w (Flight.scheme q d t k))) :
    Flight.residual w q d t y k p D z = (rawGap w q d t y k p D z:ℂ) := by
  unfold Flight.residual rawGap
  rw [Flight.run_real h c b]
  simp only [Flight.graph_real,Complex.ofReal_sub]

theorem raw_estimate (w : Wing) (s : Scan.Slice q d t y) (h : k ∈ Icc 0 (5/2))
    (i : p ∈ pBox) (a : D ∈ central) (j : z ∈ inside) :
    |rawGap w q d t y k p D z| ≤
      2*|z-surface w q d t y k D| + k*(|p-offer q d t y k|+1/10^254) := by
  have l := Flight.defect w (panel s) (room_k h) (room_p i) (room_D (extended_sub a)) (room_z j)
  rw [rawGap_real (domain w s h i a j) (small_D (extended_sub a))
    ((Flight.data (panel s) (room_k h)).direction w),Flight.graph_real,Flight.ladder_real,
    ← Complex.ofReal_sub,← Complex.ofReal_sub] at l
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1] using l

theorem clean (w : Wing) (s : Scan.Slice q d t y) (h : k ∈ Icc 0 (5/2)) (a : D ∈ central) :
    |rawGap w q d t y k (offer q d t y k) D (surface w q d t y k D)| ≤ k*(1/10^254) := by
  simpa using raw_estimate w s h (price_inside s h) a (surface_inside w s h a)

theorem comparison (w : Wing) (s : Scan.Slice q d t y) (m : Model (lift q d t) y k) :
    Carry.Comparison (m.setup w) (offer q d t y k) (surface w q d t y k) Motion.Lane.narrow := by
  have h := Ioc_subset_Icc_self m.step
  have i := price_inside s h
  refine ⟨i,by norm_num [Motion.Lane.narrow],surface_inside w s h,
    fun _ l _ r => (surface_lip w s h l r).trans (mul_le_mul_of_nonneg_right (by norm_num)
      (abs_nonneg _)),?_,?_⟩
  · intro x hx
    have v := Carry.collar_sub hx
    obtain ⟨_,b⟩ := (m.setup w).covered i
    exact (Motion.Road.inside_diameter (b x (Carry.central_sub v)).high
      (surface_inside w s h v)).trans (by norm_num [Motion.Lane.narrow])
  intro x hx
  refine (clean w s h hx).trans ?_
  change k*(1/10^254) ≤ 40*eta y*k*Carry.sharp (eta y) x*Motion.Lane.narrow
  have g := slow_mem s.arg
  have b := mul_le_mul g.1 (Carry.sharp_min g x) (by norm_num) (slow_pos g).le
  unfold Motion.Lane.narrow
  linarith only [mul_le_mul_of_nonneg_left b m.step.1.le,m.step.1]

theorem step_value (s : Scan.Slice q d t y) (h : k ∈ stepRange) :
    |cp*Lh (lift q d t) y k-offer q d t y k| ≤ 3/10^189 := by
  have m := Model.lifted s.gain_mem s.chain_mem s.moment_mem s.arg h
  exact (Carry.root_bound m (fun w => comparison w s m) (contact ..)).trans
    (by norm_num [Motion.Lane.narrow])

end Focus

end Inner

end
end RKPilot.Physical.Finite
