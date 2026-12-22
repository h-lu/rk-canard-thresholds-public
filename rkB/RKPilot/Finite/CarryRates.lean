module
public import RKPilot.Finite.TraceLaw

/-! Forward speeds and the expense of fixing the target up to two derivatives on the physical steps. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Carry
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff
variable {w : Wing} {T : Method} {η k D d f p z : ℝ}

abbrev arc := Icc (0:ℝ) (1/20)
abbrev tip : ℝ := 24/1000
def roof (D : ℝ) := 70+2000000*D^2
def loss (D : ℝ) := 17 + 76/100 * roof D
def keep (η k D : ℝ) := 1-η*k*loss D
def normal (η k D : ℝ) := 1+k*(4*η-11/10*D+η*(76/100)*roof D)

theorem cap_le (h : 0 ≤ D) : RK.cap D ≤ roof D := by
  have a : 15/(1+8000*D) ≤ 15 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold RK.cap roof
  linarith only [a]

theorem roof_incr (h : 0 ≤ d) (l : d ≤ D) : roof d ≤ roof D := by
  unfold roof
  gcongr

theorem roof_rat (h : D ∈ arc) : roof D ∈ box 70 5070 := by
  have r : D ∈ box 0 (1/20) := by norm_num [box,IntervalRat.mem_def]; exact h
  unfold roof; rw [sq]; flow_bound

theorem roof_pos (D : ℝ) : 0 < roof D := by unfold roof; positivity

theorem tip_speed {s : RK.Zone w T η k} (t : s.Safe) (h : s.D ≤ tip) :
    s.Fi ∈ Icc (1/10) (18/100) := by
  have m := t.gap.trans ((RK.radius_le t.loc.1 h).trans
    (show RK.radiusUpper tip ≤ 23/1000 by norm_num [RK.radiusUpper,RK.pad,tip]))
  have b : s.before ∈ box (-23/1000) (23/1000) := by
    have e := abs_le.mp m
    norm_num [box,IntervalRat.mem_def] at e ⊢; exact e
  have c := t.close.coef_box
  have l := t.close.l_box
  have p := t.close.P_box
  have q := t.close.B_box
  have y := s.η_mem
  have f := s.tab.avg_box s.remF_mem
  have g : s.Fi ∈ box (1/10) (18/100) := by
    have eq : s.P*s.z-s.l = s.P*(s.before+η*RK.coef k s.U) := by
      rw [RK.Zone.before,RK.target,← s.hP,RK.Zone.h]; ring
    rw [s.Fi_eq,eq]; flow_bound
  norm_num [box,IntervalRat.mem_def] at g
  exact ⟨g.1,by linarith only [g.2]⟩

structure Link (η k D d : ℝ) : Prop where
  slow : η ∈ slowBox
  step : k ∈ stepRange
  start : D ∈ arc
  finish : 0 ≤ d
  motion : ∃ f ∈ Icc (2/100:ℝ) (44/100), (D ≤ 1/1000 → 1/10 ≤ f) ∧
      (D ≤ tip → f ∈ Icc (1/10) (18/100)) ∧ d = D-η*k*f

namespace Link
variable (r : Link η k D d)
include r

theorem ep : 0 < η := slow_pos r.slow
theorem kp : 0 < k := r.step.1
theorem fall : d < D := by
  obtain ⟨f,h,_,_,e⟩ := r.motion
  exact e.trans_lt (sub_lt_self D (mul_pos (mul_pos r.ep r.kp) (lt_of_lt_of_le (by norm_num) h.1)))
theorem end_arc : d ∈ arc := ⟨r.finish,r.fall.le.trans r.start.2⟩
theorem travel : D-3/10^6 ≤ d := by
  obtain ⟨f,h,_,_,e⟩ := r.motion
  rw [e]
  exact sub_le_sub_left ((mul_le_mul (mul_le_mul r.slow.2 r.step.2 r.kp.le (by norm_num))
    h.2 (le_trans (by norm_num) h.1) (by norm_num)).trans (by norm_num)) D

theorem kp_box : k ∈ box 0 (5/2) := by
  norm_num [box,IntervalRat.mem_def]; exact ⟨r.kp.le,r.step.2⟩

theorem keep_mem : keep η k D ∈ Icc (98/100) 1 := by
  have a := slow_rat r.slow
  have b := r.kp_box
  have c := roof_rat r.start
  have g : keep η k D ∈ box (98/100) 1 := by unfold keep loss; flow_bound
  norm_num [box,IntervalRat.mem_def] at g
  exact ⟨by linarith only [g.1],g.2⟩

theorem keep_pos : 0 < keep η k D := lt_of_lt_of_le (by norm_num) r.keep_mem.1

theorem normal_pos : 0 < normal η k D := by
  have a := slow_rat r.slow
  have b := r.kp_box
  have c := roof_rat r.start
  have j : D ∈ box 0 (1/20) := by norm_num [box,IntervalRat.mem_def]; exact r.start
  have g : normal η k D ∈ box (8/10) 2 := by unfold normal; flow_bound
  exact lt_of_lt_of_le (by norm_num [box]) g.1

theorem norm_price :
    normal η k D + 40*η*k ≤ (keep η k D)^2*(1+k*(250*η-6/10*D)) ∧
      (D ≤ tip → normal η k D + 40*η*k ≤ (keep η k D)^2*(1+k*(250*η-82/100*D))) := by
  have p : 0 < η*k := mul_pos r.ep r.kp
  have v : 0 ≤ η*k*loss D := mul_nonneg p.le (by unfold loss; have := roof_pos D; positivity)
  have g {c : ℝ} (h : c ∈ box (6/10) (82/100)) :
      0 ≤ 1+k*(250*η-c*D) ∧ 1+k*(250*η-c*D) ≤ 101/100 := by
    have a := slow_rat r.slow
    have b := r.kp_box
    have j : D ∈ box 0 (1/20) := by norm_num [box,IntervalRat.mem_def]; exact r.start
    have t : 1+k*(250*η-c*D) ∈ box 0 (101/100) := by flow_bound
    norm_num [box,IntervalRat.mem_def] at t
    exact t
  have e {c : ℝ} (h : c ∈ box (6/10) (82/100))
      (b : 23/10*(η*2000000*D^2) ≤ (11/10-c)*D) :
      normal η k D + 40*η*k ≤ (keep η k D)^2*(1+k*(250*η-c*D)) := by
    have j := mul_le_mul_of_nonneg_left (g h).2 v
    have n := mul_nonneg (sq_nonneg (η*k*loss D)) (g h).1
    have m : 0 ≤ η*2000000*D^2 := by have := r.ep; positivity
    unfold keep normal loss roof at *
    linarith only [j,n,p,mul_le_mul_of_nonneg_left b r.kp.le,mul_nonneg r.kp.le m]
  have a := r.start.1
  have m := mul_le_mul_of_nonneg_right r.slow.2 (sq_nonneg D)
  constructor
  · apply e (by norm_num [box,IntervalRat.mem_def])
    linarith only [m,a,mul_le_mul_of_nonneg_left r.start.2 a]
  intro h
  apply e (by norm_num [box,IntervalRat.mem_def])
  unfold tip at h
  linarith only [m,a,mul_le_mul_of_nonneg_left h a]

end Link

end Carry

end
end RKPilot.Physical.Finite
