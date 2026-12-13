module
public import RKPilot.Finite.TraceCancel

/-! The normal acceleration is negative on the rise, and the combined source dominates the attack source near the fold. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Higher
open RKPilot.Enclosure LeanCert.Core
variable {U η p z x : ℝ} {w : Wing}

open Trace.Field

theorem accel_range (w : Wing) (m : Match η p) (hx : x ∈ actionArc) :
    let U := sourceU w x
    let z := joined w η p x;
    (-(2*η) ≤ accel η p U z ∧ accel η p U z ≤ -(η/128)) := by
  have a := action_sub hx
  have i := turn_positive w (turn_across a)
  let U := sourceU w x
  let z := joined w η p x
  have hU := U_range w a
  have hz := z_bound w m hx
  have hf := f_range w a
  have d := phi_bound w m hx
  have k := sigma_bound w m hx
  have e := slow_rat m.slow
  have l := (global_boxes w a).2.1
  have o := p_rat m.param
  have v : speed U z ∈ box (85/1000) (19/100) := by
    rw [speed_eq m.slow i]
    unfold z response Physical.b
    flow_bound
  have r : radial η p U z ∈ box (-21/10) 1 := by
    rw [sigma_eq m.slow]
    unfold U z
    flow_bound
  have n : response U ∈ box (4/10) 1 := by
    rw [show response U = 1 - Physical.b/(Physical.b+U) by
      have j : 0 < Physical.b+U := add_pos (by norm_num [Physical.b]) i
      unfold response; field_simp; ring]
    unfold U Physical.b
    flow_bound
  have b : dp U ∈ box 0 2 := by unfold dp U Physical.b; rw [sq]; flow_bound
  have j : bendTerm η p U z ∈ box (-100) 100 := by
    unfold bendTerm tiltTerm logTerm a0 df chartAttack Physical.m u
    unfold U z at *
    flow_bound
  have t : speed U z * bendScale η p U z ∈ box (1/128) 2 := by unfold bendScale; flow_bound
  norm_num [box,IntervalRat.mem_def] at t
  have ep := slow_pos m.slow
  dsimp only
  rw [Higher.accel_eq m.slow i]
  change -(2*η) ≤ -(speed U z*bendScale η p U z)*η ∧ -(speed U z*bendScale η p U z)*η ≤ _
  constructor <;> linarith only [mul_le_mul_of_nonneg_right t.1 ep.le,mul_le_mul_of_nonneg_right t.2 ep.le]

theorem core_pos (h : x ∈ core) : x ∈ actionArc :=
  ⟨le_trans (by norm_num [inner,riseStart]) h.1,h.2⟩

theorem core_U (w : Wing) (h : x ∈ core) : sourceU w x ∈ box (384/1000) (416/1000) := by
  norm_num [box,IntervalRat.mem_def,sourceU,u,width]
  unfold core inner at h
  cases w <;> simp only [Wing.sign] <;> constructor <;> linarith only [h.1,h.2]

theorem core_height (w : Wing) (m : Match η p) (h : x ∈ core) :
    let U := sourceU w x
    let z := joined w η p x
    phi η U z ∈ box (3/10) (5/10) ∧ z ∈ box (18/100) (22/100) := by
  have n := last_pos w (core_sub h)
  have a := core_U w h
  have f := last_prey w (core_sub h)
  have b := slow_rat m.slow
  have k := (divided_bounds w m (core_pos h)).1
  obtain ⟨l,_,v,_⟩ := local_boxes w (core_sub h)
  dsimp only
  have d : phi η (sourceU w x) (joined w η p x) ∈ box (3/10) (5/10) := by
    rw [phi_exact w m.slow,c₁ n]
    flow_bound
  refine ⟨d,?_⟩
  rw [phi_eq m.slow (sourceU w x) (joined w η p x)]
  unfold leading
  flow_bound

theorem core_calc (m : Match η p) (a : U ∈ box (384/1000) (416/1000))
    (f : prey U ∈ box (35/100) (36/100)) (h : z ∈ box (18/100) (22/100))
    (v : phi η U z ∈ box (3/10) (5/10)) (s : sigma η p U z ∈ box (-21) 1) :
    chainScale η p U z ∈ box (8/100) 1 := by
  have hu : 0 < U := lt_of_lt_of_le (by norm_num [box]) a.1
  have hb := add_pos (by norm_num [b] : 0 < b) hu
  have e := slow_rat m.slow
  have p' := p_rat m.param
  have c : chartAttack η p ∈ box (135/100) (1351/1000) := by unfold chartAttack; flow_bound
  have r : response U ∈ box (65/100) (68/100) := by
    rw [show response U = 1 - b/(b+U) by unfold response; field_simp; ring]
    unfold b
    flow_bound
  have d : dp U ∈ box (52/100) (59/100) := by unfold dp b; rw [sq]; flow_bound
  have t : ddp U ∈ box (-201/100) (-17/10) := by
    unfold ddp
    rw [show (b+U)^3 = (b+U)*(b+U)*(b+U) by ring]
    unfold b
    flow_bound
  have df' : df U ∈ box (-32/1000) (32/1000) := by unfold df u; flow_bound
  have g : radial η p U z ∈ box (-54/100) (-48/100) := by
    rw [sigma_eq m.slow]
    unfold leadingD b
    rw [sq]
    flow_bound
  have l : grad η p U z ∈ box (-33/1000) (33/1000) := by rw [radial_eq m.slow]; flow_bound
  have u : speed U z ∈ box (131/1000) (139/1000) := by rw [speed_eq m.slow hu]; flow_bound
  have A : a0 η p U ∈ box (-23/1000) (20/1000) := by unfold a0 Physical.m; flow_bound
  have J : logTerm η p U z ∈ box (-3/10) (-15/100) := by unfold logTerm; flow_bound
  have G : tiltTerm η p U z ∈ box (-15) 2 := by unfold tiltTerm; flow_bound
  have K : bendTerm η p U z ∈ box (-11/10) (6/10) := by unfold bendTerm; flow_bound
  have B : bendScale η p U z ∈ box (26/100) (28/100) := by unfold bendScale; flow_bound
  have C : curveTerm η p U z ∈ box (-2) (-12/10) := by unfold curveTerm; flow_bound
  unfold chainScale
  flow_bound

theorem core_sign (w : Wing) (m : Match η p) (h : x ∈ core) :
    width * η * chainScale η p (sourceU w x) (joined w η p x) -
      η/32 * (w.sign * pathQ w η p control x) ≥ η/200 := by
  have d := core_pos h
  obtain ⟨a,b⟩ := core_height w m h
  have f := last_prey w (core_sub h)
  have s := core_calc m (core_U w h) f b a (sigma_bound w m d)
  have i := slow_rat m.slow
  have q : w.sign * pathQ w η p control x ∈ box 0 (8/10) := by
    simp only [pathQ,control,sourceTerm,zero_mul,add_zero,mul_zero,mul_one,rawB]
    rw [← mul_div_assoc,← mul_assoc,← mul_assoc,sign_sq]
    simp only [one_mul,width]
    flow_bound
  norm_num [box,IntervalRat.mem_def] at q s
  have e := slow_pos m.slow
  unfold width
  linarith only [e,mul_le_mul_of_nonneg_left s.1 e.le,mul_le_mul_of_nonneg_left q.2 e.le]

end Higher

end Trace

end
end RKPilot.Physical.Finite
