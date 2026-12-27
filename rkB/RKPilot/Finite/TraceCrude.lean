module
public import RKPilot.Finite.TraceRamp

/-! Uniform source bounds for the columns before the rising switch and on the outer interval. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Transfer
open Higher
variable {w : Wing} {η p x a b : ℝ}

open Trace.Field RKPilot.Enclosure LeanCert.Core
variable {z U : ℝ} {H : Input}

theorem crude (w : Wing) (m : Match η p) (h : x ∈ across) (hz : z ∈ band)
    (hh : H = fitted ∨ H = unitChain) : |sourceTerm w η p H x z| ≤ 10^15 := by
  have e := slow_rat m.slow
  have i := p_rat m.param
  have a := U_range w h
  have n := sign_mem w
  have j := f_range w h
  have k := band_box hz
  let U := sourceU w x
  have r : response U ∈ box 0 2 := by unfold response U Physical.b; flow_bound
  have t : dp U ∈ box 0 2 := by unfold dp U Physical.b; rw [sq]; flow_bound
  have v : ddp U ∈ box (-8) 0 := by
    unfold ddp U
    rw [show (Physical.b+sourceU w x)^3 =
      (Physical.b+sourceU w x)*(Physical.b+sourceU w x)*(Physical.b+sourceU w x) by ring]
    unfold Physical.b
    flow_bound
  have g : grad η p U z ∈ box (-20) 20 := by
    unfold grad theta u U
    flow_bound
  have d : dx (point η U z) ∈ box (-10) 10 := by
    simp only [dx,point,df,u]
    unfold U at *
    flow_bound
  have l : tr η p U z ∈ box (-20) 20 := by
    unfold tr gy chartAttack Physical.m
    flow_bound
  have q : bend η p U z ∈ box (-10000) 10000 := by
    simp only [bend,normal,act,gx,gy,chartAttack,Physical.m,point]
    simp only [point] at d
    unfold U at *
    flow_bound
  have c : curv η p U z ∈ box (-100000) 100000 := by
    simp only [curv,normal,quad,dxx,chartAttack,point,df,u,one_pow]
    unfold U at *
    flow_bound
  have s : sourceTerm w η p H x z ∈ box (-1000000000000000) 1000000000000000 := by
    unfold U at *
    rcases hh with rfl|rfl <;>
      simp only [sourceTerm,fitted,unitChain,fan,stem,width,speed,zero_mul,add_zero,zero_add] <;>
      flow_bound
  norm_num [box,IntervalRat.mem_def] at s
  rw [abs_le]
  norm_num
  exact s

theorem loop_low (w : Wing) (m : Match η p) (h : x ∈ fullTurn) :
    1 ≤ loopD w η p x := by
  have hz := (incident_spec w m.slow m.param).1.maps h
  have b := base_pos w x hz
  have a := (base_mem w x hz).2
  have e := slow_pos m.slow
  unfold loopD turnA
  rw [le_div_iff₀ (by positivity),one_mul]
  refine le_trans ?_ (det_pos w m.slow m.param x)
  exact (mul_le_mul (mul_le_mul m.slow.2 a b.le (by norm_num)) a b.le (by norm_num)).trans
    (by norm_num)

theorem first_bound (m : Match η p) (C : Column w η p H) (hh : H = fitted ∨ H = unitChain) :
    |C.path riseStart| ≤ 10^20 := by
  rw [C.coincide m.slow m.param (by norm_num [riseStart,beginRaw])]
  refine periodic_column_bound (A := loopD w η p) (B := loopQ w η p H) (by norm_num)
    C.periodic C.closed ?_ _ (by norm_num [riseStart])
  intro t ht
  have k : H.control = 0 := by rcases hh with rfl|rfl <;> rfl
  have l := loop_low w m ht
  refine ⟨zero_lt_one.trans_le l,le_trans ?_ (show 10^15 ≤ 10^20*loopD w η p t by linarith only [l])⟩
  rw [loopQ,k,mul_zero,zero_add,abs_mul]
  by_cases j : Circle.gate t = 0
  · rw [j,abs_zero,zero_mul]
    positivity
  have g := Circle.gate_mem t
  have a := Circle.gate_window j
  rw [abs_of_nonneg g.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) g.2).trans (crude w m
    ⟨le_trans (by norm_num [beginRaw]) a.1,a.2.trans (by norm_num)⟩
    ((incident_spec w m.slow m.param).1.maps ht) hh)

theorem source_bound (w : Wing) (m : Match η p) (h : x ∈ across) :
    |pathQ w η p unitChain x| ≤ 10^15 := by
  rw [pathQ,show unitChain.control = 0 by rfl,mul_zero,zero_add,abs_mul,
    abs_of_nonneg (show 0 ≤ rampUp x from Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
    (crude w m h (Circle.tube_band (interior_subset (join_open w m.slow m.param h))) (Or.inr rfl))

theorem outer_bound (m : Match η p) (C : Column w η p unitChain) :
    |C.path Higher.inner| ≤ 10^22 := by
  have u := front.trans middle
  have i : Icc riseStart Higher.inner ⊆ across :=
    Icc_subset_Icc (by norm_num [beginRaw,riseStart]) inner_lt.le
  have q := first_bound m C (Or.inr rfl)
  let L := K w η p Higher.inner
  have pos : 0 < L := K_pos ..
  have e := right_mem_Icc.mpr u
  have j := left_mem_Icc.mpr u
  have rel (x : ℝ) (hx : x ∈ Icc riseStart Higher.inner) : K w η p x ≤ L :=
    K_ordered w m hx e hx.2
  have t : K w η p riseStart*|C.path riseStart| ≤ L*10^20 :=
    mul_le_mul (rel _ j) q (abs_nonneg _) pos.le
  rw [← abs_of_pos (K_pos w η p riseStart),← abs_mul] at t
  have d (x : ℝ) (hx : x ∈ Icc riseStart Higher.inner) :=
    transport w m (i hx) (C.sol x (i hx))
  have b (x : ℝ) (hx : x ∈ Icc riseStart Higher.inner) :
      |K w η p x * pathQ w η p unitChain x| ≤ L*10^15 := by
    rw [abs_mul,abs_of_pos (K_pos ..)]
    exact mul_le_mul (rel _ hx) (source_bound w m (i hx)) (abs_nonneg _) pos.le
  have g (c x : ℝ) (_ : x ∈ Icc riseStart Higher.inner) :
      HasDerivWithinAt (fun t => t*c) c across x :=
    (((hasDerivAt_id' x).mul_const c).congr_deriv (one_mul _)).hasDerivWithinAt
  have a := integrate_bound u i d (g (L*10^15)) (fun x hx => (abs_le.mp (b x hx)).2)
  have f := integrate_bound u i (g (-(L*10^15))) d (fun x hx => (abs_le.mp (b x hx)).1)
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [← abs_of_pos pos,← abs_mul,abs_of_pos pos,abs_le]
  change _ ≤ L*C.path Higher.inner - _ at f
  change L*C.path Higher.inner - _ ≤ _ at a
  unfold Higher.inner riseStart at *
  constructor <;> linarith only [pos,a,f,(abs_le.mp t).1,(abs_le.mp t).2]

end Transfer

end Trace

end
end RKPilot.Physical.Finite
