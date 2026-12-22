module
public import RKPilot.Finite.TraceApply
public import RKPilot.Finite.Endpoints
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Quantitative bounds on the response to attack at the fold, in the scaled height and attack coordinates. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

open RKPilot.Enclosure LeanCert.Core
variable {w : Wing} {η p x z : ℝ}

theorem late_path (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hx : x ∈ lastArc) :
    -(20:ℝ) ≤ pathD w η p x ∧ 1/5 < w.sign * pathQ w η p control x ∧
      w.sign * pathQ w η p control x ≤ 3 := by
  have a : x ∈ across := ⟨across_handoff.1.trans hx.1,hx.2⟩
  have i := interior_subset (join_open w he hp a)
  have d := last_height (join_high w he hp a)
  have m := last_prey w hx
  have f := last_pos w hx
  have u : joined w η p x ∈ box (5/100) (545/1000) := by
    norm_num [box,IntervalRat.mem_def,Circle.tube] at i ⊢
    exact i
  have b := p_rat hp
  have e := slow_rat he
  have s := sign_mem w
  have n := slow_pos he
  have q : pathQ w η p control x = rawB w η x (joined w η p x) := by
    simp [pathQ,control,sourceTerm]
  rw [q]
  refine ⟨?_,raw_source_pos w he hx (join_high w he hp a),?_⟩
  ·
    have i₀ : width * w.sign * p * prey (sourceU w x)/(joined w η p x*joined w η p x) ∈
        box (-20) 20 := by unfold width; flow_bound
    norm_num [box,IntervalRat.mem_def] at i₀
    have m' : 0 < prey (sourceU w x) := lt_of_lt_of_le (by norm_num [box]) m.1
    refine i₀.1.trans ?_
    unfold pathD rawA tilt
    have g := mul_nonneg (by norm_num [width] : 0 ≤ width)
      (by unfold distU width; linarith [hx.2] : 0 ≤ distU x)
    field_simp
    linarith only [g]
  have g : w.sign * rawB w η x (joined w η p x) ∈ box (-3) 3 := by
    unfold rawB width
    flow_bound
  norm_num [box,IntervalRat.mem_def] at g
  exact g.2

theorem late_small (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (h : x ∈ Icc (-(1/10^6)) 0) : pathD w η p x ≤ 10^5 := by
  have l : x ∈ lastArc := ⟨le_trans (by norm_num [handoff]) h.1,h.2⟩
  have i := interior_subset (join_open w he hp (show x ∈ across from
    ⟨across_handoff.1.trans l.1,h.2⟩))
  have z : joined w η p x ∈ box (5/100) (545/1000) := by
    norm_num [box,IntervalRat.mem_def,Circle.tube] at i ⊢
    exact i
  have d : distU x ∈ box 0 (4/10^7) := by
    norm_num [box,IntervalRat.mem_def,distU,width]
    constructor <;> linarith [h.1,h.2]
  have n := last_prey w l
  have u := last_source w l
  have b := p_rat hp
  have e := slow_rat he
  have s := sign_mem w
  have t : pathD w η p x ∈ box (-10^5) (10^5) := by
    unfold pathD rawA tilt width
    flow_bound
  norm_num [box,IntervalRat.mem_def] at t ⊢
  exact t.2

namespace Column
variable (C : Column w η p control)

theorem loop_attack (he : η ∈ slowBox) (hp : p ∈ pBox) (C : Column w η p control) (h : x ∈ fullTurn) :
    |C.loop x| ≤ 1/200 := by
  refine periodic_column_bound (by norm_num) C.periodic C.closed ?_ x h
  intro u hu
  have a := (incident_spec w he hp).1.maps hu
  simpa [loopD,loopQ,control,sourceTerm] using turn_margin w he hp u a a

theorem handoff_bound (he : η ∈ slowBox) (hp : p ∈ pBox) (C : Column w η p control) :
    |w.sign*C.path handoff| ≤ 1/200 := by
  rw [abs_mul,show |w.sign| = 1 by cases w <;> norm_num [Wing.sign],one_mul,
    C.coincide he hp (by constructor <;> norm_num [beginRaw,handoff])]
  exact C.loop_attack he hp handoff_turn

theorem control_sol (C : Column w η p control) :
    LinSol handoff 0 (pathD w η p) (fun t => w.sign * pathQ w η p control t)
      (fun t => w.sign*C.path t) := by
  intro t ht
  have d := C.sol.restrict across_handoff.1 le_rfl t ht
  apply (d.const_mul w.sign).congr_deriv
  ring

theorem control_low (he : η ∈ slowBox) (hp : p ∈ pBox) (C : Column w η p control) :
    1/10^7 ≤ w.sign*C.path 0 := by
  let g := fun t : ℝ => (t + 6/100) * (1/12)
  have dg (t : ℝ) : HasDerivAt g (1/12) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).add_const (6/100)).mul_const (1/12)
  have ha : handoff ≤ -6/100 := by norm_num [handoff]
  have hb : (-6:ℝ)/100 < 0 := by norm_num
  have a := C.control_sol
  have r := (abs_le.mp (C.handoff_bound he hp)).1
  have j (t) (ht : t ∈ lastArc) := (late_path w he hp ht).2.1
  have lo := (Solves.restrict a le_rfl hb.le).lower (g:=g) (g':=fun _ => 1/12)
    (fun t _ => (dg t).hasDerivWithinAt) (by convert r using 1; norm_num [g,handoff])
    (fun t ht eq => by
      have ht' : t ∈ lastArc := ⟨ht.1,ht.2.le.trans hb.le⟩
      have n := join_high w he hp (show t ∈ across from ⟨across_handoff.1.trans ht.1,ht'.2⟩)
      have b : 0 < pathD w η p t := raw_normal_pos w he hp ht' ht.2.le n n
      have m : w.sign*C.path t ≤ 0 := by rw [eq]; unfold g; linarith [ht.2]
      have q := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr b.le) m
      linarith only [q,j t ht'])
  have b := a.restrict ha le_rfl
  have go : 0 ≤ w.sign*C.path (-6/100) :=
    le_trans (by norm_num [g]) (lo _ (right_mem_Icc.mpr ha))
  have pos := Solves.lower b (g:=fun _ => 0) (g':=fun _ => 0)
    (fun t _ => (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt) go (fun t ht e => by
      simp only [e,mul_zero,zero_add]
      exact lt_trans (by norm_num) (j t ⟨ha.trans ht.1,ht.2.le⟩))
  let m := fun t : ℝ => (t + 1/10^6)*(1/10)
  have dm (t : ℝ) : HasDerivAt m (1/10) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).add_const (1/10^6)).mul_const (1/10)
  have k : -(6:ℝ)/100 ≤ -(1/10^6) := by norm_num
  have v : -(1/10^6:ℝ) ≤ 0 := by norm_num
  have test := Solves.lower (b.restrict k le_rfl) (g := m) (g' := fun _ => 1/10)
    (fun t _ => (dm t).hasDerivWithinAt)
    (by convert pos _ ⟨k,v⟩ using 1; norm_num [m]) (fun t ht e => by
      have n := mul_le_mul_of_nonneg_right (late_small w he hp (Ico_subset_Icc_self ht))
        (show 0 ≤ m t by unfold m; linarith [ht.1])
      rw [e,neg_mul]
      linarith only [n,j t ⟨ha.trans (k.trans ht.1),ht.2.le⟩,show m t ≤ 1/10^7 by
        unfold m; linarith [ht.2]])
  exact le_trans (by norm_num [m]) (test _ (right_mem_Icc.mpr v))

theorem control_high (he : η ∈ slowBox) (hp : p ∈ pBox) (C : Column w η p control)
    (h : x ∈ lastArc) : w.sign*C.path x ≤ 32 := by
  let g := fun t : ℝ => Real.exp (24*(t-handoff))
  have dg (t : ℝ) : HasDerivAt g (g t*24) t := by
    simpa only [mul_one] using! (((hasDerivAt_id' t).sub_const handoff).const_mul 24).exp
  have k := Solves.upper C.control_sol (g := g) (g' := fun t => g t*24)
    (fun t _ => (dg t).hasDerivWithinAt)
    (by simpa [g] using ((abs_le.mp (C.handoff_bound he hp)).2.trans (by norm_num : (1:ℝ)/200 ≤ 1)))
    (fun t ht e => by
      have v := late_path w he hp (Ico_subset_Icc_self ht)
      have u : 1 ≤ g t := Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.1))
      have q := mul_le_mul_of_nonneg_right v.1 (zero_le_one.trans u)
      rw [e,neg_mul]
      linarith only [q,v.2.2,u])
  refine (k _ h).trans ?_
  have e : 24*(x-handoff) ≤ (5:ℕ)*Real.log 2 := by
    unfold handoff
    norm_num
    linarith only [h.2,Real.log_two_gt_d9]
  have b := Real.exp_le_exp.mpr e
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num)] at b
  exact b.trans_eq (by norm_num)


end Column

end Trace

end
end RKPilot.Physical.Finite
