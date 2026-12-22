module
public import RKPilot.Finite.FocusComparison
public import RKPilot.Finite.TraceLimit

/-! Smoothness of the real approximants and passage to the true flow root by the right trace. -/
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

attribute [local irreducible] Data.trial

theorem real_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Wing) (t : ℝ) {q d y k D : E → ℝ} {x : E}
    (i : ContDiffAt ℝ 2 q x) (j : ContDiffAt ℝ 2 d x) (l : ContDiffAt ℝ 2 y x)
    (h : ContDiffAt ℝ 2 k x) (m : ContDiffAt ℝ 2 D x) (b : 0 < y x) :
    ContDiffAt ℝ 2 (fun z => surface w (q z) (d z) t (y z) (k z) (D z)) x ∧
    ContDiffAt ℝ 2 (fun z => offer (q z) (d z) t (y z) (k z)) x := by
  let a := fun z => realData (q z) (d z) t (u*k z)
  have α (r s : Stage) : (fun z => (a z).A r s) ∈ smooth x := by
    change ContDiffAt ℝ 2 (fun z => tableau (q z) (d z) t r s) x
    simp only [tableau]; fun_prop
  have g : ContDiffAt ℝ 2 (fun z => -(5/3)*w.sign*D z) x := by fun_prop
  have f : ContDiffAt ℝ 2 (fun z => rho*y z) x := by fun_prop
  have c : (fun z => (a z).c) ∈ smooth x :=
    (show ContDiffAt ℝ 2 (fun _ => (1/4:ℝ)) x from contDiffAt_const)
  have v : (fun z => (a z).h) ∈ smooth x := contDiffAt_const.mul h
  have e := Data.values (smooth x) a _ _ c v α g f
  have l' : ContDiffAt ℝ 2 (fun z => (a z).height (-(5/3)*w.sign*D z) (rho*y z)) x := e.1
  have p : ContDiffAt ℝ 2 (fun z => (a z).column (rho*y z)) x := e.2
  exact ⟨contDiffAt_const.mul l',(contDiffAt_const.mul p).div f
    (mul_ne_zero (by norm_num [rho]) b.ne')⟩

variable {q d t y k : ℝ}
theorem offer_cont (q d t : ℝ) (hy : 0 < y) (k : ℝ) :
    ContinuousAt (offer q d t y) k :=
  (real_smooth .repelling t (contDiffAt_const (c := q)) (contDiffAt_const (c := d))
    (contDiffAt_const (c := y)) (contDiffAt_id (x := k))
    (contDiffAt_const (c := 0)) hy).2.continuousAt

theorem steps : ∀ᶠ k in 𝓝[>] (0:ℝ), k ∈ stepRange := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (by norm_num : (0:ℝ) < 5/2))] with k hk hl
  exact ⟨hk,le_of_lt hl⟩

theorem approach (s : Scan.Slice q d t y) :
    Tendsto (fun k => cp*Lh (lift q d t) y k) (𝓝[>] 0) (𝓝 (Trace.selected y)) := by
  have h := Trace.Family.limit s.arg (Trace.solutions y s.arg) s.gain_mem s.chain_mem s.moment_mem
  have a : Tendsto (fun k : ℝ => k^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0:ℝ))).continuousWithinAt (s := Ioi 0)).tendsto.pow 2
  have b := ((h.mul a).div_const (eta y)).add_const (Trace.selected y)
  rw [mul_zero,zero_div,zero_add] at b
  refine b.congr' ?_
  filter_upwards [steps] with k hk
  simp only [div_mul_cancel₀ _ (pow_ne_zero 2 hk.1.ne'),displacement,Trace.selected]
  have e := slow_pos (slow_mem s.arg)
  field_simp
  ring

theorem flow_value (s : Scan.Slice q d t y) :
    |Trace.selected y - offer q d t y 0| ≤ 3/10^189 := by
  have h := ((approach s).sub (offer_cont q d t (argument_pos s.arg) 0).continuousWithinAt).abs
  exact le_of_tendsto h (steps.mono fun _ => step_value s)

end Focus

end Inner

end
end RKPilot.Physical.Finite
