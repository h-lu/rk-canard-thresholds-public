module
public import RKPilot.Finite.RKContraction

/-! Smooth dependence of the selected stages on all entries, source data and time. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

def residual (w : Wing) (x : Inp × Rate) :=
  x.2 - iterate w x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 x.2

def stages (w : Wing) (s : Inp) := solved w s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2

variable {η p k D z : ℝ} {w : Wing} {T : Method} {X : Rate}

theorem Domain.stage_positive (h : Domain w T η p k D z) (hx : ‖X‖ ≤ 3) (i : Index) :
    0 < stageU w η k D (product ((orient T w).1 i) X).1 :=
  lt_of_lt_of_le (by norm_num [box]) (h.stage_U (dot_mem (h.row hx i)).1).1

set_option maxHeartbeats 800000 in
theorem Domain.smooth_residual (h : Domain w T η p k D z) (hx : ‖X‖ ≤ 3) :
    ContDiffAt ℝ ∞ (residual w) (input T η p k D z,X) := by
  have den (i : Index) : b+stageU w η k D (product ((orient T w).1 i) X).1 ≠ 0 :=
    (add_pos (by norm_num [b]) (h.stage_positive hx i)).ne'
  unfold residual iterate rate excess response stageU stageY startU chartAttack prey product sumRow
  cases w <;> simp only [orient,SmallStep.inverseTable] <;>
    fun_prop (disch := exact den _)

theorem Domain.lipschitz (h : Domain w T η p k D z) :
    LipschitzOnWith (9/10 : ℝ≥0) (iterate w T η p k D z) {X | ‖X‖ ≤ 3} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro X hx Y hy
  simpa [dist_eq_norm] using h.contract hx hy

theorem Domain.norm_solved (h : Domain w T η p k D z) :
    ‖solved w T η p k D z‖ < 3 := h.solution.1.trans_lt (by norm_num)

theorem Domain.smooth (h : Domain w T η p k D z) :
    ContDiffAt ℝ ∞ (stages w) (input T η p k D z) := by
  let s := input T η p k D z
  let x := solved w T η p k D z
  have hn : {X : Rate | ‖X‖ ≤ 3} ∈ 𝓝 x :=
    (continuous_norm.continuousAt.eventually_lt continuousAt_const h.norm_solved).mono
      (fun _ ha => ha.le)
  let f := residual w
  have hf : ContDiffAt ℝ ∞ f (s,x) := h.smooth_residual h.norm_solved.le
  let L := fderiv ℝ (iterate w T η p k D z) x
  have hL : ‖L‖ < 1 := (norm_fderiv_le_of_lipschitzOn ℝ hn h.lipschitz).trans_lt (by norm_num)
  have ins : HasFDerivAt (fun Y : Rate => (s,Y)) (.inr ℝ Inp Rate) x :=
    (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
  have one : (∞ : ℕ∞ω) ≠ 0 := by decide
  have dr : HasFDerivAt (fun Y : Rate => f (s,Y))
      ((fderiv ℝ f (s,x)).comp (.inr ℝ Inp Rate)) x :=
    (hf.differentiableAt one).hasFDerivAt.comp x ins
  have di : DifferentiableAt ℝ (iterate w T η p k D z) x := by
    have e : iterate w T η p k D z = fun Y => Y - f (s,Y) := by
      funext Y; simp [f,s,residual,input]
    rw [e]
    exact differentiableAt_id.sub dr.differentiableAt
  have lin : (fderiv ℝ f (s,x)).comp (.inr ℝ Inp Rate) = 1-L :=
    dr.unique ((hasFDerivAt_id x).sub di.hasFDerivAt)
  have inv : ((fderiv ℝ f (s,x)).comp (.inr ℝ Inp Rate)).IsInvertible := by
    rw [lin]
    exact ⟨ContinuousLinearEquiv.ofUnit (Units.oneSub L hL),rfl⟩
  let P := hf.implicitFunction one inv
  have at0 : P s = x := hf.implicitFunction_apply_self one inv
  have hs : ContDiffAt ℝ ∞ P s := hf.contDiffAt_implicitFunction one inv
  have stays : ∀ᶠ v in 𝓝 s, ‖P v‖ ≤ 3 :=
    hs.continuousAt.tendsto (at0 ▸ hn)
  have eq : f (s,x) = 0 := sub_eq_zero.mpr h.solution.2.1.symm
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [h.nhds,stays,hf.eventually_apply_implicitFunction one inv] with v hv hv' hg
  exact (Domain.solution hv |>.2.2 _ hv' (sub_eq_zero.mp (hg.trans eq)).symm).symm

theorem Domain.continuous_stages (h : Domain w T η p k D z) :
    ContinuousOn (fun τ => solved w T η p τ D z) (Icc 0 k) := by
  have c : Continuous (fun τ => input T η p τ D z) := by unfold input; fun_prop
  intro τ ht
  change ContinuousWithinAt (stages w ∘ fun τ => input T η p τ D z) (Icc 0 k) τ
  exact ((h.shrink ht).smooth.continuousAt.comp (x := τ) c.continuousAt).continuousWithinAt

end RK
end
end RKPilot.Physical.Finite
