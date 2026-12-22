module
public import RKPilot.GeneralTableau.DotMatchedStripChord
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical AdmissionJets MatchedCollar EnhancedFlow
open scoped ContDiff Topology
noncomputable section

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E × ℝ → Y} {x : E} {t : ℝ} {m k : ℕ} {C : ℝ}

def timeColumn (f : E × ℝ → Y) (p : E × ℝ) :=
  fderiv ℝ f p (0,1)

def stateColumn (f : E × ℝ → Y) (p : E × ℝ) :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)

theorem timeColumn_bound (r : FiniteJetBound (m+1) C f (x,t)) :
    FiniteJetBound m C (timeColumn f) (x,t) := by
  let A := ContinuousLinearMap.apply ℝ Y ((0,1) : E × ℝ)
  have b : ‖A‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa [A,Prod.norm_def] using u.le_opNorm ((0,1) : E × ℝ)
  have h := r.fderiv_jet.clm_comp_left A b zero_le_one
  rw [one_mul] at h
  exact h

theorem timeColumn_deriv (d : DifferentiableAt ℝ f (x,t)) :
    HasDerivAt (fun s => f (x,s)) (timeColumn f (x,t)) t := by
  have h : HasDerivAt (fun s => (x,s)) (0,1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  exact d.hasFDerivAt.comp_hasDerivAt t h

theorem stateColumn_deriv (d : DifferentiableAt ℝ f (x,t)) :
    fderiv ℝ (fun y => f (y,t)) x = stateColumn f (x,t) := by
  have h : HasFDerivAt (fun z => (z,t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x (𝕜:=ℝ))
  exact (d.hasFDerivAt.comp x h).fderiv

theorem stateColumn_commute (p : E × ℝ) (d : ContDiffAt ℝ 2 f p) :
    stateColumn (timeColumn f) p = timeColumn (stateColumn f) p := by
  have df := (d.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  ext v
  unfold stateColumn timeColumn
  rw [fderiv_clm_apply df (differentiableAt_const _),fderiv_clm_comp df (differentiableAt_const _)]
  simpa using d.isSymmSndFDerivAt (by simp) (v,0) (0,1)

theorem stateColumn_smooth {p : E × ℝ} (d : ContDiffAt ℝ (↑(k+1) : ℕ∞ω) f p) :
    ContDiffAt ℝ (k:ℕ∞ω) (stateColumn f) p :=
  (d.fderiv_right (by simp)).clm_comp contDiffAt_const

theorem timeColumn_smooth {p : E × ℝ} (d : ContDiffAt ℝ (↑(k+1) : ℕ∞ω) f p) :
    ContDiffAt ℝ (k:ℕ∞ω) (timeColumn f) p :=
  (d.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem state_jet (r : ContDiffAt ℝ 1 f (x,t)) (k : ℕ) :
    iteratedFDeriv ℝ (k+1) (fun y => f (y,t)) x =
    (continuousMultilinearCurryRightEquiv' ℝ k E Y).symm
      (iteratedFDeriv ℝ k (fun y => stateColumn f (y,t)) x) := by
  have eq : fderiv ℝ (fun y => f (y,t)) =ᶠ[𝓝 x] fun y => stateColumn f (y,t) := by
    have h : ContinuousAt (fun y => (y,t)) x := by fun_prop
    filter_upwards [h.eventually (r.eventually (by simp))] with y hy
    exact stateColumn_deriv (hy.differentiableAt one_ne_zero)
  rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,(eq.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]

/-- A parameter derivative of the state jet, including on closed faces.
Only finite joint smoothness near the evaluation point is used. -/
theorem hasDerivAt_state_jet (k : ℕ)
    (r : ContDiffAt ℝ (↑(k+1) : ℕ∞ω) f (x,t)) :
    HasDerivAt (fun s => iteratedFDeriv ℝ k (fun y => f (y,s)) x)
      (iteratedFDeriv ℝ k (fun y => timeColumn f (y,t)) x) t := by
  induction k generalizing Y with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E Y).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (timeColumn_deriv (r.differentiableAt (by simp)))
  | succ k ih =>
    have reg := r.of_le (show (2:ℕ∞ω) ≤ ↑(k+1+1) by exact_mod_cast (show 2≤k+1+1 by omega))
    have eq : (fun y => timeColumn (stateColumn f) (y,t)) =ᶠ[𝓝 x]
        fun y => stateColumn (timeColumn f) (y,t) := by
      have h : ContinuousAt (fun y => (y,t)) x := by fun_prop
      filter_upwards [h.eventually (reg.eventually (by simp))] with y hy
      exact (stateColumn_commute _ hy).symm
    have ht : ContDiffAt ℝ 1 (timeColumn f) (x,t) := timeColumn_smooth (k:=1) reg
    rw [state_jet ht,← (eq.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
    have step := (continuousMultilinearCurryRightEquiv' ℝ k E Y).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (ih (stateColumn_smooth r))
    apply step.congr_of_eventuallyEq
    have h : ContinuousAt (fun s => (x,s)) t := by fun_prop
    filter_upwards [h.eventually (reg.eventually (by simp))] with s hs
    exact state_jet (hs.of_le (by decide)) k

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
