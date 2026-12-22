module
public import RKPilot.GeneralTableau.DotMatchedTrialMotion
import all RKPilot.GeneralTableau.BaseStage
import all RKPilot.GeneralTableau.BaseField
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.AdmissionStageJets
import all RKPilot.GeneralTableau.NormalConsistency
import all RKPilot.GeneralTableau.MatchedCollarCoefficient
import all RKPilot.GeneralTableau.AdmissionDividedJets
import all RKPilot.FoldCubic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical AdmissionJets MatchedCollar EnhancedFlow
open ReferenceJets FlowLimit ActualDetuningReadback
open scoped ContDiff Topology
noncomputable section

theorem graph_orbit {g : ℝ → ℝ} {v : Plane → Plane} {x : ℝ}
    (reg : ContDiffAt ℝ 3 g x) (field : ContDiffAt ℝ 3 v (x,g x))
    (tan : ∀ᶠ y in 𝓝 x, (v (y,g y)).2=(v (y,g y)).1*deriv g y) :
    ∃ u : ℝ → ℝ, u 0=x ∧ ContDiffAt ℝ 3 u 0 ∧
      deriv (fun t => (u t,g (u t))) =ᶠ[𝓝 0] v ∘ (fun t => (u t,g (u t))) := by
  let a := fun y => (v (y,g y)).1
  have ar : ContDiffAt ℝ 3 a x :=
    (field.comp (f:=fun y => (y,g y)) x (contDiffAt_id.prodMk reg)).fst
  obtain ⟨u,ux,ε,ep,du⟩ := (ar.of_le (by decide : 1≤(3:ℕ∞ω))).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have z : (0:ℝ) ∈ Ioo (0-ε) (0+ε) := ⟨by linarith,by linarith⟩
  have smooth (k : ℕ) (hk : k≤3) : ContDiffAt ℝ k u 0 := by
    induction k with
    | zero =>
      exact contDiffAt_zero.mpr ⟨_,isOpen_Ioo.mem_nhds z,
        fun t ht => (du t ht).continuousAt.continuousWithinAt⟩
    | succ k ih =>
      have r : ContDiffAt ℝ k (a ∘ u) 0 :=
        ((ux.symm ▸ ar : ContDiffAt ℝ 3 a (u 0)).of_le
          (by exact_mod_cast (show k≤3 by omega))).comp _ (ih (by omega))
      let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
      have c : ContDiffAt ℝ k (fun t => L (a (u t))) 0 := L.contDiff.contDiffAt.comp _ r
      rw [Nat.cast_add,Nat.cast_one]
      refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_,⟨_,isOpen_Ioo.mem_nhds z,?_⟩,c⟩
      intro t ht
      have e : ContinuousLinearMap.toSpanSingleton ℝ (a (u t))=L (a (u t)) := by
        apply ContinuousLinearMap.ext
        intro b
        simp [L]
      exact e ▸ (du t ht).hasFDerivAt
  refine ⟨u,ux,smooth 3 le_rfl,?_⟩
  have cu : Tendsto u (𝓝 0) (𝓝 x) := ux ▸ (du 0 z).continuousAt.tendsto
  have diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (reg.eventually (by decide)).mono fun _ hy => hy.differentiableAt (by decide)
  filter_upwards [isOpen_Ioo.mem_nhds z,cu.eventually tan,cu.eventually diff] with t ht he hd
  have b := hd.hasDerivAt.comp t (du t ht)
  rw [mul_comm,show a (u t)*deriv g (u t) = _ from he.symm] at b
  exact ((du t ht).prodMk b).deriv

theorem translated_box_germ {n : ℕ} {T : Table n} {v : Plane → Plane}
    {q : Plane} {d B K : ℝ} (hq : ‖q‖ < d) (_kp : 0≤K) (bp : 1≤B)
    (row : A06.RowBound T.1 B)
    (lip : ∀ p u, ‖p‖≤d → ‖u‖≤d → ‖v p-v u‖≤K*‖p-u‖)
    (reg : ContDiffAt ℝ ω v q) (b : Plane) :
    let S := fun t : ℝ => boxStages T v d t (q+t^2 • b)
    ContDiffAt ℝ ω S 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), Stages T.1 v t (q+t^2 • b) (S t) := by
  let s := fun _ : Fin n => q
  have bd : ‖s‖<d := ((pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr (fun _ => le_rfl)).trans_lt hq
  have small : ∀ᶠ t in 𝓝 (0:ℝ), |t| * K<1/(2*B) := by
    have ht : Continuous (fun t : ℝ => |t| * K) := by fun_prop
    exact ht.continuousAt.eventually_lt continuousAt_const (by simp; positivity)
  refine variable_step_germ (T:=T) (V:=fun p : ℝ × Plane => v p.2)
    (τ:=id) (q:=fun t : ℝ => q+t^2 • b) (K:=1/(2*B)) (z:=0)
    bd (by intro i; simp [s]) (by fun_prop) contDiffAt_id
    (fun _ => reg.comp _ contDiffAt_snd) (by positivity) row
    (by have : 0<B := by positivity
        exact le_of_eq (by field_simp)) ?_
  filter_upwards [small] with t ht
  intro p u hp hu
  rw [← smul_sub,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (lip p u hp hu) (abs_nonneg _)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg _))

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
