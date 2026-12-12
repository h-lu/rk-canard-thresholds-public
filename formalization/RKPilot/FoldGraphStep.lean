module
public import RKPilot.FoldCubic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Operator.Asymptotics

/-! The cubic of one signed RK output relative to a vertically translated invariant flow graph. -/
@[expose] public section
namespace RKPilot.SmallStep.Fold
open Cubic Filter Asymptotics
open scoped Topology
noncomputable section

def normal (slope : ℝ) (v : Plane) : ℝ := v.2 - slope*v.1

def graphCoefficient (a b : ℝ) (F : Plane → Plane) (p : Plane) (slope : ℝ) : ℝ :=
  normal slope (defect a b F p + ((a-b)/2) • fderiv ℝ F p (0, 1))

private theorem project_pair {u w : ℝ → Plane} {p d : Plane} {P : Plane → ℝ} {A : Plane →L[ℝ] ℝ}
    (hP : HasStrictFDerivAt P A p) (hu : Tendsto u (𝓝 0) (𝓝 p)) (hw : Tendsto w (𝓝 0) (𝓝 p))
    (h : (fun t => u t - w t - t^3 • d) =o[𝓝 0] (fun t => t^3)) :
    (fun t => P (u t) - P (w t) - t^3 * A d) =o[𝓝 0] (fun t => t^3) := by
  have hd : (fun t : ℝ => t^3 • d) =O[𝓝 0] (fun t => t^3) :=
    IsBigO.of_bound ‖d‖ (Eventually.of_forall fun t => by rw [norm_smul, mul_comm])
  have hdiff : (fun t => u t - w t) =O[𝓝 0] (fun t => t^3) := by
    simpa only [sub_add_cancel] using h.add_isBigO hd
  have strict := (hP.isLittleO.comp_tendsto (hu.prodMk_nhds hw)).trans_isBigO hdiff
  have linear := (A.isBigO_comp _ (𝓝 0)).trans_isLittleO h
  apply (strict.add linear).congr _ (fun _ => rfl)
  intro t
  simp only [Function.comp_apply, map_sub, map_smul, smul_eq_mul]
  abel

/-- The reference orbit lies on `g` and the true stages start at `p + h²(0,q)`.
The graph is evaluated at the *computed* output abscissa. -/
theorem shifted_graph_step {n : ℕ} {T : Table n} (hT : orderTwo T)
    {F : Plane → Plane} {p : Plane} {g : ℝ → ℝ} {S : ℝ → Fin n → Plane} {φ : ℝ → Plane}
    (hF : ContDiffAt ℝ 3 F p) (hg : ContDiffAt ℝ 1 g p.1)
    (hS : ∀ i, ContDiffAt ℝ 3 (fun h => S h i) 0)
    (hstage : ∀ᶠ h in 𝓝 (0 : ℝ),
      Stages T.1 F h (p + h^2 • (0, (alpha T-beta T)/2)) (S h))
    (hφ : ContDiffAt ℝ 3 φ 0) (hφ0 : φ 0 = p) (hode : deriv φ =ᶠ[𝓝 0] F ∘ φ)
    (hon : ∀ᶠ h in 𝓝 (0 : ℝ), (φ h).2 = g (φ h).1) :
    let q := (alpha T - beta T)/2
    let out := fun h => stepOutput T.2.1 F h (p + h^2 • (0, q)) (S h)
    (fun h => (out h).2 - (g (out h).1 + q*h^2) -
      h^3 * graphCoefficient (alpha T) (beta T) F p (deriv g p.1))
      =o[𝓝 (0 : ℝ)] (fun h => h^3) := by
  let q := (alpha T - beta T)/2
  let u := fun h => stepOutput T.2.1 F h p (S h)
  have h0 (i : Fin n) : S 0 i = p := by simpa using hstage.self_of_nhds i
  have hu : ContinuousAt u 0 := by
    apply continuousAt_const.add
    apply continuousAt_id.smul
    exact (ContDiffAt.sum fun i _ =>
      ((h0 i ▸ hF : ContDiffAt ℝ 3 F (S 0 i)).comp 0 (hS i)).const_smul (T.2.1 i)).continuousAt
  have uh : u 0 = p := by simp [u, stepOutput]
  let P := fun z : Plane => z.2 - g z.1
  let A : Plane →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ -
    (fderiv ℝ g p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hn : HasStrictFDerivAt P A p :=
    hasStrictFDerivAt_snd.sub ((hg.hasStrictFDerivAt_fderiv one_ne_zero).comp p hasStrictFDerivAt_fst)
  have ha (z : Plane) : A z = normal (deriv g p.1) z := by
    simp [A, normal, fderiv_eq_smul_deriv, mul_comm]
  have ut : Tendsto u (𝓝 0) (𝓝 p) := by simpa only [← uh] using hu.tendsto
  have ft : Tendsto φ (𝓝 0) (𝓝 p) := by rw [← hφ0]; exact hφ.continuousAt.tendsto
  have hp := project_pair hn ut ft
    (translated_step_expansion (0, q) hT hF hS hstage hφ hφ0 hode)
  apply hp.congr' _ (EventuallyEq.rfl)
  filter_upwards [hon] with h hh
  simp only [P, ha, u, stepOutput, hh, sub_self, sub_zero, graphCoefficient, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
  rw [show ((0, q) : Plane) = q • (0, (1 : ℝ)) by ext <;> simp, map_smul]
  dsimp [q]
  ring

end
end RKPilot.SmallStep.Fold
