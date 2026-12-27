module
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FieldSimp

/-! Scalar implicit solutions and one-sided comparisons on closed parameter faces. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

open scoped ContDiff

theorem slope_lower {g : ℝ → ℝ} {x m : ℝ} (h : DifferentiableAt ℝ g x)
    (e : ∀ᶠ y in 𝓝[>] x, m*(y-x) ≤ g y-g x) : m ≤ deriv g x := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h.hasDerivAt).2
  filter_upwards [e,self_mem_nhdsWithin] with y hy ht
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr ht)]; exact hy

theorem slope_upper {g : ℝ → ℝ} {x m : ℝ} (h : DifferentiableAt ℝ g x)
    (e : ∀ᶠ y in 𝓝[>] x, g y-g x ≤ m*(y-x)) : deriv g x ≤ m := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h.hasDerivAt).2
  filter_upwards [e,self_mem_nhdsWithin] with y hy ht
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr ht)]; exact hy

theorem scalar_inv (L : ℝ →L[ℝ] ℝ) (a : L 1 ≠ 0) : L.IsInvertible := by
  have e (x : ℝ) : L x = x*L 1 := by
    simpa only [smul_eq_mul,mul_one] using map_smul L x (1:ℝ)
  have i : Function.Injective L := by
    intro x y h; rw [e x,e y] at h
    exact mul_right_cancel₀ a h
  have s : Function.Surjective L := fun y => ⟨y/L 1,by rw [e,div_mul_cancel₀ _ a]⟩
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr i)
    (LinearMap.range_eq_top.mpr s),rfl⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {p : P} {x : ℝ} {f : P × ℝ → ℝ}

theorem local_root {n : ℕ∞ω} (hn : n ≠ 0) (a : ContDiffAt ℝ n f (p,x))
    (b : f (p,x) = 0) (d : deriv (fun t => f (p,t)) x ≠ 0) :
    ∃ g : P → ℝ, g p = x ∧ ContDiffAt ℝ n g p ∧
      (∀ᶠ q in 𝓝 p, f (q,g q) = 0) ∧
      ∀ᶠ v in 𝓝 (p,x), f v = 0 ↔ g v.1 = v.2 := by
  have ins : HasFDerivAt (fun t : ℝ => (p,t)) (.inr ℝ P ℝ) x :=
    (hasFDerivAt_const p x).prodMk (hasFDerivAt_id x)
  have v := ((a.differentiableAt hn).hasFDerivAt.comp x ins).hasDerivAt
  have e : deriv (fun t => f (p,t)) x = ((fderiv ℝ f (p,x)).comp (.inr ℝ P ℝ)) 1 := v.deriv
  rw [e] at d
  have i := scalar_inv _ d
  refine ⟨a.implicitFunction hn i,a.implicitFunction_apply_self hn i,
    a.contDiffAt_implicitFunction hn i,?_,?_⟩
  · filter_upwards [a.eventually_apply_implicitFunction hn i] with q hq
    exact hq.trans b
  filter_upwards [a.eventually_apply_eq_iff_implicitFunction hn i] with q hq
  rwa [b] at hq

end
end RKPilot.Physical.Finite
