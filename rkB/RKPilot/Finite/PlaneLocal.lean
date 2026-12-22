module
public import RKPilot.Finite.ScalarLocal
public import RKPilot.StatementB
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Two-dimensional implicit equations for a stationary match and its transverse controls. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Planar

def det (a b : Plane) : ℝ := a.1*b.2-b.1*a.2

theorem expand {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Plane →L[ℝ] E) (x : Plane) :
    L x = x.1 • L (1,0) + x.2 • L (0,1) := by
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  ext <;> simp

theorem inj (L : Plane →L[ℝ] Plane) (a : det (L (1,0)) (L (0,1)) ≠ 0) :
    Function.Injective L := by
  suffices ∀ x, L x = 0 → x = 0 by
    intro x y h
    exact sub_eq_zero.mp (this (x-y) (by rw [map_sub,h,sub_self]))
  intro x hx
  rw [expand] at hx
  let u := L (1,0)
  let v := L (0,1)
  have a' : det u v ≠ 0 := a
  have b : x.1*u.1+x.2*v.1 = 0 := congrArg Prod.fst hx
  have c : x.1*u.2+x.2*v.2 = 0 := congrArg Prod.snd hx
  apply Prod.ext
  · apply (mul_eq_zero.mp (show x.1*det u v = 0 by
      unfold det
      linarith only [congrArg (· * v.2) b,congrArg (· * v.1) c])).resolve_right a'
  apply (mul_eq_zero.mp (show x.2*det u v = 0 by
    unfold det
    linarith only [congrArg (· * u.2) b,congrArg (· * u.1) c])).resolve_right a'

theorem invertible (L : Plane →L[ℝ] Plane) (a : det (L (1,0)) (L (0,1)) ≠ 0) :
    L.IsInvertible := by
  have i := inj L a
  have s := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp i
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr i)
    (LinearMap.range_eq_top.mpr s),rfl⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {p : P} {x : Plane} {F : P × Plane → Plane}

theorem local_zero (c : ContDiffAt ℝ 1 F (p,x)) (e : F (p,x) = 0)
    (a : det (fderiv ℝ F (p,x) (0,1,0)) (fderiv ℝ F (p,x) (0,0,1)) ≠ 0) :
    ∃ g : P → Plane, g p = x ∧ ContDiffAt ℝ 1 g p ∧
      (∀ᶠ q in 𝓝 p, F (q,g q) = 0) ∧
      ∀ᶠ v in 𝓝 (p,x), F v = 0 ↔ g v.1 = v.2 := by
  have i := invertible ((fderiv ℝ F (p,x)).comp (.inr ℝ P Plane)) a
  have n : (1 : WithTop ℕ∞) ≠ 0 := by decide
  refine ⟨c.implicitFunction n i,c.implicitFunction_apply_self n i,
    c.contDiffAt_implicitFunction n i,?_,?_⟩
  · filter_upwards [c.eventually_apply_implicitFunction n i] with q h
    exact h.trans e
  filter_upwards [c.eventually_apply_eq_iff_implicitFunction n i] with q h
  rwa [e] at h

end Planar

end
end RKPilot.Physical.Finite
