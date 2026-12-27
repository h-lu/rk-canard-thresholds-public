module
public import RKPilot.Finite.BackwardCompact

/-! Uniform phase and height controls under parameter perturbation. The source derivative alone enters the two contraction factors. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Backward
open Recurrence
open scoped ContDiff Matrix.Norms.Elementwise
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable {p : P} {K : Set Plane} {F : P × Plane → Plane}

def StrictAt (r : Scale) (F : P × Plane → Plane) (p : P) (h v : ℝ) :=
  ∃ h' v', 0 ≤ h' ∧ 0 ≤ v' ∧ h' < h ∧ v' < v ∧ r.Control F p h' v'

namespace Scale
variable (r : Scale) (F : P × Plane → Plane)

def phaseD (w : P × Plane) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((fderiv ℝ F w).comp
    ((ContinuousLinearMap.inr ℝ P Plane).comp r.stretch))
def heightD (w : P × Plane) :=
  (r.K⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((fderiv ℝ F w).comp
    ((ContinuousLinearMap.inr ℝ P Plane).comp r.stretch))

theorem partials {X : Plane} (h : ContDiffAt ℝ 2 F (p,r.stretch X)) :
    HasFDerivAt (r.horiz F p) (r.phaseD F (p,r.stretch X)) X ∧
    HasFDerivAt (r.vert F p) (r.heightD F (p,r.stretch X)) X := by
  have ins : HasFDerivAt (fun x => (p,r.stretch x))
      ((ContinuousLinearMap.inr ℝ P Plane).comp r.stretch) X :=
    (hasFDerivAt_const p X).prodMk r.stretch.hasFDerivAt
  have d := (h.differentiableAt (by decide)).hasFDerivAt.comp X ins
  refine ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp X d,?_⟩
  have a : r.vert F p = (r.K⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘
      F ∘ (fun x => (p,r.stretch x)) := by
    funext x; change _ / r.K = r.K⁻¹*_; rw [div_eq_inv_mul]; rfl
  rw [a]
  exact (r.K⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp X d

theorem at_center {h v : ℝ} (m : ∀ X, ContDiffAt ℝ 2 F (p,X))
    (a : StrictAt r F p h v) (X : Plane) :
    ‖r.phaseD F (p,X)‖ < h ∧ ‖r.heightD F (p,X)‖ < v := by
  obtain ⟨x,y,hx,hy,lt,gt,f,g⟩ := a
  have b : LipschitzWith ⟨x,hx⟩ (r.horiz F p) := lipschitzWith_iff_norm_sub_le.mpr f
  have c : LipschitzWith ⟨y,hy⟩ (r.vert F p) := lipschitzWith_iff_norm_sub_le.mpr g
  let Y := (X.1,X.2/r.K)
  have e : r.stretch Y = X := Prod.ext rfl (mul_div_cancel₀ _ r.kp.ne')
  have u := r.partials F (X := Y) (m _)
  have s := norm_fderiv_le_of_lipschitz (x₀ := Y) ℝ b
  have t := norm_fderiv_le_of_lipschitz (x₀ := Y) ℝ c
  rw [u.1.fderiv,e] at s
  rw [u.2.fderiv,e] at t
  exact ⟨lt_of_le_of_lt s lt,lt_of_le_of_lt t gt⟩

theorem persist {h v : ℝ} (m : ∀ X, ContDiffAt ℝ 2 F (p,X))
    (ck : IsCompact K) (d : Reduces K F) (a : StrictAt r F p h v) :
    ∀ᶠ q in 𝓝 p, r.Control F q h v := by
  have u : ∀ᶠ q in 𝓝 p, ∀ X ∈ K, ContDiffAt ℝ 2 F (q,X) ∧
      ‖r.phaseD F (q,X)‖ < h ∧ ‖r.heightD F (q,X)‖ < v := by
    apply near_compact (B := fun z => ContDiffAt ℝ 2 F z ∧
      ‖r.phaseD F z‖ < h ∧ ‖r.heightD F z‖ < v) ck
    intro X _
    have j := (m X).continuousAt_fderiv (by decide)
    have f : ContinuousAt (r.phaseD F) (p,X) :=
      continuousAt_const.clm_comp (j.clm_comp continuousAt_const)
    have g : ContinuousAt (r.heightD F) (p,X) :=
      continuousAt_const.clm_comp (j.clm_comp continuousAt_const)
    have b := r.at_center F m a X
    exact ((m X).eventually (by decide)).and
      ((f.norm.eventually_lt continuousAt_const b.1).and (g.norm.eventually_lt continuousAt_const b.2))
  filter_upwards [u] with q hq
  have e (X : Plane) : ContDiffAt ℝ 2 F (q,X) ∧
      ‖r.phaseD F (q,X)‖ ≤ h ∧ ‖r.heightD F (q,X)‖ ≤ v := by
    obtain ⟨m',Y,t,b,_⟩ := d.represent (p := q) (fun _ ht => (hq _ ht).1) X
    refine ⟨m',?_⟩
    unfold phaseD heightD
    rw [b]
    exact ⟨(hq _ t).2.1.le,(hq _ t).2.2.le⟩
  have c (X : Plane) := r.partials F (X := X) (e _).1
  constructor
  · intro X Y
    exact (convex_univ (𝕜 := ℝ) (E := Plane)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (𝕜 := ℝ) (fun x _ => (c x).1.hasFDerivWithinAt) (fun _ _ => (e _).2.1) (mem_univ Y) (mem_univ X)
  · intro X Y
    exact (convex_univ (𝕜 := ℝ) (E := Plane)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (𝕜 := ℝ) (fun x _ => (c x).2.hasFDerivWithinAt) (fun _ _ => (e _).2.2) (mem_univ Y) (mem_univ X)

end Scale

end Backward

end
end RKPilot.Physical.Finite
