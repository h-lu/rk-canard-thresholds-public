module
public import RKPilot.Finite.RecurrenceBalance

/-! An exact change of coordinates for the differentiated recurrence, including parameter variation at a different base point. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Recurrence
open scoped ContDiff BoundedContinuousFunction
variable {P V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {s : Set P} {f : Rule P V} {u : P → ℕ → V} {c b : ℝ≥0} {M K : ℝ}
  {p q r : P} {S T : Weight V} {g : ℕ → ℝ}

def unpack (T : Weight V) (i : ℕ) : (P × Block V) ≃L[ℝ] (P × Block V) :=
  (ContinuousLinearEquiv.refl ℝ P).prodCongr (triple T i).symm

theorem unpack_eq (T : Weight V) (u : P → ℕ → V) (i : ℕ) :
    unpack T i ∘ bundle (encode T u) i = bundle u i := by
  funext p
  exact Prod.ext rfl (triple_block T u p i)

theorem bundle_deriv_eq (h : ∀ i, DifferentiableAt ℝ (fun q => u q i) p) (i : ℕ) :
    fderiv ℝ (bundle u i) p = total (block (derivative u p) i) := by
  have d := (hasFDerivAt_id (𝕜 := ℝ) p).prodMk ((h (i-1)).hasFDerivAt.prodMk
    ((h i).hasFDerivAt.prodMk (h (i+1)).hasFDerivAt))
  exact d.fderiv

theorem response_eq (T : Weight V) (hp : ∀ i, DifferentiableAt ℝ (fun q => encode T u q i) p)
    (i : ℕ) (hd : DifferentiableAt ℝ (f i) (bundle u i q)) :
    atState (response (rescale T f) (encode T u)) (derivative (encode T u) p) i q =
      (T i).toContinuousLinearMap.comp ((fderiv ℝ (f i) (bundle u i q)).comp
        (fderiv ℝ (bundle u i) p)) := by
  let E : (P × Block V) ≃L[ℝ] (P × Block V) := unpack T i
  let G := bundle (encode T u) i
  have a : E ∘ G = bundle u i := unpack_eq T u i
  have b : DifferentiableAt ℝ (f i) (E (G q)) := by
    change DifferentiableAt ℝ (f i) ((E ∘ G) q)
    rw [a]; exact hd
  have d := (T i).hasFDerivAt.comp (G q) (b.hasFDerivAt.comp (G q) E.hasFDerivAt)
  have m : rescale T f i = (T i) ∘ f i ∘ E := rfl
  have v : DifferentiableAt ℝ G p :=
    differentiableAt_id.prodMk ((hp _).prodMk ((hp _).prodMk (hp _)))
  have k := E.hasFDerivAt.comp p v.hasFDerivAt
  rw [a] at k
  change (fderiv ℝ (rescale T f i) (G q)).comp
    (total (block (derivative (encode T u) p) i)) = _
  rw [m,d.fderiv,← bundle_deriv_eq hp,k.fderiv]
  have e : E (G q) = bundle u i q := congrFun a q
  rw [e]
  rfl

variable [CompleteSpace V]
namespace Balance
variable (h : Balance S T g K) (R : SmoothRule s f M)
  (a : Regular s (rescale S f) (encode S u) c M)
  (d : Regular s (rescale T f) (encode T u) b M)

include R a d h

theorem response_estimate (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s) (i : ℕ) :
    let H := atState (response (rescale T f) (encode T u)) (derivative (encode T u) p) i
    ‖H q-H r‖ ≤ M*(constant M c K)^2*‖q-r‖ := by
  intro H
  have eq (t : P) (ht : t ∈ s) :
      H t = (T i).toContinuousLinearMap.comp ((fderiv ℝ (f i) (bundle u i t)).comp
        (fderiv ℝ (bundle u i) p)) :=
    response_eq T (fun j => (d.has_deriv hp j).differentiableAt) i
      ((R.diff t ht i _).differentiableAt (by decide))
  have v : ‖fderiv ℝ (f i) (bundle u i q)-fderiv ℝ (f i) (bundle u i r)‖ ≤
      M*(constant M c K*g i*‖q-r‖) :=
    (R.grad_lip hq hr i _ _).trans (mul_le_mul_of_nonneg_left (h.bundle_bound a hq hr i)
      R.nonneg)
  have m := h.bundle_deriv a hp i
  have A : 0 ≤ M := R.nonneg
  have B : 0 < g i := zero_lt_one.trans_le (h.one i)
  have D : 0 < constant M c K := zero_lt_one.trans_le (h.cpos a.small R.nonneg)
  rw [eq q hq,eq r hr]
  let L := fderiv ℝ (f i) (bundle u i q)-fderiv ℝ (f i) (bundle u i r)
  let U := fderiv ℝ (bundle u i) p
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  change ‖T i _-T i _‖ ≤ _
  rw [← map_sub]
  change ‖T i (L (U x))‖ ≤ _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos B)
  refine (h.twice i _).trans (((L.le_opNorm (U x)).trans
    (mul_le_mul v ((U.le_opNorm x).trans (mul_le_mul_of_nonneg_right m (norm_nonneg _)))
      (norm_nonneg _) (by positivity))).trans_eq ?_)
  ring

theorem response_uniform (hp : p ∈ s) (hq : q ∈ s) (i : ℕ) :
    ‖fderiv ℝ (atState (response (rescale T f) (encode T u)) (derivative (encode T u) p) i) q‖
      ≤ M*(constant M c K)^2 := by
  have v : 0 ≤ M*(constant M c K)^2 := mul_nonneg R.nonneg (sq_nonneg _)
  have l : LipschitzOnWith ⟨_,v⟩ (atState (response (rescale T f) (encode T u))
      (derivative (encode T u) p) i) s :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm,dist_eq_norm]; exact h.response_estimate R a d hp hx hy i
  exact norm_fderiv_le_of_lipschitzOn ℝ (a.opened.mem_nhds hq) l

end Balance

end Recurrence

end
end RKPilot.Physical.Finite
