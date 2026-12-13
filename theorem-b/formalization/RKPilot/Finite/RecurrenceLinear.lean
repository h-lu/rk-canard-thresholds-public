module
public import RKPilot.Finite.RecurrenceBase
public import Mathlib.Analysis.Calculus.MeanValue

/-! The linear response equation of a contractive recurrence at a given parameter. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Recurrence
open scoped ContDiff BoundedContinuousFunction
variable {P V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Rule (P V : Type) := ℕ → P × Block V → V
def atParam (f : Rule P V) (p : P) (i : ℕ) (v : Block V) := f i (p,v)
def atState (f : Rule P V) (x : ℕ → V) (i : ℕ) (p : P) := f i (p,block x i)
def derivRule (f : Rule P V) (p : P) (u : ℕ → V) (i : ℕ) := fderiv ℝ (f i) (p,block u i)
def together (B : Block (P →L[ℝ] V)) : P →L[ℝ] Block V := B.1.prod (B.2.1.prod B.2.2)
def total (B : Block (P →L[ℝ] V)) : P →L[ℝ] P × Block V :=
  (ContinuousLinearMap.id ℝ P).prod (together B)
def response (f : Rule P V) (u : P → ℕ → V) : Rule P (P →L[ℝ] V) :=
  fun i z => (derivRule f z.1 (u z.1) i).comp (total z.2)

/-- The unknown is already expressed in weighted coordinates. The assumed
parameter bound is only along actual states, with the parameter allowed to vary. -/
structure Regular (s : Set P) (f : Rule P V) (u : P → ℕ → V) (c : ℝ≥0) (M : ℝ) : Prop where
  opened : IsOpen s
  convex : Convex ℝ s
  small : c < 1
  nonneg : 0 ≤ M
  diff : ∀ p ∈ s, ∀ i v, ContDiffAt ℝ 1 (f i) (p,v)
  contraction : ∀ p ∈ s, ∀ i, LipschitzWith c (atParam f p i)
  uniform : ∀ p ∈ s, ∀ q ∈ s, ∀ i, ‖fderiv ℝ (atState f (u p) i) q‖ ≤ M
  bounded : ∀ p ∈ s, Limited (u p)
  equation : ∀ p ∈ s, Fits (atParam f p) (u p)

variable {s : Set P} {f : Rule P V} {u : P → ℕ → V} {c : ℝ≥0} {M : ℝ} {p q : P}

theorem together_bound (A B : Block (P →L[ℝ] V)) (x : P) :
    ‖together A x - together B x‖ ≤ ‖A-B‖*‖x‖ := by
  have t {F G : P →L[ℝ] V} (e : ‖F-G‖ ≤ ‖A-B‖) : ‖F x-G x‖ ≤ ‖A-B‖*‖x‖ :=
    ((F-G).le_opNorm x).trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))
  exact max_le (t (le_max_left ..)) (max_le (t ((le_max_left ..).trans (le_max_right ..)))
    (t ((le_max_right ..).trans (le_max_right ..))))

theorem derivative_contract {i : ℕ} {v : Block V}
    (h : ContDiffAt ℝ 1 (f i) (p,v)) (l : LipschitzWith c (atParam f p i))
    (w : Block V) : ‖fderiv ℝ (f i) (p,v) (0,w)‖ ≤ c*‖w‖ := by
  have ins : HasFDerivAt (fun y => (p,y)) (.inr ℝ P (Block V)) v :=
    (hasFDerivAt_const p v).prodMk (hasFDerivAt_id v)
  have d : HasFDerivAt (atParam f p i) ((fderiv ℝ (f i) (p,v)).comp
      (.inr ℝ P (Block V))) v := (h.differentiableAt one_ne_zero).hasFDerivAt.comp _ ins
  have b := norm_fderiv_le_of_lipschitz (x₀ := v) ℝ l
  rw [d.fderiv] at b
  exact ((fderiv ℝ (f i) (p,v) ∘L .inr ℝ P (Block V)).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right b (norm_nonneg _))

theorem response_lipschitz {i : ℕ} (h : ContDiffAt ℝ 1 (f i) (p,block (u p) i))
    (l : LipschitzWith c (atParam f p i)) :
    LipschitzWith c (atParam (response f u) p i) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro A B
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let L := derivRule f p (u p) i
  change ‖L (x,together A x)-L (x,together B x)‖ ≤ _
  rw [← map_sub,Prod.mk_sub_mk,sub_self,mul_assoc]
  exact (derivative_contract h l _).trans
    (mul_le_mul_of_nonneg_left (together_bound A B x) c.coe_nonneg)

theorem parameter_deriv {i : ℕ} {v : ℕ → V} (h : ContDiffAt ℝ 1 (f i) (p,block v i)) :
    HasFDerivAt (atState f v i) ((derivRule f p v i).comp (.inl ℝ P (Block V))) p := by
  have ins : HasFDerivAt (fun y => (y,block v i)) (.inl ℝ P (Block V)) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const _ p)
  have e := (h.differentiableAt one_ne_zero).hasFDerivAt.comp p ins
  exact e

namespace Regular
variable (h : Regular s f u c M)
include h

theorem param_lip (hp : p ∈ s) (hq : q ∈ s) (i : ℕ) :
    ‖atState f (u p) i q-atState f (u p) i p‖ ≤ M*‖q-p‖ := by
  apply h.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fderiv ℝ (atState f (u p) i)) _ (fun t ht => h.uniform p hp t ht i) hp hq
  exact fun t ht => (parameter_deriv (v := u p) (f := f)
    (h.diff t ht i _)).differentiableAt.hasFDerivAt.hasFDerivWithinAt

theorem bound (hp : p ∈ s) (hq : q ∈ s) (i : ℕ) :
    ‖u q i-u p i‖ ≤ M/(1-c)*‖q-p‖ := by
  have b : 0 ≤ M*‖q-p‖ := mul_nonneg h.nonneg (norm_nonneg _)
  rw [div_mul_eq_mul_div]
  refine compare h.small (h.bounded _ hq) (h.bounded _ hp) b (fun j => ?_) i
  have t := lipschitzWith_iff_norm_sub_le.mp (h.contraction q hq j)
    (block (u q) j) (block (u p) j)
  rw [h.equation q hq j] at t
  have e := h.param_lip hp hq j
  change ‖atParam f q j (block (u p) j)-atParam f p j (block (u p) j)‖ ≤ _ at e
  rw [h.equation p hp j] at e
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add t e)

theorem response_zero (hp : p ∈ s) (i : ℕ) :
    ‖atParam (response f u) p i 0‖ ≤ M := by
  have e : atParam (response f u) p i 0 = fderiv ℝ (atState f (u p) i) p := by
    rw [(parameter_deriv (v := u p) (f := f) (h.diff p hp i _)).fderiv]
    ext; rfl
  rw [e]; exact h.uniform p hp p hp i

theorem linear [CompleteSpace V] (hp : p ∈ s) :
    ∃ J, Limited J ∧ Fits (atParam (response f u) p) J :=
  exists_solution h.small (fun i => response_lipschitz (h.diff p hp i _) (h.contraction p hp i))
    ⟨_,h.response_zero hp⟩

theorem linear_bound (hp : p ∈ s) {J : ℕ → P →L[ℝ] V} (hj : Limited J)
    (eq : Fits (atParam (response f u) p) J) (i : ℕ) : ‖J i‖ ≤ M/(1-c) := by
  have b (j : ℕ) : ‖J j-(0 : P →L[ℝ] V)‖ ≤
      c*‖block J j-block (fun _ => (0 : P →L[ℝ] V)) j‖+M := by
    have v := lipschitzWith_iff_norm_sub_le.mp
      (response_lipschitz (u := u) (h.diff p hp j _) (h.contraction p hp j)) (block J j) 0
    rw [eq j,sub_zero] at v
    change ‖J j-0‖ ≤ c*‖block J j-0‖+M
    rw [sub_zero,sub_zero]
    exact (norm_le_norm_sub_add ..).trans (add_le_add v (h.response_zero hp j))
  have k : Limited (fun _ => (0 : P →L[ℝ] V)) := ⟨0,by simp⟩
  simpa using compare h.small hj k h.nonneg b i
end Regular

end Recurrence

end
end RKPilot.Physical.Finite
