module
public import RKPilot.Finite.RecurrenceDiff

/-! Weighted coordinates for infinite recurrences and recovery of their unscaled derivatives. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Recurrence
open scoped ContDiff BoundedContinuousFunction
variable {P V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Weight (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := ℕ → V ≃L[ℝ] V
def triple (S : Weight V) (i : ℕ) : Block V ≃L[ℝ] Block V :=
  (S (i-1)).prodCongr ((S i).prodCongr (S (i+1)))
def encode (S : Weight V) (u : P → ℕ → V) (p : P) (i : ℕ) := S i (u p i)
def rescale (S : Weight V) (f : Rule P V) : Rule P V :=
  fun i x => S i (f i (x.1,(triple S i).symm x.2))

variable {s : Set P} {f : Rule P V} {u : P → ℕ → V} {c : ℝ≥0} {M : ℝ}
  {p q : P} {S T : Weight V}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem triple_block (S : Weight V) (u : P → ℕ → V) (p : P) (i : ℕ) :
    (triple S i).symm (block (encode S u p) i) = block (u p) i := by
  change ((S (i-1)).symm (S (i-1) _),(S i).symm (S i _),
    (S (i+1)).symm (S (i+1) _)) = _
  simp only [ContinuousLinearEquiv.symm_apply_apply]; rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem rescale_eq (S : Weight V) (u : P → ℕ → V) (p q : P) (i : ℕ) :
    atState (rescale S f) (encode S u p) i q = S i (atState f (u p) i q) := by
  rw [atState,rescale,triple_block]; rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem fits_iff :
    Fits (atParam (rescale S f) p) (encode S u p) ↔ Fits (atParam f p) (u p) := by
  simp only [Fits,atParam,rescale,triple_block,encode]
  exact forall_congr' fun i => (S i).injective.eq_iff

/-- Uniform bounds on an unscaled rule over an open parameter set. -/
structure SmoothRule (s : Set P) (f : Rule P V) (M : ℝ) : Prop where
  opened : IsOpen s
  convex : Convex ℝ s
  nonneg : 0 ≤ M
  diff : ∀ p ∈ s, ∀ i v, ContDiffAt ℝ 2 (f i) (p,v)
  zero : ∀ p ∈ s, ∀ i, ‖f i (p,0)‖ ≤ M
  first : ∀ p ∈ s, ∀ i v, ‖fderiv ℝ (f i) (p,v)‖ ≤ M
  second : ∀ p ∈ s, ∀ i v, ‖fderiv ℝ (fderiv ℝ (f i)) (p,v)‖ ≤ M

structure Stable (s : Set P) (f : Rule P V) (S : Weight V) (c : ℝ≥0) : Prop where
  small : c < 1
  norm : ∀ i x, ‖S i x‖ ≤ ‖x‖
  lip : ∀ p ∈ s, ∀ i, LipschitzWith c (atParam (rescale S f) p i)

namespace SmoothRule
variable (h : SmoothRule s f M)
include h

theorem grad_lip (hp : p ∈ s) (hq : q ∈ s) (i : ℕ) (x y : Block V) :
    ‖fderiv ℝ (f i) (p,x)-fderiv ℝ (f i) (q,y)‖ ≤ M*‖(p,x)-(q,y)‖ := by
  apply (h.convex.prod (convex_univ (𝕜 := ℝ) (E := Block V))).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) _ _ (show (q,y) ∈ _ from ⟨hq,mem_univ _⟩) (show (p,x) ∈ _ from ⟨hp,mem_univ _⟩)
  · exact fun z hz => ((h.diff z.1 hz.1 i z.2).fderiv_right (m := 1) (by decide)).differentiableAt
      one_ne_zero
  exact fun z hz => h.second z.1 hz.1 i z.2

theorem scaled_diff (S : Weight V) (hp : p ∈ s) (i : ℕ) (v : Block V) :
    ContDiffAt ℝ 2 (rescale S f i) (p,v) := by
  have t : ContDiff ℝ 2 (fun x : P × Block V => (x.1,(triple S i).symm x.2)) :=
    contDiff_fst.prodMk ((triple S i).symm.contDiff.comp contDiff_snd)
  exact (S i).contDiff.contDiffAt.comp (p,v)
    ((h.diff p hp i _).comp (p,v) t.contDiffAt)

theorem unscaled_first (i : ℕ) (hq : q ∈ s) (x : ℕ → V) :
    ‖fderiv ℝ (atState f x i) q‖ ≤ M := by
  rw [(parameter_deriv (f := f) (v := x) (h.diff q hq i _ |>.of_le (by decide))).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ h.nonneg fun v => ?_
  have b := (fderiv ℝ (f i) (q,block x i)).le_opNorm (v,0)
  exact b.trans ((mul_le_mul_of_nonneg_right (h.first q hq i _) (norm_nonneg _)).trans_eq
    (by simp [Prod.norm_def]))

theorem regular (a : Stable s f S c) (b : ∀ p ∈ s, Limited (encode S u p))
    (e : ∀ p ∈ s, Fits (atParam f p) (u p)) :
    Regular s (rescale S f) (encode S u) c M := by
  refine ⟨h.opened,h.convex,a.small,h.nonneg,
    fun _ hp i v => (h.scaled_diff S hp i v).of_le (by decide),a.lip,?_,b,
    fun _ hp => fits_iff.mpr (e _ hp)⟩
  intro p _ q hq i
  have eq : atState (rescale S f) (encode S u p) i = (S i) ∘ atState f (u p) i :=
    funext fun t => rescale_eq S u p t i
  have g := parameter_deriv (f := f) (v := u p) (h.diff q hq i _ |>.of_le (by decide))
  rw [eq,((S i).hasFDerivAt.comp q g.differentiableAt.hasFDerivAt).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ h.nonneg
  intro v
  exact (a.norm i _).trans (((fderiv ℝ (atState f (u p) i) q).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h.unscaled_first i hq _) (norm_nonneg v)))

theorem exists_family [CompleteSpace V] (a : Stable s f S c) :
    ∃ u, (∀ p ∈ s, Limited (encode S u p)) ∧ ∀ p ∈ s, Fits (atParam f p) (u p) := by
  let r p := Classical.epsilon (fun x => Limited x ∧ Fits (atParam (rescale S f) p) x)
  have e (p) (hp : p ∈ s) : Limited (r p) ∧ Fits (atParam (rescale S f) p) (r p) := by
    apply Classical.epsilon_spec (p := fun x => Limited x ∧ Fits (atParam (rescale S f) p) x)
    apply exists_solution a.small (a.lip p hp)
    refine ⟨M,fun i => ?_⟩
    change ‖S i (f i (p,(triple S i).symm 0))‖ ≤ M
    rw [map_zero]
    exact (a.norm i _).trans (h.zero p hp i)
  let u := fun p i => (S i).symm (r p i)
  have eq : encode S u = r := by funext p i; simp [encode,u]
  exact ⟨u,fun p hp => by rw [eq]; exact (e p hp).1,
    fun p hp => (fits_iff (S := S)).mp (by rw [eq]; exact (e p hp).2)⟩

end SmoothRule

end Recurrence

end
end RKPilot.Physical.Finite
