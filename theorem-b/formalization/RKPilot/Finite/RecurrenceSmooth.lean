module
public import RKPilot.Finite.RecurrenceTransport

/-! Second differentiability of each term of a backward orbit via a second application of the first variation theorem. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Recurrence
open scoped ContDiff BoundedContinuousFunction
variable {P V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]

def collect : Block (P →L[ℝ] V) →L[ℝ] (P →L[ℝ] Block V) :=
  LinearMap.mkContinuous
    { toFun := together
      map_add' := fun _ _ => by ext <;> rfl
      map_smul' := fun _ _ => by ext <;> rfl }
    1 (fun A => by
      rw [one_mul]
      exact (together A).opNorm_le_bound (norm_nonneg _) fun x => by
        have e := together_bound A 0 x
        have a : together (0 : Block (P →L[ℝ] V)) x = 0 := rfl
        rwa [a,sub_zero,sub_zero] at e)

theorem total_smooth : ContDiff ℝ 1 (total (P := P) (V := V)) := by
  have e : (total (P := P) (V := V)) = fun B => ContinuousLinearMap.inl ℝ P (Block V) +
      (ContinuousLinearMap.inr ℝ P (Block V)).comp (collect B) := by
    funext B; ext x
    · change x = x+0; rw [add_zero]
    · change B.1 x = 0+B.1 x; rw [zero_add]
    · change B.2.1 x = 0+B.2.1 x; rw [zero_add]
    · change B.2.2 x = 0+B.2.2 x; rw [zero_add]
  rw [e]
  exact contDiff_const.add (contDiff_const.clm_comp (collect (P := P) (V := V)).contDiff)

variable {s : Set P} {f : Rule P V} {u : P → ℕ → V} {c d : ℝ≥0} {M K : ℝ}
  {p q : P} {S T : Weight V} {g : ℕ → ℝ}

theorem response_diff (i : ℕ) (hf : ContDiffAt ℝ 2 (f i) (p,block (u p) i))
    (h : ∀ i, ContDiffAt ℝ 1 (fun q => u q i) p) (v : Block (P →L[ℝ] V)) :
    ContDiffAt ℝ 1 (response f u i) (p,v) := by
  have b : ContDiffAt ℝ 1 (bundle u i) p :=
    contDiffAt_id.prodMk ((h _).prodMk ((h _).prodMk (h _)))
  have k : ContDiffAt ℝ 1 (fun z : P × Block (P →L[ℝ] V) =>
      fderiv ℝ (f i) (bundle u i z.1)) (p,v) :=
    (hf.fderiv_right (m := 1) (by decide)).comp (p,v) (b.comp (p,v) contDiffAt_fst)
  exact k.clm_comp ((total_smooth (P := P) (V := V)).contDiffAt.comp _ contDiffAt_snd)

variable [CompleteSpace V]

theorem response_regular (a : Regular s (rescale S f) (encode S u) c M)
    (b : Regular s (rescale T f) (encode T u) d M)
    (r : SmoothRule s f M) (w : Balance S T g K) :
    Regular s (response (rescale T f) (encode T u)) (derivative (encode T u)) d
      (M*(constant M c K)^2) where
  opened := a.opened
  convex := a.convex
  small := b.small
  nonneg := mul_nonneg a.nonneg (sq_nonneg _)
  diff _ hp i v := response_diff i (r.scaled_diff T hp i _) (b.smooth hp) v
  contraction p hp i := response_lipschitz (b.diff p hp i _) (b.contraction p hp i)
  uniform _ hp _ hq i := w.response_uniform r a b hp hq i
  bounded _ hp := (b.derivative_spec hp).1
  equation _ hp := (b.derivative_spec hp).2

theorem smooth_two (r : SmoothRule s f M) (a : Stable s f S c) (b : Stable s f T d)
    (w : Balance S T g K) (l : ∀ p ∈ s, Limited (encode S u p))
    (e : ∀ p ∈ s, Fits (atParam f p) (u p)) (hp : p ∈ s) (i : ℕ) :
    ContDiffAt ℝ 2 (fun q => u q i) p := by
  have h := r.regular b (fun p hp => w.limited (l p hp)) e
  have k := response_regular (r.regular a l e) h r w
  have v : ContDiffAt ℝ 2 (fun q => encode T u q i) p := by
    exact (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
      ⟨fun q => derivative (encode T u) q i,⟨s,r.opened.mem_nhds hp,
        fun _ hq => h.has_deriv hq i⟩,k.smooth hp i⟩
  have t := (T i).symm.contDiff.contDiffAt.comp p v
  simpa only [Function.comp_def,encode,ContinuousLinearEquiv.symm_apply_apply] using t

theorem solve_two (r : SmoothRule s f M) (a : Stable s f S c) (b : Stable s f T d)
    (w : Balance S T g K) :
    ∃ u : P → ℕ → V, ∀ p ∈ s, (∀ i, ContDiffAt ℝ 2 (fun q => u q i) p) ∧
      ∀ x : ℕ → V, Limited (fun i => S i (x i)) → Fits (atParam f p) x → u p = x := by
  obtain ⟨u,l,e⟩ := r.exists_family a
  refine ⟨u,fun p hp => ⟨smooth_two r a b w l e hp,fun x hx fx => ?_⟩⟩
  have m := unique a.small (a.lip p hp) (l p hp) hx (fits_iff.mpr (e p hp))
    ((fits_iff (S := S) (u := fun _ => x)).mpr fx)
  exact funext fun i => (S i).injective (congrFun m i)

end Recurrence

end
end RKPilot.Physical.Finite
