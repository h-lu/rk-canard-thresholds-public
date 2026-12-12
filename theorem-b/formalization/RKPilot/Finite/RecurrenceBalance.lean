module
public import RKPilot.Finite.RecurrenceWeights

/-! Comparison of weights for the first and second variation. The faster decay in the second weight absorbs the product of two first variations. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Recurrence
open scoped ContDiff BoundedContinuousFunction
variable {P V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Balance (S T : Weight V) (g : ℕ → ℝ) (K : ℝ) : Prop where
  pos : 0 ≤ K
  one : ∀ i, 1 ≤ g i
  recover : ∀ i j : ℕ, i-1 ≤ j → j ≤ i+1 → ∀ x, ‖(S j).symm x‖ ≤ K*g i*‖x‖
  twice : ∀ i x, (g i)^2*‖T i x‖ ≤ ‖x‖

def bundle (u : P → ℕ → V) (i : ℕ) (p : P) := (p,block (u p) i)
def constant (M c K : ℝ) := 1 + K*(M/(1-c))

variable {s : Set P} {f : Rule P V} {u : P → ℕ → V} {c : ℝ≥0} {M K : ℝ}
  {p q : P} {S T : Weight V} {g : ℕ → ℝ}

namespace Balance
variable (b : Balance S T g K)
include b

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem limited (hp : Limited (encode S u p)) : Limited (encode T u p) := by
  obtain ⟨N,hN⟩ := hp
  have nn : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  refine ⟨K*N,fun i => ?_⟩
  have h := b.recover i i (by omega) (by omega) (S i (u p i))
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  have a := b.one i
  have k := b.pos
  have m : g i*‖T i (u p i)‖ ≤ K*g i*N := by
    refine le_trans (mul_le_mul_of_nonneg_right (by nlinarith : g i ≤ g i^2)
      (norm_nonneg _)) ((b.twice i _).trans (h.trans ?_))
    exact mul_le_mul_of_nonneg_left (hN i) (mul_nonneg k (zero_le_one.trans a))
  exact le_of_mul_le_mul_left (m.trans_eq (by ring)) (by linarith : 0 < g i)

theorem norm_block (i : ℕ) (x : Block V) :
    ‖(triple S i).symm x‖ ≤ K*g i*‖x‖ := by
  have nn := mul_nonneg b.pos (zero_le_one.trans (b.one i))
  exact max_le
    ((b.recover i (i-1) le_rfl (by omega) _).trans
      (mul_le_mul_of_nonneg_left (le_max_left ..) nn))
    (max_le
      ((b.recover i i (by omega) (by omega) _).trans
        (mul_le_mul_of_nonneg_left ((le_max_left ..).trans (le_max_right ..)) nn))
      ((b.recover i (i+1) (by omega) le_rfl _).trans
        (mul_le_mul_of_nonneg_left ((le_max_right ..).trans (le_max_right ..)) nn)))

variable (a : Regular s (rescale S f) (encode S u) c M)

theorem cpos (hc : c < 1) (hm : 0 ≤ M) : 1 ≤ constant M c K := by
  unfold constant
  exact le_add_of_nonneg_right (mul_nonneg b.pos (div_nonneg hm
    (sub_nonneg.mpr (show (c:ℝ) < 1 from hc).le)))

include a

theorem bundle_bound (hp : p ∈ s) (hq : q ∈ s) (i : ℕ) :
    ‖bundle u i p-bundle u i q‖ ≤ constant M c K*g i*‖p-q‖ := by
  have h : ‖block (encode S u p) i-block (encode S u q) i‖ ≤ M/(1-c)*‖p-q‖ :=
    peak_le (a.bound hq hp) i
  have m := b.norm_block i (block (encode S u p) i-block (encode S u q) i)
  rw [map_sub,triple_block,triple_block] at m
  have k := mul_nonneg b.pos (zero_le_one.trans (b.one i))
  have n := mul_nonneg (zero_le_one.trans (b.one i)) (norm_nonneg (p-q))
  change max ‖p-q‖ ‖block (u p) i-block (u q) i‖ ≤ _
  refine max_le (le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
    (b.cpos a.small a.nonneg) (b.one i))) ?_
  unfold constant
  linarith only [m,n,mul_le_mul_of_nonneg_left h k]

variable [CompleteSpace V]

omit b in
theorem original_smooth (hp : p ∈ s) (i : ℕ) : ContDiffAt ℝ 1 (fun q => u q i) p := by
  have h := (S i).symm.contDiff.contDiffAt.comp p (a.smooth hp i)
  simpa only [Function.comp_def,encode,ContinuousLinearEquiv.symm_apply_apply] using h

omit b in
theorem bundle_smooth (hp : p ∈ s) (i : ℕ) : ContDiffAt ℝ 1 (bundle u i) p :=
  contDiffAt_id.prodMk ((original_smooth a hp _).prodMk
    ((original_smooth a hp _).prodMk (original_smooth a hp _)))

omit [CompleteSpace V] in
theorem bundle_deriv (hp : p ∈ s) (i : ℕ) :
    ‖fderiv ℝ (bundle u i) p‖ ≤ constant M c K*g i := by
  have h : 0 ≤ constant M c K*g i := zero_le_one.trans (one_le_mul_of_one_le_of_one_le
    (b.cpos a.small a.nonneg) (b.one i))
  have l : LipschitzOnWith ⟨_,h⟩ (bundle u i) s :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm,dist_eq_norm]; exact b.bundle_bound a hx hy i
  exact norm_fderiv_le_of_lipschitzOn ℝ (a.opened.mem_nhds hp) l

end Balance

end Recurrence

end
end RKPilot.Physical.Finite
