module
public import RKPilot.Finite.Superposition
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Infinite recurrences with local dependence on neighboring entries. Boundedness and contractivity are for a weighted coordinate system. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Recurrence
open scoped ContDiff BoundedContinuousFunction
variable {P V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Block (V : Type) := V × V × V
def block (x : ℕ → V) (i : ℕ) : Block V := (x (i-1),x i,x (i+1))
def peak (e : ℕ → ℝ) (i : ℕ) := max (e (i-1)) (max (e i) (e (i+1)))
def Limited (x : ℕ → V) := ∃ M : ℝ, ∀ i, ‖x i‖ ≤ M
def Fits (f : ℕ → Block V → V) (x : ℕ → V) := ∀ i, f i (block x i) = x i

section Basic
omit [NormedSpace ℝ V]

theorem peak_le {e : ℕ → ℝ} {M : ℝ} (h : ∀ i, e i ≤ M) (i : ℕ) : peak e i ≤ M :=
  max_le (h _) (max_le (h _) (h _))

theorem norm_block (x : ℕ → V) (i : ℕ) : ‖block x i‖ = peak (fun j => ‖x j‖) i := rfl

theorem norm_block_sub (x y : ℕ → V) (i : ℕ) :
    ‖block x i-block y i‖ = peak (fun j => ‖x j-y j‖) i := rfl

theorem block_dist (x y : ℕ →ᵇ V) (i : ℕ) :
    dist (block x i) (block y i) ≤ dist x y := by
  simp only [block,Prod.dist_eq]
  exact max_le (BoundedContinuousFunction.dist_coe_le_dist _)
    (max_le (BoundedContinuousFunction.dist_coe_le_dist _)
      (BoundedContinuousFunction.dist_coe_le_dist _))

def bounded (x : ℕ → V) (h : Limited x) : ℕ →ᵇ V :=
  BoundedContinuousFunction.mkOfBound ⟨x,continuous_of_discreteTopology⟩
    (h.choose+h.choose) (fun i j => by
      rw [dist_eq_norm]
      exact (norm_sub_le ..).trans (add_le_add (h.choose_spec i) (h.choose_spec j)))

variable {c : ℝ≥0} {f : ℕ → Block V → V} {x y : ℕ → V}

theorem exists_solution [CompleteSpace V] (hc : c < 1)
    (h : ∀ i, LipschitzWith c (f i)) (h0 : Limited (fun i => f i 0)) :
    ∃ x, Limited x ∧ Fits f x := by
  have aux (u : ℕ →ᵇ V) : Limited (fun i => f i (block u i)) := by
    obtain ⟨M,hM⟩ := h0
    refine ⟨c*‖u‖+M,fun i => ?_⟩
    have b := lipschitzWith_iff_norm_sub_le.mp (h i) (block u i) 0
    rw [sub_zero,norm_block] at b
    exact (norm_le_norm_sub_add (f i (block u i)) (f i 0)).trans (add_le_add
      (b.trans (mul_le_mul_of_nonneg_left (peak_le u.norm_coe_le_norm _) c.coe_nonneg)) (hM _))
  let F : (ℕ →ᵇ V) → ℕ →ᵇ V := fun u => bounded _ (aux u)
  have H : ContractingWith c F := by
    refine ⟨hc,LipschitzWith.of_dist_le_mul fun u v =>
      (BoundedContinuousFunction.dist_le (by positivity)).mpr fun i => ?_⟩
    exact ((h i).dist_le_mul (block u i) (block v i)).trans
      (mul_le_mul_of_nonneg_left (block_dist u v i) c.coe_nonneg)
  let u := H.fixedPoint F
  exact ⟨u,⟨_,u.norm_coe_le_norm⟩,fun i => DFunLike.congr_fun (show F u = u from
    H.fixedPoint_isFixedPt) i⟩

theorem compare (hc : c < 1) (hx : Limited x) (hy : Limited y)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, ‖x i-y i‖ ≤ c*‖block x i-block y i‖ + B) (i : ℕ) :
    ‖x i-y i‖ ≤ B/(1-c) := by
  let X := bounded x hx
  let Y := bounded y hy
  have a : dist X Y ≤ c*dist X Y + B := by
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun j => ?_
    have b := block_dist X Y j
    rw [dist_eq_norm (block X j)] at b
    rw [dist_eq_norm (X j)]
    exact (h j).trans (add_le_add_left (mul_le_mul_of_nonneg_left b c.coe_nonneg) _)
  have p : (c:ℝ) < 1 := hc
  have t : dist (X i) (Y i) ≤ dist X Y := BoundedContinuousFunction.dist_coe_le_dist _
  rw [dist_eq_norm (X i)] at t
  refine t.trans ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem unique (hc : c < 1) (h : ∀ i, LipschitzWith c (f i)) (hx : Limited x) (hy : Limited y)
    (fx : Fits f x) (fy : Fits f y) : x = y := by
  funext i
  have e (j) : ‖x j-y j‖ ≤ c*‖block x j-block y j‖+0 := by
    have b := lipschitzWith_iff_norm_sub_le.mp (h j) (block x j) (block y j)
    rw [add_zero]; rwa [fx j,fy j] at b
  simpa [sub_eq_zero] using compare hc hx hy le_rfl e i
end Basic

/-- Coordinatewise decay suffices. No uniform continuity in the index is required. -/
theorem decay {X : Type} {l : Filter X} {e : X → ℕ → ℝ} {w : X → ℝ} {M c : ℝ}
    (hc : 0 ≤ c) (lt : c < 1) (hw : ∀ x, 0 ≤ w x)
    (start : ∀ᶠ x in l, ∀ i, e x i ≤ M*w x)
    (next : ∀ i, ∀ ε > 0, ∀ᶠ x in l, e x i ≤ c*peak (e x) i + ε*w x)
    (i : ℕ) {ε : ℝ} (he : 0 < ε) : ∀ᶠ x in l, e x i ≤ ε*w x := by
  have h (m j : ℕ) : ∀ᶠ x in l, e x j ≤ (c^m*M+ε/2)*w x := by
    induction m generalizing j with
    | zero =>
      filter_upwards [start] with x hx
      exact (hx j).trans (mul_le_mul_of_nonneg_right (by simp; linarith) (hw x))
    | succ m ih =>
      filter_upwards [ih (j-1),ih j,ih (j+1),next j ((1-c)*(ε/2)) (by
        exact mul_pos (sub_pos.mpr lt) (half_pos he))] with x a b d g
      have u : peak (e x) j ≤ _ := max_le a (max_le b d)
      rw [pow_succ]
      linarith only [g,mul_le_mul_of_nonneg_left u hc]
  have v := (tendsto_pow_atTop_nhds_zero_of_lt_one hc lt).mul_const M
  rw [zero_mul] at v
  obtain ⟨n,hn⟩ := (v.eventually (gt_mem_nhds (half_pos he))).exists
  exact (h n i).mono fun x hx => hx.trans (mul_le_mul_of_nonneg_right (by linarith) (hw x))

end Recurrence

end
end RKPilot.Physical.Finite
