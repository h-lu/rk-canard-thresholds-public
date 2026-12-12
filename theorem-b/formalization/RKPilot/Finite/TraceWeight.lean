module
public import RKPilot.Finite.TraceActionRate

/-! Comparison after multiplying by the exact transfer along the joined orbit. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Transfer
open Higher
variable {w : Wing} {η p x a b : ℝ}

theorem increase {f : ℝ → ℝ} {s : Set ℝ} (u : a ≤ b) (i : Icc a b ⊆ s)
    (h : ∀ t ∈ Icc a b, ∃ d ≥ 0, HasDerivWithinAt f d s t) : f a ≤ f b := by
  have e (t) (ht : t ∈ Icc a b) := (h t ht).choose_spec.2.mono i
  have m := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (f := f) (fun t ht => (e _ ht).continuousWithinAt)
    (fun t ht => (e t (interior_subset ht)).differentiableWithinAt.mono interior_subset)
    (fun t ht => by
      rw [((e t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
      exact (h t (interior_subset ht)).choose_spec.1)
  exact m (left_mem_Icc.mpr u) (right_mem_Icc.mpr u) u

theorem integrate_bound {f g v q : ℝ → ℝ} {s : Set ℝ} (u : a ≤ b) (i : Icc a b ⊆ s)
    (d : ∀ t ∈ Icc a b, HasDerivWithinAt f (v t) s t)
    (j : ∀ t ∈ Icc a b, HasDerivWithinAt g (q t) s t)
    (e : ∀ t ∈ Icc a b, v t ≤ q t) : f b - f a ≤ g b - g a := by
  have c := increase (f := fun t => g t-f t) u i
    (fun t ht => ⟨_,sub_nonneg.mpr (e t ht),(j t ht).sub (d t ht)⟩)
  linarith only [c]

def logK (w : Wing) (η p x : ℝ) :=
  ∫ t in (0:ℝ)..x, pathD w η p (clip (inner_in.trans inner_lt.le) t)
def K (w : Wing) (η p x : ℝ) := Real.exp (logK w η p x)

theorem K_pos (w : Wing) (η p x : ℝ) : 0 < K w η p x := Real.exp_pos _
theorem logK_zero (w : Wing) (η p : ℝ) : logK w η p 0 = 0 := by simp [logK]
theorem K_zero (w : Wing) (η p : ℝ) : K w η p 0 = 1 := by rw [K,logK_zero,Real.exp_zero]

theorem logK_deriv (w : Wing) (m : Match η p) (h : x ∈ across) :
    HasDerivAt (logK w η p) (pathD w η p x) x := by
  have c := (pathD_cont w m.slow m.param).comp_continuous (clip_cont (inner_in.trans inner_lt.le))
    (fun _ => clip_mem _ _)
  have d := primitive_deriv c 0 x
  rw [Function.comp_apply,clip_id _ h] at d
  exact d

theorem K_deriv (w : Wing) (m : Match η p) (h : x ∈ across) :
    HasDerivAt (K w η p) (K w η p x*pathD w η p x) x := (logK_deriv w m h).exp

theorem K_ordered (w : Wing) (m : Match η p) : MonotoneOn (K w η p) (Icc riseStart inner) := by
  intro a ha b hb h
  refine increase h (Icc_subset_Icc ha.1 hb.2) ?_
  intro t ht
  have u := Icc_subset_Icc ha.1 hb.2 ht
  exact ⟨_,mul_nonneg (K_pos ..).le (pathD_pos w m u).le,(K_deriv w m (action_sub
    ⟨u.1,u.2.trans inner_lt.le⟩)).hasDerivWithinAt⟩

theorem transport (w : Wing) (m : Match η p) {f : ℝ → ℝ} {v : ℝ}
    (h : x ∈ across) (d : HasDerivWithinAt f (-pathD w η p x*f x+v) across x) :
    HasDerivWithinAt (fun t => K w η p t*f t) (K w η p x*v) across x := by
  apply ((K_deriv w m h).hasDerivWithinAt.mul d).congr_deriv
  ring

theorem K_last (w : Wing) (m : Match η p) (hx : x ∈ Icc (-(1/10^6)) 0) : 1/2 ≤ K w η p x := by
  have i : Icc x 0 ⊆ across := Icc_subset_Icc_left (le_trans (by norm_num [beginRaw]) hx.1)
  have j : Icc x 0 ⊆ Icc (-(1/10^6)) 0 := Icc_subset_Icc_left hx.1
  have g := increase (f := fun t => t*10^5-logK w η p t) hx.2 i
    (fun t ht => ⟨_,sub_nonneg.mpr (late_small w m.slow m.param (j ht)),
      ((((hasDerivAt_id' t).mul_const (10^5)).congr_deriv (one_mul _)).sub
        (logK_deriv w m (i ht))).hasDerivWithinAt⟩)
  rw [logK_zero] at g
  unfold K
  exact le_trans (by linarith only [g,hx.1]) (Real.add_one_le_exp _)

end Transfer

end Trace

end
end RKPilot.Physical.Finite
