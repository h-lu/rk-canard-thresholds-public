module
public import RKPilot.Finite.IntegralSystem

/-! Equivalence between the integral equation and the trajectory, including both endpoints of the interval. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Operator
open scoped ContDiff
variable {E F P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

variable {field : P × ℝ × E → E} {initial : P → E} {p : P} {x : Curve E}

def Sol (F : P × ℝ × E → E) (i : P → E) (p : P) (g : ℝ → E) :=
  g 0 = i p ∧ ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt g (F (p,t,g t)) (Icc (0:ℝ) 1) t

omit [CompleteSpace E] [NormedSpace ℝ P] [NormedAddCommGroup P] in
theorem Sol.cont {g : ℝ → E} (h : Sol field initial p g) : ContinuousOn g (Icc 0 1) :=
  fun t ht => (h.2 t ht).continuousWithinAt

def fieldPath (field : P × ℝ × E → E) (p : P) (x : Curve E) := substPath field (profile (p,x))

omit [CompleteSpace E] in
theorem fieldPath_eq (h : ∀ t : Time, ContDiffAt ℝ 2 field (p,t.val,x t)) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    extend (fieldPath field p x) t = field (p,t,extend x t) := by
  have a (s : Time) : ContinuousAt field (profile (p,x) s) := by
    rw [profile_apply]; exact (h s).continuousAt
  rw [extend,fieldPath,subst_eval a,profile_apply,atTime_val ht]; rfl

theorem eq_iff (hf : ∀ t : Time, ContDiffAt ℝ 2 field (p,t.val,x t)) :
    equation field initial (p,x) = 0 ↔ Sol field initial p (extend x) := by
  let g := fieldPath field p x
  have a : equation field initial (p,x) = 0 ↔
      ∀ t ∈ Icc (0:ℝ) 1, extend x t = integral g t+initial p := by
    rw [equation,sub_eq_zero,sub_eq_iff_eq_add]
    constructor
    · intro h t ht
      have e := DFunLike.congr_fun h (atTime t)
      change extend x t = integral g (atTime t).val + initial p at e
      rwa [atTime_val ht] at e
    · intro h
      ext t
      have e := h t t.property
      rw [extend,atTime_coe] at e; exact e
  rw [a]
  constructor
  · intro h
    refine ⟨by simpa [integral] using h 0 (by constructor <;> norm_num),?_⟩
    intro t ht
    rw [← fieldPath_eq hf ht]
    exact ((integral_deriv g t).add_const (initial p)).hasDerivWithinAt.congr
      (fun s hs => h s hs) (h _ ht)
  intro h t ht
  have e : integral g t = extend x t - extend x 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((extend_cont x).continuousOn) _ ((extend_cont g).intervalIntegrable _ _)
    intro s hs
    have u : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1,hs.2.trans_le ht.2⟩
    unfold g
    rw [fieldPath_eq hf (Ioo_subset_Icc_self u)]
    exact (h.2 s (Ioo_subset_Icc_self u)).hasDerivAt (Icc_mem_nhds u.1 u.2)
  rw [e,h.1,sub_add_cancel]

omit [CompleteSpace E] [NormedSpace ℝ E] [NormedSpace ℝ P] in
theorem extend_restrict {g : ℝ → E} (h : ContinuousOn g (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    extend (⟨_,continuousOn_iff_continuous_domRestrict.mp h⟩ : Curve E) t = g t := by
  change g (atTime t).val = _
  rw [atTime_val ht]

theorem solve_curve [CompleteSpace P] (hi : ContDiffAt ℝ 2 initial p) {g : ℝ → E}
    (hg : Sol field initial p g)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 field (p,t,g t)) :
    ∃ G : P → Curve E, (∀ t : Time, G p t = g t) ∧ ContDiffAt ℝ 2 G p ∧
      ∀ᶠ q in 𝓝 p, Sol field initial q (extend (G q)) ∧
        ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 field (q,t,extend (G q) t) := by
  let x : Curve E := ⟨_,continuousOn_iff_continuous_domRestrict.mp hg.cont⟩
  have e (t : ℝ) (ht : t ∈ Icc 0 1) : extend x t = g t := extend_restrict hg.cont ht
  have b : Sol field initial p (extend x) := by
    refine ⟨(e _ (by constructor <;> norm_num)).trans hg.1,?_⟩
    intro t ht
    rw [e t ht]; exact (hg.2 t ht).congr e (e t ht)
  have a (t : Time) : ContDiffAt ℝ 2 field (p,t.val,x t) := hf _ t.property
  obtain ⟨G,hG,c,s⟩ := implicit_curve hi a ((eq_iff a).mpr b)
  refine ⟨G,fun t => by rw [hG]; rfl,c,?_⟩
  filter_upwards [s] with q hq
  refine ⟨(eq_iff hq.2).mp hq.1,fun t ht => ?_⟩
  have m := hq.2 (atTime t)
  rw [atTime_val ht] at m; exact m

end Operator

end
end RKPilot.Physical.Finite
