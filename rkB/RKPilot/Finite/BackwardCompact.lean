module
public import RKPilot.Finite.BackwardRule

/-! Uniform estimates near one parameter, using compact representatives of the spatial translation classes. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Backward
open Recurrence
open scoped ContDiff Matrix.Norms.Elementwise
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x y : V} {p : P} {K : Set V} {F : P × V → E}

def Reduces (K : Set V) (F : P × V → E) : Prop :=
  ∀ x, ∃ y ∈ K, ∃ c : E, ∀ᶠ z in 𝓝 x, ∀ q, F (q,z) = F (q,z+(y-x))+c

omit [NormedSpace ℝ P] [NormedSpace ℝ V] in
theorem near_compact {B : P × V → Prop} (ck : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 (p,x), B z) : ∀ᶠ q in 𝓝 p, ∀ x ∈ K, B (q,x) := by
  have a : {z | B z} ∈ 𝓝 p ×ˢ 𝓝ˢ K := ck.mem_prod_nhdsSet_of_forall
    fun x hx => by rw [← nhds_prod_eq]; exact h x hx
  obtain ⟨t,ht,e⟩ := mem_prod_iff_right.mp a
  exact e.mono fun _ h x hx => h x (subset_of_mem_nhdsSet ht hx)

theorem translate_deriv {f : V → E} {b : V} {c : E}
    (h : f =ᶠ[𝓝 x] fun z => f (z+b)+c) (m : DifferentiableAt ℝ f (x+b)) :
    fderiv ℝ f x = fderiv ℝ f (x+b) := by
  have d := m.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const b)
  exact ((d.add_const c).congr_of_eventuallyEq h).fderiv

theorem translate_two {f : V → E} {c : E}
    (h : f =ᶠ[𝓝 x] fun z => f (z+(y-x))+c) (m : ContDiffAt ℝ 2 f y) :
    ContDiffAt ℝ 2 f x ∧ fderiv ℝ f x = fderiv ℝ f y ∧
      fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ f) y := by
  have a : ContDiffAt ℝ 2 f (x+(y-x)) := by rwa [add_sub_cancel]
  have v : ContDiff ℝ 2 (fun z => z+(y-x)) := contDiff_id.add contDiff_const
  have d : fderiv ℝ f =ᶠ[𝓝 x] fun z => fderiv ℝ f (z+(y-x))+0 := by
    filter_upwards [h.eventuallyEq_nhds,v.continuous.continuousAt.eventually
      (a.eventually (by decide))] with z hz h'
    rw [add_zero]
    exact translate_deriv hz (h'.differentiableAt (by decide))
  have g := a.fderiv_right (m := 1) (by decide)
  exact ⟨((a.comp x v.contDiffAt).add contDiffAt_const).congr_of_eventuallyEq h,
    by simpa only [add_sub_cancel] using translate_deriv h (a.differentiableAt (by decide)),
    by simpa only [add_sub_cancel] using translate_deriv d (g.differentiableAt one_ne_zero)⟩

theorem Reduces.represent (r : Reduces K F) (h : ∀ y ∈ K, ContDiffAt ℝ 2 F (p,y)) (x : V) :
    ContDiffAt ℝ 2 F (p,x) ∧ ∃ y ∈ K, fderiv ℝ F (p,x) = fderiv ℝ F (p,y) ∧
      fderiv ℝ (fderiv ℝ F) (p,x) = fderiv ℝ (fderiv ℝ F) (p,y) := by
  obtain ⟨y,hy,c,e⟩ := r x
  have t : F =ᶠ[𝓝 (p,x)] fun z => F (z+((p,y)-(p,x)))+c := by
    filter_upwards [continuous_snd.continuousAt.eventually e] with z hz
    simp only [Prod.mk_sub_mk,sub_self]
    change F z = F (z.1+0,z.2+(y-x))+c
    rw [add_zero]; exact hz _
  have a := translate_two t (h _ hy)
  exact ⟨a.1,y,hy,a.2⟩

def sizeAt (F : P × V → E) (v : P × V) :=
  ‖F v‖+‖fderiv ℝ F v‖+‖fderiv ℝ (fderiv ℝ F) v‖

theorem size_cont {v : P × V} (h : ContDiffAt ℝ 2 F v) : ContinuousAt (sizeAt F) v :=
  (h.continuousAt.norm.add (h.continuousAt_fderiv (by decide)).norm).add
    ((h.fderiv_right (m := 1) (by decide)).continuousAt_fderiv one_ne_zero).norm

theorem uniform_bounds (ck : IsCompact K) (z : (0:V) ∈ K)
    (r : Reduces K F) (h : ∀ x, ContDiffAt ℝ 2 F (p,x)) :
    ∃ M ≥ (0:ℝ), ∀ᶠ q in 𝓝 p, ‖F (q,0)‖ ≤ M ∧ ∀ x, ContDiffAt ℝ 2 F (q,x) ∧
      ‖fderiv ℝ F (q,x)‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ F) (q,x)‖ ≤ M := by
  have e : ContinuousOn (fun x => sizeAt F (p,x)) K := fun x _ =>
    ((size_cont (h x)).comp (x := x) (f := Prod.mk p)
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨C,hC⟩ := ck.bddAbove_image e
  let M := max 0 C+1
  have a : ∀ᶠ q in 𝓝 p, ∀ y ∈ K, ContDiffAt ℝ 2 F (q,y) ∧ sizeAt F (q,y) < M := by
    apply near_compact (B := fun v => ContDiffAt ℝ 2 F v ∧ sizeAt F v < M) ck
    intro y hy
    have k : sizeAt F (p,y) ≤ C := hC (mem_image_of_mem _ hy)
    exact ((h y).eventually (by decide)).and ((size_cont (h y)).eventually_lt continuousAt_const
      (lt_of_le_of_lt (k.trans (le_max_right ..)) (lt_add_one _)))
  refine ⟨M,by unfold M; positivity,?_⟩
  filter_upwards [a] with q hq
  constructor
  · have v := (hq 0 z).2
    unfold sizeAt at v
    linarith only [v,norm_nonneg (fderiv ℝ F (q,0)),norm_nonneg (fderiv ℝ (fderiv ℝ F) (q,0))]
  intro x
  obtain ⟨m,y,hy,b,d⟩ := r.represent (p := q) (fun _ ht => (hq _ ht).1) x
  have v := (hq y hy).2
  unfold sizeAt at v
  rw [b,d]
  exact ⟨m,by linarith only [v,norm_nonneg (F (q,y)),norm_nonneg (fderiv ℝ (fderiv ℝ F) (q,y))],
    by linarith only [v,norm_nonneg (F (q,y)),norm_nonneg (fderiv ℝ F (q,y))]⟩

end Backward

end
end RKPilot.Physical.Finite
