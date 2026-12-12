module
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import RKPilot.GeneralTableau.DotUniformEndpointPositiveJets

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion

open Set Filter MeasureTheory
open scoped Topology Interval ContDiff
noncomputable section
universe u

/-- Joint regularity of the successive spatial derivatives only.
This formulation avoids asking for a time derivative of the final jet. -/
def IntervalSpatialReg {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (n : ℕ) → (Y : Type u) → [NormedAddCommGroup Y] → [NormedSpace ℝ Y] →
      (X → ℝ → Y) → Set X → ℝ → ℝ → Prop
  | 0, _, _, _, _, _, _, _ => True
  | n+1, Y, _, _, f, O, a, b =>
    ContDiffOn ℝ 1 f.uncurry (O ×ˢ [[a,b]]) ∧
      IntervalSpatialReg n (X →L[ℝ] Y)
        (fun x t => fderiv ℝ (fun p => f p t) x) O a b

/-- Integrating a uniformly bounded spatial jet over a fixed time interval
multiplies its bound by the length of the interval, at every finite order. -/
theorem interval_spatial_integral_jet_bound {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) :
    ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      {f : X → ℝ → Y} {O : Set X} {a b C : ℝ} {x : X}, IsOpen O → x∈O →
      IntervalSpatialReg n Y f O a b →
      (∀ t ∈ [[a,b]], ‖iteratedFDeriv ℝ n (fun p => f p t) x‖ ≤ C) →
      ‖iteratedFDeriv ℝ n (fun p => ∫ t in a..b, f p t) x‖ ≤ C * |b-a| := by
  induction n with
  | zero =>
    intro Y _ _ _ f O a b C x op hx reg bound
    simp only [norm_iteratedFDeriv_zero] at bound ⊢
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => bound t (uIoc_subset_uIcc ht))
  | succ n ih =>
    intro Y _ _ _ f O a b C x op hx reg bound
    obtain ⟨reg₁,regRest⟩ := reg
    let g := fun (p : X) => ∫ t in a..b, f p t
    let df := fun (p : X) (t : ℝ) => fderiv ℝ (fun q => f q t) p
    have eq : fderiv ℝ g =ᶠ[𝓝 x] (fun p => ∫ t in a..b, df p t) := by
      filter_upwards [op.mem_nhds hx] with p hp
      exact (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (op.mem_nhds hp) reg₁).fderiv
    change ‖iteratedFDeriv ℝ (n+1) g x‖ ≤ _
    rw [←norm_iteratedFDeriv_fderiv, (Filter.EventuallyEq.iteratedFDeriv ℝ eq n).eq_of_nhds]
    refine ih (X →L[ℝ] Y) op hx regRest ?_
    intro t ht
    change ‖iteratedFDeriv ℝ n (fderiv ℝ (fun p => f p t)) x‖ ≤ C
    rw [norm_iteratedFDeriv_fderiv]
    exact bound t ht

/-- A small outer field bound is retained when composing with a bounded
flow jet on its open spatial domain. -/
theorem spatial_composition_jet_bound {X Y Z : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {O : Set X} {V : Set Y} {g : Y → Z} {f : X → Y}
    {x : X} {n : ℕ} {N : ℕ∞ω} {C D : ℝ}
    (ho : IsOpen O) (hv : IsOpen V) (hx : x ∈ O) (hfV : MapsTo f O V)
    (hg : ContDiffOn ℝ N g V) (hf : ContDiffOn ℝ N f O) (hn : n ≤ N)
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D^i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D^n := by
  rw [← iteratedFDerivWithin_of_isOpen n ho hx]
  refine norm_iteratedFDerivWithin_comp_le hg hf hn hv.uniqueDiffOn ho.uniqueDiffOn hfV hx ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hv (hfV hx)]
    exact hC i hi
  · intro i hi hni
    rw [iteratedFDerivWithin_of_isOpen i ho hx]
    exact hD i hi hni

/-- The quantitative bridge for a displacement represented by an integral
of a small field along a family of time slices. The length factor and
the smallness of the field are independent. -/
theorem spatial_displacement_jet_bound {X Y Z : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {O : Set X} {V : Set Y} {g : Y → Z} {flow : X → ℝ → Y}
    {x : X} {n : ℕ} {N : ℕ∞ω} {a b C D : ℝ}
    (ho : IsOpen O) (hv : IsOpen V) (hx : x ∈ O)
    (hg : ContDiffOn ℝ N g V) (hn : n ≤ N)
    (reg : IntervalSpatialReg n Z (fun p t => g (flow p t)) O a b)
    (slice : ∀ t ∈ [[a,b]], MapsTo (fun p => flow p t) O V ∧
        ContDiffOn ℝ N (fun p => flow p t) O)
    (hC : ∀ t ∈ [[a,b]], ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (flow x t)‖ ≤ C)
    (hD : ∀ t ∈ [[a,b]], ∀ i, 1 ≤ i → i ≤ n →
        ‖iteratedFDeriv ℝ i (fun p => flow p t) x‖ ≤ D^i) :
    ‖iteratedFDeriv ℝ n (fun p => ∫ t in a..b, g (flow p t)) x‖ ≤
      (n.factorial * C * D^n) * |b-a| := by
  refine interval_spatial_integral_jet_bound n Z ho hx reg ?_
  intro t ht
  exact spatial_composition_jet_bound ho hv hx (slice t ht).1 hg (slice t ht).2
    hn (hC t ht) (hD t ht)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
