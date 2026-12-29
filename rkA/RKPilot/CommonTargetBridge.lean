module
public import RKPilot.CommonTarget
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A C¹ contained-cell bridge for A02's common-target recurrence.

The bridge records an open convex source tube and an open convex graph interval.
The two actual source points and the whole straight segment stay explicit. FTC
turns the actual partial-derivative and graph-derivative averages into
`SecantData`. Pointwise derivative margins are a separate certificate. -/
@[expose] public section
open Set MeasureTheory
open RKPilot
namespace RKPilot.SmallStep.CommonTarget
noncomputable section

-- use existing CommonTarget.Plane

def segmentPoint (x y : Plane) (s : ℝ) : Plane := x + s • (y - x)

def partialAverage (G : Plane → ℝ) (x y : Plane) (u : Plane) : ℝ :=
  ∫ s in (0 : ℝ)..1, (fderiv ℝ G (segmentPoint x y s)) u

def graphAverage (e : ℝ → ℝ) (ξ ζ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, deriv e (ξ + s * (ζ - ξ))

structure C1Cell (P V : Plane → ℝ) (e : ℝ → ℝ)
    (D : Set Plane) (I : Set ℝ) : Prop where
  tube_open : IsOpen D
  tube_convex : Convex ℝ D
  graph_open : IsOpen I
  graph_convex : Convex ℝ I
  P_c1 : ContDiffOn ℝ 1 P D
  V_c1 : ContDiffOn ℝ 1 V D
  e_c1 : ContDiffOn ℝ 1 e I

private theorem segment_deriv (x y : Plane) (s : ℝ) :
    HasDerivAt (fun t : ℝ => segmentPoint x y t) (y - x) s := by
  dsimp [segmentPoint]
  convert ((hasDerivAt_id s).smul_const (y - x)).const_add x using 1 <;> simp [sub_eq_add_neg]

private theorem segment_maps (h : C1Cell P V e D I) {x y : Plane}
    (hx : x ∈ D) (hy : y ∈ D) :
    Set.MapsTo (segmentPoint x y) (Icc (0 : ℝ) 1) D := by
  intro s hs
  have hm := h.tube_convex.lineMap_mem hx hy hs
  simpa [segmentPoint, AffineMap.lineMap_apply, sub_eq_add_neg, add_comm] using hm

private theorem graph_maps (h : C1Cell P V e D I) {ξ ζ : ℝ}
    (hξ : ξ ∈ I) (hζ : ζ ∈ I) :
    Set.MapsTo (fun s : ℝ => ξ + s * (ζ - ξ)) (Icc (0 : ℝ) 1) I := by
  intro s hs
  have hm := h.graph_convex.lineMap_mem hξ hζ hs
  simpa [AffineMap.lineMap_apply, sub_eq_add_neg, add_comm] using hm

private theorem partialAverage_continuous (h : C1Cell P V e D I)
    (G : Plane → ℝ) (hG : ContDiffOn ℝ 1 G D) (x y : Plane)
    (hxy : Set.MapsTo (segmentPoint x y) (Icc (0 : ℝ) 1) D) (u : Plane) :
    ContinuousOn (fun s : ℝ => (fderiv ℝ G (segmentPoint x y s)) u) (Icc 0 1) := by
  have hseg : ContinuousOn (segmentPoint x y) (Icc (0 : ℝ) 1) := by
    unfold segmentPoint
    fun_prop
  have hderiv : ContinuousOn (fderiv ℝ G) D :=
    hG.continuousOn_fderiv_of_isOpen h.tube_open (by norm_num)
  exact (hderiv.comp hseg hxy).clm_apply continuousOn_const

private theorem graphAverage_continuous (h : C1Cell P V e D I)
    (ξ ζ : ℝ) (hξζ : Set.MapsTo (fun s : ℝ => ξ + s * (ζ - ξ)) (Icc (0 : ℝ) 1) I) :
    ContinuousOn (fun s : ℝ => deriv e (ξ + s * (ζ - ξ))) (Icc 0 1) := by
  have harg : ContinuousOn (fun s : ℝ => ξ + s * (ζ - ξ)) (Icc (0 : ℝ) 1) := by fun_prop
  have hfd : ContinuousOn (fun x : ℝ => fderiv ℝ e x (1 : ℝ)) I :=
    (h.e_c1.continuousOn_fderiv_of_isOpen h.graph_open (by norm_num)).clm_apply continuousOn_const
  have hd : ContinuousOn (deriv e) I := by
    simpa [fderiv_eq_smul_deriv] using hfd
  exact hd.comp harg hξζ

private theorem line_integral (h : C1Cell P V e D I)
    (G : Plane → ℝ) (hG : ContDiffOn ℝ 1 G D) (x y : Plane)
    (hxy : Set.MapsTo (segmentPoint x y) (Icc (0 : ℝ) 1) D) :
    partialAverage G x y (y - x) = G y - G x := by
  unfold partialAverage
  have hcont : ContinuousOn
      (fun s : ℝ => (fderiv ℝ G (segmentPoint x y s)) (y - x)) (Icc 0 1) :=
    partialAverage_continuous h G hG x y hxy (y-x)
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => G (segmentPoint x y t))
        ((fderiv ℝ G (segmentPoint x y s)) (y-x)) s := by
    intro s hs
    have hp := hxy hs
    have hc := (hG.differentiableOn (by norm_num)).differentiableAt
      (h.tube_open.mem_nhds hp)
    have hh := hc.hasFDerivAt.comp_hasDerivAt s (segment_deriv x y s)
    simpa [Function.comp_def] using hh
  have h' := intervalIntegral.integral_unitInterval_deriv_eq_sub (𝕜 := ℝ)
    (f := fun t : ℝ => G (segmentPoint x y t))
    (f' := fun t : ℝ => (fderiv ℝ G (segmentPoint x y t)) (y-x))
    (z₀ := (0 : ℝ)) (z₁ := (1 : ℝ)) (by simpa using hcont) (by
      intro s hs
      simpa using hderiv s hs)
  simpa [segmentPoint] using h'

private theorem graph_integral (h : C1Cell P V e D I)
    (ξ ζ : ℝ) (hξζ : Set.MapsTo (fun s : ℝ => ξ + s * (ζ - ξ)) (Icc (0 : ℝ) 1) I) :
    (ζ - ξ) * graphAverage e ξ ζ = e ζ - e ξ := by
  unfold graphAverage
  have hcont : ContinuousOn
      (fun s : ℝ => deriv e (ξ + s * (ζ - ξ))) (Icc 0 1) :=
    graphAverage_continuous h ξ ζ hξζ
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt e (deriv e (ξ + s * (ζ - ξ))) (ξ + s * (ζ - ξ)) := by
    intro s hs
    have hp := hξζ hs
    have hc := (h.e_c1.differentiableOn (by norm_num)).differentiableAt
      (h.graph_open.mem_nhds hp)
    simpa using hc.hasDerivAt
  have h' := intervalIntegral.integral_unitInterval_deriv_eq_sub (𝕜 := ℝ)
    (f := e) (f' := deriv e) (z₀ := ξ) (z₁ := ζ - ξ) hcont hderiv
  simpa [smul_eq_mul] using h'

private theorem partial_decompose (h : C1Cell P V e D I)
    (G : Plane → ℝ) (hG : ContDiffOn ℝ 1 G D) (x y : Plane)
    (hxy : Set.MapsTo (segmentPoint x y) (Icc (0 : ℝ) 1) D) :
    partialAverage G x y (y - x) =
      (y.1 - x.1) * partialAverage G x y ((1, 0) : Plane) +
      (y.2 - x.2) * partialAverage G x y ((0, 1) : Plane) := by
  unfold partialAverage
  have hintegrable (u : Plane) : IntervalIntegrable
      (fun s : ℝ => (fderiv ℝ G (segmentPoint x y s)) u) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable (μ := (volume : Measure ℝ))
    simpa [uIcc_of_le] using partialAverage_continuous h G hG x y hxy u
  rw [show y - x = (y.1-x.1) • (1,0) + (y.2-x.2) • (0,1) by ext <;> simp]
  simp only [map_add, map_smul, smul_eq_mul]
  have hadd := intervalIntegral.integral_add (μ := volume)
    ((hintegrable ((1,0) : Plane)).const_mul (y.1-x.1))
    ((hintegrable ((0,1) : Plane)).const_mul (y.2-x.2))
  rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private theorem partial_decompose' (h : C1Cell P V e D I)
    (G : Plane → ℝ) (hG : ContDiffOn ℝ 1 G D) (x y : Plane)
    (hxy : Set.MapsTo (segmentPoint x y) (Icc (0 : ℝ) 1) D) :
    G y - G x =
      (y.1 - x.1) * partialAverage G x y ((1, 0) : Plane) +
      (y.2 - x.2) * partialAverage G x y ((0, 1) : Plane) := by
  rw [← line_integral h G hG x y hxy, partial_decompose h G hG x y hxy]

private theorem graph_average_eq (h : C1Cell P V e D I)
    (ξ ζ : ℝ) (hξζ : Set.MapsTo (fun s : ℝ => ξ + s * (ζ - ξ)) (Icc (0 : ℝ) 1) I) :
    e ζ - e ξ = graphAverage e ξ ζ * (ζ - ξ) := by
  rw [← graph_integral h ξ ζ hξζ]
  ring


/-- FTC secant data for the two actual source points of one contained cell.
The coefficients are the actual partial-derivative and graph-derivative averages
on the full straight segment. -/
theorem secantData_of_c1
    {P V : Plane → ℝ} {w e : ℝ → ℝ} {D : Set Plane} {I : Set ℝ}
    {ξ ζ : ℝ} (h : C1Cell P V e D I)
    (hξ : ξ ∈ I) (hζ : ζ ∈ I)
    (hx : source ξ (e ξ) ∈ D) (hy : source ζ (w ζ) ∈ D) :
    SecantData P V w e ξ ζ
      (partialAverage P (source ξ (e ξ)) (source ζ (w ζ)) ((1, 0) : Plane))
      (partialAverage P (source ξ (e ξ)) (source ζ (w ζ)) ((0, 1) : Plane))
      (partialAverage V (source ξ (e ξ)) (source ζ (w ζ)) ((1, 0) : Plane))
      (partialAverage V (source ξ (e ξ)) (source ζ (w ζ)) ((0, 1) : Plane))
      (graphAverage e ξ ζ) := by
  let x : Plane := source ξ (e ξ)
  let y : Plane := source ζ (w ζ)
  have hxy : Set.MapsTo (segmentPoint x y) (Icc (0 : ℝ) 1) D :=
    segment_maps h hx hy
  have hgraph : Set.MapsTo (fun s : ℝ => ξ + s * (ζ - ξ)) (Icc (0 : ℝ) 1) I :=
    graph_maps h hξ hζ
  have hP := partial_decompose' h P h.P_c1 x y hxy
  have hV := partial_decompose' h V h.V_c1 x y hxy
  have he := graph_average_eq h ξ ζ hgraph
  refine ⟨?_, ?_, ?_⟩
  · simpa [x, y, source] using hP
  · calc
      w ζ - e ξ = (w ζ - e ζ) + (e ζ - e ξ) := by ring
      _ = (w ζ - e ζ) + graphAverage e ξ ζ * (ζ - ξ) := by rw [he]
  · simpa [x, y, source] using hV


/-- Pointwise derivative bounds that can be discharged on a concrete contained
cell. They are kept separate from the already-proved exact recurrence. -/
structure DerivativeMargins (P : Plane → ℝ) (e : ℝ → ℝ)
    (H : ℝ) (x y : Plane) (ξ ζ : ℝ) : Prop where
  pz : ∀ s ∈ uIoc (0 : ℝ) 1,
    |H * (fderiv ℝ P (segmentPoint x y s)) ((1, 0) : Plane)| ≤ (1 : ℝ) / 4
  pv : ∀ s ∈ uIoc (0 : ℝ) 1,
    |H * (fderiv ℝ P (segmentPoint x y s)) ((0, 1) : Plane)| ≤ (1 : ℝ) / 4
  graph : ∀ s ∈ uIoc (0 : ℝ) 1,
    |deriv e (ξ + s * (ζ - ξ))| ≤ 1

/-- Pointwise bounds on the actual segment imply the two secant margin inputs
used by `denominator_margins`. This is the analytic-to-algebraic adapter. -/
theorem derivative_margins
    {P : Plane → ℝ} {w e : ℝ → ℝ} {ξ ζ H : ℝ}
    (hm : DerivativeMargins P e H (source ξ (e ξ)) (source ζ (w ζ)) ξ ζ) :
    |H * partialAverage P (source ξ (e ξ)) (source ζ (w ζ)) ((1, 0) : Plane)| ≤ (1 : ℝ) / 4 ∧
      |H * partialAverage P (source ξ (e ξ)) (source ζ (w ζ)) ((0, 1) : Plane) *
          graphAverage e ξ ζ| ≤ (1 : ℝ) / 4 := by
  let x : Plane := source ξ (e ξ)
  let y : Plane := source ζ (w ζ)
  have hpz : |H * partialAverage P x y ((1, 0) : Plane)| ≤ (1 : ℝ) / 4 := by
    unfold partialAverage
    rw [← intervalIntegral.integral_const_mul]
    have hnorm : ‖∫ s in (0 : ℝ)..1,
        H * (fderiv ℝ P (segmentPoint x y s)) ((1, 0) : Plane)‖ ≤
        (1 : ℝ) / 4 * |(1 : ℝ) - 0| := by
      apply (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s : ℝ =>
        H * (fderiv ℝ P (segmentPoint x y s)) ((1, 0) : Plane)))
      intro s hs
      simpa [Real.norm_eq_abs] using hm.pz s hs
    simpa [Real.norm_eq_abs] using hnorm
  have hpv : |H * partialAverage P x y ((0, 1) : Plane)| ≤ (1 : ℝ) / 4 := by
    unfold partialAverage
    rw [← intervalIntegral.integral_const_mul]
    have hnorm : ‖∫ s in (0 : ℝ)..1,
        H * (fderiv ℝ P (segmentPoint x y s)) ((0, 1) : Plane)‖ ≤
        (1 : ℝ) / 4 * |(1 : ℝ) - 0| := by
      apply (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s : ℝ =>
        H * (fderiv ℝ P (segmentPoint x y s)) ((0, 1) : Plane)))
      intro s hs
      simpa [Real.norm_eq_abs] using hm.pv s hs
    simpa [Real.norm_eq_abs] using hnorm
  have hes : |graphAverage e ξ ζ| ≤ 1 := by
    unfold graphAverage
    have hnorm : ‖∫ s in (0 : ℝ)..1,
        deriv e (ξ + s * (ζ - ξ))‖ ≤ (1 : ℝ) * |(1 : ℝ) - 0| := by
      apply (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s : ℝ =>
        deriv e (ξ + s * (ζ - ξ))))
      intro s hs
      simpa [Real.norm_eq_abs] using hm.graph s hs
    simpa [Real.norm_eq_abs] using hnorm
  constructor
  · simpa [x, y] using hpz
  · rw [abs_mul]
    exact (mul_le_mul hpv hes (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- The derivative-bound adapter discharges the exact two denominator margins
for the same averaged coefficients used by secantData_of_c1. -/
theorem derivative_denominator_margins
    {P : Plane → ℝ} {w e : ℝ → ℝ} {ξ ζ H : ℝ}
    (hm : DerivativeMargins P e H (source ξ (e ξ)) (source ζ (w ζ)) ξ ζ) :
    (3 : ℝ) / 4 ≤ 1 - H *
        partialAverage P (source ξ (e ξ)) (source ζ (w ζ)) ((1, 0) : Plane) ∧
      (2 : ℝ) / 3 ≤ 1 - H *
        (partialAverage P (source ξ (e ξ)) (source ζ (w ζ)) ((0, 1) : Plane) /
          (1 - H * partialAverage P (source ξ (e ξ)) (source ζ (w ζ)) ((1, 0) : Plane))) *
        graphAverage e ξ ζ := by
  obtain ⟨hpz, hpves⟩ := derivative_margins hm
  exact denominator_margins hpz hpves

/-- One contained C¹ cell feeds the exact A02 recurrence. Monotonicity,
endpoint selection, and the target/invariance witnesses remain explicit inputs. -/
theorem common_target_cell_of_c1
    {P V : Plane → ℝ} {w e : ℝ → ℝ} {D : Set Plane} {I : Set ℝ}
    {ξ ζ t H : ℝ}
    (h : C1Cell P V e D I) (hξ : ξ ∈ I) (hζ : ζ ∈ I)
    (hx : source ξ (e ξ) ∈ D) (hy : source ζ (w ζ) ∈ D)
    (hm : DerivativeMargins P e H (source ξ (e ξ)) (source ζ (w ζ)) ξ ζ)
    (target : (targetMap H P V (source ζ (w ζ))).1 = t ∧
      (targetMap H P V (source ξ (e ξ))).1 = t)
    (invariant : w t = V (source ζ (w ζ))) :
    w t - e t =
      multiplier H
        (partialAverage P (source ξ (e ξ)) (source ζ (w ζ)) ((1, 0) : Plane))
        (partialAverage P (source ξ (e ξ)) (source ζ (w ζ)) ((0, 1) : Plane))
        (partialAverage V (source ξ (e ξ)) (source ζ (w ζ)) ((1, 0) : Plane))
        (partialAverage V (source ξ (e ξ)) (source ζ (w ζ)) ((0, 1) : Plane))
        (graphAverage e ξ ζ) * (w ζ - e ζ) +
      residual V e ξ t := by
  have hs := secantData_of_c1 h hξ hζ hx hy
  obtain ⟨hd₁, hd₂⟩ := derivative_denominator_margins hm
  exact common_target_cell hs target invariant
    (ne_of_gt (lt_of_lt_of_le (by norm_num) hd₁))
    (ne_of_gt (lt_of_lt_of_le (by norm_num) hd₂))

end
end RKPilot.SmallStep.CommonTarget
