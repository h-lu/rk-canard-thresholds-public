module
public import RKPilot.GeneralTableau.DotMatchedFittedFamily
public import RKPilot.GeneralTableau.MatchedCollarCoefficient
import all RKPilot.GeneralTableau.MatchedCollarCoefficient
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings AdmissionJets
open CommonCompletion ActualDetuningReadback ActualGluedWingReadback
open FlowLimit EnhancedFlow NumericRoot NumericRoot.Sharp MatchedCollar
open scoped ContDiff Topology
noncomputable section


/-! The actual chart already bounds the slope by δ/8. Use it in the
normal damping estimate from MatchedCollarCoefficient, without changing
the critical graph or tracing a second reference. -/
set_option maxHeartbeats 1100000 in
theorem fitted_damping {ρ Ω : Radii} {G : Set (Data ρ)}
    {b Kb D_phys B r : ℝ}
    {U : Uniform} {φ_s : Data ρ → ℝ → ℝ} {Sf : Plane → ℝ}
    (box : FieldBox Ω ρ G b Kb (1 / 128))
    (valid : U.valid)
    (h5δ_b : 5 * U.δ / 2 < b / 2)
    (hD1 : 1 ≤ D_phys) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hrB : r^2 * (B + 1) ≤ b / 8)
    (hrL : r^2 * (max |U.Llo - 1| |U.Lhi + 1| + 1) ≤ b / 8)
    (hr_δ : r^2 * (2 * B + D_phys) ≤ U.δ / 8)
    {J : Data ρ} (hJ : J ∈ G)
    (hφ : ∀ x, |x| ≤ 3 * U.δ → |φ_s J x| ≤ b / 4 ∧ ContDiffAt ℝ ω (φ_s J) x)
    (hφ_slope : ∀ x, |x| < 3 * U.δ → |deriv (φ_s J) x - 2 * x| ≤ U.δ/8)
    (hphys : ∀ q : Plane × Plane, ‖q‖ ≤ b / 2 → JetBound (𝕜 := ℝ) 7 D_phys (physicalRates J) q)
    (hSf : boundedJointJet 6 B Sf)
    (w : Wing) {z : Plane} (hz_rect : z ∈ chartRectangle U) (hz_near : nearCollar U.δ w z.1) :
    U.δ / 2 ≤ collarDampingCoeff J (φ_s J) Sf w r z := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (by
    simpa only [norm_iteratedFDeriv_zero] using hSf.2 z 0 (by decide))
  have hr2_le1 : r^2 ≤ 1 := pow_le_one₀ hr0.le hr1
  have hz_abs : |z.1| ≤ 5 * U.δ / 2 := abs_le.mpr hz_rect.1
  have hz_lt : |z.1| < 3 * U.δ := by linarith only [hz_abs,valid.1]
  have h_slope_dev : |deriv (φ_s J) z.1 - 2 * z.1| ≤ (3 / 16) * U.δ := by
    linarith only [hφ_slope z.1 hz_lt,valid.1]
  have hw_deriv : w.sign * deriv (φ_s J) z.1 ≤ -(11 / 16) * U.δ := by
    have hsign1 : |w.sign| = 1 := by cases w <;> simp [Wing.sign]
    have h1 : |w.sign * (deriv (φ_s J) z.1 - 2 * z.1)| ≤ (3 / 16) * U.δ := by
      rw [abs_mul, hsign1, one_mul]; exact h_slope_dev
    have h2 : w.sign * (2 * z.1) ≤ -(7 / 8) * U.δ := by
      have := hz_near.2
      linarith
    have h3 := (abs_le.mp h1).2
    linarith
  have hSf0 : |Sf z| ≤ B := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hSf.2 z 0 (by decide)
  have hSf1 : |fderiv ℝ Sf z (1, 0)| ≤ B := by
    have h10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have hfd : ‖fderiv ℝ Sf z‖ ≤ B := by
      rw [← norm_iteratedFDeriv_one]; exact hSf.2 z 1 (by decide)
    exact (Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hfd h10 (norm_nonneg _) hB0).trans_eq (mul_one _))
  have hz2_abs : |z.2| ≤ max |U.Llo - 1| |U.Lhi + 1| :=
    abs_le.mpr ⟨by linarith [hz_rect.2.1, neg_abs_le (U.Llo - 1), le_max_left |U.Llo - 1| |U.Lhi + 1|],
      by linarith [hz_rect.2.2, le_abs_self (U.Lhi + 1), le_max_right |U.Llo - 1| |U.Lhi + 1|]⟩
  have hr2_b8 : r^2 ≤ b / 8 :=
    (le_mul_of_one_le_right (sq_nonneg r) (by linarith [hB0])).trans hrB
  have hr2L_b8 : |r^2 * z.2| ≤ b / 8 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left (hz2_abs.trans (by linarith)) (sq_nonneg r)).trans hrL
  have hr2Sf_b8 : |r^2 * Sf z| ≤ b / 8 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left (hSf0.trans (by linarith)) (sq_nonneg r)).trans hrB
  let y_pt : Plane := (z.1, φ_s J z.1 + r^2 * Sf z)
  have hy_pt_b : ‖y_pt‖ < b / 2 := by
    rw [Prod.norm_def, max_lt_iff]
    refine ⟨hz_abs.trans_lt h5δ_b, ?_⟩
    exact (abs_add_le _ _).trans_lt (by linarith [(hφ z.1 hz_lt.le).1, hr2Sf_b8, box.radius_pos])
  have harg_b : ‖(y_pt, (r^2, r^2 * z.2))‖ ≤ b / 2 := by
    rw [norm_prod_le_iff]
    refine ⟨hy_pt_b.le, norm_prod_le_iff.mpr ⟨?_, hr2L_b8.trans (by linarith [box.radius_pos])⟩⟩
    change |r^2| ≤ b / 2
    rw [abs_of_nonneg (sq_nonneg r)]
    linarith [box.radius_pos]
  have hphys_pt := hphys (y_pt, (r^2, r^2 * z.2)) harg_b
  have hVamb_reg : ContDiffAt ℝ 2 (Vamb J r) (y_pt, r^2 * z.2) :=
    (Vamb_contDiffAt_of_phys hphys_pt.regular).of_le (by decide)
  have hy_diff : DifferentiableAt ℝ (fun y => (parts J (r^2) (r^2 * z.2) (z.1, y)).1) y_pt.2 := by
    have harg_y : ContDiffAt ℝ 1 (fun y : ℝ => ((z.1, y), (r^2, r^2 * z.2))) y_pt.2 :=
      (contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt.comp y_pt.2
      ((hphys_pt.regular.of_le (by decide : (1 : ℕ∞ω) ≤ ω)).comp y_pt.2 harg_y)).differentiableAt (by decide)
  have hfast := fast_vertical box (by norm_num) hJ (z := y_pt)
    (hy_pt_b.trans (by linarith [box.radius_pos]))
    (by rw [abs_of_nonneg (sq_nonneg r)]; linarith [box.radius_pos])
    (hr2L_b8.trans (by linarith [box.radius_pos])) hy_diff
  have hvd1_eq : (collarVerticalDeriv J (φ_s J) Sf r z).1 =
      deriv (fun y => (parts J (r^2) (r^2 * z.2) (z.1, y)).1) y_pt.2 := by
    have hline : HasDerivAt (fun y => (Vamb J r ((z.1, y), r^2 * z.2)).1)
        (collarVerticalDeriv J (φ_s J) Sf r z).1 y_pt.2 := by
      have df := (hVamb_reg.differentiableAt (by decide)).hasFDerivAt
      have dh : HasDerivAt (fun y : ℝ => ((z.1, y), r^2 * z.2)) (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) y_pt.2 :=
        ((hasDerivAt_const y_pt.2 z.1).prodMk (hasDerivAt_id y_pt.2)).prodMk (hasDerivAt_const y_pt.2 (r^2 * z.2))
      exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y_pt.2 (df.comp_hasDerivAt y_pt.2 dh)
    have hfn : (fun y => (Vamb J r ((z.1, y), r^2 * z.2)).1) =
        fun y => (parts J (r^2) (r^2 * z.2) (z.1, y)).1 := funext fun y => rfl
    rw [← hfn]
    exact hline.deriv.symm
  have hvd2_eq : (collarVerticalDeriv J (φ_s J) Sf r z).2 =
      r^2 * (fderiv ℝ (physicalRates J) (y_pt, (r^2, r^2 * z.2)) (((0, 1), 0) : Plane × Plane)).2 := by
    have hline1 : HasDerivAt (fun y => (Vamb J r ((z.1, y), r^2 * z.2)).2)
        (collarVerticalDeriv J (φ_s J) Sf r z).2 y_pt.2 := by
      have df := (hVamb_reg.differentiableAt (by decide)).hasFDerivAt
      have dh : HasDerivAt (fun y : ℝ => ((z.1, y), r^2 * z.2)) (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) y_pt.2 :=
        ((hasDerivAt_const y_pt.2 z.1).prodMk (hasDerivAt_id y_pt.2)).prodMk (hasDerivAt_const y_pt.2 (r^2 * z.2))
      exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y_pt.2 (df.comp_hasDerivAt y_pt.2 dh)
    have hline2 : HasDerivAt (fun y => r^2 * (physicalRates J ((z.1, y), (r^2, r^2 * z.2))).2)
        (r^2 * (fderiv ℝ (physicalRates J) (y_pt, (r^2, r^2 * z.2)) (((0, 1), 0) : Plane × Plane)).2) y_pt.2 := by
      have df := (hphys_pt.regular.differentiableAt (by decide)).hasFDerivAt
      have dh : HasDerivAt (fun y : ℝ => ((z.1, y), (r^2, r^2 * z.2))) (((0 : ℝ), (1 : ℝ)), (0 : Plane)) y_pt.2 :=
        ((hasDerivAt_const y_pt.2 z.1).prodMk (hasDerivAt_id y_pt.2)).prodMk (hasDerivAt_const y_pt.2 (r^2, r^2 * z.2))
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y_pt.2
        (df.comp_hasDerivAt y_pt.2 dh)).const_mul (r^2)
    have hfn : (fun y => (Vamb J r ((z.1, y), r^2 * z.2)).2) =
        fun y => r^2 * (physicalRates J ((z.1, y), (r^2, r^2 * z.2))).2 :=
      funext fun y => rfl
    rw [hfn] at hline1
    exact hline1.unique hline2
  have hvd1_lo : -(129 / 128 : ℝ) ≤ (collarVerticalDeriv J (φ_s J) Sf r z).1 := by
    rw [hvd1_eq]; linarith [(abs_le.mp hfast).1]
  have hvd1_hi : (collarVerticalDeriv J (φ_s J) Sf r z).1 ≤ -(127 / 128 : ℝ) := by
    rw [hvd1_eq]; linarith [(abs_le.mp hfast).2]
  have hvd1_abs : |(collarVerticalDeriv J (φ_s J) Sf r z).1| ≤ 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hvd2_abs : |(collarVerticalDeriv J (φ_s J) Sf r z).2| ≤ r^2 * D_phys := by
    rw [hvd2_eq, abs_mul, abs_of_nonneg (sq_nonneg r)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
    have h010 : ‖(((0 : ℝ), (1 : ℝ)), (0 : Plane))‖ ≤ 1 := by simp [Prod.norm_def]
    have hfd : ‖fderiv ℝ (physicalRates J) (y_pt, (r^2, r^2 * z.2))‖ ≤ D_phys := by
      rw [← norm_iteratedFDeriv_one]; exact hphys_pt.bound 1 (by decide)
    have hD0 : 0 ≤ D_phys := zero_le_one.trans hD1
    exact (norm_snd_le _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hfd h010 (norm_nonneg _) hD0).trans_eq (mul_one _)))
  have hmain : (165 / 256 : ℝ) * U.δ ≤ w.sign * deriv (φ_s J) z.1 * (collarVerticalDeriv J (φ_s J) Sf r z).1 := by
    have hn1 : 0 ≤ -(w.sign * deriv (φ_s J) z.1) - (11 / 16) * U.δ := by linarith
    have hn2 : 0 ≤ -(collarVerticalDeriv J (φ_s J) Sf r z).1 - (127 / 128) := by linarith
    nlinarith [mul_nonneg hn1 hn2, valid.1]
  have herr1 : |w.sign * (r^2 * fderiv ℝ Sf z (1, 0) * (collarVerticalDeriv J (φ_s J) Sf r z).1)| ≤ 2 * r^2 * B := by
    have hsign1 : |w.sign| = 1 := by cases w <;> simp [Wing.sign]
    rw [abs_mul, hsign1, one_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r)]
    calc r^2 * |fderiv ℝ Sf z (1, 0)| * |(collarVerticalDeriv J (φ_s J) Sf r z).1|
        ≤ r^2 * B * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hSf1 (sq_nonneg r)) hvd1_abs (abs_nonneg _) (by positivity)
      _ = 2 * r^2 * B := by ring
  have herr2 : |w.sign * (collarVerticalDeriv J (φ_s J) Sf r z).2| ≤ r^2 * D_phys := by
    have hsign1 : |w.sign| = 1 := by cases w <;> simp [Wing.sign]
    rw [abs_mul, hsign1, one_mul]
    exact hvd2_abs
  have heq_damp : collarDampingCoeff J (φ_s J) Sf w r z =
      w.sign * deriv (φ_s J) z.1 * (collarVerticalDeriv J (φ_s J) Sf r z).1 +
      w.sign * (r^2 * fderiv ℝ Sf z (1, 0) * (collarVerticalDeriv J (φ_s J) Sf r z).1) -
      w.sign * (collarVerticalDeriv J (φ_s J) Sf r z).2 := by
    dsimp [collarDampingCoeff, collarGraphSlope]
    ring
  rw [heq_damp]
  linarith [(abs_le.mp herr1).1, (abs_le.mp herr2).2, hr_δ, valid.1]


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
