module
public import RKPilot.GeneralTableau.NormalColumn
import all RKPilot.GeneralTableau.Field

/-! Uniform first variations of the physical rates in state and frozen parameters. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section
variable {ρ Ω : Radii} {G : Set (Data ρ)}

/-- Arguments are grouped as physical state and physical parameters (ε,λ). -/
def physicalRates (J : Data ρ) (z : Plane × Plane) : Plane := parts J z.2.1 z.2.2 z.1

private def insertCoords : (Plane × Plane) →L[ℝ] C4 :=
  ContinuousLinearMap.pi ![
    Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.fst ℝ Plane Plane)),
    Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.fst ℝ Plane Plane)),
    Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ Plane Plane)),
    Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ Plane Plane))]

private theorem insert_eq (z : Plane × Plane) : insertCoords z = coords z.1 z.2.1 z.2.2 := by
  ext i; fin_cases i <;> rfl

private theorem insert_bound (z : Plane × Plane) : ‖insertCoords z‖ ≤ ‖z‖ := by
  rw [insert_eq]
  exact coords_le (norm_fst_le z) ((norm_fst_le z.2).trans (norm_snd_le z))
    ((norm_snd_le z.2).trans (norm_snd_le z))

private def extractRe : (ℂ × ℂ) →L[ℝ] Plane :=
  (Complex.reCLM.comp (.fst ℝ ℂ ℂ)).prod (Complex.reCLM.comp (.snd ℝ ℂ ℂ))

private theorem extract_bound (z : ℂ × ℂ) : ‖extractRe z‖ ≤ ‖z‖ :=
  norm_prod_le_iff.mpr ⟨(Complex.abs_re_le_norm _).trans (norm_fst_le z),
                         (Complex.abs_re_le_norm _).trans (norm_snd_le z)⟩

private def complexParts (J : Data ρ) (z : C4) := ((rates J z).1-z 1,(rates J z).2)

private theorem physical_repr (J : Data ρ) :
    physicalRates J = extractRe ∘ complexParts J ∘ insertCoords := by
  funext z
  simp only [physicalRates,rates_real,Function.comp_apply,insert_eq]
  rfl

/-- Cauchy's estimate on an inner ball with an explicit amount of room. -/
private theorem derivative_on_inner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : C4 → E} {a e M : ℝ} (he : 0 < e)
    (reg : ∀ z, ‖z‖ ≤ a+e → DifferentiableAt ℂ f z)
    (size : ∀ z, ‖z‖ ≤ a+e → ‖f z‖ ≤ M) {z : C4} (hz : ‖z‖ ≤ a) :
    ‖fderiv ℂ f z‖ ≤ 2*M/e := by
  have inside {u : C4} (hu : u ∈ ball z e) : ‖u‖ ≤ a+e := by
    rw [mem_ball,dist_eq_norm] at hu
    linarith [norm_le_norm_sub_add u z]
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball
    (fun u hu => (reg u (inside hu)).differentiableWithinAt) _ he
  intro u hu
  rw [mem_closedBall,dist_eq_norm]
  exact (norm_sub_le ..).trans (by linarith [size u (inside hu),size z (by linarith)])

/-- The derivative in all four real arguments varies uniformly over the data class.
The inner radius leaves room for two Cauchy estimates in the given holomorphic domain. -/
theorem uniform_rate_derivative (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    {d K η : ℝ} (box : FieldBox Ω ρ G d K η) :
    ∃ D ≥ (1:ℝ), ∀ J ∈ G,
      (∀ z, ‖z‖ ≤ d → ContDiffAt ℝ ω (physicalRates J) z) ∧
      (∀ z, ‖z‖ < d → ‖fderiv ℝ (physicalRates J) z‖ ≤ K) ∧
      ∀ z u, ‖z‖ ≤ 3*d/4 → ‖u‖ ≤ 3*d/4 →
        ‖fderiv ℝ (physicalRates J) z-fderiv ℝ (physicalRates J) u‖ ≤ D*‖z-u‖ := by
  have dp := box.radius_pos
  have inc : closedBall (0:C4) d ⊆ disc ρ := fun z hz i =>
    (box.contained z (by simpa using hz) i).trans (hΩ i).2
  obtain ⟨M,m1,bound⟩ := rates_bounded hn inc
  let e := d/8
  have ep : 0 < e := by dsimp [e]; positivity
  let P := 2*(M+d)/e
  let D := 2*P/e
  have Dp : 0 ≤ D := by dsimp [D,P]; positivity
  refine ⟨max 1 D,le_max_left ..,?_⟩
  intro J hJ
  let f := complexParts J
  have reg {z : C4} (hz : ‖z‖ ≤ d) : AnalyticAt ℂ f z := by
    have h := (rates_analytic hn hJ (inc (by simpa using hz))).contDiffAt (n := ω)
    exact ((h.fst.sub (contDiffAt_apply ℂ (fun _ : Fin 4 => ℂ) 1 z)).prodMk h.snd).analyticAt
  have diff {z : Plane × Plane} (hz : ‖z‖ ≤ d) :
      ContDiffAt ℝ ω (physicalRates J) z := by
    rw [physical_repr]
    exact extractRe.contDiff.contDiffAt.comp z
      ((show AnalyticAt ℝ f (insertCoords z) from (reg ((insert_bound z).trans hz)).restrictScalars).contDiffAt.comp z
        insertCoords.contDiff.contDiffAt)
  have fder {z : Plane × Plane} (hz : ‖z‖ ≤ d) :
      fderiv ℝ (physicalRates J) z =
        extractRe.comp (((fderiv ℂ f (insertCoords z)).restrictScalars ℝ).comp insertCoords) := by
    rw [physical_repr]
    exact (extractRe.hasFDerivAt.comp z
      ((((reg ((insert_bound z).trans hz)).differentiableAt.hasFDerivAt).restrictScalars ℝ).comp z
        insertCoords.hasFDerivAt)).fderiv
  refine ⟨fun _ hz => diff hz,?_,?_⟩
  · intro z hz
    apply norm_fderiv_le_of_lip' ℝ (by linarith [box.bound_one])
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with u hu
    change ‖parts J _ _ _ - parts J _ _ _‖ ≤ _
    have h := box.lipschitz J hJ u.1 z.1 u.2.1 z.2.1 u.2.2 z.2.2
      (by rw [← insert_eq u]; exact (insert_bound u).trans hu.le)
      (by rw [← insert_eq z]; exact (insert_bound z).trans hz.le)
    rw [← insert_eq u,← insert_eq z,← map_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_left (insert_bound _) (by linarith [box.bound_one]))
  · have size {z : C4} (hz : ‖z‖ ≤ d) : ‖f z‖ ≤ M+d := by
      have b := bound J hJ z (by simpa using hz)
      exact norm_prod_le_iff.mpr ⟨(norm_sub_le ..).trans
        (add_le_add ((norm_fst_le _).trans b) ((norm_le_pi_norm z 1).trans hz)),
        ((norm_snd_le _).trans b).trans (by linarith)⟩
    have db {z : C4} (hz : ‖z‖ ≤ 7*d/8) : ‖fderiv ℂ f z‖ ≤ P :=
      derivative_on_inner ep (fun _ hu => (reg (by dsimp [e] at hu; linarith)).differentiableAt)
        (fun _ hu => size (by dsimp [e] at hu; linarith)) hz
    have ddb {z : C4} (hz : ‖z‖ ≤ 3*d/4) : ‖fderiv ℂ (fderiv ℂ f) z‖ ≤ D :=
      derivative_on_inner ep (fun _ hu => (reg (by dsimp [e] at hu; linarith)).fderiv.differentiableAt)
        (fun _ hu => db (by dsimp [e] at hu; linarith)) hz
    intro z u hz hu
    have lip := (convex_closedBall (0:C4) (3*d/4)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
      (fun y hy => (reg (by rw [mem_closedBall,dist_zero_right] at hy; linarith)).fderiv.differentiableAt)
      (fun y hy => ddb (by simpa using hy))
      (x := insertCoords u) (y := insertCoords z) (by simpa using (insert_bound u).trans hu)
      (by simpa using (insert_bound z).trans hz)
    rw [← map_sub] at lip
    rw [fder (by linarith : ‖z‖ ≤ d),fder (by linarith : ‖u‖ ≤ d)]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro b
    change ‖extractRe (fderiv ℂ f (insertCoords z) (insertCoords b))-extractRe (fderiv ℂ f (insertCoords u) (insertCoords b))‖ ≤ _
    rw [← map_sub]
    apply (extract_bound _).trans
    apply ((fderiv ℂ f (insertCoords z)-fderiv ℂ f (insertCoords u)).le_opNorm _).trans
    exact mul_le_mul (lip.trans (mul_le_mul (le_max_right ..) (insert_bound _) (norm_nonneg _)
      (le_trans Dp (le_max_right ..)))) (insert_bound b) (norm_nonneg _) (by positivity)

end
end RKPilot.SmallStep.CompactFold
