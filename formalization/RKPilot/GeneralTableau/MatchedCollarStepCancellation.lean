module
public import RKPilot.GeneralTableau.MatchedCollarDefect
public import RKPilot.GeneralTableau.MatchedCollarResolvent
import all RKPilot.GeneralTableau.StageMap

/-! Real-stage vertical perturbation estimate and exact `O(h^3 r^4)` one-step
defect cancellation on both wings for `m_corr u := S.paste U.δ w u L + h^2 * r^4 * U_corr (u, L)`. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar
open Set Filter Metric Physical ReferenceJets AdmissionJets
open scoped ContDiff Topology BigOperators
noncomputable section

section VerticalPerturbation

theorem real_stage_vertical_perturbation {n : ℕ} {T : Table n} {V : Plane → Plane}
    {d K B_tab H : ℝ} (hT : orderTwo T) (hd : 0 < d) (hK : 1 ≤ K) (hBt1 : 1 ≤ B_tab)
    (hH : 0 < H) (row : A06.RowBound T.1 B_tab) (wt : ∑ i, |T.2.1 i| ≤ B_tab)
    (hreg_V : ∀ u, ‖u‖ ≤ d → ContDiffAt ℝ ω V u)
    (hjet_V : ∀ u, ‖u‖ ≤ d → JetBound (𝕜 := ℝ) 4 K V u)
    (small_st : 2 * H * B_tab * K ≤ 1 / 2)
    {q₀ q₁ : Plane} (hq₀ : ‖q₀‖ ≤ d / 2)
    (s₀ : StagePath T V d (2 * H) B_tab q₀) (s₁ : StagePath T V d (2 * H) B_tab q₁)
    {τ : ℝ} (hτ : τ ∈ Icc (-H) H) :
    ‖s₁.stages τ - s₀.stages τ‖ ≤ 2 * ‖q₁ - q₀‖ ∧
    (∀ i, ‖(s₁.stages τ i - s₀.stages τ i) - (q₁ - q₀)‖ ≤ 2 * B_tab * K * |τ| * ‖q₁ - q₀‖) ∧
    ‖s₁.out τ - s₀.out τ - (q₁ - q₀) - τ • fderiv ℝ V q₀ (q₁ - q₀)‖ ≤
      (6 * B_tab^2 * K^2) * |τ|^2 * ‖q₁ - q₀‖ + (4 * B_tab * K) * |τ| * ‖q₁ - q₀‖^2 := by
  have hK0 : 0 ≤ K := by linarith
  have hB0 : 0 ≤ B_tab := by linarith
  have hτ_H : |τ| ≤ H := abs_le.mpr hτ
  have hτ_2H : |τ| ≤ 2 * H := hτ_H.trans (by linarith [hH])
  have hV_bd : ∀ u, ‖u‖ ≤ d → ‖V u‖ ≤ K := fun u hu => by
    simpa only [norm_iteratedFDeriv_zero] using (hjet_V u hu).2 0 (by decide)
  have hV_lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u - V v‖ ≤ K * ‖u - v‖ := fun u v hu hv => by
    have hconv : Convex ℝ (closedBall (0 : Plane) d) := convex_closedBall 0 d
    exact hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hreg_V z (mem_closedBall_zero_iff.mp hz)).differentiableAt (by decide))
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact (hjet_V z (mem_closedBall_zero_iff.mp hz)).2 1 (by decide))
      (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
  have hDf_lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖fderiv ℝ V v - fderiv ℝ V u‖ ≤ K * ‖v - u‖ := fun u v hu hv => by
    have hconv : Convex ℝ (closedBall (0 : Plane) d) := convex_closedBall 0 d
    exact hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hreg_V z (mem_closedBall_zero_iff.mp hz)).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
      (fun z hz => by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact (hjet_V z (mem_closedBall_zero_iff.mp hz)).2 2 (by decide))
      (mem_closedBall_zero_iff.mpr hu) (mem_closedBall_zero_iff.mpr hv)
  have hS0_in (i : Fin n) : ‖s₀.stages τ i‖ ≤ d :=
    (norm_le_pi_norm (s₀.stages τ) i).trans (s₀.inside τ hτ_2H).le
  have hS1_in (i : Fin n) : ‖s₁.stages τ i‖ ≤ d :=
    (norm_le_pi_norm (s₁.stages τ) i).trans (s₁.inside τ hτ_2H).le
  have hrow_diff (i : Fin n) :
      (s₁.stages τ i - s₀.stages τ i) - (q₁ - q₀) =
        τ • ∑ j, T.1 i j • (V (s₁.stages τ j) - V (s₀.stages τ j)) := by
    have r1 := s₁.rows τ hτ_2H i
    have r0 := s₀.rows τ hτ_2H i
    rw [r1, r0]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  have hsum_A_bd (i : Fin n) :
      ‖∑ j, T.1 i j • (V (s₁.stages τ j) - V (s₀.stages τ j))‖ ≤
        B_tab * (K * ‖s₁.stages τ - s₀.stages τ‖) := by
    calc ‖∑ j, T.1 i j • (V (s₁.stages τ j) - V (s₀.stages τ j))‖
        ≤ ∑ j, ‖T.1 i j • (V (s₁.stages τ j) - V (s₀.stages τ j))‖ := norm_sum_le _ _
      _ = ∑ j, |T.1 i j| * ‖V (s₁.stages τ j) - V (s₀.stages τ j)‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j, |T.1 i j| * (K * ‖s₁.stages τ - s₀.stages τ‖) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact (hV_lip _ _ (hS1_in j) (hS0_in j)).trans
            (mul_le_mul_of_nonneg_left (norm_le_pi_norm (s₁.stages τ - s₀.stages τ) j) hK0)
      _ = (∑ j, |T.1 i j|) * (K * ‖s₁.stages τ - s₀.stages τ‖) := (Finset.sum_mul ..).symm
      _ ≤ B_tab * (K * ‖s₁.stages τ - s₀.stages τ‖) :=
          mul_le_mul_of_nonneg_right (row i) (mul_nonneg hK0 (norm_nonneg _))
  have h_sup : ‖s₁.stages τ - s₀.stages τ‖ ≤ 2 * ‖q₁ - q₀‖ := by
    have hτBK : |τ| * B_tab * K ≤ 1 / 2 := by
      have : |τ| * B_tab * K ≤ 2 * H * B_tab * K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ_2H hB0) hK0
      exact this.trans small_st
    have h_each : ∀ i, ‖(s₁.stages τ - s₀.stages τ) i‖ ≤ ‖q₁ - q₀‖ + (1 / 2) * ‖s₁.stages τ - s₀.stages τ‖ := by
      intro i
      change ‖s₁.stages τ i - s₀.stages τ i‖ ≤ _
      have heq : s₁.stages τ i - s₀.stages τ i =
          (q₁ - q₀) + ((s₁.stages τ i - s₀.stages τ i) - (q₁ - q₀)) := by abel
      rw [heq, hrow_diff i]
      have h2 : ‖τ • ∑ j, T.1 i j • (V (s₁.stages τ j) - V (s₀.stages τ j))‖ ≤
          (1 / 2) * ‖s₁.stages τ - s₀.stages τ‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |τ| * ‖∑ j, T.1 i j • (V (s₁.stages τ j) - V (s₀.stages τ j))‖
            ≤ |τ| * (B_tab * (K * ‖s₁.stages τ - s₀.stages τ‖)) :=
              mul_le_mul_of_nonneg_left (hsum_A_bd i) (abs_nonneg τ)
          _ = (|τ| * B_tab * K) * ‖s₁.stages τ - s₀.stages τ‖ := by ring
          _ ≤ (1 / 2) * ‖s₁.stages τ - s₀.stages τ‖ := mul_le_mul_of_nonneg_right hτBK (norm_nonneg _)
      exact (norm_add_le ..).trans (add_le_add le_rfl h2)
    have h_pi : ‖s₁.stages τ - s₀.stages τ‖ ≤ ‖q₁ - q₀‖ + (1 / 2) * ‖s₁.stages τ - s₀.stages τ‖ :=
      (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)))).mpr h_each
    linarith
  have h_dev (i : Fin n) : ‖(s₁.stages τ i - s₀.stages τ i) - (q₁ - q₀)‖ ≤ 2 * B_tab * K * |τ| * ‖q₁ - q₀‖ := by
    rw [hrow_diff i, norm_smul, Real.norm_eq_abs]
    calc |τ| * ‖∑ j, T.1 i j • (V (s₁.stages τ j) - V (s₀.stages τ j))‖
        ≤ |τ| * (B_tab * (K * ‖s₁.stages τ - s₀.stages τ‖)) :=
          mul_le_mul_of_nonneg_left (hsum_A_bd i) (abs_nonneg τ)
      _ ≤ |τ| * (B_tab * (K * (2 * ‖q₁ - q₀‖))) := by gcongr
      _ = 2 * B_tab * K * |τ| * ‖q₁ - q₀‖ := by ring
  refine ⟨h_sup, h_dev, ?_⟩
  have hsum1 : (∑ i, T.2.1 i • fderiv ℝ V q₀ (q₁ - q₀)) = fderiv ℝ V q₀ (q₁ - q₀) := by
    rw [← Finset.sum_smul, hT.2.1, one_smul]
  have hout_diff : s₁.out τ - s₀.out τ - (q₁ - q₀) - τ • fderiv ℝ V q₀ (q₁ - q₀) =
      τ • ∑ i, T.2.1 i • (V (s₁.stages τ i) - V (s₀.stages τ i) - fderiv ℝ V q₀ (q₁ - q₀)) := by
    dsimp [StagePath.out, stepOutput]
    simp only [smul_sub, Finset.sum_sub_distrib, hsum1]
    abel
  have hterm_i (i : Fin n) :
      ‖V (s₁.stages τ i) - V (s₀.stages τ i) - fderiv ℝ V q₀ (q₁ - q₀)‖ ≤
        (6 * B_tab * K^2) * |τ| * ‖q₁ - q₀‖ + (4 * K) * ‖q₁ - q₀‖^2 := by
    have hsplit : V (s₁.stages τ i) - V (s₀.stages τ i) - fderiv ℝ V q₀ (q₁ - q₀) =
        (V (s₁.stages τ i) - V (s₀.stages τ i) - fderiv ℝ V (s₀.stages τ i) (s₁.stages τ i - s₀.stages τ i)) +
        (fderiv ℝ V (s₀.stages τ i) - fderiv ℝ V q₀) (s₁.stages τ i - s₀.stages τ i) +
        fderiv ℝ V q₀ ((s₁.stages τ i - s₀.stages τ i) - (q₁ - q₀)) := by
      simp only [sub_apply, map_sub]
      abel
    have hs_diff : ‖s₁.stages τ i - s₀.stages τ i‖ ≤ 2 * ‖q₁ - q₀‖ :=
      (norm_le_pi_norm (s₁.stages τ - s₀.stages τ) i).trans h_sup
    have ht1 : ‖V (s₁.stages τ i) - V (s₀.stages τ i) -
        fderiv ℝ V (s₀.stages τ i) (s₁.stages τ i - s₀.stages τ i)‖ ≤ 4 * K * ‖q₁ - q₀‖^2 := by
      have hconv : Convex ℝ (closedBall (0 : Plane) d) := convex_closedBall 0 d
      have hrem := NumericRoot.vector_quadratic_remainder (E := Plane) (F := Plane) hconv hK0
        (fun z hz => ((hreg_V z (mem_closedBall_zero_iff.mp hz)).differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt)
        (fun a ha b hb => hDf_lip a b (mem_closedBall_zero_iff.mp ha) (mem_closedBall_zero_iff.mp hb))
        (mem_closedBall_zero_iff.mpr (hS0_in i)) (mem_closedBall_zero_iff.mpr (hS1_in i))
      calc ‖V (s₁.stages τ i) - V (s₀.stages τ i) -
            fderiv ℝ V (s₀.stages τ i) (s₁.stages τ i - s₀.stages τ i)‖
          ≤ K * ‖s₁.stages τ i - s₀.stages τ i‖^2 := hrem
        _ ≤ K * (2 * ‖q₁ - q₀‖)^2 := by gcongr
        _ = 4 * K * ‖q₁ - q₀‖^2 := by ring
    have ht2 : ‖(fderiv ℝ V (s₀.stages τ i) - fderiv ℝ V q₀) (s₁.stages τ i - s₀.stages τ i)‖ ≤
        4 * B_tab * K^2 * |τ| * ‖q₁ - q₀‖ := by
      have hq0_in : ‖q₀‖ ≤ d := hq₀.trans (by linarith)
      have htr : ‖s₀.stages τ i - q₀‖ ≤ 2 * B_tab * K * |τ| := by
        have h1 := s₀.travel τ hτ_2H i
        have h2 : ‖V q₀‖ ≤ K := hV_bd q₀ hq0_in
        calc ‖s₀.stages τ i - q₀‖ ≤ 2 * B_tab * |τ| * ‖V q₀‖ := h1
          _ ≤ 2 * B_tab * |τ| * K := by gcongr
          _ = 2 * B_tab * K * |τ| := by ring
      calc ‖(fderiv ℝ V (s₀.stages τ i) - fderiv ℝ V q₀) (s₁.stages τ i - s₀.stages τ i)‖
          ≤ ‖fderiv ℝ V (s₀.stages τ i) - fderiv ℝ V q₀‖ * ‖s₁.stages τ i - s₀.stages τ i‖ :=
            ContinuousLinearMap.le_opNorm ..
        _ ≤ (K * ‖s₀.stages τ i - q₀‖) * ‖s₁.stages τ i - s₀.stages τ i‖ :=
            mul_le_mul_of_nonneg_right (hDf_lip q₀ (s₀.stages τ i) hq0_in (hS0_in i)) (norm_nonneg _)
        _ ≤ (K * (2 * B_tab * K * |τ|)) * (2 * ‖q₁ - q₀‖) := by gcongr
        _ = 4 * B_tab * K^2 * |τ| * ‖q₁ - q₀‖ := by ring
    have ht3 : ‖fderiv ℝ V q₀ ((s₁.stages τ i - s₀.stages τ i) - (q₁ - q₀))‖ ≤
        2 * B_tab * K^2 * |τ| * ‖q₁ - q₀‖ := by
      have hfd0 : ‖fderiv ℝ V q₀‖ ≤ K := by
        rw [← norm_iteratedFDeriv_one]
        exact (hjet_V q₀ (hq₀.trans (by linarith))).2 1 (by decide)
      calc ‖fderiv ℝ V q₀ ((s₁.stages τ i - s₀.stages τ i) - (q₁ - q₀))‖
          ≤ ‖fderiv ℝ V q₀‖ * ‖(s₁.stages τ i - s₀.stages τ i) - (q₁ - q₀)‖ :=
            ContinuousLinearMap.le_opNorm ..
        _ ≤ K * (2 * B_tab * K * |τ| * ‖q₁ - q₀‖) := mul_le_mul hfd0 (h_dev i) (norm_nonneg _) hK0
        _ = 2 * B_tab * K^2 * |τ| * ‖q₁ - q₀‖ := by ring
    have htri : ‖(V (s₁.stages τ i) - V (s₀.stages τ i) - fderiv ℝ V (s₀.stages τ i) (s₁.stages τ i - s₀.stages τ i)) +
        (fderiv ℝ V (s₀.stages τ i) - fderiv ℝ V q₀) (s₁.stages τ i - s₀.stages τ i) +
        fderiv ℝ V q₀ ((s₁.stages τ i - s₀.stages τ i) - (q₁ - q₀))‖ ≤
        ‖V (s₁.stages τ i) - V (s₀.stages τ i) - fderiv ℝ V (s₀.stages τ i) (s₁.stages τ i - s₀.stages τ i)‖ +
        ‖(fderiv ℝ V (s₀.stages τ i) - fderiv ℝ V q₀) (s₁.stages τ i - s₀.stages τ i)‖ +
        ‖fderiv ℝ V q₀ ((s₁.stages τ i - s₀.stages τ i) - (q₁ - q₀))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [hsplit]
    linarith [htri, ht1, ht2, ht3]
  rw [hout_diff, norm_smul, Real.norm_eq_abs]
  have hsum_out : ‖∑ i, T.2.1 i • (V (s₁.stages τ i) - V (s₀.stages τ i) - fderiv ℝ V q₀ (q₁ - q₀))‖ ≤
      B_tab * ((6 * B_tab * K^2) * |τ| * ‖q₁ - q₀‖ + (4 * K) * ‖q₁ - q₀‖^2) := by
    calc ‖∑ i, T.2.1 i • (V (s₁.stages τ i) - V (s₀.stages τ i) - fderiv ℝ V q₀ (q₁ - q₀))‖
        ≤ ∑ i, ‖T.2.1 i • (V (s₁.stages τ i) - V (s₀.stages τ i) - fderiv ℝ V q₀ (q₁ - q₀))‖ := norm_sum_le _ _
      _ = ∑ i, |T.2.1 i| * ‖V (s₁.stages τ i) - V (s₀.stages τ i) - fderiv ℝ V q₀ (q₁ - q₀)‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i, |T.2.1 i| * ((6 * B_tab * K^2) * |τ| * ‖q₁ - q₀‖ + (4 * K) * ‖q₁ - q₀‖^2) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hterm_i i) (abs_nonneg _)
      _ = (∑ i, |T.2.1 i|) * ((6 * B_tab * K^2) * |τ| * ‖q₁ - q₀‖ + (4 * K) * ‖q₁ - q₀‖^2) := (Finset.sum_mul ..).symm
      _ ≤ B_tab * ((6 * B_tab * K^2) * |τ| * ‖q₁ - q₀‖ + (4 * K) * ‖q₁ - q₀‖^2) :=
          mul_le_mul_of_nonneg_right wt (by positivity)
  calc |τ| * ‖∑ i, T.2.1 i • (V (s₁.stages τ i) - V (s₀.stages τ i) - fderiv ℝ V q₀ (q₁ - q₀))‖
      ≤ |τ| * (B_tab * ((6 * B_tab * K^2) * |τ| * ‖q₁ - q₀‖ + (4 * K) * ‖q₁ - q₀‖^2)) :=
        mul_le_mul_of_nonneg_left hsum_out (abs_nonneg τ)
    _ = (6 * B_tab^2 * K^2) * |τ|^2 * ‖q₁ - q₀‖ + (4 * B_tab * K) * |τ| * ‖q₁ - q₀‖^2 := by ring

end VerticalPerturbation

section StepCancellation

def collarCorrDefectBound (K B_tab H M_v M_vv P_φ B_gr DriftHi A_cub B_res : ℝ) : ℝ :=
  let C_raw := collarRawDefectBound K B_tab H M_v M_vv P_φ B_gr DriftHi A_cub
  let C_lip := collarStepStepLipBound K H M_v M_vv B_tab A_cub
  let C_pert₁ := 6 * B_tab^2 * K^2
  let C_pert₂ := 4 * B_tab * K
  let C_x := K * B_res + C_pert₁ * H * B_res + C_pert₂ * H^2 * B_res^2
  C_raw +
    (1 + (P_φ + B_gr)) * (C_pert₁ * B_res + C_pert₂ * H * B_res^2) +
    (P_φ + B_gr) * (C_x^2 * H^2 + (DriftHi + C_lip * H) * C_x) +
    B_res * (4 * DriftHi^2 + C_lip + C_x * H)

theorem collarCorrDefectBound_nonneg {K B_tab H M_v M_vv P_φ B_gr DriftHi A_cub B_res : ℝ}
    (hK : 0 ≤ K) (hBt : 0 ≤ B_tab) (hH : 0 ≤ H) (_hMv : 0 ≤ M_v) (hMvv : 0 ≤ M_vv)
    (hP : 0 ≤ P_φ) (hBgr : 0 ≤ B_gr) (hDr : 0 ≤ DriftHi) (hAc : 0 ≤ A_cub) (hBr : 0 ≤ B_res) :
    0 ≤ collarCorrDefectBound K B_tab H M_v M_vv P_φ B_gr DriftHi A_cub B_res := by
  have hCcd0 : 0 ≤ cubicDefectBound K B_tab H M_v M_vv := le_trans zero_le_one (le_max_left ..)
  dsimp [collarCorrDefectBound, collarRawDefectBound, collarStepStepLipBound]
  positivity

set_option maxHeartbeats 800000 in
theorem corrected_collar_one_step_defect {ρ : Radii} {J : Data ρ} {n₀ n : ℕ}
    {T₀ : Table n₀} {T_w : Table n}
    {U : Uniform} {φ : ℝ → ℝ} {Sf : Plane → ℝ} {S : Selection} {U_corr : Plane → ℝ} {w : Wing}
    {d K B_tab H M_v M_vv P_φ A_cub B_res r : ℝ}
    (valid : U.valid) (hd : 0 < d) (hK : 1 ≤ K) (hBt1 : 1 ≤ B_tab) (hH : 0 < H)
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hMv0 : 0 ≤ M_v) (hMvv0 : 0 ≤ M_vv) (hP0 : 0 ≤ P_φ) (hAc0 : 0 ≤ A_cub) (hBr0 : 0 ≤ B_res)
    (hT : orderTwo T_w) (row : A06.RowBound T_w.1 B_tab) (wt : ∑ i, |T_w.2.1 i| ≤ B_tab)
    (halpha : Cubic.alpha T_w = Cubic.alpha T₀) (hbeta : Cubic.beta T_w = Cubic.beta T₀)
    (hflow : flowOK U φ J r S)
    (hSm_eq : ∀ x ∈ collar U.δ w, ∀ L ∈ Icc U.Llo U.Lhi, S.m w x L = φ x + r^2 * Sf (x, L))
    (hφ_reg : ∀ x ∈ collar U.δ w, ContDiffAt ℝ 4 φ x ∧ |deriv φ x| ≤ P_φ ∧ |iteratedDeriv 2 φ x| ≤ P_φ)
    (hSf_reg : ∀ x ∈ collar U.δ w, ∀ L ∈ Icc U.Llo U.Lhi, ContDiffAt ℝ 1 Sf (x, L))
    (hcrit : ∀ x ∈ collar U.δ w, ∀ᶠ t in 𝓝 x, (parts J 0 0 (t, φ t)).1 = 0)
    (hphys_reg : ∀ x ∈ collar U.δ w, ∀ L ∈ Icc U.Llo U.Lhi, ∀ᶠ t in 𝓝 x, ∀ u ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (physicalRates J) (collarPathArg φ Sf r (t, L) u))
    (hVamb_reg : ∀ x ∈ collar U.δ w, ∀ L ∈ Icc U.Llo U.Lhi,
      ContDiffAt ℝ 2 (Vamb J r) ((x, φ x + r^2 * Sf (x, L)), r^2 * L))
    (hVhat_reg : ∀ x ∈ collar U.δ w, ∀ L ∈ Icc U.Llo U.Lhi,
      ContDiffAt ℝ 1 (dividedFlowRate J φ Sf r) (x, L))
    (hreg_V : ∀ L ∈ Icc U.Llo U.Lhi, ∀ u, ‖u‖ ≤ d → ContDiffAt ℝ ω (vector J (r^2) (r^2 * L)) u)
    (hjet_V : ∀ L ∈ Icc U.Llo U.Lhi, ∀ u, ‖u‖ ≤ d → JetBound (𝕜 := ℝ) 4 K (vector J (r^2) (r^2 * L)) u)
    (hgraph_bd : ∀ p ∈ U.graphRegion, ‖p‖ ≤ d / 2)
    (hq0_room : ∀ x ∈ collar U.δ w, ∀ L ∈ Icc U.Llo U.Lhi, ‖(x, S.m w x L)‖ ≤ 3 * d / 8)
    (hV_fl_bd : ∀ x ∈ collar U.δ w, ∀ L ∈ Icc U.Llo U.Lhi,
      ‖vector J (r^2) (r^2 * L) (x, S.m w x L)‖ ≤ M_v * r^2 ∧
      ‖fderiv ℝ (vector J (r^2) (r^2 * L)) (x, S.m w x L) (vector J (r^2) (r^2 * L) (x, S.m w x L))‖ ≤ M_vv * r^4)
    (hD_bd : ∀ x ∈ collar U.δ w, ∀ L ∈ Icc U.Llo U.Lhi,
      ‖Cubic.defect (Cubic.alpha T_w) (Cubic.beta T_w) (vector J (r^2) (r^2 * L)) (x, S.m w x L)‖ ≤ A_cub * r^4)
    (hU_jet : boundedJointJet 4 B_res U_corr)
    (hU_pde : ∀ x ∈ collar U.δ w, ∀ L ∈ Icc U.Llo U.Lhi,
      w.sign * (vector J (r^2) (r^2 * L) (x, S.m w x L)).1 * fderiv ℝ U_corr (x, L) (1, 0) +
      w.sign * (collarGraphSlope φ Sf r (x, L) *
          (fderiv ℝ (vector J (r^2) (r^2 * L)) (x, S.m w x L) (0, 1)).1 -
        (fderiv ℝ (vector J (r^2) (r^2 * L)) (x, S.m w x L) (0, 1)).2) * U_corr (x, L) =
      collarDefectCoeff J T₀ φ Sf w r x L)
    (small_st : 2 * H * B_tab * K ≤ 1 / 2) (stay : 2 * H * B_tab * K ≤ d / 4)
    (small_fl : H * K ≤ 1 / 2) (hstay_ode : 3 * H * K ≤ d / 4)
    (hstay_drift : 2 * H * U.driftHi ≤ U.δ / 4)
    (hcub_stay : (A_cub + cubicDefectBound K B_tab H M_v M_vv * H) * H^2 ≤ U.driftLo / 2)
    (hcorr_room : H^2 * B_res ≤ d / 8)
    (hcorr_stay : (collarStepStepLipBound K H M_v M_vv B_tab A_cub * H +
      (K * B_res + 6 * B_tab^2 * K^2 * H * B_res + 4 * B_tab * K * H^2 * B_res^2) * H^2) ≤ U.driftLo / 2)
    {x L h : ℝ} (hx : x ∈ collar U.δ w) (hL : L ∈ Icc U.Llo U.Lhi) (hh : h ∈ Ioc 0 H) :
    let V := vector J (r^2) (r^2 * L)
    let m0 := fun u => S.paste U.δ w u L
    let m_corr := fun u => m0 u + h^2 * r^4 * U_corr (u, L)
    let q₀ := (x, m0 x)
    let q₁ := (x, m_corr x)
    (∃! out₀, branch T_w V (ball 0 d) w.sign h q₀ out₀) ∧
    (∀ out₀, branch T_w V (ball 0 d) w.sign h q₀ out₀ →
      out₀.1 ∈ collar U.δ w ∪ bridge U.δ w ∧
      |out₀.2 - m0 out₀.1 - h^3 * r^4 * collarDefectCoeff J T₀ φ Sf w r x L| ≤
        collarRawDefectBound K B_tab H M_v M_vv P_φ U.graphBound U.driftHi A_cub * h^4 * r^4) ∧
    (∃! out₁, branch T_w V (ball 0 d) w.sign h q₁ out₁) ∧
    (∀ out₁, branch T_w V (ball 0 d) w.sign h q₁ out₁ →
      out₁.1 ∈ collar U.δ w ∪ bridge U.δ w ∧
      |out₁.2 - m_corr out₁.1| ≤
        collarCorrDefectBound K B_tab H M_v M_vv P_φ U.graphBound U.driftHi A_cub B_res * h^4 * r^4) := by
  let V := vector J (r^2) (r^2 * L)
  let I_w := collar U.δ w ∪ bridge U.δ w
  let m0 := fun u => S.paste U.δ w u L
  let m_corr := fun u => m0 u + h^2 * r^4 * U_corr (u, L)
  let q₀ : Plane := (x, m0 x)
  let q₁ : Plane := (x, m_corr x)
  have hK0 : 0 ≤ K := by linarith
  have hBt0 : 0 ≤ B_tab := by linarith
  have hh0 : 0 ≤ h := hh.1.le
  have hτ_H : h ≤ H := hh.2
  have hr2_le1 : r^2 ≤ 1 := pow_le_one₀ hr0.le hr1
  have hr4_le1 : r^4 ≤ 1 := pow_le_one₀ hr0.le hr1
  have hr8_le4 : r^8 ≤ r^4 := by
    calc r^8 = r^4 * r^4 := by ring
      _ ≤ 1 * r^4 := by gcongr
      _ = r^4 := one_mul _
  have hV_bd : ∀ u, ‖u‖ ≤ d → ‖V u‖ ≤ K := fun u hu => by
    simpa only [norm_iteratedFDeriv_zero] using (hjet_V L hL u hu).2 0 (by decide)
  have hV_lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u - V v‖ ≤ K * ‖u - v‖ := fun u v hu hv => by
    have hconv : Convex ℝ (closedBall (0 : Plane) d) := convex_closedBall 0 d
    exact hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hreg_V L hL z (mem_closedBall_zero_iff.mp hz)).differentiableAt (by decide))
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact (hjet_V L hL z (mem_closedBall_zero_iff.mp hz)).2 1 (by decide))
      (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
  have hm0x : m0 x = S.m w x L := by dsimp [m0, Selection.paste]; split_ifs; rfl
  have hq0_eq : q₀ = (x, S.m w x L) := by simp [q₀, hm0x]
  have hq0_38 : ‖q₀‖ ≤ 3 * d / 8 := hq0_eq ▸ hq0_room x hx L hL
  have hq0_norm : ‖q₀‖ ≤ d / 2 := hq0_38.trans (by linarith [hd])
  have hU_bd : |U_corr (x, L)| ≤ B_res := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hU_jet.2 (x, L) 0 (by decide)
  let δy : ℝ := h^2 * r^4 * U_corr (x, L)
  have hδy_bd : |δy| ≤ h^2 * r^4 * B_res := by
    dsimp [δy]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^2 * r^4)]
    exact mul_le_mul_of_nonneg_left hU_bd (by positivity)
  have hδy_d8 : |δy| ≤ d / 8 := by
    calc |δy| ≤ h^2 * r^4 * B_res := hδy_bd
      _ ≤ H^2 * 1 * B_res := by gcongr
      _ = H^2 * B_res := by ring
      _ ≤ d / 8 := hcorr_room
  have hq10 : q₁ - q₀ = δy • ((0, 1) : Plane) := by
    ext <;> simp [q₁, q₀, m_corr, δy]
  have hq1_norm : ‖q₁‖ ≤ d / 2 := by
    have hdiff_n : ‖q₁ - q₀‖ = |δy| := by
      rw [hq10, norm_smul, Real.norm_eq_abs, show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by norm_num [Prod.norm_def], mul_one]
    have htri : ‖q₁‖ ≤ ‖q₀‖ + ‖q₁ - q₀‖ := by
      simpa using norm_add_le q₀ (q₁ - q₀)
    linarith [htri, hq0_38, hdiff_n, hδy_d8]
  obtain ⟨s₀, hs0_Iw, hs0_def, hs0_lip⟩ :=
    collar_rk_graph_defect_expansion valid hd hK hBt1 hH hr0 hr1 hMv0 hMvv0 hP0 hAc0
      hT row wt hflow hSm_eq hφ_reg hSf_reg hcrit hphys_reg hVamb_reg hVhat_reg
      hreg_V hjet_V hgraph_bd hV_fl_bd hD_bd small_st stay small_fl hstay_ode hstay_drift hcub_stay
      hx hL hh
  obtain ⟨s₁⟩ := stage_path T_w V hd (by linarith : 0 ≤ 2 * H) hBt1 hK row
    small_st stay hV_bd hV_lip q₁ hq1_norm
  have hsign1 : |w.sign| = 1 := by cases w <;> simp [Wing.sign]
  have h_2H : h ≤ 2 * H := hτ_H.trans (by linarith [hH])
  have hbr0 : ∀ out₀, branch T_w V (ball 0 d) w.sign h q₀ out₀ ↔ out₀ = s₀.out (w.sign * h) := fun out₀ => by
    dsimp [q₀]; rw [hm0x]; exact s₀.branch_iff hsign1 hh0 h_2H out₀
  have hbr1 : ∀ out₁, branch T_w V (ball 0 d) w.sign h q₁ out₁ ↔ out₁ = s₁.out (w.sign * h) := fun out₁ =>
    s₁.branch_iff hsign1 hh0 h_2H out₁
  have hcoeff_eq : collarDefectCoeff J T_w φ Sf w r x L = collarDefectCoeff J T₀ φ Sf w r x L := by
    simp [collarDefectCoeff, collarCubicHat, halpha, hbeta]
  rw [hcoeff_eq] at hs0_def
  let τ := w.sign * h
  let out₀ := s₀.out τ
  let out₁ := s₁.out τ
  let q₀' : Plane := (x, S.m w x L)
  have hq0_eq' : q₀ = q₀' := hq0_eq
  have hq10' : q₁ - q₀' = δy • ((0, 1) : Plane) := hq0_eq' ▸ hq10
  have hτ_abs : |τ| = h := by cases w <;> simp [τ, Wing.sign, abs_of_pos hh.1]
  have hτ_mem : τ ∈ Icc (-H) H := abs_le.mp (by rw [hτ_abs]; exact hτ_H)
  have hpert := real_stage_vertical_perturbation hT hd hK hBt1 hH row wt
    (hreg_V L hL) (hjet_V L hL) small_st (hq0_eq ▸ hq0_norm) s₀ s₁ hτ_mem
  have hpert_out := hpert.2.2
  rw [hτ_abs] at hpert_out
  have hq10_norm : ‖q₁ - q₀'‖ = |δy| := by
    rw [hq10', norm_smul, Real.norm_eq_abs, show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by norm_num [Prod.norm_def], mul_one]
  rw [hq10_norm] at hpert_out
  let C_pert₁ := 6 * B_tab^2 * K^2
  let C_pert₂ := 4 * B_tab * K
  let C_lip := collarStepStepLipBound K H M_v M_vv B_tab A_cub
  let C_x := K * B_res + C_pert₁ * H * B_res + C_pert₂ * H^2 * B_res^2
  have hClip0 : 0 ≤ C_lip := by
    have hCcd0 : 0 ≤ cubicDefectBound K B_tab H M_v M_vv := le_trans zero_le_one (le_max_left ..)
    dsimp [C_lip, collarStepStepLipBound]; positivity
  have hCx0 : 0 ≤ C_x := by dsimp [C_x, C_pert₁, C_pert₂]; positivity
  have h_pert_h4 : C_pert₁ * h^2 * |δy| + C_pert₂ * h * |δy|^2 ≤
      (C_pert₁ * B_res + C_pert₂ * H * B_res^2) * h^4 * r^4 := by
    have htA : C_pert₁ * h^2 * |δy| ≤ C_pert₁ * B_res * h^4 * r^4 := by
      calc C_pert₁ * h^2 * |δy| ≤ C_pert₁ * h^2 * (h^2 * r^4 * B_res) :=
            mul_le_mul_of_nonneg_left hδy_bd (by dsimp [C_pert₁]; positivity)
        _ = C_pert₁ * B_res * h^4 * r^4 := by ring
    have htB : C_pert₂ * h * |δy|^2 ≤ C_pert₂ * H * B_res^2 * h^4 * r^4 := by
      calc C_pert₂ * h * |δy|^2 ≤ C_pert₂ * h * (h^2 * r^4 * B_res)^2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hδy_bd 2) (by dsimp [C_pert₂]; positivity)
        _ = C_pert₂ * h * B_res^2 * h^4 * r^8 := by ring
        _ ≤ C_pert₂ * H * B_res^2 * h^4 * r^4 := by gcongr
    linarith
  have hfd_δy : fderiv ℝ V q₀' (q₁ - q₀') = δy • fderiv ℝ V q₀' (0, 1) := by
    rw [hq10', map_smul]
  have hout10_rem : ‖out₁ - out₀ - (q₁ - q₀') - τ • (δy • fderiv ℝ V q₀' (0, 1))‖ ≤
      (C_pert₁ * B_res + C_pert₂ * H * B_res^2) * h^4 * r^4 := by
    rw [← hfd_δy]
    exact hpert_out.trans h_pert_h4
  have hout10_x : |out₁.1 - out₀.1| ≤ C_x * h^3 * r^4 := by
    have h1 := (norm_fst_le _).trans hout10_rem
    have hq10_1 : (q₁ - q₀').1 = 0 := by simp [q₁, q₀']
    change |(out₁.1 - out₀.1 - (q₁ - q₀').1) - τ * (δy * (fderiv ℝ V q₀' (0, 1)).1)| ≤ _ at h1
    rw [hq10_1, sub_zero] at h1
    have hlin_1 : |τ * (δy * (fderiv ℝ V q₀' (0, 1)).1)| ≤ K * B_res * h^3 * r^4 := by
      have hq0'_norm : ‖q₀'‖ ≤ d := (hq0_eq' ▸ hq0_norm).trans (by linarith [hd])
      have hfd0 : ‖fderiv ℝ V q₀'‖ ≤ K := by
        rw [← norm_iteratedFDeriv_one]
        exact (hjet_V L hL q₀' hq0'_norm).2 1 (by decide)
      have hfd01 : |(fderiv ℝ V q₀' (0, 1)).1| ≤ K := by
        have h01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
        exact (norm_fst_le _).trans ((ContinuousLinearMap.le_opNorm _ _).trans (by
          calc ‖fderiv ℝ V q₀'‖ * ‖((0 : ℝ), (1 : ℝ))‖ ≤ K * 1 := mul_le_mul hfd0 h01 (norm_nonneg _) hK0
            _ = K := mul_one _))
      calc |τ * (δy * (fderiv ℝ V q₀' (0, 1)).1)|
          = |τ| * (|δy| * |(fderiv ℝ V q₀' (0, 1)).1|) := by simp only [abs_mul]
        _ ≤ h * ((h^2 * r^4 * B_res) * K) := by
            rw [hτ_abs]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hδy_bd hfd01 (abs_nonneg _) (by positivity)) hh0
        _ = K * B_res * h^3 * r^4 := by ring
    have hc_h43 : (C_pert₁ * B_res + C_pert₂ * H * B_res^2) * h^4 * r^4 ≤
        (C_pert₁ * H * B_res + C_pert₂ * H^2 * B_res^2) * h^3 * r^4 := by
      calc (C_pert₁ * B_res + C_pert₂ * H * B_res^2) * h^4 * r^4
          = h * (C_pert₁ * B_res + C_pert₂ * H * B_res^2) * h^3 * r^4 := by ring
        _ ≤ H * (C_pert₁ * B_res + C_pert₂ * H * B_res^2) * h^3 * r^4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hh.2 (by dsimp [C_pert₁, C_pert₂]; positivity))
              (pow_nonneg hh0 3)) (pow_nonneg hr0.le 4)
        _ = (C_pert₁ * H * B_res + C_pert₂ * H^2 * B_res^2) * h^3 * r^4 := by ring
    have htri : |out₁.1 - out₀.1| ≤ |out₁.1 - out₀.1 - τ * (δy * (fderiv ℝ V q₀' (0, 1)).1)| +
        |τ * (δy * (fderiv ℝ V q₀' (0, 1)).1)| := by
      have := abs_add_le (out₁.1 - out₀.1 - τ * (δy * (fderiv ℝ V q₀' (0, 1)).1))
        (τ * (δy * (fderiv ℝ V q₀' (0, 1)).1))
      simpa only [sub_add_cancel] using this
    dsimp [C_x]
    linarith [htri, h1, hlin_1, hc_h43]
  have hout0_x : |out₀.1 - x - τ * (V q₀').1| ≤ C_lip * h^2 * r^4 := by
    have h1 := (norm_fst_le _).trans hs0_lip
    simpa [out₀, τ, q₀', smul_eq_mul] using h1
  have hout1_x : |out₁.1 - x - τ * (V q₀').1| ≤ (C_lip + C_x * H) * h^2 * r^4 := by
    have heq : out₁.1 - x - τ * (V q₀').1 = (out₁.1 - out₀.1) + (out₀.1 - x - τ * (V q₀').1) := by ring
    have htri : |out₁.1 - x - τ * (V q₀').1| ≤ |out₁.1 - out₀.1| + |out₀.1 - x - τ * (V q₀').1| := by
      rw [heq]; exact abs_add_le _ _
    have hCx_h2 : C_x * h^3 * r^4 ≤ C_x * H * h^2 * r^4 := by
      calc C_x * h^3 * r^4 = C_x * h * h^2 * r^4 := by ring
        _ ≤ C_x * H * h^2 * r^4 := by gcongr
    linarith [htri, hout10_x, hout0_x, hCx_h2]
  have hVq0_bd : U.driftLo * r^2 ≤ (V q₀').1 ∧ (V q₀').1 ≤ U.driftHi * r^2 := by
    have hfl := (hflow.2 w x (Or.inl hx) L hL).2
    change U.driftLo * r^2 ≤ (vector J (r^2) (r^2 * L) (x, m0 x)).1 ∧
      (vector J (r^2) (r^2 * L) (x, m0 x)).1 ≤ U.driftHi * r^2 at hfl
    rw [hm0x] at hfl
    exact hfl
  have hdrlo0 : 0 ≤ U.driftLo := valid.2.2.2.1.le
  have hdrhi0 : 0 ≤ U.driftHi := valid.2.2.2.2.1.le
  have hδ12 : |(out₁.1 - x) - τ * (V q₀').1| ≤ (U.driftLo / 2) * h * r^2 := by
    calc |out₁.1 - x - τ * (V q₀').1| ≤ (C_lip + C_x * H) * h^2 * r^4 := hout1_x
      _ = ((C_lip + C_x * H) * h) * h * r^2 * r^2 := by ring
      _ ≤ ((C_lip + C_x * H) * H) * h * r^2 * 1 := by gcongr
      _ = (C_lip * H + C_x * H^2) * h * r^2 := by ring
      _ ≤ (U.driftLo / 2) * h * r^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcorr_stay hh0) (pow_nonneg hr0.le 2)
  have hw1_sub : (U.driftLo / 2) * h * r^2 ≤ w.sign * (out₁.1 - x) ∧
      w.sign * (out₁.1 - x) ≤ (U.driftHi + U.driftLo / 2) * h * r^2 := by
    have hsign2 : w.sign * w.sign = 1 := by cases w <;> simp [Wing.sign]
    have h_v : w.sign * (τ * (V q₀').1) = h * (V q₀').1 := by
      calc w.sign * (τ * (V q₀').1) = (w.sign * w.sign) * h * (V q₀').1 := by dsimp [τ]; ring
        _ = h * (V q₀').1 := by rw [hsign2, one_mul]
    have h_abs : |w.sign * (out₁.1 - x - τ * (V q₀').1)| ≤ (U.driftLo / 2) * h * r^2 := by
      rw [abs_mul, hsign1, one_mul]; exact hδ12
    have h1 := (abs_le.mp h_abs).1
    have h2 := (abs_le.mp h_abs).2
    have hlo : U.driftLo * h * r^2 ≤ h * (V q₀').1 :=
      (mul_le_mul_of_nonneg_left hVq0_bd.1 hh0).trans_eq' (by ring)
    have hhi : h * (V q₀').1 ≤ U.driftHi * h * r^2 :=
      (mul_le_mul_of_nonneg_left hVq0_bd.2 hh0).trans_eq (by ring)
    have hmul_sub : w.sign * (out₁.1 - x) - h * (V q₀').1 = w.sign * (out₁.1 - x - τ * (V q₀').1) := by
      rw [← h_v]; ring
    exact ⟨by linarith, by linarith⟩
  have hlo_hi : U.driftLo ≤ U.driftHi := by
    have : U.driftLo * r^2 ≤ U.driftHi * r^2 := hVq0_bd.1.trans hVq0_bd.2
    exact (mul_le_mul_iff_left₀ (pow_pos hr0 2)).mp this
  have hout1_Iw : out₁.1 ∈ I_w := by
    have hup : (U.driftHi + U.driftLo / 2) * h * r^2 ≤ U.δ / 4 := by
      calc (U.driftHi + U.driftLo / 2) * h * r^2
          ≤ (2 * U.driftHi) * H * 1 := mul_le_mul (mul_le_mul (by linarith) hτ_H hh0 (by positivity))
            hr2_le1 (pow_nonneg hr0.le 2) (by positivity)
        _ = 2 * H * U.driftHi := by ring
        _ ≤ U.δ / 4 := hstay_drift
    have hlow : 0 ≤ (U.driftLo / 2) * h * r^2 := mul_nonneg (mul_nonneg (by positivity) hh0) (pow_nonneg hr0.le 2)
    rw [show I_w = wingInterval U.δ w from collar_union_bridge_eq_Icc valid.1 w]
    cases w with
    | attracting =>
      simp only [Wing.sign, one_mul] at hw1_sub
      have hx_ab : x ∈ Icc (-2 * U.δ) (-U.δ / 2) := hx
      exact ⟨by linarith [hx_ab.1, hw1_sub.1, hlow], by linarith [hx_ab.2, hw1_sub.2, hup]⟩
    | repelling =>
      simp only [Wing.sign, neg_one_mul] at hw1_sub
      have hx_ab : x ∈ Icc (U.δ / 2) (2 * U.δ) := hx
      exact ⟨by linarith [hx_ab.1, hw1_sub.2, hup], by linarith [hx_ab.2, hw1_sub.1, hlow]⟩
  have hφ_on : ContDiffOn ℝ (4 : ℕ∞ω) φ (collar U.δ w) := fun u hu => (hφ_reg u hu).1.contDiffWithinAt
  have hφ1 : ∀ u ∈ collar U.δ w, |derivWithin φ (collar U.δ w) u| ≤ P_φ := fun u hu => by
    have hu_uni := collar_uniqueDiff valid w u hu
    rw [((hφ_reg u hu).1.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt.derivWithin hu_uni]
    exact (hφ_reg u hu).2.1
  have hφ2 : ∀ u ∈ collar U.δ w, |derivWithin (derivWithin φ (collar U.δ w)) (collar U.δ w) u| ≤ P_φ := fun u hu => by
    have huni := collar_uniqueDiff valid w
    have hcongr : ∀ y ∈ collar U.δ w, derivWithin φ (collar U.δ w) y = deriv φ y := fun y hy =>
      ((hφ_reg y hy).1.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt.derivWithin (huni y hy)
    rw [derivWithin_congr hcongr (hcongr u hu)]
    have hd1_diff : DifferentiableAt ℝ (deriv φ) u := by
      have hfd := (((hφ_reg u hu).1.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
      have heq_d : deriv φ = fun y => fderiv ℝ φ y 1 := funext fun y => by
        rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]
      rw [heq_d]
      exact (ContinuousLinearMap.apply ℝ ℝ 1).differentiableAt.comp u hfd
    rw [hd1_diff.hasDerivAt.hasDerivWithinAt.derivWithin (huni u hu)]
    have heq2 : iteratedDeriv 2 φ u = deriv (deriv φ) u := by rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [← heq2]; exact (hφ_reg u hu).2.2
  obtain ⟨hg_reg, hg_d1, hg_lip⟩ := paste_first_deriv_lip_of_admittedGraphs valid (by decide : 2 ≤ 4)
    hr0 hr1 valid.2.2.1.le hP0 hflow.1 hφ_on hφ1 hφ2 hL
  have hPB0 : 0 ≤ P_φ + U.graphBound := by linarith [valid.2.2.1]
  have h_slope_x : derivWithin m0 I_w x = collarGraphSlope φ Sf r (x, L) := by
    have hIc_uni := collar_uniqueDiff valid w
    have hgm_eq : ∀ u ∈ collar U.δ w, m0 u = φ u + r^2 * Sf (u, L) := fun u hu => by
      dsimp [m0, Selection.paste]; split_ifs; exact hSm_eq u hu L hL
    have hd_sub : derivWithin m0 I_w x = derivWithin m0 (collar U.δ w) x :=
      (((hg_reg.differentiableOn (by decide) x (Or.inl hx)).hasDerivWithinAt.mono
        subset_union_left).derivWithin (hIc_uni x hx)).symm
    rw [hd_sub, derivWithin_congr hgm_eq (hgm_eq x hx)]
    have hSf1 : HasDerivAt (fun u => Sf (u, L)) (fderiv ℝ Sf (x, L) (1, 0)) x :=
      ((hSf_reg x hx L hL).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x L))
    have hφ1' : HasDerivAt φ (deriv φ x) x := ((hφ_reg x hx).1.differentiableAt (by decide)).hasDerivAt
    exact (hφ1'.add (hSf1.const_mul (r^2))).hasDerivWithinAt.derivWithin (hIc_uni x hx)
  have h_pde_cancel :
      h^3 * r^4 * collarDefectCoeff J T₀ φ Sf w r x L +
        τ * (δy * (fderiv ℝ V q₀' (0, 1)).2 - derivWithin m0 I_w x * (δy * (fderiv ℝ V q₀' (0, 1)).1)) -
        h^2 * r^4 * ((τ * (V q₀').1) * fderiv ℝ U_corr (x, L) (1, 0)) = 0 := by
    have h_pde := hU_pde x hx L hL
    rw [← h_slope_x] at h_pde
    dsimp [δy, τ, q₀']
    rw [← h_pde]
    ring
  refine ⟨⟨s₀.out τ, (hbr0 _).2 rfl, fun y hy => (hbr0 y).1 hy⟩, ?_,
      ⟨s₁.out τ, (hbr1 _).2 rfl, fun y hy => (hbr1 y).1 hy⟩, ?_⟩
  · intro out₀' hout₀'
    rw [(hbr0 out₀').1 hout₀']
    exact ⟨hs0_Iw, hs0_def⟩
  · intro out₁' hout₁'
    rw [(hbr1 out₁').1 hout₁']
    refine ⟨hout1_Iw, ?_⟩
    have hm0_conv : Convex ℝ I_w := by
      rw [show I_w = wingInterval U.δ w from collar_union_bridge_eq_Icc valid.1 w]
      cases w <;> exact convex_Icc ..
    have hm0_quad : |m0 out₁.1 - m0 out₀.1 - derivWithin m0 I_w out₀.1 * (out₁.1 - out₀.1)| ≤
        (P_φ + U.graphBound) * |out₁.1 - out₀.1|^2 := by
      have hrem := NumericRoot.vector_quadratic_remainder (E := ℝ) (F := ℝ) hm0_conv hPB0
        (D := fun z => ContinuousLinearMap.toSpanSingleton ℝ (derivWithin m0 I_w z))
        (fun z hz => ((hg_reg.differentiableOn (by decide) z hz).hasDerivWithinAt).hasFDerivWithinAt)
        (fun a ha b hb => by
          have eq : ContinuousLinearMap.toSpanSingleton ℝ (derivWithin m0 I_w b) -
              ContinuousLinearMap.toSpanSingleton ℝ (derivWithin m0 I_w a) =
              ContinuousLinearMap.toSpanSingleton ℝ (derivWithin m0 I_w b - derivWithin m0 I_w a) := by
            ext; simp [ContinuousLinearMap.toSpanSingleton_apply]
          rw [eq, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, Real.norm_eq_abs]
          exact hg_lip b hb a ha) hs0_Iw hout1_Iw
      rw [mul_comm (derivWithin m0 I_w out₀.1)]
      simpa only [Real.norm_eq_abs, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using hrem
    have hout0_dx : |out₀.1 - x| ≤ (U.driftHi + C_lip * H) * h * r^2 := by
      have h1 : |τ * (V q₀').1| ≤ U.driftHi * h * r^2 := by
        rw [abs_mul, hτ_abs]
        have hpos : 0 ≤ (V q₀').1 := by
          have : 0 ≤ U.driftLo * r^2 := mul_nonneg hdrlo0 (pow_nonneg hr0.le 2)
          exact this.trans (by simpa [q₀'] using hVq0_bd.1)
        rw [abs_of_nonneg hpos]
        calc h * (V q₀').1 ≤ h * (U.driftHi * r^2) :=
              mul_le_mul_of_nonneg_left (by simpa [q₀'] using hVq0_bd.2) hh0
          _ = U.driftHi * h * r^2 := by ring
      have h2 : C_lip * h^2 * r^4 ≤ C_lip * H * h * r^2 := by
        calc C_lip * h^2 * r^4 = C_lip * h * h * r^2 * r^2 := by ring
          _ ≤ C_lip * H * h * r^2 * 1 := by gcongr
          _ = C_lip * H * h * r^2 := mul_one _
      have htri : |out₀.1 - x| ≤ |out₀.1 - x - τ * (V q₀').1| + |τ * (V q₀').1| := by
        simpa using abs_add_le (out₀.1 - x - τ * (V q₀').1) (τ * (V q₀').1)
      have hout0_x' : |out₀.1 - x - τ * (V q₀').1| ≤ C_lip * h^2 * r^4 := by
        simpa [q₀'] using hout0_x
      linarith [htri, hout0_x', h1, h2]
    have hm0_slope_diff : |derivWithin m0 I_w out₀.1 - derivWithin m0 I_w x| ≤
        (P_φ + U.graphBound) * (U.driftHi + C_lip * H) * h * r^2 := by
      exact (hg_lip out₀.1 hs0_Iw x (Or.inl hx)).trans
        ((mul_le_mul_of_nonneg_left hout0_dx hPB0).trans_eq (by ring))
    have hU_dx : |out₁.1 - x| ≤ 2 * U.driftHi * h * r^2 := by
      have h1 : |w.sign * (out₁.1 - x)| ≤ 2 * U.driftHi * h * r^2 := by
        have hpos : 0 ≤ (U.driftLo / 2) * h * r^2 := mul_nonneg (mul_nonneg (by positivity) hh0) (pow_nonneg hr0.le 2)
        rw [abs_of_nonneg (hpos.trans hw1_sub.1)]
        calc w.sign * (out₁.1 - x) ≤ (U.driftHi + U.driftLo / 2) * h * r^2 := hw1_sub.2
          _ ≤ (2 * U.driftHi) * h * r^2 := by gcongr; linarith
      rwa [abs_mul, hsign1, one_mul] at h1
    have hU_quad : |U_corr (out₁.1, L) - U_corr (x, L) - (out₁.1 - x) * fderiv ℝ U_corr (x, L) (1, 0)| ≤
        4 * B_res * U.driftHi^2 * h^2 * r^4 := by
      have hU_lip (a b : Plane) : ‖fderiv ℝ U_corr b - fderiv ℝ U_corr a‖ ≤ B_res * ‖b - a‖ :=
        (convex_univ : Convex ℝ univ).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => (hU_jet.1.fderiv_right (by decide)).differentiable one_ne_zero z)
          (fun z _ => by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hU_jet.2 z 2 (by decide))
          (mem_univ a) (mem_univ b)
      have hrem := NumericRoot.vector_quadratic_remainder (E := Plane) (F := ℝ) (convex_univ : Convex ℝ univ) hBr0
        (fun z _ => (hU_jet.1.differentiable (by decide) z).hasFDerivAt.hasFDerivWithinAt)
        (fun a _ b _ => hU_lip a b) (mem_univ (x, L)) (mem_univ (out₁.1, L))
      have hdiff_p : (out₁.1, L) - (x, L) = (out₁.1 - x) • ((1 : ℝ), (0 : ℝ)) := by
        ext <;> simp [smul_eq_mul]
      have hnorm_p : ‖(out₁.1, L) - (x, L)‖ ≤ 2 * U.driftHi * h * r^2 := by
        rw [hdiff_p, norm_smul, Real.norm_eq_abs, show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one]
        exact hU_dx
      rw [hdiff_p, map_smul, smul_eq_mul, Real.norm_eq_abs] at hrem
      have hdiff_norm : ‖(out₁.1 - x) • ((1 : ℝ), (0 : ℝ))‖ ≤ 2 * U.driftHi * h * r^2 := hdiff_p ▸ hnorm_p
      calc |U_corr (out₁.1, L) - U_corr (x, L) - (out₁.1 - x) * fderiv ℝ U_corr (x, L) (1, 0)|
          ≤ B_res * ‖(out₁.1 - x) • ((1 : ℝ), (0 : ℝ))‖^2 := hrem
        _ ≤ B_res * (2 * U.driftHi * h * r^2)^2 := by gcongr
        _ = 4 * B_res * U.driftHi^2 * h^2 * r^4 := by ring
    have hU_d1 : |fderiv ℝ U_corr (x, L) (1, 0)| ≤ B_res := by
      have h10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
      have hfdn : ‖fderiv ℝ U_corr (x, L)‖ ≤ B_res := by
        rw [← norm_iteratedFDeriv_one]; exact hU_jet.2 (x, L) 1 (by decide)
      exact (Real.norm_eq_abs _ ▸ (ContinuousLinearMap.le_opNorm _ _)).trans (by
        calc ‖fderiv ℝ U_corr (x, L)‖ * ‖((1 : ℝ), (0 : ℝ))‖ ≤ B_res * 1 := mul_le_mul hfdn h10 (norm_nonneg _) hBr0
          _ = B_res := mul_one _)
    have heq_cancel : out₁.2 - m_corr out₁.1 =
        (out₀.2 - m0 out₀.1 - h^3 * r^4 * collarDefectCoeff J T₀ φ Sf w r x L) +
        ((out₁.2 - out₀.2 - δy) - τ * (δy * (fderiv ℝ V q₀' (0, 1)).2)) -
        (m0 out₁.1 - m0 out₀.1 - derivWithin m0 I_w out₀.1 * (out₁.1 - out₀.1)) -
        (derivWithin m0 I_w out₀.1 - derivWithin m0 I_w x) * (out₁.1 - out₀.1) -
        derivWithin m0 I_w x * ((out₁.1 - out₀.1) - τ * (δy * (fderiv ℝ V q₀' (0, 1)).1)) -
        h^2 * r^4 * (U_corr (out₁.1, L) - U_corr (x, L) - (out₁.1 - x) * fderiv ℝ U_corr (x, L) (1, 0)) -
        h^2 * r^4 * ((out₁.1 - x - τ * (V q₀').1) * fderiv ℝ U_corr (x, L) (1, 0)) +
        (h^3 * r^4 * collarDefectCoeff J T₀ φ Sf w r x L +
          τ * (δy * (fderiv ℝ V q₀' (0, 1)).2 - derivWithin m0 I_w x * (δy * (fderiv ℝ V q₀' (0, 1)).1)) -
          h^2 * r^4 * ((τ * (V q₀').1) * fderiv ℝ U_corr (x, L) (1, 0))) := by
      dsimp [m_corr]
      ring
    have hm0x_d1 : |derivWithin m0 I_w x| ≤ P_φ + U.graphBound := hg_d1 x (Or.inl hx)
    have ht1 : |out₀.2 - m0 out₀.1 - h^3 * r^4 * collarDefectCoeff J T₀ φ Sf w r x L| ≤
        collarRawDefectBound K B_tab H M_v M_vv P_φ U.graphBound U.driftHi A_cub * h^4 * r^4 := hs0_def
    have ht2 : |(out₁.2 - out₀.2 - δy) - τ * (δy * (fderiv ℝ V q₀' (0, 1)).2)| ≤
        (C_pert₁ * B_res + C_pert₂ * H * B_res^2) * h^4 * r^4 := by
      have h1 := (norm_snd_le _).trans hout10_rem
      have hq10_2 : (q₁ - q₀').2 = δy := by dsimp [q₁, q₀', m_corr]; rw [hm0x]; ring
      simpa [hq10_2, smul_eq_mul] using h1
    have ht3 : |m0 out₁.1 - m0 out₀.1 - derivWithin m0 I_w out₀.1 * (out₁.1 - out₀.1)| ≤
        (P_φ + U.graphBound) * C_x^2 * H^2 * h^4 * r^4 := by
      have hh2 : h^2 ≤ H^2 := pow_le_pow_left₀ hh0 hh.2 2
      have hsub : |out₁.1 - out₀.1|^2 ≤ C_x^2 * H^2 * h^4 * r^4 := by
        calc |out₁.1 - out₀.1|^2 ≤ (C_x * h^3 * r^4)^2 := pow_le_pow_left₀ (abs_nonneg _) hout10_x 2
          _ = C_x^2 * h^2 * h^4 * r^8 := by ring
          _ ≤ C_x^2 * H^2 * h^4 * r^4 := mul_le_mul
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh2 (sq_nonneg C_x)) (pow_nonneg hh0 4))
              hr8_le4 (pow_nonneg hr0.le 8) (by positivity)
      exact hm0_quad.trans ((mul_le_mul_of_nonneg_left hsub hPB0).trans_eq (by ring))
    have ht4 : |(derivWithin m0 I_w out₀.1 - derivWithin m0 I_w x) * (out₁.1 - out₀.1)| ≤
        (P_φ + U.graphBound) * (U.driftHi + C_lip * H) * C_x * h^4 * r^4 := by
      have hr64 : r^6 ≤ r^4 := by
        calc r^6 = r^2 * r^4 := by ring
          _ ≤ 1 * r^4 := mul_le_mul_of_nonneg_right hr2_le1 (pow_nonneg hr0.le 4)
          _ = r^4 := one_mul _
      rw [abs_mul]
      calc |derivWithin m0 I_w out₀.1 - derivWithin m0 I_w x| * |out₁.1 - out₀.1|
          ≤ ((P_φ + U.graphBound) * (U.driftHi + C_lip * H) * h * r^2) * (C_x * h^3 * r^4) :=
            mul_le_mul hm0_slope_diff hout10_x (abs_nonneg _) (by positivity)
        _ = ((P_φ + U.graphBound) * (U.driftHi + C_lip * H) * C_x * h^4) * r^6 := by ring
        _ ≤ ((P_φ + U.graphBound) * (U.driftHi + C_lip * H) * C_x * h^4) * r^4 :=
            mul_le_mul_of_nonneg_left hr64 (by positivity)
        _ = (P_φ + U.graphBound) * (U.driftHi + C_lip * H) * C_x * h^4 * r^4 := by ring
    have ht5 : |derivWithin m0 I_w x * ((out₁.1 - out₀.1) - τ * (δy * (fderiv ℝ V q₀' (0, 1)).1))| ≤
        (P_φ + U.graphBound) * (C_pert₁ * B_res + C_pert₂ * H * B_res^2) * h^4 * r^4 := by
      have h1 := (norm_fst_le _).trans hout10_rem
      have hq10_1 : (q₁ - q₀').1 = 0 := by simp [q₁, q₀']
      change |(out₁.1 - out₀.1 - (q₁ - q₀').1) - τ * (δy * (fderiv ℝ V q₀' (0, 1)).1)| ≤ _ at h1
      rw [hq10_1, sub_zero] at h1
      rw [abs_mul]
      calc |derivWithin m0 I_w x| * |(out₁.1 - out₀.1) - τ * (δy * (fderiv ℝ V q₀' (0, 1)).1)|
          ≤ (P_φ + U.graphBound) * ((C_pert₁ * B_res + C_pert₂ * H * B_res^2) * h^4 * r^4) :=
            mul_le_mul hm0x_d1 h1 (abs_nonneg _) hPB0
        _ = (P_φ + U.graphBound) * (C_pert₁ * B_res + C_pert₂ * H * B_res^2) * h^4 * r^4 := by ring
    have hh2r4 : 0 ≤ h^2 * r^4 := mul_nonneg (sq_nonneg h) (pow_nonneg hr0.le 4)
    have ht6 : |h^2 * r^4 * (U_corr (out₁.1, L) - U_corr (x, L) - (out₁.1 - x) * fderiv ℝ U_corr (x, L) (1, 0))| ≤
        4 * B_res * U.driftHi^2 * h^4 * r^4 := by
      rw [abs_mul, abs_of_nonneg hh2r4]
      calc h^2 * r^4 * |U_corr (out₁.1, L) - U_corr (x, L) - (out₁.1 - x) * fderiv ℝ U_corr (x, L) (1, 0)|
          ≤ h^2 * r^4 * (4 * B_res * U.driftHi^2 * h^2 * r^4) :=
            mul_le_mul_of_nonneg_left hU_quad hh2r4
        _ = (4 * B_res * U.driftHi^2 * h^4) * r^8 := by ring
        _ ≤ (4 * B_res * U.driftHi^2 * h^4) * r^4 := mul_le_mul_of_nonneg_left hr8_le4 (by positivity)
        _ = 4 * B_res * U.driftHi^2 * h^4 * r^4 := by ring
    have ht7 : |h^2 * r^4 * ((out₁.1 - x - τ * (V q₀').1) * fderiv ℝ U_corr (x, L) (1, 0))| ≤
        B_res * (C_lip + C_x * H) * h^4 * r^4 := by
      rw [abs_mul, abs_of_nonneg hh2r4, abs_mul]
      calc h^2 * r^4 * (|out₁.1 - x - τ * (V q₀').1| * |fderiv ℝ U_corr (x, L) (1, 0)|)
          ≤ h^2 * r^4 * (((C_lip + C_x * H) * h^2 * r^4) * B_res) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hout1_x hU_d1 (abs_nonneg _) (by positivity)) hh2r4
        _ = (B_res * (C_lip + C_x * H) * h^4) * r^8 := by ring
        _ ≤ (B_res * (C_lip + C_x * H) * h^4) * r^4 := mul_le_mul_of_nonneg_left hr8_le4 (by positivity)
        _ = B_res * (C_lip + C_x * H) * h^4 * r^4 := by ring
    rw [heq_cancel, h_pde_cancel, add_zero]
    have hsum :
        collarRawDefectBound K B_tab H M_v M_vv P_φ U.graphBound U.driftHi A_cub * h^4 * r^4 +
        (C_pert₁ * B_res + C_pert₂ * H * B_res^2) * h^4 * r^4 +
        (P_φ + U.graphBound) * C_x^2 * H^2 * h^4 * r^4 +
        (P_φ + U.graphBound) * (U.driftHi + C_lip * H) * C_x * h^4 * r^4 +
        (P_φ + U.graphBound) * (C_pert₁ * B_res + C_pert₂ * H * B_res^2) * h^4 * r^4 +
        4 * B_res * U.driftHi^2 * h^4 * r^4 +
        B_res * (C_lip + C_x * H) * h^4 * r^4 =
        collarCorrDefectBound K B_tab H M_v M_vv P_φ U.graphBound U.driftHi A_cub B_res * h^4 * r^4 := by
      dsimp only [collarCorrDefectBound, C_lip, C_pert₁, C_pert₂, C_x]
      ring
    refine le_trans ?_ (le_of_eq hsum)
    exact (abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add
            ((abs_sub _ _).trans (add_le_add
              ((abs_add_le _ _).trans (add_le_add ht1 ht2))
              ht3))
            ht4))
          ht5))
        ht6))
      ht7)

end StepCancellation

end
end RKPilot.SmallStep.CompactFold.MatchedCollar
