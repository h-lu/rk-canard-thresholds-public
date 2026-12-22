module
public import RKPilot.GeneralTableau.MatchedCollarAnchored
public import RKPilot.GeneralTableau.MatchedCollarContraction
public import RKPilot.GeneralTableau.MatchedCollarCoefficient
public import RKPilot.GeneralTableau.BaseChart
public import RKPilot.GeneralTableau.AdmissionDividedJets

/-! Common-geometry Theorem A(ii) numerical collar value & contraction synthesis on ONE
common physical geometry `(U', φ)` and ONE independent parameter rectangle `(0, r₀] × (0, h₀]`.

Combines:
1. Preserved R01 (`mapOK` + sharp root comparison), R02 (`flowOK ∧ StatementA.enhanced`), and R03
   (uniform `(3,1)` `collarJet`, exact collar PDE, and `O(h^4 r^4)` one-step defect cancellation);
2. **Part A** (universal contraction & first-entry propagation for ANY `mapOK` selection `m`):
   one-step `branch` contraction `(1 - (U'.δ / 4) * h) * |e| + C_corr * h^4 r^4`, finite-step
   orbit transport from `collarFirstEntry`, first-entry `O(h^3 r^4)` compatibility `⇒ O(h^3 r^4)`
   uniformly on `collar U'.δ w`, and unconditional exponential decay in the interior;
3. **Part B** (unconditional boundary-anchored two-wing physical RK collar graph `m_collar`):
   on both wings and `Icc U'.Llo U'.Lhi`, literal forward/backward `branch (oriented T w)`,
   `branch (inverseTable (oriented T w))`, `branch T`, and `branch (inverseTable T)` uniqueness,
   drift, and collar invariance on `U'.stageRegion`, `U'.graphRegion` containment, uniform
   `x`-Lipschitz regularity, and unconditional `O(h^3 r^4)` value error relative to
   `flow.m + h^2 r^4 collarJet`. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar

open Set Filter Metric Physical ReferenceJets AdmissionJets EnhancedFlow CommonGeometry ActualGluedWingReadback
open scoped ContDiff Topology BigOperators
noncomputable section

section MonotonicityAndBudgets

private theorem cubicDefectBound_mono' {K B_tab H₁ H₂ M_v M_vv : ℝ}
    (hK : 0 ≤ K) (hBt : 0 ≤ B_tab) (hH₁ : 0 ≤ H₁) (hH : H₁ ≤ H₂) (hMv : 0 ≤ M_v) (hMvv : 0 ≤ M_vv) :
    cubicDefectBound K B_tab H₁ M_v M_vv ≤ cubicDefectBound K B_tab H₂ M_v M_vv := by
  have hH₂ : 0 ≤ H₂ := hH₁.trans hH
  dsimp only [cubicDefectBound, stageThirdDerivBound, stageC_df1, stageC_Z1, stageC_E, flowFourthDerivBound]
  gcongr

private theorem collarStepStepLipBound_mono' {K H₁ H₂ M_v M_vv B_tab A_cub : ℝ}
    (hK : 0 ≤ K) (hBt : 0 ≤ B_tab) (hH₁ : 0 ≤ H₁) (hH : H₁ ≤ H₂)
    (hMv : 0 ≤ M_v) (hMvv : 0 ≤ M_vv) (hAc : 0 ≤ A_cub) :
    collarStepStepLipBound K H₁ M_v M_vv B_tab A_cub ≤
      collarStepStepLipBound K H₂ M_v M_vv B_tab A_cub := by
  have hcb := cubicDefectBound_mono' hK hBt hH₁ hH hMv hMvv
  have hcb0 : 0 ≤ cubicDefectBound K B_tab H₁ M_v M_vv := le_trans zero_le_one (le_max_left ..)
  dsimp only [collarStepStepLipBound]
  have t1 : 2 * (4 * K * M_v^2 * H₁ + M_vv) ≤ 2 * (4 * K * M_v^2 * H₂ + M_vv) := by
    have : 4 * K * M_v^2 * H₁ ≤ 4 * K * M_v^2 * H₂ := mul_le_mul_of_nonneg_left hH (by positivity)
    linarith
  have t2 : A_cub * H₁ ≤ A_cub * H₂ := mul_le_mul_of_nonneg_left hH hAc
  have t3 : cubicDefectBound K B_tab H₁ M_v M_vv * H₁^2 ≤ cubicDefectBound K B_tab H₂ M_v M_vv * H₂^2 :=
    mul_le_mul hcb (pow_le_pow_left₀ hH₁ hH 2) (sq_nonneg H₁) (hcb0.trans hcb)
  linarith

private theorem collarRawDefectBound_mono' {K B_tab H₁ H₂ M_v M_vv P_φ B_gr DriftHi A_cub : ℝ}
    (hK : 0 ≤ K) (hBt : 0 ≤ B_tab) (hH₁ : 0 ≤ H₁) (hH : H₁ ≤ H₂)
    (hMv : 0 ≤ M_v) (hMvv : 0 ≤ M_vv) (hP : 0 ≤ P_φ) (hBgr : 0 ≤ B_gr)
    (hDr : 0 ≤ DriftHi) (hAc : 0 ≤ A_cub) :
    collarRawDefectBound K B_tab H₁ M_v M_vv P_φ B_gr DriftHi A_cub ≤
      collarRawDefectBound K B_tab H₂ M_v M_vv P_φ B_gr DriftHi A_cub := by
  have hcb := cubicDefectBound_mono' hK hBt hH₁ hH hMv hMvv
  have hcb0 : 0 ≤ cubicDefectBound K B_tab H₁ M_v M_vv := le_trans zero_le_one (le_max_left ..)
  have hcb20 : 0 ≤ cubicDefectBound K B_tab H₂ M_v M_vv := hcb0.trans hcb
  dsimp only [collarRawDefectBound]
  have hH₂ : 0 ≤ H₂ := hH₁.trans hH
  have hsum : A_cub + cubicDefectBound K B_tab H₁ M_v M_vv * H₁ ≤
      A_cub + cubicDefectBound K B_tab H₂ M_v M_vv * H₂ := by
    have := mul_le_mul hcb hH hH₁ hcb20
    linarith
  have hsum0 : 0 ≤ A_cub + cubicDefectBound K B_tab H₁ M_v M_vv * H₁ := by positivity
  have t1 : (1 + P_φ + B_gr) * cubicDefectBound K B_tab H₁ M_v M_vv ≤
      (1 + P_φ + B_gr) * cubicDefectBound K B_tab H₂ M_v M_vv :=
    mul_le_mul_of_nonneg_left hcb (by positivity)
  have t2 : (P_φ + B_gr) * (A_cub + cubicDefectBound K B_tab H₁ M_v M_vv * H₁)^2 * H₁^2 ≤
      (P_φ + B_gr) * (A_cub + cubicDefectBound K B_tab H₂ M_v M_vv * H₂)^2 * H₂^2 :=
    mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum0 hsum 2) (by positivity))
      (pow_le_pow_left₀ hH₁ hH 2) (sq_nonneg H₁) (by positivity)
  have t3 : (P_φ + B_gr) * DriftHi * (A_cub + cubicDefectBound K B_tab H₁ M_v M_vv * H₁) ≤
      (P_φ + B_gr) * DriftHi * (A_cub + cubicDefectBound K B_tab H₂ M_v M_vv * H₂) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  linarith

private theorem collarCorrDefectBound_mono_H {K B_tab H₁ H₂ M_v M_vv P_φ B_gr DriftHi A_cub B_res : ℝ}
    (hK : 0 ≤ K) (hBt : 0 ≤ B_tab) (hH₁ : 0 ≤ H₁) (hH : H₁ ≤ H₂)
    (hMv : 0 ≤ M_v) (hMvv : 0 ≤ M_vv) (hP : 0 ≤ P_φ) (hBgr : 0 ≤ B_gr)
    (hDr : 0 ≤ DriftHi) (hAc : 0 ≤ A_cub) (hBr : 0 ≤ B_res) :
    collarCorrDefectBound K B_tab H₁ M_v M_vv P_φ B_gr DriftHi A_cub B_res ≤
      collarCorrDefectBound K B_tab H₂ M_v M_vv P_φ B_gr DriftHi A_cub B_res := by
  have hraw := collarRawDefectBound_mono' hK hBt hH₁ hH hMv hMvv hP hBgr hDr hAc
  have hclip := collarStepStepLipBound_mono' hK hBt hH₁ hH hMv hMvv hAc
  have hH₂ : 0 ≤ H₂ := hH₁.trans hH
  have hclip0 : 0 ≤ collarStepStepLipBound K H₁ M_v M_vv B_tab A_cub := by
    have : 0 ≤ cubicDefectBound K B_tab H₁ M_v M_vv := le_trans zero_le_one (le_max_left ..)
    dsimp [collarStepStepLipBound]; positivity
  dsimp only [collarCorrDefectBound]
  have hcx_le :
      K * B_res + 6 * B_tab^2 * K^2 * H₁ * B_res + 4 * B_tab * K * H₁^2 * B_res^2 ≤
      K * B_res + 6 * B_tab^2 * K^2 * H₂ * B_res + 4 * B_tab * K * H₂^2 * B_res^2 := by
    have s1 : 6 * B_tab^2 * K^2 * H₁ * B_res ≤ 6 * B_tab^2 * K^2 * H₂ * B_res := by
      gcongr
    have s2 : 4 * B_tab * K * H₁^2 * B_res^2 ≤ 4 * B_tab * K * H₂^2 * B_res^2 := by
      gcongr
    linarith
  have hcx0 : 0 ≤ K * B_res + 6 * B_tab^2 * K^2 * H₁ * B_res + 4 * B_tab * K * H₁^2 * B_res^2 := by positivity
  have t1 : (1 + (P_φ + B_gr)) * (6 * B_tab^2 * K^2 * B_res + 4 * B_tab * K * H₁ * B_res^2) ≤
      (1 + (P_φ + B_gr)) * (6 * B_tab^2 * K^2 * B_res + 4 * B_tab * K * H₂ * B_res^2) := by
    gcongr
  have h1 : (K * B_res + 6 * B_tab^2 * K^2 * H₁ * B_res + 4 * B_tab * K * H₁^2 * B_res^2)^2 * H₁^2 ≤
      (K * B_res + 6 * B_tab^2 * K^2 * H₂ * B_res + 4 * B_tab * K * H₂^2 * B_res^2)^2 * H₂^2 :=
    mul_le_mul (pow_le_pow_left₀ hcx0 hcx_le 2) (pow_le_pow_left₀ hH₁ hH 2) (sq_nonneg H₁) (by positivity)
  have h2 : (DriftHi + collarStepStepLipBound K H₁ M_v M_vv B_tab A_cub * H₁) *
        (K * B_res + 6 * B_tab^2 * K^2 * H₁ * B_res + 4 * B_tab * K * H₁^2 * B_res^2) ≤
      (DriftHi + collarStepStepLipBound K H₂ M_v M_vv B_tab A_cub * H₂) *
        (K * B_res + 6 * B_tab^2 * K^2 * H₂ * B_res + 4 * B_tab * K * H₂^2 * B_res^2) :=
    mul_le_mul (by have := mul_le_mul hclip hH hH₁ (hclip0.trans hclip); linarith) hcx_le hcx0
      (add_nonneg hDr (mul_nonneg (hclip0.trans hclip) hH₂))
  have t2 : (P_φ + B_gr) * ((K * B_res + 6 * B_tab^2 * K^2 * H₁ * B_res + 4 * B_tab * K * H₁^2 * B_res^2)^2 * H₁^2 +
        (DriftHi + collarStepStepLipBound K H₁ M_v M_vv B_tab A_cub * H₁) *
          (K * B_res + 6 * B_tab^2 * K^2 * H₁ * B_res + 4 * B_tab * K * H₁^2 * B_res^2)) ≤
      (P_φ + B_gr) * ((K * B_res + 6 * B_tab^2 * K^2 * H₂ * B_res + 4 * B_tab * K * H₂^2 * B_res^2)^2 * H₂^2 +
        (DriftHi + collarStepStepLipBound K H₂ M_v M_vv B_tab A_cub * H₂) *
          (K * B_res + 6 * B_tab^2 * K^2 * H₂ * B_res + 4 * B_tab * K * H₂^2 * B_res^2)) :=
    mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
  have t3 : B_res * (4 * DriftHi^2 + collarStepStepLipBound K H₁ M_v M_vv B_tab A_cub +
        (K * B_res + 6 * B_tab^2 * K^2 * H₁ * B_res + 4 * B_tab * K * H₁^2 * B_res^2) * H₁) ≤
      B_res * (4 * DriftHi^2 + collarStepStepLipBound K H₂ M_v M_vv B_tab A_cub +
        (K * B_res + 6 * B_tab^2 * K^2 * H₂ * B_res + 4 * B_tab * K * H₂^2 * B_res^2) * H₂) := by
    have := mul_le_mul hcx_le hH hH₁ (hcx0.trans hcx_le)
    exact mul_le_mul_of_nonneg_left (by linarith) hBr
  linarith

private theorem collarCorrDefectBound_pos {K B_tab H M_v M_vv P_φ B_gr DriftHi A_cub B_res : ℝ}
    (hK : 0 ≤ K) (hBt : 0 ≤ B_tab) (hH : 0 ≤ H) (_hMv : 0 ≤ M_v) (hMvv : 0 ≤ M_vv)
    (hP : 0 ≤ P_φ) (hBgr : 0 ≤ B_gr) (hDr : 0 ≤ DriftHi) (hAc : 0 ≤ A_cub) (hBr : 0 ≤ B_res) :
    0 < collarCorrDefectBound K B_tab H M_v M_vv P_φ B_gr DriftHi A_cub B_res := by
  have h1 : 1 ≤ collarCorrDefectBound K B_tab H M_v M_vv P_φ B_gr DriftHi A_cub B_res := by
    have hcd1 : 1 ≤ cubicDefectBound K B_tab H M_v M_vv := le_max_left ..
    have hraw1 : 1 ≤ collarRawDefectBound K B_tab H M_v M_vv P_φ B_gr DriftHi A_cub := by
      dsimp only [collarRawDefectBound]
      have hcd0 : 0 ≤ cubicDefectBound K B_tab H M_v M_vv := zero_le_one.trans hcd1
      have h_lead : 1 ≤ (1 + P_φ + B_gr) * cubicDefectBound K B_tab H M_v M_vv := by nlinarith
      have t2 : 0 ≤ (P_φ + B_gr) * (A_cub + cubicDefectBound K B_tab H M_v M_vv * H)^2 * H^2 := by positivity
      have t3 : 0 ≤ (P_φ + B_gr) * DriftHi * (A_cub + cubicDefectBound K B_tab H M_v M_vv * H) := by positivity
      linarith
    have hcd0 : 0 ≤ cubicDefectBound K B_tab H M_v M_vv := zero_le_one.trans hcd1
    have hclip0 : 0 ≤ collarStepStepLipBound K H M_v M_vv B_tab A_cub := by
      dsimp only [collarStepStepLipBound]; positivity
    dsimp only [collarCorrDefectBound]
    have e1 : 0 ≤ (1 + (P_φ + B_gr)) * (6 * B_tab^2 * K^2 * B_res + 4 * B_tab * K * H * B_res^2) := by positivity
    have e2 : 0 ≤ (P_φ + B_gr) * ((K * B_res + 6 * B_tab^2 * K^2 * H * B_res + 4 * B_tab * K * H^2 * B_res^2)^2 * H^2 +
        (DriftHi + collarStepStepLipBound K H M_v M_vv B_tab A_cub * H) *
          (K * B_res + 6 * B_tab^2 * K^2 * H * B_res + 4 * B_tab * K * H^2 * B_res^2)) := by positivity
    have e3 : 0 ≤ B_res * (4 * DriftHi^2 + collarStepStepLipBound K H M_v M_vv B_tab A_cub +
        (K * B_res + 6 * B_tab^2 * K^2 * H * B_res + 4 * B_tab * K * H^2 * B_res^2) * H) := by positivity
    linarith
  linarith

set_option maxHeartbeats 2400000 in
private theorem r04_threshold_budgets {U' : Uniform}
    {R H d K_vec Bt M_v M_vv P_7 M_hat B_sf B_coeff C_inc C_base R_box H_box r_sq_cap : ℝ}
    (valid' : U'.valid) (hR : 0 < R) (hH : 0 < H) (hd : 0 < d)
    (hK1 : 1 ≤ K_vec) (hBt1 : 1 ≤ Bt) (hMv0 : 0 ≤ M_v) (hMvv0 : 0 ≤ M_vv)
    (hP1 : 1 ≤ P_7) (hMhat0 : 0 ≤ M_hat) (hBsf1 : 1 ≤ B_sf) (hBc : 0 < B_coeff)
    (hCinc1 : 1 ≤ C_inc) (hCb : 0 < C_base) (hRbox : 0 < R_box) (hHbox : 0 < H_box)
    (hrsq : 0 < r_sq_cap) :
    ∃ r₀ > (0 : ℝ), ∃ h₀ > (0 : ℝ),
      r₀ ≤ R ∧ r₀ ≤ 1 / 2 ∧ r₀ ≤ R_box ∧ r₀^2 ≤ r_sq_cap ∧
      h₀ ≤ H ∧ h₀ ≤ 1 ∧ h₀ ≤ H_box / 2 ∧
      (2 * h₀ * Bt * K_vec ≤ 1 / 2) ∧
      (2 * h₀ * Bt * K_vec ≤ d / 4) ∧
      (h₀ * K_vec ≤ 1 / 2) ∧
      (3 * h₀ * K_vec ≤ d / 4) ∧
      (2 * h₀ * U'.driftHi ≤ U'.δ / 4) ∧
      ((M_hat + cubicDefectBound K_vec Bt h₀ M_v M_vv * h₀) * h₀^2 ≤ U'.driftLo / 2) ∧
      (h₀^2 * B_coeff ≤ d / 8) ∧
      (collarStepStepLipBound K_vec h₀ M_v M_vv Bt M_hat * h₀ +
        (K_vec * B_coeff + 6 * Bt^2 * K_vec^2 * h₀ * B_coeff +
          4 * Bt * K_vec * h₀^2 * B_coeff^2) * h₀^2 ≤ U'.driftLo / 2) ∧
      (2 * Bt^2 * K_vec * h₀ * (M_v + 2 * K_vec * U'.graphBound) ≤ U'.driftLo / 4) ∧
      (2 * Bt^2 * K_vec * h₀ * (M_v + K_vec) ≤ U'.driftLo / 4) ∧
      (h₀ * Bt * K_vec ≤ min (1 / 2) (d / 16)) ∧
      (h₀^2 * B_coeff ≤ min (min (1 / 2) (2 * U'.graphBound)) (U'.driftLo / (4 * K_vec))) ∧
      ∀ r h : ℝ, r ∈ Ioc 0 r₀ → h ∈ Ioc 0 h₀ →
        let γ := U'.δ / 4
        let ρ_v := min (min (1 / 2) (2 * U'.graphBound)) (U'.driftLo / (4 * K_vec))
        let C_corr := collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff
        let ℓ := max (2 * C_inc / γ + 1) (B_sf + B_coeff + (2 * C_corr) / U'.driftLo + 1)
        let D_p := K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 8 * Bt * K_vec
        collarContractCheck U'.δ K_vec Bt h₀ P_7 U'.graphBound B_coeff U'.driftHi r ∧
        (r^2 ≤ d / 16) ∧
        (C_inc * h ≤ 1 / 2) ∧
        (C_inc * h₀ * r^2 ≤ U'.δ / 2) ∧
        (r^2 * ℓ * (1 + ℓ) ≤ 1) ∧
        (C_inc * h * (1 + ℓ) ≤ 1 / 4) ∧
        (C_inc * h * r^2 * (1 + 2 * C_inc * h + 2 * ℓ) ≤ 1 / 2) ∧
        (ℓ * (2 * U'.driftHi * h * r^2) ≤ 1 / 2) ∧
        ((C_corr / γ) * h^3 * r^2 + h^2 * r^2 * B_coeff ≤ ρ_v / 2) ∧
        (C_base * h + B_sf * (C_base * h * r^2) ≤ ρ_v / 2) ∧
        (r^2 * (B_sf * K_vec + 8 * Bt * K_vec * (1 + P_7) + K_vec * (1 + P_7) + P_7 * C_inc * D_p * h₀) +
          (6 * Bt^2 * K_vec^2 * (1 + P_7) + 2 * P_7 * D_p^2) * h ≤ U'.δ / 4) ∧
        (h * ((1 + P_7) * K_vec) ≤ 1 / 2) := by
  have hK0 : 0 ≤ K_vec := zero_le_one.trans hK1
  have hBt0 : 0 ≤ Bt := zero_le_one.trans hBt1
  have hP0 : 0 ≤ P_7 := zero_le_one.trans hP1
  have hBsf0 : 0 ≤ B_sf := zero_le_one.trans hBsf1
  have hCinc0 : 0 ≤ C_inc := zero_le_one.trans hCinc1
  have hgr0 : 0 ≤ U'.graphBound := valid'.2.2.1.le
  have hdl : 0 < U'.driftLo := valid'.2.2.2.1
  have hdh : 0 < U'.driftHi := valid'.2.2.2.2.1
  have hδ : 0 < U'.δ := valid'.1
  let γ : ℝ := U'.δ / 4
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let ρ_v : ℝ := min (min (1 / 2) (2 * U'.graphBound)) (U'.driftLo / (4 * K_vec))
  have hρ_pos : 0 < ρ_v := lt_min (lt_min (by norm_num) (by linarith [valid'.2.2.1]))
    (div_pos hdl (by positivity))
  let H_cub : ℝ := cubicDefectBound K_vec Bt 1 M_v M_vv
  have hHcub0 : 0 ≤ H_cub := le_trans zero_le_one (le_max_left ..)
  let H_clip : ℝ := collarStepStepLipBound K_vec 1 M_v M_vv Bt M_hat
  have hHclip0 : 0 ≤ H_clip := by dsimp [H_clip, collarStepStepLipBound]; positivity
  let H_x : ℝ := K_vec * B_coeff + 6 * Bt^2 * K_vec^2 * 1 * B_coeff + 4 * Bt * K_vec * 1^2 * B_coeff^2
  have hHx0 : 0 ≤ H_x := by dsimp [H_x]; positivity
  let C_corr_1 : ℝ := collarCorrDefectBound K_vec Bt 1 M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff
  have hCc1_pos : 0 < C_corr_1 := collarCorrDefectBound_pos hK0 hBt0 zero_le_one hMv0 hMvv0
    hP0 hgr0 hdh.le hMhat0 hBc.le
  let ℓ_top : ℝ := max (2 * C_inc / γ + 1) (B_sf + B_coeff + (2 * C_corr_1) / U'.driftLo + 1)
  have hℓtop_pos : 0 < ℓ_top := lt_of_lt_of_le (by positivity) (le_max_left ..)
  let D_p1 : ℝ := K_vec + 6 * Bt^2 * K_vec^2 * 1 + 8 * Bt * K_vec
  have hDp1_0 : 0 ≤ D_p1 := by dsimp [D_p1]; positivity
  let P_c1 : ℝ := P_7 + U'.graphBound + 1^2 * B_coeff
  let C_init1 : ℝ := 2 * U'.graphBound + 1^2 * B_coeff
  let D_dx1 : ℝ := 2 * K_vec + 6 * Bt^2 * K_vec^2 * 1 + 4 * Bt * K_vec * C_init1
  let C_01 : ℝ := 6 * Bt^2 * K_vec^2 * (1 + P_c1) + K_vec * 1 * B_coeff * (2 + P_c1)
  have hPc1_0 : 0 ≤ P_c1 := by dsimp [P_c1]; positivity
  have hCinit1_0 : 0 ≤ C_init1 := by dsimp [C_init1]; positivity
  have hDdx1_0 : 0 ≤ D_dx1 := by dsimp [D_dx1]; positivity
  have hC01_0 : 0 ≤ C_01 := by dsimp [C_01]; positivity
  let h₀_r03 : ℝ := min H (min 1 (min (H_box / 2) (min (1 / (4 * Bt * K_vec))
    (min (d / (8 * Bt * K_vec)) (min (1 / (2 * K_vec)) (min (d / (12 * K_vec))
    (min (U'.δ / (8 * U'.driftHi)) (min (Real.sqrt ((U'.driftLo / 2) / (M_hat + H_cub * 1 + 1)))
    (min (Real.sqrt ((d / 8) / (B_coeff + 1)))
    (min ((U'.driftLo / 4) / (H_clip + 1)) (Real.sqrt ((U'.driftLo / 4) / (H_x + 1)))))))))))))
  have hh0_r03 : 0 < h₀_r03 := lt_min hH (lt_min zero_lt_one (lt_min (half_pos hHbox)
    (lt_min (div_pos one_pos (by positivity))
    (lt_min (div_pos hd (by positivity))
    (lt_min (div_pos one_pos (by positivity))
    (lt_min (div_pos hd (by positivity))
    (lt_min (div_pos hδ (by positivity))
    (lt_min (Real.sqrt_pos.mpr (div_pos (half_pos hdl) (by positivity)))
    (lt_min (Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity)))
    (lt_min (div_pos (by positivity) (by positivity))
      (Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity)))))))))))))
  let h₀_contr : ℝ := min ((U'.driftLo / 4) / (2 * Bt^2 * K_vec * (M_v + 2 * K_vec * U'.graphBound + K_vec) + 1))
    (min (1 / (2 * ((1 + P_7 + U'.graphBound) * K_vec)))
    (min ((U'.δ / 8) / (C_01 + 1))
    (min ((U'.δ / 8) / (6 * Bt^2 * K_vec^2 * (1 + P_7) + 2 * P_7 * D_p1^2 + 1))
      ((d / 16) / (Bt * K_vec)))))
  have hh0_contr : 0 < h₀_contr := lt_min
    (div_pos (by positivity) (by positivity))
    (lt_min (div_pos one_pos (by positivity))
    (lt_min (div_pos (by positivity) (by positivity))
    (lt_min (div_pos (by positivity) (by positivity))
      (div_pos (by positivity) (by positivity)))))
  let h₀_anch : ℝ := min (1 / (2 * C_inc)) (min (Real.sqrt (ρ_v / (4 * B_coeff + 1)))
    (min (1 / (4 * C_inc * (1 + ℓ_top)))
    (min (1 / (2 * C_inc * (1 + 2 * C_inc + 2 * ℓ_top)))
    (min (1 / (4 * ℓ_top * U'.driftHi + 1))
    (min ((ρ_v / 4) / (C_corr_1 / γ + 1)) ((ρ_v / 2) / (C_base * (1 + B_sf) + 1)))))))
  have hh0_anch : 0 < h₀_anch := lt_min
    (div_pos one_pos (by positivity))
    (lt_min (Real.sqrt_pos.mpr (div_pos hρ_pos (by positivity)))
    (lt_min (div_pos one_pos (by positivity))
    (lt_min (div_pos one_pos (by positivity))
    (lt_min (div_pos one_pos (by positivity))
    (lt_min (div_pos (by positivity) (by positivity))
      (div_pos (by positivity) (by positivity)))))))
  let h₀ : ℝ := min h₀_r03 (min h₀_contr h₀_anch)
  have hh₀ : 0 < h₀ := lt_min hh0_r03 (lt_min hh0_contr hh0_anch)
  let r_sq_anch : ℝ := min (d / 16) (min ((U'.δ / 2) / (C_inc + 1))
    (min ((U'.δ / 8) / (C_init1 * ((1 + P_c1) * (4 * Bt * K_vec) + P_c1 * D_dx1^2) +
        (P_7 + U'.graphBound) * (2 * U'.driftHi) * K_vec + 1))
    (min ((U'.δ / 8) / (B_sf * K_vec + 8 * Bt * K_vec * (1 + P_7) + K_vec * (1 + P_7) + P_7 * C_inc * D_p1 + 1))
      (1 / (ℓ_top * (1 + ℓ_top) + 1)))))
  have hrsq_anch : 0 < r_sq_anch := lt_min (by positivity) (lt_min (div_pos (by positivity) (by positivity))
    (lt_min (div_pos (by positivity) (by positivity))
    (lt_min (div_pos (by positivity) (by positivity))
      (div_pos one_pos (by positivity)))))
  let r₀ : ℝ := min R (min (1 / 2) (min R_box (min (Real.sqrt r_sq_cap) (Real.sqrt r_sq_anch))))
  have hr₀ : 0 < r₀ := lt_min hR (lt_min (by norm_num) (lt_min hRbox
    (lt_min (Real.sqrt_pos.mpr hrsq) (Real.sqrt_pos.mpr hrsq_anch))))
  have hh_r03 : h₀ ≤ h₀_r03 := min_le_left ..
  have hh_ctr : h₀ ≤ h₀_contr := (min_le_right ..).trans (min_le_left ..)
  have hh_anc : h₀ ≤ h₀_anch := (min_le_right ..).trans (min_le_right ..)
  have hhH : h₀ ≤ H := hh_r03.trans (min_le_left ..)
  have hh1 : h₀ ≤ 1 := hh_r03.trans ((min_le_right ..).trans (min_le_left ..))
  have hhHb : h₀ ≤ H_box / 2 := hh_r03.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hrR : r₀ ≤ R := min_le_left ..
  have hr_half : r₀ ≤ 1 / 2 := (min_le_right ..).trans (min_le_left ..)
  have hrRb : r₀ ≤ R_box := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hr_cap : r₀^2 ≤ r_sq_cap := by
    have h1 : r₀ ≤ Real.sqrt r_sq_cap :=
      (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
    calc r₀^2 ≤ (Real.sqrt r_sq_cap)^2 := pow_le_pow_left₀ hr₀.le h1 2
      _ = r_sq_cap := Real.sq_sqrt hrsq.le
  have h1_4BK : 2 * h₀ * Bt * K_vec ≤ 1 / 2 := by
    have h1 : h₀ ≤ 1 / (4 * Bt * K_vec) :=
      hh_r03.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
    have h2 : h₀ * (4 * Bt * K_vec) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have h1_dBK : 2 * h₀ * Bt * K_vec ≤ d / 4 := by
    have h1 : h₀ ≤ d / (8 * Bt * K_vec) :=
      hh_r03.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans (min_le_left ..)))))
    have h2 : h₀ * (8 * Bt * K_vec) ≤ d := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have h1_2K : h₀ * K_vec ≤ 1 / 2 := by
    have h1 : h₀ ≤ 1 / (2 * K_vec) :=
      hh_r03.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))))
    have h2 : h₀ * (2 * K_vec) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have h1_dK : 3 * h₀ * K_vec ≤ d / 4 := by
    have h1 : h₀ ≤ d / (12 * K_vec) :=
      hh_r03.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))))))
    have h2 : h₀ * (12 * K_vec) ≤ d := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have h1_dr : 2 * h₀ * U'.driftHi ≤ U'.δ / 4 := by
    have h1 : h₀ ≤ U'.δ / (8 * U'.driftHi) :=
      hh_r03.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
          ((min_le_right ..).trans (min_le_left ..))))))))
    have h2 : h₀ * (8 * U'.driftHi) ≤ U'.δ := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have h1_cub : (M_hat + cubicDefectBound K_vec Bt h₀ M_v M_vv * h₀) * h₀^2 ≤ U'.driftLo / 2 := by
    have h1 : h₀ ≤ Real.sqrt ((U'.driftLo / 2) / (M_hat + H_cub * 1 + 1)) :=
      hh_r03.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
          ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))))))))
    have hden : 0 < M_hat + H_cub * 1 + 1 := by positivity
    have hsq : h₀^2 ≤ (U'.driftLo / 2) / (M_hat + H_cub * 1 + 1) := by
      calc h₀^2 ≤ (Real.sqrt ((U'.driftLo / 2) / (M_hat + H_cub * 1 + 1)))^2 := pow_le_pow_left₀ hh₀.le h1 2
        _ = (U'.driftLo / 2) / (M_hat + H_cub * 1 + 1) := Real.sq_sqrt (div_nonneg (by positivity) hden.le)
    have h2 : (M_hat + H_cub * 1 + 1) * h₀^2 ≤ U'.driftLo / 2 := by
      have h2' := (le_div_iff₀ hden).mp hsq
      linarith
    have hcb_le := cubicDefectBound_mono' hK0 hBt0 hh₀.le hh1 hMv0 hMvv0
    have hcoeff_le : M_hat + cubicDefectBound K_vec Bt h₀ M_v M_vv * h₀ ≤ M_hat + H_cub * 1 + 1 := by
      have := mul_le_mul hcb_le hh1 hh₀.le hHcub0
      linarith
    exact (mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg h₀)).trans h2
  have h1_room : h₀^2 * B_coeff ≤ d / 8 := by
    have h1 : h₀ ≤ Real.sqrt ((d / 8) / (B_coeff + 1)) :=
      hh_r03.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
          ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))))))))
    have hden : 0 < B_coeff + 1 := by positivity
    have hsq : h₀^2 ≤ (d / 8) / (B_coeff + 1) := by
      calc h₀^2 ≤ (Real.sqrt ((d / 8) / (B_coeff + 1)))^2 := pow_le_pow_left₀ hh₀.le h1 2
        _ = (d / 8) / (B_coeff + 1) := Real.sq_sqrt (div_nonneg (by positivity) hden.le)
    have h2 := (le_div_iff₀ hden).mp hsq
    linarith [sq_nonneg h₀]
  have h1_cstay : collarStepStepLipBound K_vec h₀ M_v M_vv Bt M_hat * h₀ +
      (K_vec * B_coeff + 6 * Bt^2 * K_vec^2 * h₀ * B_coeff +
        4 * Bt * K_vec * h₀^2 * B_coeff^2) * h₀^2 ≤ U'.driftLo / 2 := by
    have h1 : h₀ ≤ (U'.driftLo / 4) / (H_clip + 1) :=
      hh_r03.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
          ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
            ((min_le_right ..).trans (min_le_left ..)))))))))))
    have h2 : h₀ ≤ Real.sqrt ((U'.driftLo / 4) / (H_x + 1)) :=
      hh_r03.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
          ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
            ((min_le_right ..).trans (min_le_right ..)))))))))))
    have hden1 : 0 < H_clip + 1 := by positivity
    have hden2 : 0 < H_x + 1 := by positivity
    have hm1 : (H_clip + 1) * h₀ ≤ U'.driftLo / 4 := by
      rw [mul_comm]; exact (le_div_iff₀ hden1).mp h1
    have hsq2 : h₀^2 ≤ (U'.driftLo / 4) / (H_x + 1) := by
      calc h₀^2 ≤ (Real.sqrt ((U'.driftLo / 4) / (H_x + 1)))^2 := pow_le_pow_left₀ hh₀.le h2 2
        _ = (U'.driftLo / 4) / (H_x + 1) := Real.sq_sqrt (div_nonneg (by positivity) hden2.le)
    have hm2 : (H_x + 1) * h₀^2 ≤ U'.driftLo / 4 := by
      rw [mul_comm]; exact (le_div_iff₀ hden2).mp hsq2
    have hclip_le := collarStepStepLipBound_mono' hK0 hBt0 hh₀.le hh1 hMv0 hMvv0 hMhat0
    have hx_le : K_vec * B_coeff + 6 * Bt^2 * K_vec^2 * h₀ * B_coeff + 4 * Bt * K_vec * h₀^2 * B_coeff^2 ≤ H_x := by
      have hh2_1 : h₀^2 ≤ 1^2 := pow_le_pow_left₀ hh₀.le hh1 2
      dsimp [H_x]; gcongr
    have t1 : collarStepStepLipBound K_vec h₀ M_v M_vv Bt M_hat * h₀ ≤ U'.driftLo / 4 :=
      (mul_le_mul_of_nonneg_right (by linarith) hh₀.le).trans hm1
    have hHx1 : H_x * h₀^2 ≤ (H_x + 1) * h₀^2 := by linarith [sq_nonneg h₀]
    have t2 : (K_vec * B_coeff + 6 * Bt^2 * K_vec^2 * h₀ * B_coeff + 4 * Bt * K_vec * h₀^2 * B_coeff^2) * h₀^2 ≤
        U'.driftLo / 4 :=
      (mul_le_mul_of_nonneg_right hx_le (sq_nonneg h₀)).trans (hHx1.trans hm2)
    linarith
  have h2_dr1 : 2 * Bt^2 * K_vec * h₀ * (M_v + 2 * K_vec * U'.graphBound) ≤ U'.driftLo / 4 := by
    have h1 : h₀ ≤ (U'.driftLo / 4) / (2 * Bt^2 * K_vec * (M_v + 2 * K_vec * U'.graphBound + K_vec) + 1) :=
      hh_ctr.trans (min_le_left ..)
    have hden : 0 < 2 * Bt^2 * K_vec * (M_v + 2 * K_vec * U'.graphBound + K_vec) + 1 := by positivity
    have h2 : h₀ * (2 * Bt^2 * K_vec * (M_v + 2 * K_vec * U'.graphBound + K_vec) + 1) ≤ U'.driftLo / 4 :=
      (le_div_iff₀ hden).mp h1
    have hle : 2 * Bt^2 * K_vec * h₀ * (M_v + 2 * K_vec * U'.graphBound) ≤
        h₀ * (2 * Bt^2 * K_vec * (M_v + 2 * K_vec * U'.graphBound + K_vec) + 1) := by
      have hK_add : 0 ≤ 2 * Bt^2 * K_vec * h₀ * K_vec := by positivity
      linarith
    exact hle.trans h2
  have h2_dr2 : 2 * Bt^2 * K_vec * h₀ * (M_v + K_vec) ≤ U'.driftLo / 4 := by
    have h1 : h₀ ≤ (U'.driftLo / 4) / (2 * Bt^2 * K_vec * (M_v + 2 * K_vec * U'.graphBound + K_vec) + 1) :=
      hh_ctr.trans (min_le_left ..)
    have hden : 0 < 2 * Bt^2 * K_vec * (M_v + 2 * K_vec * U'.graphBound + K_vec) + 1 := by positivity
    have h2 : h₀ * (2 * Bt^2 * K_vec * (M_v + 2 * K_vec * U'.graphBound + K_vec) + 1) ≤ U'.driftLo / 4 :=
      (le_div_iff₀ hden).mp h1
    have hle : 2 * Bt^2 * K_vec * h₀ * (M_v + K_vec) ≤
        h₀ * (2 * Bt^2 * K_vec * (M_v + 2 * K_vec * U'.graphBound + K_vec) + 1) := by
      have hKG : 0 ≤ 2 * Bt^2 * K_vec * h₀ * (2 * K_vec * U'.graphBound) := by positivity
      linarith
    exact hle.trans h2
  have h2_small : h₀ * Bt * K_vec ≤ min (1 / 2) (d / 16) := by
    have ht1 : h₀ * Bt * K_vec ≤ 1 / 2 := by linarith [h1_4BK, show 0 ≤ h₀ * Bt * K_vec by positivity]
    have h1 : h₀ ≤ (d / 16) / (Bt * K_vec) :=
      hh_ctr.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
    have ht2 : h₀ * Bt * K_vec ≤ d / 16 := by
      have h2 := (le_div_iff₀ (by positivity : 0 < Bt * K_vec)).mp h1
      linarith
    exact le_min ht1 ht2
  have h2_tube : h₀^2 * B_coeff ≤ ρ_v := by
    have h1 : h₀ ≤ Real.sqrt (ρ_v / (4 * B_coeff + 1)) :=
      hh_anc.trans ((min_le_right ..).trans (min_le_left ..))
    have hden : 0 < 4 * B_coeff + 1 := by positivity
    have hsq : h₀^2 ≤ ρ_v / (4 * B_coeff + 1) := by
      calc h₀^2 ≤ (Real.sqrt (ρ_v / (4 * B_coeff + 1)))^2 := pow_le_pow_left₀ hh₀.le h1 2
        _ = ρ_v / (4 * B_coeff + 1) := Real.sq_sqrt (div_nonneg hρ_pos.le hden.le)
    have h2 : h₀^2 * (4 * B_coeff + 1) ≤ ρ_v := (le_div_iff₀ hden).mp hsq
    nlinarith [sq_nonneg h₀, hBc]
  have h1_c0 : h₀ ≤ (U'.δ / 8) / (C_01 + 1) :=
    hh_ctr.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have h1_dp : h₀ ≤ (U'.δ / 8) / (6 * Bt^2 * K_vec^2 * (1 + P_7) + 2 * P_7 * D_p1^2 + 1) :=
    hh_ctr.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
  have h_dv_r_cap : ∀ r : ℝ, r^2 ≤ r_sq_anch →
      r^2 ≤ d / 16 ∧
      r^2 * (C_inc + 1) ≤ U'.δ / 2 ∧
      r^2 * (C_init1 * ((1 + P_c1) * (4 * Bt * K_vec) + P_c1 * D_dx1^2) +
        (P_7 + U'.graphBound) * (2 * U'.driftHi) * K_vec + 1) ≤ U'.δ / 8 ∧
      r^2 * (B_sf * K_vec + 8 * Bt * K_vec * (1 + P_7) + K_vec * (1 + P_7) + P_7 * C_inc * D_p1 + 1) ≤ U'.δ / 8 ∧
      r^2 * (ℓ_top * (1 + ℓ_top) + 1) ≤ 1 := by
    intro r hr_a
    refine ⟨hr_a.trans (min_le_left ..), ?_, ?_, ?_, ?_⟩
    · exact (le_div_iff₀ (by positivity)).mp (hr_a.trans ((min_le_right ..).trans (min_le_left ..)))
    · exact (le_div_iff₀ (by positivity)).mp
        (hr_a.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
    · exact (le_div_iff₀ (by positivity)).mp
        (hr_a.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))))
    · exact (le_div_iff₀ (by positivity)).mp
        (hr_a.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))))
  have h_anc_h_cap :
      h₀ * (2 * C_inc) ≤ 1 ∧
      h₀^2 * (4 * B_coeff + 1) ≤ ρ_v ∧
      h₀ * (4 * C_inc * (1 + ℓ_top)) ≤ 1 ∧
      h₀ * (2 * C_inc * (1 + 2 * C_inc + 2 * ℓ_top)) ≤ 1 ∧
      h₀ * (4 * ℓ_top * U'.driftHi + 1) ≤ 1 ∧
      h₀ * (C_corr_1 / γ + 1) ≤ ρ_v / 4 ∧
      h₀ * (C_base * (1 + B_sf) + 1) ≤ ρ_v / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (le_div_iff₀ (by positivity)).mp (hh_anc.trans (min_le_left ..))
    · have h1 : h₀ ≤ Real.sqrt (ρ_v / (4 * B_coeff + 1)) := hh_anc.trans ((min_le_right ..).trans (min_le_left ..))
      have hsq : h₀^2 ≤ ρ_v / (4 * B_coeff + 1) := by
        calc h₀^2 ≤ (Real.sqrt (ρ_v / (4 * B_coeff + 1)))^2 := pow_le_pow_left₀ hh₀.le h1 2
          _ = ρ_v / (4 * B_coeff + 1) := Real.sq_sqrt (div_nonneg hρ_pos.le (by positivity))
      exact (le_div_iff₀ (by positivity)).mp hsq
    · exact (le_div_iff₀ (by positivity)).mp (hh_anc.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
    · exact (le_div_iff₀ (by positivity)).mp
        (hh_anc.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))))
    · exact (le_div_iff₀ (by positivity)).mp
        (hh_anc.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
          ((min_le_right ..).trans (min_le_left ..))))))
    · exact (le_div_iff₀ (by positivity)).mp
        (hh_anc.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
          ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))))))
    · exact (le_div_iff₀ (by positivity)).mp
        (hh_anc.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
          ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))))))
  refine ⟨r₀, hr₀, h₀, hh₀, hrR, hr_half, hrRb, hr_cap, hhH, hh1, hhHb,
    h1_4BK, h1_dBK, h1_2K, h1_dK, h1_dr, h1_cub, h1_room, h1_cstay,
    h2_dr1, h2_dr2, h2_small, h2_tube, ?_⟩
  intro r h hr hh
  have hr0 : 0 < r := hr.1
  have hh_0 : 0 < h := hh.1
  have hr_anch : r^2 ≤ r_sq_anch := by
    have h1 : r ≤ Real.sqrt r_sq_anch :=
      hr.2.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
    calc r^2 ≤ (Real.sqrt r_sq_anch)^2 := pow_le_pow_left₀ hr0.le h1 2
      _ = r_sq_anch := Real.sq_sqrt hrsq_anch.le
  obtain ⟨hr_d16, hr_uδ, hr_ctr2, hr_dv_r, hr_ell_r⟩ := h_dv_r_cap r hr_anch
  obtain ⟨ha_ch, ha_tube, ha_cone, ha_inv, ha_dr, ha_err, ha_opp⟩ := h_anc_h_cap
  have hr1 : r ≤ 1 := hr.2.trans (hr_half.trans (by norm_num))
  have hh_1 : h ≤ 1 := hh.2.trans hh1
  have hr2_1 : r^2 ≤ 1 := pow_le_one₀ hr0.le hr1
  have hCc_le : collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff ≤ C_corr_1 :=
    collarCorrDefectBound_mono_H hK0 hBt0 hh₀.le hh1 hMv0 hMvv0 hP0 hgr0 hdh.le hMhat0 hBc.le
  have hℓ_le : max (2 * C_inc / γ + 1) (B_sf + B_coeff + (2 *
      collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff) / U'.driftLo + 1) ≤ ℓ_top :=
    max_le_max le_rfl (by gcongr)
  have hℓ0 : 0 ≤ max (2 * C_inc / γ + 1) (B_sf + B_coeff + (2 *
      collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff) / U'.driftLo + 1) :=
    le_trans (by positivity) (le_max_left ..)
  have h_damp : h₀ * ((1 + P_7 + U'.graphBound) * K_vec) ≤ 1 / 2 := by
    have h1 : h₀ ≤ 1 / (2 * ((1 + P_7 + U'.graphBound) * K_vec)) :=
      hh_ctr.trans ((min_le_right ..).trans (min_le_left ..))
    have h2 : h₀ * (2 * ((1 + P_7 + U'.graphBound) * K_vec)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have h_contract : collarContractCheck U'.δ K_vec Bt h₀ P_7 U'.graphBound B_coeff U'.driftHi r := by
    refine ⟨h_damp, ?_⟩
    have hh2_1 : h₀^2 ≤ 1^2 := pow_le_pow_left₀ hh₀.le hh1 2
    have hPc_le : P_7 + U'.graphBound + h₀^2 * B_coeff ≤ P_c1 := by dsimp [P_c1]; gcongr
    have hCi_le : 2 * U'.graphBound + h₀^2 * B_coeff ≤ C_init1 := by dsimp [C_init1]; gcongr
    have hCi0 : 0 ≤ 2 * U'.graphBound + h₀^2 * B_coeff := by positivity
    have hDdx_le : 2 * K_vec + 6 * Bt^2 * K_vec^2 * h₀ +
        4 * Bt * K_vec * (2 * U'.graphBound + h₀^2 * B_coeff) ≤ D_dx1 := by dsimp [D_dx1]; gcongr
    have hDdx0 : 0 ≤ 2 * K_vec + 6 * Bt^2 * K_vec^2 * h₀ +
        4 * Bt * K_vec * (2 * U'.graphBound + h₀^2 * B_coeff) := by positivity
    have hC0_le : 6 * Bt^2 * K_vec^2 * (1 + (P_7 + U'.graphBound + h₀^2 * B_coeff)) +
        K_vec * h₀ * B_coeff * (2 + (P_7 + U'.graphBound + h₀^2 * B_coeff)) ≤ C_01 := by dsimp [C_01]; gcongr
    have h_t1 : h₀ * (6 * Bt^2 * K_vec^2 * (1 + (P_7 + U'.graphBound + h₀^2 * B_coeff)) +
        K_vec * h₀ * B_coeff * (2 + (P_7 + U'.graphBound + h₀^2 * B_coeff))) ≤ U'.δ / 8 := by
      have hm := (le_div_iff₀ (by positivity : 0 < C_01 + 1)).mp h1_c0
      exact (mul_le_mul_of_nonneg_left (by linarith [hC0_le]) hh₀.le).trans hm
    have h_t2 : (2 * U'.graphBound + h₀^2 * B_coeff) * r^2 *
          ((1 + (P_7 + U'.graphBound + h₀^2 * B_coeff)) * (4 * Bt * K_vec) +
            (P_7 + U'.graphBound + h₀^2 * B_coeff) *
              (2 * K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 4 * Bt * K_vec * (2 * U'.graphBound + h₀^2 * B_coeff))^2 * h₀) +
        (P_7 + U'.graphBound) * (2 * U'.driftHi) * K_vec * r^2 ≤ U'.δ / 8 := by
      have hd2 : (2 * K_vec + 6 * Bt^2 * K_vec^2 * h₀ +
          4 * Bt * K_vec * (2 * U'.graphBound + h₀^2 * B_coeff))^2 * h₀ ≤ D_dx1^2 * 1 :=
        mul_le_mul (pow_le_pow_left₀ hDdx0 hDdx_le 2) hh1 hh₀.le (by positivity)
      have hpc_dx : (P_7 + U'.graphBound + h₀^2 * B_coeff) *
          ((2 * K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 4 * Bt * K_vec * (2 * U'.graphBound + h₀^2 * B_coeff))^2 * h₀) ≤
          P_c1 * D_dx1^2 := by
        calc (P_7 + U'.graphBound + h₀^2 * B_coeff) *
              ((2 * K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 4 * Bt * K_vec * (2 * U'.graphBound + h₀^2 * B_coeff))^2 * h₀)
            ≤ P_c1 * (D_dx1^2 * 1) := mul_le_mul hPc_le hd2 (by positivity) hPc1_0
          _ = P_c1 * D_dx1^2 := by ring
      have hcin : (2 * U'.graphBound + h₀^2 * B_coeff) *
            ((1 + (P_7 + U'.graphBound + h₀^2 * B_coeff)) * (4 * Bt * K_vec) +
              (P_7 + U'.graphBound + h₀^2 * B_coeff) *
                (2 * K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 4 * Bt * K_vec * (2 * U'.graphBound + h₀^2 * B_coeff))^2 * h₀) ≤
          C_init1 * ((1 + P_c1) * (4 * Bt * K_vec) + P_c1 * D_dx1^2) := by
        refine mul_le_mul hCi_le ?_ (by positivity) hCinit1_0
        calc (1 + (P_7 + U'.graphBound + h₀^2 * B_coeff)) * (4 * Bt * K_vec) +
              (P_7 + U'.graphBound + h₀^2 * B_coeff) *
                (2 * K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 4 * Bt * K_vec * (2 * U'.graphBound + h₀^2 * B_coeff))^2 * h₀
            = (1 + (P_7 + U'.graphBound + h₀^2 * B_coeff)) * (4 * Bt * K_vec) +
                (P_7 + U'.graphBound + h₀^2 * B_coeff) *
                  ((2 * K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 4 * Bt * K_vec * (2 * U'.graphBound + h₀^2 * B_coeff))^2 * h₀) := by ring
          _ ≤ (1 + P_c1) * (4 * Bt * K_vec) + P_c1 * D_dx1^2 := add_le_add (by gcongr) hpc_dx
      have hsq_r : r^2 * ((2 * U'.graphBound + h₀^2 * B_coeff) *
            ((1 + (P_7 + U'.graphBound + h₀^2 * B_coeff)) * (4 * Bt * K_vec) +
              (P_7 + U'.graphBound + h₀^2 * B_coeff) *
                (2 * K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 4 * Bt * K_vec * (2 * U'.graphBound + h₀^2 * B_coeff))^2 * h₀) +
            (P_7 + U'.graphBound) * (2 * U'.driftHi) * K_vec) ≤
          r^2 * (C_init1 * ((1 + P_c1) * (4 * Bt * K_vec) + P_c1 * D_dx1^2) +
            (P_7 + U'.graphBound) * (2 * U'.driftHi) * K_vec + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)
      calc (2 * U'.graphBound + h₀^2 * B_coeff) * r^2 *
            ((1 + (P_7 + U'.graphBound + h₀^2 * B_coeff)) * (4 * Bt * K_vec) +
              (P_7 + U'.graphBound + h₀^2 * B_coeff) *
                (2 * K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 4 * Bt * K_vec * (2 * U'.graphBound + h₀^2 * B_coeff))^2 * h₀) +
          (P_7 + U'.graphBound) * (2 * U'.driftHi) * K_vec * r^2
          = r^2 * ((2 * U'.graphBound + h₀^2 * B_coeff) *
              ((1 + (P_7 + U'.graphBound + h₀^2 * B_coeff)) * (4 * Bt * K_vec) +
                (P_7 + U'.graphBound + h₀^2 * B_coeff) *
                  (2 * K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 4 * Bt * K_vec * (2 * U'.graphBound + h₀^2 * B_coeff))^2 * h₀) +
              (P_7 + U'.graphBound) * (2 * U'.driftHi) * K_vec) := by ring
        _ ≤ U'.δ / 8 := hsq_r.trans hr_ctr2
    linarith [h_t1, h_t2]
  have hCh_half : C_inc * h ≤ 1 / 2 := by
    calc C_inc * h ≤ C_inc * h₀ := mul_le_mul_of_nonneg_left hh.2 hCinc0
      _ ≤ 1 / 2 := by linarith
  have hCh_out : C_inc * h₀ * r^2 ≤ U'.δ / 2 := by
    have h1 : C_inc * h₀ ≤ C_inc * 1 := mul_le_mul_of_nonneg_left hh1 hCinc0
    have h2 : C_inc * h₀ * r^2 ≤ r^2 * (C_inc + 1) := by
      calc C_inc * h₀ * r^2 ≤ (C_inc * 1) * r^2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg r)
        _ = r^2 * C_inc := by ring
        _ ≤ r^2 * (C_inc + 1) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)
    exact h2.trans hr_uδ
  have hr_ell : r^2 * max (2 * C_inc / γ + 1) (B_sf + B_coeff + (2 *
      collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff) / U'.driftLo + 1) *
      (1 + max (2 * C_inc / γ + 1) (B_sf + B_coeff + (2 *
      collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff) / U'.driftLo + 1)) ≤ 1 := by
    have hprod : max (2 * C_inc / γ + 1) (B_sf + B_coeff + (2 *
        collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff) / U'.driftLo + 1) *
        (1 + max (2 * C_inc / γ + 1) (B_sf + B_coeff + (2 *
        collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff) / U'.driftLo + 1)) ≤
        ℓ_top * (1 + ℓ_top) := mul_le_mul hℓ_le (by linarith) (by linarith) hℓtop_pos.le
    calc r^2 * max (2 * C_inc / γ + 1) _ * (1 + max (2 * C_inc / γ + 1) _)
        = r^2 * (max (2 * C_inc / γ + 1) _ * (1 + max (2 * C_inc / γ + 1) _)) := by ring
      _ ≤ r^2 * (ℓ_top * (1 + ℓ_top) + 1) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)
      _ ≤ 1 := hr_ell_r
  have hh_cone : C_inc * h * (1 + max (2 * C_inc / γ + 1) (B_sf + B_coeff + (2 *
      collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff) / U'.driftLo + 1)) ≤ 1 / 4 := by
    have hmul : C_inc * h * (1 + max (2 * C_inc / γ + 1) _) ≤ C_inc * h₀ * (1 + ℓ_top) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hh.2 hCinc0)
        (add_le_add (le_refl (1 : ℝ)) hℓ_le) (add_nonneg zero_le_one hℓ0) (by positivity)
    linarith
  have hh_inv : C_inc * h * r^2 * (1 + 2 * C_inc * h + 2 * max (2 * C_inc / γ + 1) (B_sf + B_coeff + (2 *
      collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff) / U'.driftLo + 1)) ≤ 1 / 2 := by
    have hmul1 : C_inc * h * r^2 ≤ C_inc * h₀ * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hh.2 hCinc0) hr2_1 (sq_nonneg r) (by positivity)
    have hmul2 : 1 + 2 * C_inc * h + 2 * max (2 * C_inc / γ + 1) (B_sf + B_coeff + (2 *
        collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff) / U'.driftLo + 1) ≤
        1 + 2 * C_inc + 2 * ℓ_top := by
      have : 2 * C_inc * h ≤ 2 * C_inc * 1 := mul_le_mul_of_nonneg_left hh_1 (by positivity)
      linarith
    have htot := mul_le_mul hmul1 hmul2
      (by have hch0 : 0 ≤ C_inc * h := mul_nonneg hCinc0 hh_0.le; linarith)
      (by positivity)
    linarith
  have hh_drift : max (2 * C_inc / γ + 1) (B_sf + B_coeff + (2 *
      collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff) / U'.driftLo + 1) *
      (2 * U'.driftHi * h * r^2) ≤ 1 / 2 := by
    have hdr_le : 2 * U'.driftHi * h * r^2 ≤ 2 * U'.driftHi * h₀ * 1 := by
      have h1 : 2 * U'.driftHi * (h * r^2) ≤ 2 * U'.driftHi * (h₀ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hh.2 hr2_1 (sq_nonneg r) hh₀.le) (by positivity)
      linarith
    have htot := mul_le_mul hℓ_le hdr_le (by positivity) hℓtop_pos.le
    linarith [hh₀]
  have h_err_tube : (collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff / γ) *
      h^3 * r^2 + h^2 * r^2 * B_coeff ≤ ρ_v / 2 := by
    have hh3_h0 : h^3 ≤ h₀ := by
      have h3 : h^3 ≤ h^1 := pow_le_pow_of_le_one hh_0.le hh_1 (by omega)
      linarith [hh.2, pow_one h]
    have ht1 : (collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff / γ) *
        h^3 * r^2 ≤ ρ_v / 4 := by
      have hm1 : (collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff / γ) * h^3 ≤
          (C_corr_1 / γ) * h₀ :=
        mul_le_mul (div_le_div_of_nonneg_right hCc_le hγ.le) hh3_h0 (by positivity) (by positivity)
      have hm2 : ((collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff / γ) * h^3) * r^2 ≤
          ((C_corr_1 / γ) * h₀) * 1 :=
        mul_le_mul hm1 hr2_1 (sq_nonneg r) (by positivity)
      linarith [hh₀]
    have ht2 : h^2 * r^2 * B_coeff ≤ ρ_v / 4 := by
      have hsq_h : h^2 ≤ h₀^2 := pow_le_pow_left₀ hh_0.le hh.2 2
      have hm1 : h^2 * r^2 * B_coeff ≤ h₀^2 * 1 * B_coeff :=
        mul_le_mul_of_nonneg_right (mul_le_mul hsq_h hr2_1 (sq_nonneg r) (sq_nonneg h₀)) hBc.le
      linarith [sq_nonneg h₀]
    linarith
  have h_opp_tube : C_base * h + B_sf * (C_base * h * r^2) ≤ ρ_v / 2 := by
    have h1 : C_base * h ≤ C_base * h₀ := mul_le_mul_of_nonneg_left hh.2 hCb.le
    have h2 : B_sf * (C_base * h * r^2) ≤ B_sf * (C_base * h₀ * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h1 hr2_1 (sq_nonneg r) (by positivity)) hBsf0
    linarith [hh₀]
  have h_dv1 : r^2 * (B_sf * K_vec + 8 * Bt * K_vec * (1 + P_7) + K_vec * (1 + P_7) +
        P_7 * C_inc * (K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 8 * Bt * K_vec) * h₀) +
      (6 * Bt^2 * K_vec^2 * (1 + P_7) + 2 * P_7 * (K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 8 * Bt * K_vec)^2) * h ≤ U'.δ / 4 := by
    have hDp_le : K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 8 * Bt * K_vec ≤ D_p1 := by
      dsimp [D_p1]
      have : 6 * Bt^2 * K_vec^2 * h₀ ≤ 6 * Bt^2 * K_vec^2 * 1 :=
        mul_le_mul_of_nonneg_left hh1 (by positivity)
      linarith
    have hDp0 : 0 ≤ K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 8 * Bt * K_vec := by positivity
    have hp1 : P_7 * C_inc * (K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 8 * Bt * K_vec) * h₀ ≤ P_7 * C_inc * D_p1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hDp_le (by positivity)) hh1 hh₀.le (by positivity)
    have ht1 : r^2 * (B_sf * K_vec + 8 * Bt * K_vec * (1 + P_7) + K_vec * (1 + P_7) +
        P_7 * C_inc * (K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 8 * Bt * K_vec) * h₀) ≤ U'.δ / 8 :=
      (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)).trans hr_dv_r
    have hm2 := (le_div_iff₀ (by positivity :
      0 < 6 * Bt^2 * K_vec^2 * (1 + P_7) + 2 * P_7 * D_p1^2 + 1)).mp h1_dp
    have hsq : (K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 8 * Bt * K_vec)^2 ≤ D_p1^2 :=
      pow_le_pow_left₀ hDp0 hDp_le 2
    have hlin2 : 6 * Bt^2 * K_vec^2 * (1 + P_7) +
        2 * P_7 * (K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 8 * Bt * K_vec)^2 ≤
        6 * Bt^2 * K_vec^2 * (1 + P_7) + 2 * P_7 * D_p1^2 + 1 := by
      have : 2 * P_7 * (K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 8 * Bt * K_vec)^2 ≤ 2 * P_7 * D_p1^2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
    have ht2 : (6 * Bt^2 * K_vec^2 * (1 + P_7) +
        2 * P_7 * (K_vec + 6 * Bt^2 * K_vec^2 * h₀ + 8 * Bt * K_vec)^2) * h ≤ U'.δ / 8 :=
      (mul_le_mul hlin2 hh.2 hh_0.le (by positivity)).trans (by rw [mul_comm]; exact hm2)
    linarith
  have h_dv2 : h * ((1 + P_7) * K_vec) ≤ 1 / 2 := by
    have hmul : h * ((1 + P_7) * K_vec) ≤ h₀ * ((1 + P_7 + U'.graphBound) * K_vec) :=
      mul_le_mul hh.2 (mul_le_mul_of_nonneg_right (by linarith) hK0) (by positivity) hh₀.le
    exact hmul.trans h_damp
  exact ⟨h_contract, hr_d16, hCh_half, hCh_out, hr_ell, hh_cone, hh_inv, hh_drift,
    h_err_tube, h_opp_tube, h_dv1, h_dv2⟩

end MonotonicityAndBudgets

section LocalHelpers

private theorem abs_iteratedDeriv_le_norm_iteratedFDeriv {f : ℝ → ℝ} (k : ℕ) (x : ℝ) :
    |iteratedDeriv k f x| ≤ ‖iteratedFDeriv ℝ k f x‖ := by
  rw [← Real.norm_eq_abs, iteratedDeriv_eq_iteratedFDeriv]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans (by simp)

private theorem Vamb_contDiffAt_of_phys {ρ : Radii} {J : Data ρ} {r μ : ℝ} {y : Plane}
    (h : ContDiffAt ℝ ω (physicalRates J) (y, (r^2, μ))) :
    ContDiffAt ℝ ω (Vamb J r) (y, μ) := by
  let scaleVec : Plane →L[ℝ] Plane :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((r^2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let argFun : Plane × ℝ → Plane × Plane := fun q => (q.1, (r^2, q.2))
  have heq : Vamb J r = fun q => scaleVec (physicalRates J (argFun q)) := by
    funext q; simp [Vamb, scaleVec, argFun, vector, physicalRates, smul_eq_mul]
  rw [heq]
  have harg_da : ContDiffAt ℝ ω argFun (y, μ) :=
    contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)
  have hphys_comp : ContDiffAt ℝ ω (physicalRates J ∘ argFun) (y, μ) := h.comp (y, μ) harg_da
  exact (scaleVec.contDiff.contDiffAt (x := physicalRates J (argFun (y, μ)))).comp (y, μ) hphys_comp

private theorem box_transverse_eq {ρ Ω : Radii} {G : Set (Data ρ)} {b Kb : ℝ}
    (box : FieldBox Ω ρ G b Kb (1 / 128)) {J : Data ρ} (hJ : J ∈ G) {x y₁ y₂ : ℝ}
    (hx : |x| ≤ b) (hy₁ : |y₁| ≤ b) (hy₂ : |y₂| ≤ b)
    (h1 : (parts J 0 0 (x, y₁)).1 = 0) (h2 : (parts J 0 0 (x, y₂)).1 = 0) :
    y₁ = y₂ := by
  have c1 : ‖coords (x, y₁) 0 0‖ ≤ b :=
    coords_le (norm_prod_le_iff.mpr ⟨hx, hy₁⟩) (by simpa using box.radius_pos.le) (by simpa using box.radius_pos.le)
  have c2 : ‖coords (x, y₂) 0 0‖ ≤ b :=
    coords_le (norm_prod_le_iff.mpr ⟨hx, hy₂⟩) (by simpa using box.radius_pos.le) (by simpa using box.radius_pos.le)
  have htr := box.transverse J hJ (x, y₁) (x, y₂) 0 0 0 0 rfl c1 c2
  change |(y₁ + (parts J 0 0 (x, y₁)).1) - (y₂ + (parts J 0 0 (x, y₂)).1)| ≤ _ at htr
  rw [h1, h2, add_zero, add_zero] at htr
  have hdist : ‖coords (x, y₁) 0 0 - coords (x, y₂) 0 0‖ ≤ |y₁ - y₂| := by
    rw [coords_sub]
    exact coords_le (norm_prod_le_iff.mpr ⟨by simp, le_rfl⟩) (by simp) (by simp)
  have hcontr : |y₁ - y₂| ≤ (1 / 128 : ℝ) * |y₁ - y₂| :=
    htr.trans (mul_le_mul_of_nonneg_left hdist (by norm_num))
  have hzero : |y₁ - y₂| = 0 := by linarith [abs_nonneg (y₁ - y₂)]
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

end LocalHelpers

section PointwiseCollarBundle

set_option maxHeartbeats 1200000 in
private theorem r04_pointwise_collar_data {ρ Ω : Radii} {G : Set (Data ρ)}
    {b Kb δ_s P_7 D_phys B_sf K_vec M_flow M_vv d K_χ : ℝ}
    (box : FieldBox Ω ρ G b Kb (1 / 128))
    (hD_phys : ∀ J ∈ G, ∀ q : Plane × Plane, ‖q‖ ≤ b / 2 → JetBound (𝕜 := ℝ) 7 D_phys (physicalRates J) q)
    {U' : Uniform} (valid' : U'.valid) (hd : 0 < d) (hd_le_b8 : d ≤ b / 8)
    (hδ_lt_d4 : U'.δ < d / 4) (h5δ_lt_b2 : 5 * U'.δ / 2 < b / 2)
    (hUδ_le_δs2 : U'.δ ≤ δ_s / 2) (hUδ_le_P7 : U'.δ ≤ 1 / (320 * P_7))
    (h2δ_lt_3δs : 2 * U'.δ < 3 * δ_s) (hδs_pos : 0 < δ_s)
    (hP1 : 1 ≤ P_7) (hD1 : 1 ≤ D_phys) (hBsf1 : 1 ≤ B_sf) (hKvec_def : K_vec = (4 : ℕ).factorial * D_phys)
    (hMflow0 : 0 ≤ M_flow)
    {φ_s : Data ρ → ℝ → ℝ}
    (hφ_s : ∀ J ∈ G, φ_s J 0 = 0 ∧ ∀ x, |x| ≤ 3 * δ_s →
      |φ_s J x| ≤ b / 4 ∧ (parts J 0 0 (x, φ_s J x)).1 = 0 ∧
      ContDiffAt ℝ ω (φ_s J) x ∧ |deriv (φ_s J) x - 2 * x| ≤ δ_s / 8)
    (hφ_jet : ∀ J ∈ G, ∀ x, |x| < 3 * δ_s → JetBound (𝕜 := ℝ) 7 P_7 (φ_s J) x)
    (hslope_near : ∀ J ∈ G, deriv (φ_s J) 0 = 0 ∧ |iteratedDeriv 2 (φ_s J) 0 - 2| ≤ 1 / 16 ∧
      ∀ x, |x| < 3 * δ_s → |deriv (φ_s J) x - 2 * x| ≤ (1 / 16) * |x| + P_7 * |x| ^ 2)
    (χ : Wing → Plane → ℝ) (hcut : ∀ w, ChartCutoff U' w (χ w) K_χ)
    {J : Data ρ} (hJ : J ∈ G) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hrB : r^2 * (B_sf + 1) ≤ b / 8) (hrL : r^2 * (max |U'.Llo - 1| |U'.Lhi + 1| + 1) ≤ b / 8)
    (hr_δ : r^2 * (2 * B_sf + D_phys) ≤ U'.δ / 8)
    (hrLbd : r^2 * (max |U'.Llo| |U'.Lhi| + 1) ≤ b / 4)
    {nT : ℕ} {T_w : Table nT} {M_hat : ℝ}
    (hMvv_eq : M_vv = M_flow^2)
    {flow : Selection} {Sf : Wing → Plane → ℝ} (w : Wing)
    (hfl_J : flowOK U' (φ_s J) J r flow) (hSf_jet : boundedJointJet 6 B_sf (Sf w))
    (hSm_eq : ∀ u ∈ collar U'.δ w, ∀ μ, flow.m w u μ = φ_s J u + r^2 * Sf w (u, μ))
    (hflow_pt : ∀ z ∈ chartRectangle U', FiniteJetBound 6 M_flow (dividedFlowRate J (φ_s J) (Sf w) r) z)
    (hhat_pt : ∀ z ∈ chartRectangle U', FiniteJetBound 5 M_hat (collarCubicHat J T_w (φ_s J) (Sf w) r) z) :
    (∀ u ∈ collar U'.δ w, ContDiffAt ℝ 4 (φ_s J) u ∧ |deriv (φ_s J) u| ≤ P_7 ∧ |iteratedDeriv 2 (φ_s J) u| ≤ P_7) ∧
    (∀ u ∈ collar U'.δ w, ∀ᶠ t in 𝓝 u, (parts J 0 0 (t, φ_s J t)).1 = 0) ∧
    (∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi, ∀ᶠ t in 𝓝 u, ∀ s ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (physicalRates J) (collarPathArg (φ_s J) (Sf w) r (t, μ) s)) ∧
    (∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
      ContDiffAt ℝ 2 (Vamb J r) ((u, φ_s J u + r^2 * Sf w (u, μ)), r^2 * μ)) ∧
    (∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
      ContDiffAt ℝ 1 (dividedFlowRate J (φ_s J) (Sf w) r) (u, μ)) ∧
    (∀ μ ∈ Icc U'.Llo U'.Lhi, ∀ u : Plane, ‖u‖ ≤ d →
      ContDiffAt ℝ ω (vector J (r^2) (r^2 * μ)) u ∧ JetBound (𝕜 := ℝ) 4 K_vec (vector J (r^2) (r^2 * μ)) u) ∧
    (∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
      (vector J (r^2) (r^2 * μ) (u, φ_s J u + r^2 * Sf w (u, μ))).2 =
      (vector J (r^2) (r^2 * μ) (u, φ_s J u + r^2 * Sf w (u, μ))).1 * collarGraphSlope (φ_s J) (Sf w) r (u, μ)) ∧
    (∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
      ‖vector J (r^2) (r^2 * μ) (u, flow.m w u μ)‖ ≤ M_flow * r^2 ∧
      ‖fderiv ℝ (vector J (r^2) (r^2 * μ)) (u, flow.m w u μ)
        (vector J (r^2) (r^2 * μ) (u, flow.m w u μ))‖ ≤ M_vv * r^4) ∧
    (∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
      ‖Cubic.defect (Cubic.alpha T_w) (Cubic.beta T_w) (vector J (r^2) (r^2 * μ))
        (u, flow.m w u μ)‖ ≤ M_hat * r^4) ∧
    (∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
      U'.δ / 2 ≤ collarDampingCoeff J (φ_s J) (Sf w) w r (u, μ)) := by
  have hP_pos : 0 < P_7 := zero_lt_one.trans_le hP1
  let L_bd := max |U'.Llo| |U'.Lhi| + 1
  have hφ_box : ∀ J_1 ∈ G, ∀ x, |x| < 3 * U'.δ → JetBound (𝕜 := ℝ) 7 P_7 (φ_s J_1) x ∧ |φ_s J_1 x| ≤ b / 4 := by
    intro J_1 hJ1 x hx
    have hx_s : |x| < 3 * δ_s := hx.trans (by linarith [hUδ_le_δs2, hδs_pos])
    exact ⟨hφ_jet J_1 hJ1 x hx_s, ((hφ_s J_1 hJ1).2 x hx_s.le).1⟩
  have hr_b8 : r^2 ≤ b / 8 := (le_mul_of_one_le_right (sq_nonneg r) (by linarith [hBsf1])).trans hrB
  have hμ_bd : ∀ μ ∈ Icc U'.Llo U'.Lhi, |r^2 * μ| ≤ b / 4 := fun μ hμ => by
    have hμ_ab : |μ| ≤ L_bd := by
      dsimp [L_bd]
      have : |μ| ≤ max |U'.Llo| |U'.Lhi| :=
        abs_le.mpr ⟨by linarith [hμ.1, neg_abs_le U'.Llo, le_max_left |U'.Llo| |U'.Lhi|],
          by linarith [hμ.2, le_abs_self U'.Lhi, le_max_right |U'.Llo| |U'.Lhi|]⟩
      linarith
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left hμ_ab (sq_nonneg r)).trans hrLbd
  have hφ_reg : ∀ u ∈ collar U'.δ w, ContDiffAt ℝ 4 (φ_s J) u ∧ |deriv (φ_s J) u| ≤ P_7 ∧
      |iteratedDeriv 2 (φ_s J) u| ≤ P_7 := fun u hu => by
    have hjb := hφ_jet J hJ u ((collar_coordinate_bound valid' w hu).trans_lt h2δ_lt_3δs)
    refine ⟨hjb.regular.of_le (by decide), ?_, ?_⟩
    · rw [← iteratedDeriv_one]
      exact (abs_iteratedDeriv_le_norm_iteratedFDeriv 1 u).trans (hjb.bound 1 (by decide))
    · exact (abs_iteratedDeriv_le_norm_iteratedFDeriv 2 u).trans (hjb.bound 2 (by decide))
  have hcrit_all : ∀ u ∈ collar U'.δ w, ∀ᶠ t in 𝓝 u, (parts J 0 0 (t, φ_s J t)).1 = 0 := by
    intro u hu
    have hus := (collar_coordinate_bound valid' w hu).trans_lt h2δ_lt_3δs
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hus).1 (abs_lt.mp hus).2] with t ht
    exact ((hφ_s J hJ).2 t (abs_lt.mpr ht).le).2.1
  have hphys_reg : ∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi, ∀ᶠ t in 𝓝 u, ∀ s ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (physicalRates J) (collarPathArg (φ_s J) (Sf w) r (t, μ) s) := by
    intro u hu μ hμ
    have hu_s := (collar_coordinate_bound valid' w hu).trans_lt h2δ_lt_3δs
    have hup := collar_coordinate_bound valid' w hu
    have hμL_b4 := hμ_bd μ hμ
    let η_t := min (3 * δ_s) (b / 8)
    have hη_tp : 0 < η_t := lt_min (by positivity) (by linarith [box.radius_pos])
    have hu_ηt : |u| < η_t := lt_min hu_s (hup.trans_lt (by linarith [hd_le_b8, hδ_lt_d4]))
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hu_ηt).1 (abs_lt.mp hu_ηt).2] with t ht s hs
    have ht_abs := abs_lt.mpr ht
    have ht_s : |t| ≤ 3 * δ_s := (ht_abs.le).trans (min_le_left ..)
    have ht_b8 : |t| ≤ b / 8 := (ht_abs.le).trans (min_le_right ..)
    have hSf_t : |Sf w (t, μ)| ≤ B_sf := by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hSf_jet.2 (t, μ) 0 (by decide)
    have htrSf : |s * r^2 * Sf w (t, μ)| ≤ b / 8 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (sq_nonneg r)]
      calc s * r^2 * |Sf w (t, μ)| ≤ 1 * r^2 * B_sf :=
            mul_le_mul (mul_le_mul_of_nonneg_right hs.2 (sq_nonneg r)) hSf_t (abs_nonneg _) (by positivity)
        _ ≤ r^2 * (B_sf + 1) := by linarith [sq_nonneg r]
        _ ≤ b / 8 := hrB
    have htr2 : |s * r^2| ≤ b / 8 := by
      rw [abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_of_le_one_left (sq_nonneg r) hs.2).trans hr_b8
    have htr2μ : |s * r^2 * μ| ≤ b / 4 := by
      rw [show s * r^2 * μ = s * (r^2 * μ) by ring, abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans hμL_b4
    refine ((hD_phys J hJ _ ?_).regular.of_le (by decide))
    rw [norm_prod_le_iff]
    refine ⟨norm_prod_le_iff.mpr ⟨ht_b8.trans (by linarith [box.radius_pos]),
        (abs_add_le _ _).trans (by linarith [((hφ_s J hJ).2 t ht_s).1, htrSf, box.radius_pos])⟩,
      norm_prod_le_iff.mpr ⟨htr2.trans (by linarith [box.radius_pos]), htr2μ.trans (by linarith [box.radius_pos])⟩⟩
  have hVamb_reg : ∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
      ContDiffAt ℝ 2 (Vamb J r) ((u, φ_s J u + r^2 * Sf w (u, μ)), r^2 * μ) := by
    intro u hu μ hμ
    have hup := collar_coordinate_bound valid' w hu
    have hus := hup.trans_lt h2δ_lt_3δs
    have hSf_u : |Sf w (u, μ)| ≤ B_sf := by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hSf_jet.2 (u, μ) 0 (by decide)
    have hr2Sf_b8 : |r^2 * Sf w (u, μ)| ≤ b / 8 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_mul_of_nonneg_left (hSf_u.trans (by linarith)) (sq_nonneg r)).trans hrB
    have hμL_b4 := hμ_bd μ hμ
    have harg_b2 : ‖((u, φ_s J u + r^2 * Sf w (u, μ)), (r^2, r^2 * μ))‖ ≤ b / 2 := by
      rw [norm_prod_le_iff]
      refine ⟨norm_prod_le_iff.mpr ⟨hup.trans (by linarith [hδ_lt_d4, hd_le_b8, box.radius_pos]),
          (abs_add_le _ _).trans (by linarith [((hφ_s J hJ).2 u hus.le).1, hr2Sf_b8, box.radius_pos])⟩,
        norm_prod_le_iff.mpr ⟨by change |r^2| ≤ b / 2; rw [abs_of_nonneg (sq_nonneg r)]; linarith [box.radius_pos],
          hμL_b4.trans (by linarith [box.radius_pos])⟩⟩
    exact (Vamb_contDiffAt_of_phys (hD_phys J hJ _ harg_b2).regular).of_le (by decide)
  have hVhat_reg : ∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
      ContDiffAt ℝ 1 (dividedFlowRate J (φ_s J) (Sf w) r) (u, μ) := by
    intro u hu μ hμ
    have hup := collar_coordinate_bound valid' w hu
    have hup5 := abs_le.mp (hup.trans (by linarith [valid'.1] : 2 * U'.δ ≤ 5 * U'.δ / 2))
    have hfl := hflow_pt (u, μ) ⟨⟨by linarith [hup5.1], by linarith [hup5.2]⟩, ⟨by linarith [hμ.1], by linarith [hμ.2]⟩⟩
    exact hfl.regular.of_le (by decide)
  have hV_reg_jet : ∀ μ ∈ Icc U'.Llo U'.Lhi, ∀ u : Plane, ‖u‖ ≤ d →
      ContDiffAt ℝ ω (vector J (r^2) (r^2 * μ)) u ∧ JetBound (𝕜 := ℝ) 4 K_vec (vector J (r^2) (r^2 * μ)) u := by
    intro μ hμ u hu
    have hμL_b4 := hμ_bd μ hμ
    have harg_b2 : ‖(u, (r^2, r^2 * μ))‖ ≤ b / 2 := by
      rw [norm_prod_le_iff]
      refine ⟨hu.trans (by linarith [hd_le_b8, box.radius_pos]),
        norm_prod_le_iff.mpr ⟨by change |r^2| ≤ b / 2; rw [abs_of_nonneg (sq_nonneg r)]; linarith [hr_b8, box.radius_pos],
          hμL_b4.trans (by linarith [box.radius_pos])⟩⟩
    rw [hKvec_def]
    exact vector_jet_of_physicalRates hr0.le hr1 (hD_phys J hJ _ harg_b2)
  have h_tang_all : ∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
      (vector J (r^2) (r^2 * μ) (u, φ_s J u + r^2 * Sf w (u, μ))).2 =
      (vector J (r^2) (r^2 * μ) (u, φ_s J u + r^2 * Sf w (u, μ))).1 * collarGraphSlope (φ_s J) (Sf w) r (u, μ) := by
    intro u hu μ hμ
    have hup := collar_coordinate_bound valid' w hu
    have hus := hup.trans_lt h2δ_lt_3δs
    have hφ_on : ContDiffOn ℝ (4 : ℕ∞ω) (φ_s J) (collar U'.δ w) := fun y hy =>
      ((hφ_box J hJ y ((collar_coordinate_bound valid' w hy).trans_lt (by linarith [valid'.1]))).1.regular.of_le (by decide)).contDiffWithinAt
    have hφ1 : ∀ y ∈ collar U'.δ w, |derivWithin (φ_s J) (collar U'.δ w) y| ≤ P_7 := fun y hy => by
      have hjb := hφ_jet J hJ y ((collar_coordinate_bound valid' w hy).trans_lt h2δ_lt_3δs)
      rw [(hjb.regular.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt.derivWithin
        (collar_uniqueDiff valid' w y hy), ← iteratedDeriv_one]
      exact (abs_iteratedDeriv_le_norm_iteratedFDeriv 1 y).trans (hjb.bound 1 (by decide))
    have hφ2 : ∀ y ∈ collar U'.δ w,
        |derivWithin (derivWithin (φ_s J) (collar U'.δ w)) (collar U'.δ w) y| ≤ P_7 := fun y hy => by
      have huni := collar_uniqueDiff valid' w
      have hcongr : ∀ z ∈ collar U'.δ w, derivWithin (φ_s J) (collar U'.δ w) z = deriv (φ_s J) z := fun z hz =>
        ((hφ_jet J hJ z ((collar_coordinate_bound valid' w hz).trans_lt h2δ_lt_3δs)).regular.differentiableAt
          (by decide)).hasDerivAt.hasDerivWithinAt.derivWithin (huni z hz)
      rw [derivWithin_congr hcongr (hcongr y hy)]
      have hjb := hφ_jet J hJ y ((collar_coordinate_bound valid' w hy).trans_lt h2δ_lt_3δs)
      have hd1_diff : DifferentiableAt ℝ (deriv (φ_s J)) y := by
        have hfd := (hjb.regular.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
        rw [show deriv (φ_s J) = fun z => fderiv ℝ (φ_s J) z 1 from funext fun z => by
          rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]]
        exact (ContinuousLinearMap.apply ℝ ℝ 1).differentiableAt.comp y hfd
      rw [hd1_diff.hasDerivAt.hasDerivWithinAt.derivWithin (huni y hy),
        show deriv (deriv (φ_s J)) y = iteratedDeriv 2 (φ_s J) y by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact (abs_iteratedDeriv_le_norm_iteratedFDeriv 2 y).trans (hjb.bound 2 (by decide))
    obtain ⟨hg_reg, _, _⟩ := paste_first_deriv_lip_of_admittedGraphs valid' (by decide : 2 ≤ 4)
      hr0 hr1 valid'.2.2.1.le hP_pos.le hfl_J.1 hφ_on hφ1 hφ2 hμ
    have hIc_uni := collar_uniqueDiff valid' w
    have hm_eq : ∀ y ∈ collar U'.δ w, flow.paste U'.δ w y μ = φ_s J y + r^2 * Sf w (y, μ) :=
      fun y hy => by dsimp [Selection.paste]; split_ifs; exact hSm_eq y hy μ
    have hd_sub := (((hg_reg.differentiableOn (by decide) u (Or.inl hu)).hasDerivWithinAt.mono
      subset_union_left).derivWithin (hIc_uni u hu)).symm
    have h_sl : derivWithin (fun y => flow.paste U'.δ w y μ) (collar U'.δ w ∪ bridge U'.δ w) u =
        collarGraphSlope (φ_s J) (Sf w) r (u, μ) := by
      rw [hd_sub, derivWithin_congr hm_eq (hm_eq u hu)]
      have hSf1 : HasDerivAt (fun y => Sf w (y, μ)) (fderiv ℝ (Sf w) (u, μ) (1, 0)) u :=
        ((hSf_jet.1.differentiable (by decide) (u, μ)).hasFDerivAt.comp_hasDerivAt u
          ((hasDerivAt_id u).prodMk (hasDerivAt_const u μ)))
      have hφ1' : HasDerivAt (φ_s J) (deriv (φ_s J) u) u :=
        ((hφ_jet J hJ u hus).regular.differentiableAt (by decide)).hasDerivAt
      exact (hφ1'.add (hSf1.const_mul (r^2))).hasDerivWithinAt.derivWithin (hIc_uni u hu)
    have hfl := (hfl_J.2 w u (Or.inl hu) μ hμ).1
    change r^2 * (parts J (r^2) (r^2 * μ) (u, flow.paste U'.δ w u μ)).2 =
      derivWithin (fun y => flow.paste U'.δ w y μ) (collar U'.δ w ∪ bridge U'.δ w) u *
        (parts J (r^2) (r^2 * μ) (u, flow.paste U'.δ w u μ)).1 at hfl
    have hpu : flow.paste U'.δ w u μ = φ_s J u + r^2 * Sf w (u, μ) := hm_eq u hu
    rw [hpu, h_sl] at hfl
    exact hfl.trans (mul_comm _ _)
  have hV_fl_bd : ∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
      ‖vector J (r^2) (r^2 * μ) (u, flow.m w u μ)‖ ≤ M_flow * r^2 ∧
      ‖fderiv ℝ (vector J (r^2) (r^2 * μ)) (u, flow.m w u μ)
        (vector J (r^2) (r^2 * μ) (u, flow.m w u μ))‖ ≤ M_vv * r^4 := by
    intro u hu μ hμ
    have hup := collar_coordinate_bound valid' w hu
    have hup5 := abs_le.mp (hup.trans (by linarith [valid'.1] : 2 * U'.δ ≤ 5 * U'.δ / 2))
    have hfl := hflow_pt (u, μ) ⟨⟨by linarith [hup5.1], by linarith [hup5.2]⟩, ⟨by linarith [hμ.1], by linarith [hμ.2]⟩⟩
    have h2 := collar_flow_second_deriv_bound (p := (u, μ)) (r := r) hMflow0
      (hcrit_all u hu) ((hφ_reg u hu).1.of_le (by decide)) (hSf_jet.1.contDiffAt.of_le (by decide))
      (hVamb_reg u hu μ hμ) (hphys_reg u hu μ hμ) (hfl.mono (by decide) le_rfl) (h_tang_all u hu μ hμ)
    dsimp only at h2
    rw [hMvv_eq]
    rwa [← hSm_eq u hu μ] at h2
  have hD_bd : ∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
      ‖Cubic.defect (Cubic.alpha T_w) (Cubic.beta T_w) (vector J (r^2) (r^2 * μ))
        (u, flow.m w u μ)‖ ≤ M_hat * r^4 := by
    intro u hu μ hμ
    have hup := collar_coordinate_bound valid' w hu
    have hup5 := abs_le.mp (hup.trans (by linarith [valid'.1] : 2 * U'.δ ≤ 5 * U'.δ / 2))
    have hhat := (hhat_pt (u, μ)
      ⟨⟨by linarith [hup5.1], by linarith [hup5.2]⟩, ⟨by linarith [hμ.1], by linarith [hμ.2]⟩⟩).bound 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at hhat
    have hid := collarCubicHat_eq_cubic_defect (T := T_w) (hcrit_all u hu)
      ((hφ_reg u hu).1.of_le (by decide)) (hSf_jet.1.contDiffAt.of_le (by decide))
      (hVamb_reg u hu μ hμ) (hphys_reg u hu μ hμ) (hVhat_reg u hu μ hμ) (h_tang_all u hu μ hμ)
    dsimp only at hid
    rw [hSm_eq u hu μ, ← hid, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ r^4), mul_comm]
    exact mul_le_mul_of_nonneg_right hhat (by positivity)
  have hdamp_all : ∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
      U'.δ / 2 ≤ collarDampingCoeff J (φ_s J) (Sf w) w r (u, μ) := by
    intro u hu μ hμ
    have hup := collar_coordinate_bound valid' w hu
    have hup5 := abs_le.mp (hup.trans (by linarith [valid'.1] : 2 * U'.δ ≤ 5 * U'.δ / 2))
    have hrect : (u, μ) ∈ chartRectangle U' := ⟨⟨hup5.1, hup5.2⟩, ⟨by linarith [hμ.1], by linarith [hμ.2]⟩⟩
    have h1 : χ w (u, μ) = 1 := (hcut w).plateau (u, μ) ((hcut w).collar_base ⟨hu, hμ⟩)
    have hnear : nearCollar U'.δ w u := ((hcut w).support (u, μ) (by rw [h1]; exact one_ne_zero)).1
    exact collar_damping_coercive box valid' hUδ_le_δs2 hUδ_le_P7 h5δ_lt_b2 hP1 hD1
      hr0 hr1 hrB hrL hr_δ hJ (fun x hx => ⟨((hφ_s J hJ).2 x hx).1, ((hφ_s J hJ).2 x hx).2.2.1⟩)
      (hslope_near J hJ).2.2 (hD_phys J hJ) hSf_jet w hrect hnear
  exact ⟨hφ_reg, hcrit_all, hphys_reg, hVamb_reg, hVhat_reg, hV_reg_jet, h_tang_all, hV_fl_bd, hD_bd, hdamp_all⟩

end PointwiseCollarBundle

section MainSynthesis

set_option maxHeartbeats 4000000 in
/-- Common-geometry Theorem A(ii) numerical collar value & contraction synthesis on ONE
common physical geometry `(U', φ)` and ONE independent rectangle `(0, r₀] × (0, h₀]`:
- Preserves R01 (`mapOK` + sharp root comparison), R02 (`flowOK ∧ enhanced`), and R03
  (uniform `(3,1)` `collarJet`, exact collar PDE, and `O(h^4 r^4)` one-step defect);
- Establishes **Part A** (universal contraction & first-entry propagation for any `mapOK`
  selection `m`) and **Part B** (unconditional two-wing invariant physical RK collar graph
  `m_collar` with `O(h^3 r^4)` value error relative to `flow.m + h^2 r^4 collarJet` and
  literal forward/backward `branch` invariance on `U'.stageRegion`). -/
theorem theorem_a_ii_matched_collar_value_and_contraction {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) :
    ∃ r₀ > (0 : ℝ), ∃ h₀ > (0 : ℝ),
    ∃ C_root > (0 : ℝ), ∃ c_A > (0 : ℝ), ∃ CW > (0 : ℝ), ∃ M_tail : ℤ,
    ∃ B_enh > (0 : ℝ), ∃ ℓ_enh > (0 : ℝ),
    ∃ B_coeff > (0 : ℝ), ∃ C_raw > (0 : ℝ), ∃ C_corr > (0 : ℝ),
    ∃ C_val > (0 : ℝ), ∃ C_init > (0 : ℝ), ∃ L_lip > (0 : ℝ),
    ∃ U' : Uniform, ∃ φ : Data ρ → ℝ → ℝ,
    ∃ flow : Data ρ → ℝ → Selection,
    ∃ collarJet : Data ρ → F.Param → ℝ → Wing → Graph,
      U'.valid ∧
      (∀ r ∈ Ioc 0 r₀, ∀ L ∈ Icc U'.Llo U'.Lhi, ∀ X ∈ U'.stageRegion,
        ![(X.1 : ℂ), (X.2 : ℂ), ((r^2 : ℝ) : ℂ), ((r^2 * L : ℝ) : ℂ)] ∈ disc Ω) ∧
      (∀ J ∈ G, critical J U' (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 r₀, ∀ L, |L - center J| ≤ CW * r → L ∈ Icc U'.Llo U'.Lhi) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 r₀,
        flowOK U' (φ J) J r (flow J r) ∧ enhanced U' (φ J) J r B_enh ℓ_enh (flow J r)) ∧
      (∀ J ∈ G, ∀ θ r h, rect r₀ h₀ r h →
        (∃ f, flowOK U' (φ J) J r f) ∧ (∃ m, mapOK U' (φ J) J (F.atParam θ) r h m) ∧
        ∀ f, flowOK U' (φ J) J r f → ∀ m, mapOK U' (φ J) J (F.atParam θ) r h m →
          ∃ lamf lamm, simple J f r CW c_A lamf ∧ simple J m r CW c_A lamm ∧
            |lamm - lamf - coefficient J (F.atParam θ) * h^2 * r^4| ≤
              C_root * (h^2 * r^5 + h^3 * r^5 + tail M_tail c_A r)) ∧
      (∀ J ∈ G, ∀ θ : F.Param, ∀ r ∈ Ioc 0 r₀, ∀ w : Wing,
        jetBounds (collarJet J θ r w) (collar U'.δ w) (Icc U'.Llo U'.Lhi) 3 1 (fun _ => B_coeff) ∧
        ∀ x ∈ collar U'.δ w, ∀ L ∈ Icc U'.Llo U'.Lhi,
          let f := flow J r
          let V := vector J (r^2) (r^2 * L)
          let q := (x, f.m w x L)
          let sl := derivWithin (fun u => f.paste U'.δ w u L) (collar U'.δ w ∪ bridge U'.δ w) x
          let D := Cubic.defect (Cubic.alpha (F.atParam θ)) (Cubic.beta (F.atParam θ)) V q
          r^4 * (w.sign * (V q).1 * derivWithin (fun u => collarJet J θ r w u L) (collar U'.δ w) x +
            w.sign * (sl * (fderiv ℝ V q (0, 1)).1 - (fderiv ℝ V q (0, 1)).2) * collarJet J θ r w x L) =
            (w.sign) ^ 3 * (D.2 - sl * D.1)) ∧
      (∀ J ∈ G, ∀ θ r h, rect r₀ h₀ r h → ∀ w : Wing,
        let T_w := match w with
          | .attracting => F.atParam θ
          | .repelling => inverseTable (F.atParam θ)
        ∀ x ∈ collar U'.δ w, ∀ L ∈ Icc U'.Llo U'.Lhi,
          let f := flow J r
          let V := vector J (r^2) (r^2 * L)
          let m0 := fun u => f.paste U'.δ w u L
          let m_corr := fun u => m0 u + h^2 * r^4 * collarJet J θ r w u L
          let sl := derivWithin m0 (collar U'.δ w ∪ bridge U'.δ w) x
          let D := Cubic.defect (Cubic.alpha T_w) (Cubic.beta T_w) V (x, m0 x)
          (∃! out₀, branch T_w V U'.stageRegion w.sign h (x, m0 x) out₀) ∧
          (∀ out₀, branch T_w V U'.stageRegion w.sign h (x, m0 x) out₀ →
            out₀.1 ∈ collar U'.δ w ∪ bridge U'.δ w ∧
            |out₀.2 - m0 out₀.1 - (w.sign * h)^3 * (D.2 - sl * D.1)| ≤ C_raw * h^4 * r^4) ∧
          (∃! out₁, branch T_w V U'.stageRegion w.sign h (x, m_corr x) out₁) ∧
          (∀ out₁, branch T_w V U'.stageRegion w.sign h (x, m_corr x) out₁ →
            out₁.1 ∈ collar U'.δ w ∪ bridge U'.δ w ∧
            |out₁.2 - m_corr out₁.1| ≤ C_corr * h^4 * r^4)) ∧
      (∀ J ∈ G, ∀ θ r h, rect r₀ h₀ r h → ∀ m : Selection,
        mapOK U' (φ J) J (F.atParam θ) r h m →
        ∀ w : Wing, ∀ L ∈ Icc U'.Llo U'.Lhi, ∀ x ∈ collar U'.δ w,
          let γ := U'.δ / 4
          let c_dec := γ / (2 * U'.driftHi)
          let T_w := oriented (F.atParam θ) w
          let V := vector J (r^2) (r^2 * L)
          (∀ out_m : Plane,
            branch T_w V U'.stageRegion w.sign h (x, m.m w x L) out_m →
            out_m.1 ∈ collar U'.δ w →
            |collarError (flow J r) m (collarJet J θ r) r h w out_m.1 L| ≤
              (1 - γ * h) * |collarError (flow J r) m (collarJet J θ r) r h w x L| +
              C_corr * h^4 * r^4) ∧
          (∃ k : ℕ, ∃ x₀ ∈ collarFirstEntry U' w r h,
            collarOuterDist U'.δ w x - 2 * U'.driftHi * h * r^2 ≤ (k : ℝ) * (2 * U'.driftHi * h * r^2) ∧
            |collarError (flow J r) m (collarJet J θ r) r h w x L| ≤
              (1 - γ * h)^k * |collarError (flow J r) m (collarJet J θ r) r h w x₀ L| +
              C_val * h^3 * r^4) ∧
          (∀ B_entry : ℝ, 0 ≤ B_entry →
            (∀ x₀ ∈ collarFirstEntry U' w r h,
              |collarError (flow J r) m (collarJet J θ r) r h w x₀ L| ≤ B_entry * h^3 * r^4) →
            |collarError (flow J r) m (collarJet J θ r) r h w x L| ≤
              (B_entry + C_val) * h^3 * r^4) ∧
          |collarError (flow J r) m (collarJet J θ r) r h w x L| ≤
            C_init * r^2 * Real.exp (-c_dec * max 0 (collarOuterDist U'.δ w x - 2 * U'.driftHi * h * r^2) / r^2) +
            C_val * h^3 * r^4) ∧
      (∀ J ∈ G, ∀ θ r h, rect r₀ h₀ r h →
        ∃ m_collar : Wing → Graph,
          ∀ w : Wing, ∀ x ∈ collar U'.δ w, ∀ L ∈ Icc U'.Llo U'.Lhi,
            |m_collar w x L - (flow J r).m w x L - h^2 * r^4 * collarJet J θ r w x L| ≤ C_val * h^3 * r^4 ∧
            (x, m_collar w x L) ∈ U'.graphRegion ∧
            (∀ y ∈ collar U'.δ w, |m_collar w x L - m_collar w y L| ≤ L_lip * |x - y|) ∧
            let T := F.atParam θ
            let T_w := oriented T w
            let V := vector J (r^2) (r^2 * L)
            (∃! out, branch T_w V U'.stageRegion w.sign h (x, m_collar w x L) out) ∧
            (∃! pre, branch (inverseTable T_w) V U'.stageRegion (-w.sign) h (x, m_collar w x L) pre) ∧
            (∀ out, branch T_w V U'.stageRegion w.sign h (x, m_collar w x L) out →
              (U'.driftLo / 2) * h * r^2 ≤ w.sign * (out.1 - x) ∧
              w.sign * (out.1 - x) ≤ 2 * U'.driftHi * h * r^2 ∧
              (out.1 ∈ collar U'.δ w → out = (out.1, m_collar w out.1 L))) ∧
            (∀ pre, branch (inverseTable T_w) V U'.stageRegion (-w.sign) h (x, m_collar w x L) pre →
              (U'.driftLo / 2) * h * r^2 ≤ w.sign * (x - pre.1) ∧
              w.sign * (x - pre.1) ≤ 2 * U'.driftHi * h * r^2 ∧
              (pre.1 ∈ collar U'.δ w → pre = (pre.1, m_collar w pre.1 L))) ∧
            (∃! out, branch T V U'.stageRegion 1 h (x, m_collar w x L) out) ∧
            (∃! pre, branch (inverseTable T) V U'.stageRegion (-1) h (x, m_collar w x L) pre) ∧
            (∀ out, branch T V U'.stageRegion 1 h (x, m_collar w x L) out →
              (U'.driftLo / 2) * h * r^2 ≤ out.1 - x ∧
              out.1 - x ≤ 2 * U'.driftHi * h * r^2 ∧
              (out.1 ∈ collar U'.δ w → out = (out.1, m_collar w out.1 L))) ∧
            (∀ pre, branch (inverseTable T) V U'.stageRegion (-1) h (x, m_collar w x L) pre →
              (U'.driftLo / 2) * h * r^2 ≤ x - pre.1 ∧
              x - pre.1 ≤ 2 * U'.driftHi * h * r^2 ∧
              (pre.1 ∈ collar U'.δ w → pre = (pre.1, m_collar w pre.1 L)))) := by
  classical
  obtain ⟨b, Kb, box⟩ := field_box hΩ hn (by norm_num : (0 : ℝ) < 1 / 128)
  obtain ⟨D_phys, hD1, hD_phys⟩ := uniform_rate_jets hΩ hn box 7
  obtain ⟨δ_s, hδs_pos, h3δs, _, φ_s, hφ_s⟩ :=
    uniform_critical_slope hΩ hn box (by norm_num) le_rfl
  have hP_vert : ∀ J ∈ G, ∀ x, |x| < 3 * δ_s →
      1 / 2 ≤ |rateColumn ((0, 1), 0) (fderiv ℝ (physicalRates J) (criticalPoint (φ_s J) x))| := by
    intro J hJ x hx
    have hpt_lt : ‖(x, φ_s J x)‖ < b := by
      rw [Prod.norm_def, max_lt_iff]
      exact ⟨(hx.trans h3δs).trans (by linarith [box.radius_pos]),
        ((hφ_s J hJ).2 x hx.le).1.trans_lt (by linarith [box.radius_pos])⟩
    have hy_diff : DifferentiableAt ℝ (fun y => (parts J 0 0 (x, y)).1) (φ_s J x) := by
      have harg_b : ‖criticalPoint (φ_s J) x‖ ≤ b / 2 := by
        rw [norm_prod_le_iff]
        refine ⟨norm_prod_le_iff.mpr ⟨by rw [Real.norm_eq_abs]; exact hx.le.trans h3δs.le,
            by rw [Real.norm_eq_abs]; exact ((hφ_s J hJ).2 x hx.le).1.trans (by linarith [box.radius_pos])⟩,
          by change ‖(0 : Plane)‖ ≤ b / 2; rw [norm_zero]; exact (half_pos box.radius_pos).le⟩
      have harg_y : ContDiffAt ℝ 1 (fun y : ℝ => ((x, y), (0 : Plane))) (φ_s J x) :=
        (contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const
      exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt.comp (φ_s J x)
        ((hD_phys J hJ _ harg_b).regular.of_le (by decide : (1 : ℕ∞ω) ≤ ω) |>.comp (φ_s J x) harg_y)).differentiableAt (by decide)
    have hfast := fast_vertical box (by norm_num) hJ (z := (x, φ_s J x))
      hpt_lt (by simpa using box.radius_pos.le) (by simpa using box.radius_pos.le) hy_diff
    have harg_eq : ‖criticalPoint (φ_s J) x‖ ≤ b / 2 := by
      rw [norm_prod_le_iff]
      refine ⟨norm_prod_le_iff.mpr ⟨by rw [Real.norm_eq_abs]; exact hx.le.trans h3δs.le,
          by rw [Real.norm_eq_abs]; exact ((hφ_s J hJ).2 x hx.le).1.trans (by linarith [box.radius_pos])⟩,
        by change ‖(0 : Plane)‖ ≤ b / 2; rw [norm_zero]; exact (half_pos box.radius_pos).le⟩
    have hcols := reference_columns ((hD_phys J hJ _ harg_eq).regular.differentiableAt (by decide))
    have htr : |1 + InnerReference.transverse J (φ_s J) x| ≤ 1 / 128 := by
      simpa [InnerReference.transverse] using hfast
    rw [hcols.2.2] at htr
    have hab := (abs_le.mp htr).2
    have hneg : rateColumn ((0, 1), 0) (fderiv ℝ (physicalRates J) (criticalPoint (φ_s J) x)) ≤ -(1 / 2) := by
      linarith
    exact (by linarith : (1 / 2 : ℝ) ≤ -rateColumn ((0, 1), 0)
      (fderiv ℝ (physicalRates J) (criticalPoint (φ_s J) x))).trans (neg_le_abs _)
  have hφ_curve : ∀ J ∈ G, ∀ x, |x| < 3 * δ_s →
      ContDiffAt ℝ ω (φ_s J) x ∧ ‖criticalPoint (φ_s J) x‖ ≤ 1 ∧ (parts J 0 0 (x, φ_s J x)).1 = 0 := by
    intro J hJ x hx
    have hpt := (hφ_s J hJ).2 x hx.le
    refine ⟨hpt.2.2.1, ?_, hpt.2.1⟩
    rw [norm_prod_le_iff]
    refine ⟨norm_prod_le_iff.mpr ⟨hx.le.trans (by linarith [h3δs, box.radius_le_one]),
      hpt.1.trans (by linarith [box.radius_pos, box.radius_le_one])⟩, by change ‖(0 : Plane)‖ ≤ 1; rw [norm_zero]; exact zero_le_one⟩
  have hP_phys : ∀ J ∈ G, ∀ x, |x| < 3 * δ_s →
      JetBound (𝕜 := ℝ) 7 D_phys (physicalRates J) (criticalPoint (φ_s J) x) := by
    intro J hJ x hx
    refine hD_phys J hJ _ ?_
    rw [norm_prod_le_iff]
    refine ⟨norm_prod_le_iff.mpr ⟨by rw [Real.norm_eq_abs]; exact hx.le.trans h3δs.le,
      by rw [Real.norm_eq_abs]; exact ((hφ_s J hJ).2 x hx.le).1.trans (by linarith [box.radius_pos])⟩,
      by change ‖(0 : Plane)‖ ≤ b / 2; rw [norm_zero]; exact (half_pos box.radius_pos).le⟩
  obtain ⟨P_7, hP1, hφ_jet⟩ := uniform_critical_jets hφ_curve hP_vert 7 hP_phys
  have hP_pos : 0 < P_7 := zero_lt_one.trans_le hP1
  have hslope_near := critical_slope_near_zero hΩ hn box hδs_pos h3δs hφ_s hφ_jet hP1
  let Ω_small : Radii := fun i => min (Ω i) (min (b / 8) (min (δ_s / 4) (min (1 / (80 * P_7)) (1 / 8))))
  have hΩ_small : ∀ i, 0 < Ω_small i ∧ Ω_small i < ρ i := fun i =>
    ⟨lt_min (hΩ i).1 (lt_min (by have := box.radius_pos; positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))),
     (min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨R, hRp, H, hHp, P_r, hP_rp, Q_r, hQ_rp, κ_r, hκ_rp, c_r, hc_rp, CW, hCWp,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, B_enh0, _, D_enh0, _,
    B_enh, hB_enhp, ℓ_enh, hℓ_enhp, U, φ_enh, d, hdp, P_crit, _,
    _, valid', hstage_eq, hgraph_eq, hlo_eq, hhi_eq, hcrit_enh, hdisc, hwin, hbody⟩ :=
    uniform_enhanced_flow_on_common_geometry hΩ_small hn F
  let U' := bridgeAdmissionGeometry U (P_crit + max B_enh0 D_enh0)
  change U'.valid at valid'
  change U'.stageRegion = ball 0 d at hstage_eq
  change U'.graphRegion = ball 0 (d / 2) at hgraph_eq
  change U'.driftLo = 1 / 16 at hlo_eq
  change U'.driftHi = 3 at hhi_eq
  have hd_le_om0 : d ≤ Ω_small 0 := by
    by_contra hlt
    push Not at hlt
    have hmem : ((Ω_small 0 : ℝ), (0 : ℝ)) ∈ U'.stageRegion := by
      rw [hstage_eq, mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      have h0p := (hΩ_small 0).1
      exact ⟨by simpa [Real.norm_eq_abs, abs_of_pos h0p] using hlt, by simpa using hlt.trans' h0p⟩
    have hco := hdisc R ⟨hRp, le_rfl⟩ U'.Llo ⟨le_rfl, valid'.2.1.le⟩ _ hmem 0
    have hnorm0 : ‖coords ((Ω_small 0 : ℝ), (0 : ℝ)) (R^2) (R^2 * U'.Llo) 0‖ = Ω_small 0 := by
      simp [coords, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hΩ_small 0).1]
    linarith
  have hd_le_b8 : d ≤ b / 8 := hd_le_om0.trans ((min_le_right ..).trans (min_le_left ..))
  have hd_le_δs4 : d ≤ δ_s / 4 :=
    hd_le_om0.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hd_le_P7 : d ≤ 1 / (80 * P_7) :=
    hd_le_om0.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
  have hd_le_8 : d ≤ 1 / 8 :=
    hd_le_om0.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
  have hδ_lt_d4 : U'.δ < d / 4 := by
    obtain ⟨J₀, hJ₀⟩ := hn.1
    have hc0 := (hcrit_enh J₀ hJ₀).2.2 (2 * U'.δ) ⟨by linarith [valid'.1], by linarith [valid'.1]⟩
    have hgr := hc0.2
    rw [hgraph_eq, mem_ball_zero_iff] at hgr
    have hfst := (norm_fst_le _).trans_lt hgr
    change |2 * U'.δ| < d / 2 at hfst
    rw [abs_of_pos (by linarith [valid'.1])] at hfst
    linarith
  have h3δ_lt_b2 : 3 * U'.δ < b / 2 := by linarith [hδ_lt_d4, hd_le_b8, box.radius_pos]
  have hUδ_le_8 : U'.δ ≤ 1 / 8 := by linarith [hδ_lt_d4, hd_le_8]
  have hUδ_le_δs2 : U'.δ ≤ δ_s / 2 := by linarith [hδ_lt_d4, hd_le_δs4]
  have hUδ_le_P7 : U'.δ ≤ 1 / (320 * P_7) := by
    have h1 : 1 / (80 * P_7) / 4 = 1 / (320 * P_7) := by ring
    linarith [hδ_lt_d4, hd_le_P7, h1]
  have hUδ_le_320 : U'.δ ≤ 1 / 320 := by
    have h1 : 1 / (320 * P_7) ≤ 1 / 320 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    exact hUδ_le_P7.trans h1
  have h5δ_lt_b2 : 5 * U'.δ / 2 < b / 2 := by linarith [h3δ_lt_b2, valid'.1]
  have h2δ_lt_3δs : 2 * U'.δ < 3 * δ_s := by linarith [hUδ_le_δs2, hδs_pos]
  have h2δ_lt_b : 2 * U'.δ < b := by linarith [h3δ_lt_b2, valid'.1]
  have hφ_congr : ∀ J ∈ G, EqOn (φ_enh J) (φ_s J) (Icc (-2 * U'.δ) (2 * U'.δ)) := by
    intro J hJ x hx
    have hx_abs : |x| ≤ 2 * U'.δ := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hx_U : x ∈ Icc (-2 * U.δ) (2 * U.δ) := hx
    have hxc := (hcrit_enh J hJ).2.2 x hx_U
    have hy1 : |φ_enh J x| ≤ b := by
      have hgr := hxc.2
      rw [hgraph_eq, mem_ball_zero_iff] at hgr
      have hs := (norm_snd_le _).trans_lt hgr
      change |φ_enh J x| < d / 2 at hs
      linarith [hd_le_b8, box.radius_pos]
    have hxs : |x| ≤ 3 * δ_s := hx_abs.trans h2δ_lt_3δs.le
    have hy2 : |φ_s J x| ≤ b := ((hφ_s J hJ).2 x hxs).1.trans (by linarith [box.radius_pos])
    exact box_transverse_eq box hJ (hx_abs.trans h2δ_lt_b.le) hy1 hy2 hxc.1 ((hφ_s J hJ).2 x hxs).2.1
  obtain ⟨K_χ, hKχ_pos, χ, hcut⟩ := uniform_chart_cutoff valid'
  obtain ⟨Bt, hBt1, htabs⟩ := family_cubic_bounds F
  let B_sf := max 1 B_enh0
  have hBsf1 : 1 ≤ B_sf := le_max_left ..
  let A_cub := Bt ^ 3 + 1
  have hAcub1 : 1 ≤ A_cub := by dsimp [A_cub]; exact le_add_of_nonneg_left (pow_nonneg (zero_le_one.trans hBt1) 3)
  obtain ⟨M_div, hMdiv1, hdiv_uni⟩ :=
    dividedFastRate_uniform_jet (ρ := ρ) valid' hUδ_le_8 box.radius_pos (by linarith [h3δ_lt_b2]) hP1 hBsf1 hD1
  obtain ⟨M_flow, hMflow1, hflow_uni⟩ :=
    dividedFlowRate_uniform_jet (ρ := ρ) valid' hUδ_le_8 box.radius_pos (by linarith [h3δ_lt_b2]) hP1 hBsf1 hD1
  obtain ⟨M_hat, hMhat1, hhat_uni⟩ :=
    collarCubicHat_uniform_jet (ρ := ρ) valid' hUδ_le_8 box.radius_pos (by linarith [h3δ_lt_b2]) hP1 hBsf1 hD1 hAcub1
  obtain ⟨M_def, hMdef1, hdef_uni⟩ :=
    collarDefectCoeff_uniform_jet (ρ := ρ) valid' hUδ_le_8 box.radius_pos (by linarith [h3δ_lt_b2]) hP1 hBsf1 hD1 hAcub1
  obtain ⟨M_damp, hMdamp1, hdamp_uni⟩ :=
    collarDampingCoeff_uniform_jet (ρ := ρ) valid' hUδ_le_8 box.radius_pos (by linarith [h3δ_lt_b2]) hP1 hBsf1 hD1
  let c₀ : ℝ := U'.δ / 2
  have hc₀_pos : 0 < c₀ := half_pos valid'.1
  obtain ⟨Mb_att, hMba1, hcut_b_att⟩ :=
    chart_cutoff_finite_jet (hcut .attracting) (zero_le_one.trans hMdiv1)
  obtain ⟨Mb_rep, hMbr1, hcut_b_rep⟩ :=
    chart_cutoff_finite_jet (hcut .repelling) (zero_le_one.trans hMdiv1)
  let M_b_hat := max Mb_att Mb_rep
  have hMbhat1 : 1 ≤ M_b_hat := hMba1.trans (le_max_left ..)
  obtain ⟨Mc_att, hMca1, hcut_c_att⟩ :=
    chart_cutoff_finite_jet (hcut .attracting) (add_nonneg (zero_le_one.trans hMdamp1) hc₀_pos.le)
  obtain ⟨Mc_rep, hMcr1, hcut_c_rep⟩ :=
    chart_cutoff_finite_jet (hcut .repelling) (add_nonneg (zero_le_one.trans hMdamp1) hc₀_pos.le)
  let M_c_cut := max Mc_att Mc_rep
  have hMccut1 : 1 ≤ M_c_cut := hMca1.trans (le_max_left ..)
  obtain ⟨MR_att, hMRa1, hcut_R_att⟩ :=
    chart_cutoff_finite_jet (hcut .attracting) (zero_le_one.trans hMdef1)
  obtain ⟨MR_rep, hMRr1, hcut_R_rep⟩ :=
    chart_cutoff_finite_jet (hcut .repelling) (zero_le_one.trans hMdef1)
  let M_R := max MR_att MR_rep
  have hMR1 : 1 ≤ M_R := hMRa1.trans (le_max_left ..)
  let M_b : ℝ := c₀ / 20
  have hMb0 : 0 ≤ M_b := by dsimp [M_b]; positivity
  have h_small_Mb : 5 * M_b ≤ c₀ / 4 := by dsimp [M_b]; linarith
  let M_c : ℝ := c₀ + M_c_cut
  have hMc0 : 0 ≤ M_c := by dsimp [M_c]; linarith [hc₀_pos, hMccut1]
  let B_coeff := resolventSupBudget c₀ M_b M_c M_R
  have hBcoeff_pos : 0 < B_coeff := by
    have h0le : (2 / c₀) * M_R ≤ B_coeff := by
      have h0eq : resolventBudget c₀ M_b M_c M_R 0 = (2 / c₀) * M_R :=
        resolventBudget_zero c₀ M_b M_c M_R
      rw [← h0eq]
      exact resolventBudget_le_sup hc₀_pos hMb0 hMc0 (zero_le_one.trans hMR1) (by omega)
    exact lt_of_lt_of_le (mul_pos (div_pos two_pos hc₀_pos) (zero_lt_one.trans_le hMR1)) h0le
  let K_vec : ℝ := (4 : ℕ).factorial * D_phys
  have hKvec1 : 1 ≤ K_vec := by
    dsimp [K_vec]
    have : (1 : ℝ) ≤ ((4 : ℕ).factorial : ℝ) := by norm_num
    nlinarith [hD1]
  let M_v : ℝ := M_flow
  let M_vv : ℝ := M_flow ^ 2
  have hMv0 : 0 ≤ M_v := zero_le_one.trans hMflow1
  have hMvv0 : 0 ≤ M_vv := sq_nonneg M_flow
  have hMhat0 : 0 ≤ M_hat := zero_le_one.trans hMhat1
  let L_abs := max |U'.Llo - 1| |U'.Lhi + 1| + 1
  have hLabs1 : 1 ≤ L_abs := by dsimp [L_abs]; linarith [le_max_left |U'.Llo - 1| |U'.Lhi + 1|, abs_nonneg (U'.Llo - 1)]
  have hLabs_pos : 0 < L_abs := zero_lt_one.trans_le hLabs1
  let L_bd := max |U'.Llo| |U'.Lhi| + 1
  have hLbd_pos : 0 < L_bd := by dsimp [L_bd]; positivity
  let R_box : ℝ := min 1 (min (Real.sqrt ((d / 4) / (B_sf + 2))) (Real.sqrt ((d / 4) / L_abs)))
  have hRbox_pos : 0 < R_box := lt_min zero_lt_one
    (lt_min (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith [hBsf1])))
      (Real.sqrt_pos.mpr (div_pos (by linarith) hLabs_pos)))
  let H_box : ℝ := (U'.δ / 16) / (Bt * Kb)
  have hHbox_pos : 0 < H_box := div_pos (by linarith [valid'.1]) (mul_pos (zero_lt_one.trans_le hBt1) (zero_lt_one.trans_le box.bound_one))
  obtain ⟨hvalid_box, hgeo_box⟩ := collarChartBounds_of_critical (R_box := R_box) (H_box := H_box) (A := B_sf)
    hΩ hn box valid' hdp (by linarith [hd_le_b8])
    hδ_lt_d4 hUδ_le_320 hP1 hδs_pos (by linarith [h2δ_lt_3δs, valid'.1]) hUδ_le_P7
    (fun J hJ => ⟨(hφ_s J hJ).1, (hslope_near J hJ).1⟩)
    hφ_jet
    (fun J hJ x hx => by
      have hxs : |x| ≤ 3 * δ_s := by linarith [hUδ_le_δs2, hδs_pos]
      exact ⟨((hφ_s J hJ).2 x hxs).2.1, ((hφ_s J hJ).2 x hxs).2.2.1⟩)
    hBt1 hLabs1
    (fun θ w => by
      have hT := htabs θ
      cases w
      · exact ⟨hT.2.1, hT.2.2.1⟩
      · exact ⟨hT.2.2.2.2.1, hT.2.2.2.2.2.1⟩)
    (fun L hL => by
      dsimp [L_abs]
      have h1 : |L| ≤ max |U'.Llo - 1| |U'.Lhi + 1| :=
        abs_le.mpr ⟨by linarith [hL.1, neg_abs_le (U'.Llo - 1), le_max_left |U'.Llo - 1| |U'.Lhi + 1|],
          by linarith [hL.2, le_abs_self (U'.Lhi + 1), le_max_right |U'.Llo - 1| |U'.Lhi + 1|]⟩
      linarith)
    (fun r hr => by
      have hr1 : r ≤ 1 := hr.2.trans (min_le_left ..)
      have hB2 : r^2 * (B_sf + 2) ≤ d / 4 := by
        have hrt : r ≤ Real.sqrt ((d / 4) / (B_sf + 2)) := hr.2.trans ((min_le_right ..).trans (min_le_left ..))
        have hsq : r^2 ≤ (d / 4) / (B_sf + 2) := by
          calc r^2 ≤ (Real.sqrt ((d / 4) / (B_sf + 2)))^2 := pow_le_pow_left₀ hr.1.le hrt 2
            _ = (d / 4) / (B_sf + 2) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
        exact (le_div_iff₀ (by linarith)).mp hsq
      have hW2 : r^2 * L_abs ≤ d / 4 := by
        have hrt : r ≤ Real.sqrt ((d / 4) / L_abs) := hr.2.trans ((min_le_right ..).trans (min_le_right ..))
        have hsq : r^2 ≤ (d / 4) / L_abs := by
          calc r^2 ≤ (Real.sqrt ((d / 4) / L_abs))^2 := pow_le_pow_left₀ hr.1.le hrt 2
            _ = (d / 4) / L_abs := Real.sq_sqrt (div_nonneg (by linarith) hLabs_pos.le)
        exact (le_div_iff₀ hLabs_pos).mp hsq
      exact ⟨pow_le_one₀ hr.1.le hr1, by linarith, by linarith⟩)
    (by
      calc H_box * Bt * Kb = ((U'.δ / 16) / (Bt * Kb)) * (Bt * Kb) := by dsimp [H_box]; ring
        _ = U'.δ / 16 := div_mul_cancel₀ _ (mul_pos (zero_lt_one.trans_le hBt1) (zero_lt_one.trans_le box.bound_one)).ne'
        _ ≤ U'.δ / 16 := le_rfl)
  let d_box := 2 * d
  let U_box : Uniform := ⟨U'.δ, U'.Llo, U'.Lhi, U'.graphBound, 1 / 16, 1, ball 0 (d_box / 2), ball 0 d_box⟩
  change U_box.valid at hvalid_box
  change CollarChartBounds Ω G F U_box φ_s R_box H_box B_sf d_box Kb (1 / 128) Bt L_abs at hgeo_box
  obtain ⟨C_base, hCbase_pos, hbase_all⟩ :=
    uniform_base_cells hΩ hn hgeo_box hvalid_box hUδ_le_8 hBsf1
  obtain ⟨C_inc, hCinc1, hdiv_jets_all⟩ :=
    uniform_divided_increment_jets hΩ hn hgeo_box hvalid_box hUδ_le_8 hBsf1 hHbox_pos 1
  let r_sq_cap := min 1 (min (M_b / M_b_hat) (min ((b / 8) / (B_sf + 1))
    (min ((b / 8) / L_abs) (min ((U'.δ / 8) / (2 * B_sf + D_phys)) ((b / 4) / L_bd)))))
  have hr_sq_cap_pos : 0 < r_sq_cap := by
    dsimp [r_sq_cap]
    refine lt_min zero_lt_one (lt_min (div_pos (by dsimp [M_b]; positivity) (by linarith))
      (lt_min (div_pos (by linarith [box.radius_pos]) (by linarith))
      (lt_min (div_pos (by linarith [box.radius_pos]) hLabs_pos)
      (lt_min (div_pos (by linarith [valid'.1]) (by linarith [hBsf1, hD1]))
        (div_pos (by linarith [box.radius_pos]) hLbd_pos)))))
  obtain ⟨r₀, hr₀_pos, h₀, hh₀_pos, hr₀_R, hr₀_half, hr₀_RBox, hr_cap, hh₀_H, hh₀_1, hh₀_Hbox,
    small_st, stay, small_fl, hstay_ode, hstay_drift, hcub_stay, hcorr_room, hcorr_stay,
    h_drift_contr, h_drift_anch, h_small_st_r04, h_tube_res, hr_h_budgets⟩ :=
    r04_threshold_budgets valid' hRp hHp hdp hKvec1 hBt1 hMv0 hMvv0 hP1 hMhat0 hBsf1 hBcoeff_pos
      hCinc1 hCbase_pos hRbox_pos hHbox_pos hr_sq_cap_pos
  have hr₀_1 : r₀ ≤ 1 := hr₀_half.trans (by norm_num)
  let C_raw := collarRawDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat
  have hCraw_pos : 0 < C_raw := by
    have hcd1 : 1 ≤ cubicDefectBound K_vec Bt h₀ M_v M_vv := le_max_left ..
    have hcd0 : 0 ≤ cubicDefectBound K_vec Bt h₀ M_v M_vv := zero_le_one.trans hcd1
    dsimp only [C_raw, collarRawDefectBound]
    have t1 : 1 ≤ (1 + P_7 + U'.graphBound) * cubicDefectBound K_vec Bt h₀ M_v M_vv := by
      nlinarith [hP1, valid'.2.2.1]
    have t2 : 0 ≤ (P_7 + U'.graphBound) * (M_hat + cubicDefectBound K_vec Bt h₀ M_v M_vv * h₀)^2 * h₀^2 := by
      positivity [hP1, valid'.2.2.1.le, hh₀_pos.le]
    have t3 : 0 ≤ (P_7 + U'.graphBound) * U'.driftHi * (M_hat + cubicDefectBound K_vec Bt h₀ M_v M_vv * h₀) := by
      positivity [hP1, valid'.2.2.1.le, valid'.2.2.2.2.1.le, hh₀_pos.le]
    linarith
  let C_corr := collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff
  have hCcorr_pos : 0 < C_corr := collarCorrDefectBound_pos (zero_le_one.trans hKvec1) (zero_le_one.trans hBt1)
    hh₀_pos.le hMv0 hMvv0 hP_pos.le valid'.2.2.1.le valid'.2.2.2.2.1.le hMhat0 hBcoeff_pos.le
  let γ : ℝ := U'.δ / 4
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith [valid'.1]
  let C_val : ℝ := C_corr / γ
  have hCval_pos : 0 < C_val := div_pos hCcorr_pos hγ_pos
  let C_init : ℝ := 2 * U'.graphBound + h₀^2 * B_coeff
  have hCinit_pos : 0 < C_init := by dsimp [C_init]; positivity [valid'.2.2.1, hBcoeff_pos]
  let ℓ_max : ℝ := max (2 * C_inc / γ + 1) (B_sf + B_coeff + (2 * C_corr) / U'.driftLo + 1)
  let L_lip : ℝ := P_7 + ℓ_max
  have hℓmax_pos : 0 < ℓ_max := lt_of_lt_of_le (by positivity) (le_max_left ..)
  have hLlip_pos : 0 < L_lip := by dsimp [L_lip]; linarith [hP_pos, hℓmax_pos]
  have hflow_ex : ∀ J : Data ρ, ∀ r : ℝ, ∃ Sf : Wing → Plane → ℝ, ∃ Zf : Selection,
      (J ∈ G → r ∈ Ioc 0 r₀ →
        flowOK U' (φ_s J) J r Zf ∧ enhanced U' (φ_s J) J r B_enh ℓ_enh Zf ∧
        ∀ w, boundedJointJet 6 B_sf (Sf w) ∧
          (∀ x ∈ collar U'.δ w, ∀ L ∈ Icc U'.Llo U'.Lhi, ‖(x, Zf.m w x L)‖ ≤ 3 * d / 8) ∧
          (∀ x ∈ collar U'.δ w, ∀ L, Zf.m w x L = φ_s J x + r^2 * Sf w (x, L))) := by
    intro J r
    by_cases hJ : J ∈ G
    · by_cases hr : r ∈ Ioc 0 r₀
      · obtain ⟨Sf, Zf, hfl, henh, hpair⟩ := (hbody J hJ r ⟨hr.1, hr.2.trans hr₀_R⟩).1
        refine ⟨Sf, Zf, fun _ _ => ⟨flowOK_congr_phi valid' (hφ_congr J hJ) hfl,
          enhanced_congr_phi valid' (hφ_congr J hJ) henh, fun w => ?_⟩⟩
        have hfc_w := (hpair w).1
        have hm_w := (hpair w).2
        have hjt' : boundedJointJet 6 B_sf (Sf w) :=
          ⟨hfc_w.joint.1, fun p k hk => (hfc_w.joint.2 p k hk).trans (le_max_right 1 B_enh0)⟩
        refine ⟨hjt', fun x hx L _ => ?_, fun x hx L => ?_⟩
        · have hrm := (hfc_w.room (x, L) ⟨hx, ‹_›⟩).1
          have hmeq : Zf.m w x L = φ_enh J x + r^2 * Sf w (x, L) := congrFun (congrFun hm_w x) L
          calc ‖(x, Zf.m w x L)‖ = ‖collarGraphPoint (φ_enh J) (r^2) (Sf w) (x, L)‖ := by rw [hmeq]; rfl
            _ ≤ 3 * d / 8 := hrm
        · have hmeq : Zf.m w x L = φ_enh J x + r^2 * Sf w (x, L) := congrFun (congrFun hm_w x) L
          have hsub := collar_coordinate_bound valid' w hx
          have hmem : x ∈ Icc (-2 * U'.δ) (2 * U'.δ) := ⟨by linarith [(abs_le.mp hsub).1], (abs_le.mp hsub).2⟩
          rw [hmeq, hφ_congr J hJ hmem]
      · exact ⟨fun _ _ => 0, ⟨fun _ _ _ => 0, fun _ _ _ => 0⟩, fun _ hbad => absurd hbad hr⟩
    · exact ⟨fun _ _ => 0, ⟨fun _ _ _ => 0, fun _ _ _ => 0⟩, fun hbad _ => absurd hbad hJ⟩
  choose Sf flow hflow using hflow_ex
  have hr_sq_bounds : ∀ r ∈ Ioc 0 r₀,
      r ≤ 1 ∧ r^2 * M_b_hat ≤ M_b ∧ r^2 * (B_sf + 1) ≤ b / 8 ∧ r^2 * L_abs ≤ b / 8 ∧
      r^2 * (2 * B_sf + D_phys) ≤ U'.δ / 8 ∧ r^2 * L_bd ≤ b / 4 := by
    intro r hr
    have hr1 : r ≤ 1 := hr.2.trans hr₀_1
    have hsq : r^2 ≤ r_sq_cap := (pow_le_pow_left₀ hr.1.le hr.2 2).trans hr_cap
    refine ⟨hr1, ?_, ?_, ?_, ?_, ?_⟩
    · exact (le_div_iff₀ (by linarith)).mp (hsq.trans ((min_le_right ..).trans (min_le_left ..)))
    · exact (le_div_iff₀ (by linarith)).mp (hsq.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
    · exact (le_div_iff₀ hLabs_pos).mp (hsq.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))))
    · exact (le_div_iff₀ (by linarith [hBsf1, hD1])).mp (hsq.trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))))
    · exact (le_div_iff₀ hLbd_pos).mp (hsq.trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))))
  have hφ_box : ∀ J ∈ G, ∀ x, |x| < 3 * U'.δ → JetBound (𝕜 := ℝ) 7 P_7 (φ_s J) x ∧ |φ_s J x| ≤ b / 4 := by
    intro J hJ x hx
    have hx_s : |x| < 3 * δ_s := hx.trans (by linarith [hUδ_le_δs2, hδs_pos])
    exact ⟨hφ_jet J hJ x hx_s, ((hφ_s J hJ).2 x hx_s.le).1⟩
  have hres_ex : ∀ J : Data ρ, ∀ θ : F.Param, ∀ r : ℝ, ∀ w : Wing, ∃ U_w : Plane → ℝ,
      J ∈ G → r ∈ Ioc 0 r₀ →
        boundedJointJet 4 B_coeff U_w ∧
        jetBounds (fun x L => U_w (x, L)) (collar U'.δ w) (Icc U'.Llo U'.Lhi) 3 1 (fun _ => B_coeff) ∧
        ∀ x ∈ collar U'.δ w, ∀ L ∈ Icc U'.Llo U'.Lhi,
          let f := flow J r
          let Sf_w := Sf J r w
          let V := vector J (r^2) (r^2 * L)
          w.sign * (V (x, f.m w x L)).1 * fderiv ℝ U_w (x, L) (1, 0) +
          w.sign * (collarGraphSlope (φ_s J) Sf_w r (x, L) * (fderiv ℝ V (x, f.m w x L) (0, 1)).1 -
            (fderiv ℝ V (x, f.m w x L) (0, 1)).2) * U_w (x, L) =
          collarDefectCoeff J (F.atParam θ) (φ_s J) Sf_w w r x L := by
    intro J θ r w
    by_cases hJ : J ∈ G
    · by_cases hr : r ∈ Ioc 0 r₀
      · obtain ⟨hr1, hrb, hrB, hrL, hr_δ, hrLbd⟩ := hr_sq_bounds r hr
        obtain ⟨_, _, hSf_all⟩ := hflow J r hJ hr
        let Sf_w := Sf J r w
        have hSf_jet : boundedJointJet 6 B_sf Sf_w := (hSf_all w).1
        have hSm_eq := (hSf_all w).2.2
        let T₀ := F.atParam θ
        have hT₀ := htabs θ
        have hT₀_cub : |Cubic.alpha T₀| ≤ A_cub ∧ |Cubic.beta T₀| ≤ A_cub := hT₀.2.2.2.2.2.2.2.2
        let b_w : Plane → ℝ := fun p => w.sign * r^2 * dividedFastRate J (φ_s J) Sf_w r p
        let c_w : Plane → ℝ := collarDampingCoeff J (φ_s J) Sf_w w r
        let R_w : Plane → ℝ := fun p => collarDefectCoeff J T₀ (φ_s J) Sf_w w r p.1 p.2
        let b_g : Plane → ℝ := fun p => w.sign * r^2 * (χ w p * dividedFastRate J (φ_s J) Sf_w r p)
        let c_g : Plane → ℝ := fun p => c₀ + χ w p * (c_w p - c₀)
        let R_g : Plane → ℝ := cutCollarDefectCoeff J T₀ (φ_s J) Sf_w (χ w) w r
        have hdiv_cut : boundedJointJet 5 M_b_hat (fun p => χ w p * dividedFastRate J (φ_s J) Sf_w r p) := by
          have hf := fun z hz => (hdiv_uni hr.1 hr1 hrB hrL (hφ_box J hJ) hSf_jet (hD_phys J hJ) z hz).mono
            (by decide : 5 ≤ 6) le_rfl
          cases w
          · exact ⟨(hcut_b_att hf).1, fun p k hk => ((hcut_b_att hf).2 p k hk).trans (le_max_left ..)⟩
          · exact ⟨(hcut_b_rep hf).1, fun p k hk => ((hcut_b_rep hf).2 p k hk).trans (le_max_right ..)⟩
        have hb_jet : boundedJointJet 5 M_b b_g := by
          refine ⟨contDiff_const.mul hdiv_cut.1, fun p k hk => ?_⟩
          have he := iteratedFDeriv_const_smul_apply' (R := ℝ) (a := w.sign * r^2)
            ((hdiv_cut.1.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 5)).contDiffAt (x := p))
          change ‖iteratedFDeriv ℝ k (fun q => (w.sign * r^2) • (χ w q * dividedFastRate J (φ_s J) Sf_w r q)) p‖ ≤ M_b
          rw [he, norm_smul, Real.norm_eq_abs, abs_mul,
            show |w.sign| = 1 by cases w <;> simp [Wing.sign], one_mul, abs_of_nonneg (sq_nonneg r)]
          exact (mul_le_mul_of_nonneg_left (hdiv_cut.2 p k hk) (sq_nonneg r)).trans hrb
        have hc_cut : boundedJointJet 5 M_c_cut (fun p => χ w p * (c_w p - c₀)) := by
          have hd := hdamp_uni hr.1 hr1 hrB hrL (hφ_box J hJ) hSf_jet (hD_phys J hJ) (w := w)
          have hsub : ∀ z ∈ chartRectangle U', FiniteJetBound 5 (M_damp + c₀) (fun p => c_w p - c₀) z :=
            fun z hz => (hd z hz).sub (FiniteJetBound.const c₀ (by simp [abs_of_pos hc₀_pos]) 5 z)
          cases w
          · exact ⟨(hcut_c_att hsub).1, fun p k hk => ((hcut_c_att hsub).2 p k hk).trans (le_max_left ..)⟩
          · exact ⟨(hcut_c_rep hsub).1, fun p k hk => ((hcut_c_rep hsub).2 p k hk).trans (le_max_right ..)⟩
        have hc_jet : boundedJointJet 5 M_c c_g := by
          refine ⟨contDiff_const.add hc_cut.1, fun p k hk => ?_⟩
          cases k with
          | zero =>
            rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
            have h0 : |χ w p * (c_w p - c₀)| ≤ M_c_cut := by
              simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hc_cut.2 p 0 (by decide)
            exact (abs_add_le c₀ _).trans (by rw [abs_of_pos hc₀_pos]; exact add_le_add le_rfl h0)
          | succ k =>
            have hk_inf : ((k + 1 : ℕ) : ℕ∞ω) ≤ 5 := by exact_mod_cast hk
            have he := fun_iteratedFDeriv_add_apply (f := fun _ : Plane => c₀)
              (g := fun q => χ w q * (c_w q - c₀)) (contDiffAt_const.of_le hk_inf)
              (hc_cut.1.contDiffAt.of_le hk_inf) (i := k + 1) (x := p)
            change ‖iteratedFDeriv ℝ (k + 1) (fun q => c₀ + χ w q * (c_w q - c₀)) p‖ ≤ M_c
            rw [he, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, zero_add]
            exact (hc_cut.2 p (k + 1) hk).trans (by dsimp [M_c]; linarith [hc₀_pos])
        have hR_jet : boundedJointJet 5 M_R R_g := by
          have hd := hdef_uni hr.1 hr1 hrB hrL hT₀_cub (hφ_box J hJ) hSf_jet (hD_phys J hJ) (w := w)
          cases w
          · exact ⟨(hcut_R_att hd).1, fun p k hk => ((hcut_R_att hd).2 p k hk).trans (le_max_left ..)⟩
          · exact ⟨(hcut_R_rep hd).1, fun p k hk => ((hcut_R_rep hd).2 p k hk).trans (le_max_right ..)⟩
        have hc_lo : ∀ p, c₀ ≤ c_g p := by
          intro p
          by_cases hχ0 : χ w p = 0
          · simp [c_g, hχ0]
          · obtain ⟨hnear, hl2⟩ := (hcut w).support p hχ0
            have hrect : p ∈ chartRectangle U' := ⟨abs_le.mp hnear.1, hl2⟩
            have hdamp_lo : c₀ ≤ collarDampingCoeff J (φ_s J) Sf_w w r p :=
              collar_damping_coercive box valid' hUδ_le_δs2 hUδ_le_P7 h5δ_lt_b2 hP1 hD1
                hr.1 hr1 hrB hrL hr_δ hJ (fun x hx => ⟨((hφ_s J hJ).2 x hx).1, ((hφ_s J hJ).2 x hx).2.2.1⟩)
                (hslope_near J hJ).2.2 (hD_phys J hJ) hSf_jet w hrect hnear
            have hχ_nonneg : 0 ≤ χ w p := ((hcut w).range p).1
            have hprod : 0 ≤ χ w p * (c_w p - c₀) := mul_nonneg hχ_nonneg (by dsimp [c_w]; linarith [hdamp_lo])
            dsimp [c_g]; linarith
        have hb_eq : ∀ x ∈ collar U'.δ w, ∀ L ∈ Icc U'.Llo U'.Lhi, b_g (x, L) = b_w (x, L) := by
          intro x hx L hL
          have h1 : χ w (x, L) = 1 := (hcut w).plateau (x, L) ((hcut w).collar_base ⟨hx, hL⟩)
          simp [b_g, b_w, h1]
        have hc_eq : ∀ x ∈ collar U'.δ w, ∀ L ∈ Icc U'.Llo U'.Lhi, c_g (x, L) = c_w (x, L) := by
          intro x hx L hL
          have h1 : χ w (x, L) = 1 := (hcut w).plateau (x, L) ((hcut w).collar_base ⟨hx, hL⟩)
          simp [c_g, c_w, h1]
        have hR_eq : ∀ x ∈ collar U'.δ w, ∀ L ∈ Icc U'.Llo U'.Lhi, R_g (x, L) = R_w (x, L) := by
          intro x hx L hL
          have h1 : χ w (x, L) = 1 := (hcut w).plateau (x, L) ((hcut w).collar_base ⟨hx, hL⟩)
          simp [R_g, R_w, cutCollarDefectCoeff, h1]
        obtain ⟨U_w, hU_jet, hU_jb, _, hU_pde⟩ :=
          collar_resolvent_solution valid' hc₀_pos hMb0 hMc0 (zero_le_one.trans hMR1)
            hc_lo h_small_Mb hb_jet hc_jet hR_jet hb_eq hc_eq hR_eq
        refine ⟨U_w, fun _ _ => ⟨hU_jet, hU_jb, fun x hx L hL => ?_⟩⟩
        have hderiv_eq : derivWithin (fun u => U_w (u, L)) (collar U'.δ w) x = fderiv ℝ U_w (x, L) (1, 0) := by
          have h1 : HasDerivAt (fun u => U_w (u, L)) (fderiv ℝ U_w (x, L) (1, 0)) x :=
            (hU_jet.1.differentiable (by decide) (x, L)).hasFDerivAt.comp_hasDerivAt x
              ((hasDerivAt_id x).prodMk (hasDerivAt_const x L))
          exact h1.hasDerivWithinAt.derivWithin (collar_uniqueDiff valid' w x hx)
        have hxp := collar_coordinate_bound valid' w hx
        have hxs : |x| < 3 * δ_s := hxp.trans_lt h2δ_lt_3δs
        have hcrit_pt : (parts J 0 0 (x, φ_s J x)).1 = 0 := ((hφ_s J hJ).2 x hxs.le).2.1
        have hr_b8 : r^2 ≤ b / 8 := (le_mul_of_one_le_right (sq_nonneg r) (by linarith [hBsf1])).trans hrB
        have hrL_b4 : |r^2 * L| ≤ b / 4 := by
          have hL_ab : |L| ≤ L_bd := by
            dsimp [L_bd]
            have : |L| ≤ max |U'.Llo| |U'.Lhi| :=
              abs_le.mpr ⟨by linarith [hL.1, neg_abs_le U'.Llo, le_max_left |U'.Llo| |U'.Lhi|],
                by linarith [hL.2, le_abs_self U'.Lhi, le_max_right |U'.Llo| |U'.Lhi|]⟩
            linarith
          rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
          exact (mul_le_mul_of_nonneg_left hL_ab (sq_nonneg r)).trans hrLbd
        have hphys_path : ∀ t ∈ Icc (0 : ℝ) 1,
            ContDiffAt ℝ 2 (physicalRates J) (collarPathArg (φ_s J) Sf_w r (x, L) t) := by
          intro t ht
          refine ((hD_phys J hJ _ ?_).regular.of_le (by decide))
          have hSf0 : |Sf_w (x, L)| ≤ B_sf := by
            simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hSf_jet.2 (x, L) 0 (by decide)
          have htrSf : |t * r^2 * Sf_w (x, L)| ≤ b / 8 := by
            rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sq_nonneg r)]
            calc t * r^2 * |Sf_w (x, L)| ≤ 1 * r^2 * B_sf :=
                  mul_le_mul (mul_le_mul_of_nonneg_right ht.2 (sq_nonneg r)) hSf0 (abs_nonneg _) (by positivity)
              _ ≤ r^2 * (B_sf + 1) := by linarith [sq_nonneg r]
              _ ≤ b / 8 := hrB
          have htr2 : |t * r^2| ≤ b / 8 := by
            rw [abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sq_nonneg r)]
            exact (mul_le_of_le_one_left (sq_nonneg r) ht.2).trans hr_b8
          have htr2L : |t * r^2 * L| ≤ b / 4 := by
            rw [show t * r^2 * L = t * (r^2 * L) by ring, abs_mul, abs_of_nonneg ht.1]
            exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hrL_b4
          rw [norm_prod_le_iff]
          refine ⟨norm_prod_le_iff.mpr ⟨hxp.trans (by linarith [h3δ_lt_b2, valid'.1]),
              (abs_add_le _ _).trans (by linarith [((hφ_s J hJ).2 x hxs.le).1, htrSf, box.radius_pos])⟩,
            norm_prod_le_iff.mpr ⟨htr2.trans (by linarith [box.radius_pos]), htr2L.trans (by linarith [box.radius_pos])⟩⟩
        have hb_eq_V : b_w (x, L) = w.sign * (vector J (r^2) (r^2 * L) (x, (flow J r).m w x L)).1 := by
          dsimp [b_w]
          rw [hSm_eq x hx L, mul_assoc, sq_mul_dividedFastRate_eq J hcrit_pt hphys_path]
          rfl
        have hvd_eq : collarVerticalDeriv J (φ_s J) Sf_w r (x, L) =
            fderiv ℝ (vector J (r^2) (r^2 * L)) (x, (flow J r).m w x L) (0, 1) := by
          have hSf0 : |Sf_w (x, L)| ≤ B_sf := by
            simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hSf_jet.2 (x, L) 0 (by decide)
          have hr2Sf_b8 : |r^2 * Sf_w (x, L)| ≤ b / 8 := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
            exact (mul_le_mul_of_nonneg_left (hSf0.trans (by linarith)) (sq_nonneg r)).trans hrB
          let y_pt : Plane := (x, φ_s J x + r^2 * Sf_w (x, L))
          have hy_b2 : ‖y_pt‖ ≤ b / 2 := by
            rw [norm_prod_le_iff]
            exact ⟨hxp.trans (by linarith [h3δ_lt_b2, valid'.1]),
              (abs_add_le _ _).trans (by linarith [((hφ_s J hJ).2 x hxs.le).1, hr2Sf_b8, box.radius_pos])⟩
          have harg_b2 : ‖(y_pt, (r^2, r^2 * L))‖ ≤ b / 2 := by
            rw [norm_prod_le_iff]
            refine ⟨hy_b2, norm_prod_le_iff.mpr ⟨?_, hrL_b4.trans (by linarith [box.radius_pos])⟩⟩
            change |r^2| ≤ b / 2; rw [abs_of_nonneg (sq_nonneg r)]; linarith [box.radius_pos]
          have hVamb_r : ContDiffAt ℝ 1 (Vamb J r) (y_pt, r^2 * L) :=
            (Vamb_contDiffAt_of_phys (hD_phys J hJ _ harg_b2).regular).of_le (by decide)
          have df := (hVamb_r.differentiableAt (by decide)).hasFDerivAt
          have harg_line : HasFDerivAt (fun v : Plane => (v, r^2 * L))
              (ContinuousLinearMap.inl ℝ Plane ℝ) y_pt :=
            (hasFDerivAt_id y_pt).prodMk (hasFDerivAt_const (r^2 * L) y_pt)
          have hfd_comp := (df.comp y_pt harg_line).fderiv
          have hV_eq : vector J (r^2) (r^2 * L) = (Vamb J r) ∘ (fun v => (v, r^2 * L)) := funext fun _ => rfl
          rw [hSm_eq x hx L, hV_eq, hfd_comp]
          rfl
        have hpde := hU_pde x hx L hL
        rw [hderiv_eq, hb_eq_V] at hpde
        dsimp [c_w, collarDampingCoeff] at hpde
        rw [hvd_eq] at hpde
        exact hpde
      · exact ⟨fun _ => 0, fun _ hbad => absurd hbad hr⟩
    · exact ⟨fun _ => 0, fun hbad _ => absurd hbad hJ⟩
  choose collarJet_raw hres using hres_ex
  let collarJet : Data ρ → F.Param → ℝ → Wing → Graph := fun J θ r w x L => collarJet_raw J θ r w (x, L)
  let C_A := max P_r Q_r
  let c_A := min c_r κ_r
  have hCA_pos : 0 < C_A := lt_max_iff.mpr (Or.inl hP_rp)
  have hcA_pos : 0 < c_A := lt_min hc_rp hκ_rp
  have hpw_bundle : ∀ {J θ r} (_hJ : J ∈ G) (_hr : r ∈ Ioc 0 r₀) (w : Wing),
      let T_w := oriented (F.atParam θ) w
      (∀ u ∈ collar U'.δ w, ContDiffAt ℝ 4 (φ_s J) u ∧ |deriv (φ_s J) u| ≤ P_7 ∧ |iteratedDeriv 2 (φ_s J) u| ≤ P_7) ∧
      (∀ u ∈ collar U'.δ w, ∀ᶠ t in 𝓝 u, (parts J 0 0 (t, φ_s J t)).1 = 0) ∧
      (∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi, ∀ᶠ t in 𝓝 u, ∀ s ∈ Icc (0 : ℝ) 1,
        ContDiffAt ℝ 2 (physicalRates J) (collarPathArg (φ_s J) (Sf J r w) r (t, μ) s)) ∧
      (∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
        ContDiffAt ℝ 2 (Vamb J r) ((u, φ_s J u + r^2 * Sf J r w (u, μ)), r^2 * μ)) ∧
      (∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
        ContDiffAt ℝ 1 (dividedFlowRate J (φ_s J) (Sf J r w) r) (u, μ)) ∧
      (∀ μ ∈ Icc U'.Llo U'.Lhi, ∀ u : Plane, ‖u‖ ≤ d →
        ContDiffAt ℝ ω (vector J (r^2) (r^2 * μ)) u ∧ JetBound (𝕜 := ℝ) 4 K_vec (vector J (r^2) (r^2 * μ)) u) ∧
      (∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
        (vector J (r^2) (r^2 * μ) (u, φ_s J u + r^2 * Sf J r w (u, μ))).2 =
        (vector J (r^2) (r^2 * μ) (u, φ_s J u + r^2 * Sf J r w (u, μ))).1 * collarGraphSlope (φ_s J) (Sf J r w) r (u, μ)) ∧
      (∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
        ‖vector J (r^2) (r^2 * μ) (u, (flow J r).m w u μ)‖ ≤ M_v * r^2 ∧
        ‖fderiv ℝ (vector J (r^2) (r^2 * μ)) (u, (flow J r).m w u μ)
          (vector J (r^2) (r^2 * μ) (u, (flow J r).m w u μ))‖ ≤ M_vv * r^4) ∧
      (∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
        ‖Cubic.defect (Cubic.alpha T_w) (Cubic.beta T_w) (vector J (r^2) (r^2 * μ))
          (u, (flow J r).m w u μ)‖ ≤ M_hat * r^4) ∧
      (∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
        U'.δ / 2 ≤ collarDampingCoeff J (φ_s J) (Sf J r w) w r (u, μ)) := by
    intro J θ r hJ hr w
    obtain ⟨hr1, _, hrB, hrL, hr_δ, hrLbd⟩ := hr_sq_bounds r hr
    obtain ⟨hfl_J, _, hSf_all⟩ := hflow J r hJ hr
    have hT₀ := htabs θ
    have hT_alpha : Cubic.alpha (oriented (F.atParam θ) w) = Cubic.alpha (F.atParam θ) := by
      cases w; rfl; exact hT₀.2.2.2.2.2.2.1
    have hT_beta : Cubic.beta (oriented (F.atParam θ) w) = Cubic.beta (F.atParam θ) := by
      cases w; rfl; exact hT₀.2.2.2.2.2.2.2.1
    have hT_cub : |Cubic.alpha (oriented (F.atParam θ) w)| ≤ A_cub ∧
        |Cubic.beta (oriented (F.atParam θ) w)| ≤ A_cub :=
      ⟨by rw [hT_alpha]; exact hT₀.2.2.2.2.2.2.2.2.1, by rw [hT_beta]; exact hT₀.2.2.2.2.2.2.2.2.2⟩
    exact r04_pointwise_collar_data box hD_phys valid' hdp hd_le_b8 hδ_lt_d4 h5δ_lt_b2
      hUδ_le_δs2 hUδ_le_P7 h2δ_lt_3δs hδs_pos hP1 hD1 hBsf1 rfl hMv0
      hφ_s hφ_jet hslope_near χ hcut hJ hr.1 hr1 hrB hrL hr_δ hrLbd rfl w hfl_J (hSf_all w).1 (hSf_all w).2.2
      (fun z hz => hflow_uni hr.1 hr1 hrB hrL (hφ_box J hJ) (hSf_all w).1 (hD_phys J hJ) z hz)
      (fun z hz => hhat_uni hr.1 hr1 hrB hrL hT_cub (hφ_box J hJ) (hSf_all w).1 (hD_phys J hJ) z hz)
  refine ⟨r₀, hr₀_pos, h₀, hh₀_pos, C_A, hCA_pos, c_A, hcA_pos, CW, hCWp, (1 : ℤ),
    B_enh, hB_enhp, ℓ_enh, hℓ_enhp, B_coeff, hBcoeff_pos, C_raw, hCraw_pos, C_corr, hCcorr_pos,
    C_val, hCval_pos, C_init, hCinit_pos, L_lip, hLlip_pos, U', φ_s, flow, collarJet,
    valid',
    (fun r hr L hL X hX i => (hdisc r ⟨hr.1, hr.2.trans hr₀_R⟩ L hL X hX i).trans_le (min_le_left ..)),
    (fun J hJ => critical_congr_phi valid' (hφ_congr J hJ) (hcrit_enh J hJ)),
    (fun J hJ r hr L hL => Ioo_subset_Icc_self (hwin J hJ r ⟨hr.1, hr.2.trans hr₀_R⟩ L hL)),
    (fun J hJ r hr => ⟨(hflow J r hJ hr).1, (hflow J r hJ hr).2.1⟩),
    ?_, ?_, ?_, ?_, ?_⟩
  · -- Conjunct 6: R01 mapOK + sharp root comparison
    intro J hJ θ r h hrect
    have hfl := (hflow J r hJ hrect.1).1
    have hbody_r := hbody J hJ r ⟨hrect.1.1, hrect.1.2.trans hr₀_R⟩
    refine ⟨⟨flow J r, hfl⟩, ?_, ?_⟩
    · obtain ⟨S, _, a, N, _, hm, _⟩ := hbody_r.2.1 θ h ⟨hrect.2.1, hrect.2.2.trans hh₀_H⟩
      exact ⟨BridgeDetuning.gluedSelection (F.atParam θ) J (φ_enh J) U d r h S a N,
        mapOK_congr_phi valid' (hφ_congr J hJ) hm⟩
    · intro f hf m hm
      have hf_enh := flowOK_congr_phi valid' (fun _ ht => (hφ_congr J hJ ht).symm) hf
      have hm_enh := mapOK_congr_phi valid' (fun _ ht => (hφ_congr J hJ ht).symm) hm
      obtain ⟨lamf, hf_simple, h_cont⟩ := hbody_r.2.2.1 f hf_enh
      obtain ⟨lamm, hm_simple, h_disp⟩ := h_cont θ h ⟨hrect.2.1, hrect.2.2.trans hh₀_H⟩ m hm_enh
      have hrp := hrect.1.1
      refine ⟨lamf, lamm, simple_mono_slope hf_simple hrp (min_le_left ..),
        simple_mono_slope hm_simple hrp (min_le_left ..), ?_⟩
      have hP : P_r * h^2 * r^5 ≤ C_A * (h^2 * r^5) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left P_r Q_r) (by positivity)
      have hExp : Real.exp (-κ_r / r^2) ≤ Real.exp (-c_A / r^2) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (min_le_right ..)) (sq_nonneg r))
      have hQ : (Q_r / r) * Real.exp (-κ_r / r^2) ≤ C_A * tail (1 : ℤ) c_A r := by
        have htail : tail (1 : ℤ) c_A r = (1 / r) * Real.exp (-c_A / r^2) := by
          unfold tail; rw [zpow_neg_one, one_div]
        rw [htail]
        have h1 : Q_r / r ≤ C_A * (1 / r) := by
          rw [div_eq_mul_inv, mul_one_div, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (le_max_right ..) (inv_nonneg.mpr hrp.le)
        calc (Q_r / r) * Real.exp (-κ_r / r^2)
            ≤ (C_A * (1 / r)) * Real.exp (-κ_r / r^2) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ ≤ (C_A * (1 / r)) * Real.exp (-c_A / r^2) := mul_le_mul_of_nonneg_left hExp (by positivity)
          _ = C_A * ((1 / r) * Real.exp (-c_A / r^2)) := by ring
      have hCubic : 0 ≤ C_A * (h^3 * r^5) :=
        mul_nonneg hCA_pos.le (mul_nonneg (pow_nonneg hrect.2.1.le 3) (pow_nonneg hrp.le 5))
      calc |lamm - lamf - coefficient J (F.atParam θ) * h^2 * r^4|
          ≤ P_r * h^2 * r^5 + (Q_r / r) * Real.exp (-κ_r / r^2) := h_disp
        _ ≤ C_A * (h^2 * r^5) + C_A * tail (1 : ℤ) c_A r := add_le_add hP hQ
        _ ≤ C_A * (h^2 * r^5) + C_A * (h^3 * r^5) + C_A * tail (1 : ℤ) c_A r := by linarith only [hCubic]
        _ = C_A * (h^2 * r^5 + h^3 * r^5 + tail (1 : ℤ) c_A r) := by ring
  · -- Conjunct 7: R03 uniform (3,1) jetBounds on collarJet + exact collar PDE
    intro J hJ θ r hr w
    obtain ⟨_, hjb, hpde⟩ := hres J θ r w hJ hr
    refine ⟨hjb, fun x hx L hL => ?_⟩
    obtain ⟨_, _, hSf_all⟩ := hflow J r hJ hr
    have hSm_eq := (hSf_all w).2.2
    obtain ⟨hφ_reg, hcrit_all, hphys_reg, hVamb_reg, hVhat_reg, _, h_tang_all, _, _, _⟩ :=
      hpw_bundle (θ := θ) hJ hr w
    have hcrit_pt := hcrit_all x hx
    have hφ_1 : ContDiffAt ℝ 1 (φ_s J) x := (hφ_reg x hx).1.of_le (by decide)
    have hSf_1 : ContDiffAt ℝ 1 (Sf J r w) (x, L) := (hSf_all w).1.1.contDiffAt.of_le (by decide)
    have h_m_eq : (flow J r).m w x L = φ_s J x + r^2 * Sf J r w (x, L) := hSm_eq x hx L
    have hhtang := h_tang_all x hx L hL
    have h_slope_eq : derivWithin (fun u => (flow J r).paste U'.δ w u L) (collar U'.δ w ∪ bridge U'.δ w) x =
        collarGraphSlope (φ_s J) (Sf J r w) r (x, L) := by
      have hfl := ((hflow J r hJ hr).1.2 w x (Or.inl hx) L hL).1
      have h_m0_eq : (flow J r).paste U'.δ w x L = (flow J r).m w x L := by
        dsimp [Selection.paste]; split_ifs; rfl
      have hne_v : (vector J (r^2) (r^2 * L) (x, φ_s J x + r^2 * Sf J r w (x, L))).1 ≠ 0 := by
        have hlo := ((hflow J r hJ hr).1.2 w x (Or.inl hx) L hL).2.1
        change U'.driftLo * r^2 ≤ (vector J (r^2) (r^2 * L) (x, (flow J r).paste U'.δ w x L)).1 at hlo
        rw [h_m0_eq, hSm_eq x hx L] at hlo
        have hpos : 0 < U'.driftLo * r^2 := mul_pos valid'.2.2.2.1 (sq_pos_of_pos hr.1)
        linarith
      change r^2 * (parts J (r^2) (r^2 * L) (x, (flow J r).paste U'.δ w x L)).2 =
        derivWithin (fun u => (flow J r).paste U'.δ w u L) (collar U'.δ w ∪ bridge U'.δ w) x *
          (parts J (r^2) (r^2 * L) (x, (flow J r).paste U'.δ w x L)).1 at hfl
      rw [h_m0_eq, hSm_eq x hx L] at hfl
      have h2 : (vector J (r^2) (r^2 * L) (x, φ_s J x + r^2 * Sf J r w (x, L))).2 =
          derivWithin (fun u => (flow J r).paste U'.δ w u L) (collar U'.δ w ∪ bridge U'.δ w) x *
            (vector J (r^2) (r^2 * L) (x, φ_s J x + r^2 * Sf J r w (x, L))).1 := hfl
      have hmul_eq := hhtang.symm.trans h2
      rw [mul_comm] at hmul_eq
      exact (mul_right_cancel₀ hne_v hmul_eq).symm
    have hcoeff_id := collarDefectCoeff_eq_cubic_defect (T := F.atParam θ) (w := w)
      hcrit_pt hφ_1 hSf_1 (hVamb_reg x hx L hL) (hphys_reg x hx L hL) (hVhat_reg x hx L hL) hhtang
    dsimp only at hcoeff_id
    have hpde_pt := hpde x hx L hL
    dsimp only at hpde_pt
    rw [h_m_eq, ← h_slope_eq] at hpde_pt
    have heq_r4 := congrArg (fun z => r^4 * z) hpde_pt
    have hU_jet := (hres J θ r w hJ hr).1
    have hder_eq : derivWithin (fun u => collarJet_raw J θ r w (u, L)) (collar U'.δ w) x =
        fderiv ℝ (collarJet_raw J θ r w) (x, L) (1, 0) :=
      ((hU_jet.1.differentiable (by decide) (x, L)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x L))).hasDerivWithinAt.derivWithin
        (collar_uniqueDiff valid' w x hx)
    rw [← h_slope_eq] at hcoeff_id
    dsimp only [collarJet]
    rw [hder_eq, h_m_eq, heq_r4, hcoeff_id]
  · -- Conjunct 8: R03 raw & corrected O(h^4 r^4) one-step defect
    intro J hJ θ r h hrect w
    dsimp only
    intro x hx L hL
    have hr1 : r ≤ 1 := hrect.1.2.trans hr₀_1
    obtain ⟨_, _, hSf_all⟩ := hflow J r hJ hrect.1
    have hfl_J := (hflow J r hJ hrect.1).1
    have hSf_jet := (hSf_all w).1
    have hq0_rm := (hSf_all w).2.1
    have hSm_eq := (hSf_all w).2.2
    obtain ⟨hU_jet, _, hU_pde⟩ := hres J θ r w hJ hrect.1
    have hT₀ := htabs θ
    let T_w := match w with
      | .attracting => F.atParam θ
      | .repelling => inverseTable (F.atParam θ)
    have hT_ord : orderTwo T_w := by cases w; exact hT₀.1; exact hT₀.2.2.2.1
    have hT_row : A06.RowBound T_w.1 Bt := by cases w; exact hT₀.2.1; exact hT₀.2.2.2.2.1
    have hT_wt : ∑ i, |T_w.2.1 i| ≤ Bt := by cases w; exact hT₀.2.2.1; exact hT₀.2.2.2.2.2.1
    have hT_alpha : Cubic.alpha T_w = Cubic.alpha (F.atParam θ) := by
      cases w; rfl; exact hT₀.2.2.2.2.2.2.1
    have hT_beta : Cubic.beta T_w = Cubic.beta (F.atParam θ) := by
      cases w; rfl; exact hT₀.2.2.2.2.2.2.2.1
    obtain ⟨hφ_reg, hcrit_all, hphys_reg, hVamb_reg, hVhat_reg, hV_reg_jet,
      h_tang_all, hV_fl_bd, hD_bd, _⟩ := hpw_bundle (θ := θ) hJ hrect.1 w
    have hstep := corrected_collar_one_step_defect (T₀ := F.atParam θ) (T_w := T_w) (S := flow J r)
      (U_corr := collarJet_raw J θ r w) valid' hdp hKvec1 hBt1 hh₀_pos hrect.1.1 hr1
      hMv0 hMvv0 hP_pos.le hMhat0 hBcoeff_pos.le hT_ord hT_row hT_wt hT_alpha hT_beta
      hfl_J (fun u hu μ _ => hSm_eq u hu μ) hφ_reg (fun u _ μ _ => hSf_jet.1.contDiffAt.of_le (by decide))
      hcrit_all hphys_reg hVamb_reg hVhat_reg
      (fun μ hμ u hu => (hV_reg_jet μ hμ u hu).1)
      (fun μ hμ u hu => (hV_reg_jet μ hμ u hu).2)
      (fun p hp => by rw [hgraph_eq, mem_ball_zero_iff] at hp; exact hp.le)
      hq0_rm hV_fl_bd hD_bd hU_jet hU_pde
      small_st stay small_fl hstay_ode hstay_drift hcub_stay hcorr_room hcorr_stay
      hx hL hrect.2
    rcases hstep with ⟨hu0, hbr0, hu1, hbr1⟩
    rw [← hstage_eq] at hu0 hbr0 hu1 hbr1
    refine ⟨hu0, fun out₀ hout₀ => ?_, hu1, fun out₁ hout₁ => ?_⟩
    · obtain ⟨hIw0, hdef0⟩ := hbr0 out₀ hout₀
      refine ⟨hIw0, ?_⟩
      have h_m0_eq : (flow J r).paste U'.δ w x L = (flow J r).m w x L := by
        dsimp [Selection.paste]; split_ifs; rfl
      have hhtang := h_tang_all x hx L hL
      have h_sl_eq : derivWithin (fun u => (flow J r).paste U'.δ w u L) (collar U'.δ w ∪ bridge U'.δ w) x =
          collarGraphSlope (φ_s J) (Sf J r w) r (x, L) := by
        have hfl := ((hflow J r hJ hrect.1).1.2 w x (Or.inl hx) L hL).1
        have hne_v : (vector J (r^2) (r^2 * L) (x, φ_s J x + r^2 * Sf J r w (x, L))).1 ≠ 0 := by
          have hlo := ((hflow J r hJ hrect.1).1.2 w x (Or.inl hx) L hL).2.1
          change U'.driftLo * r^2 ≤ (vector J (r^2) (r^2 * L) (x, (flow J r).paste U'.δ w x L)).1 at hlo
          rw [h_m0_eq, hSm_eq x hx L] at hlo
          have hpos : 0 < U'.driftLo * r^2 := mul_pos valid'.2.2.2.1 (sq_pos_of_pos hrect.1.1)
          linarith
        change r^2 * (parts J (r^2) (r^2 * L) (x, (flow J r).paste U'.δ w x L)).2 =
          derivWithin (fun u => (flow J r).paste U'.δ w u L) (collar U'.δ w ∪ bridge U'.δ w) x *
            (parts J (r^2) (r^2 * L) (x, (flow J r).paste U'.δ w x L)).1 at hfl
        rw [h_m0_eq, hSm_eq x hx L] at hfl
        have h2 : (vector J (r^2) (r^2 * L) (x, φ_s J x + r^2 * Sf J r w (x, L))).2 =
            derivWithin (fun u => (flow J r).paste U'.δ w u L) (collar U'.δ w ∪ bridge U'.δ w) x *
              (vector J (r^2) (r^2 * L) (x, φ_s J x + r^2 * Sf J r w (x, L))).1 := hfl
        have hmul_eq := hhtang.symm.trans h2
        rw [mul_comm] at hmul_eq
        exact (mul_right_cancel₀ hne_v hmul_eq).symm
      have hcoeff_id := collarDefectCoeff_eq_cubic_defect (T := F.atParam θ) (w := w)
        (hcrit_all x hx) ((hφ_reg x hx).1.of_le (by decide)) ((hSf_jet.1.contDiffAt.of_le (by decide)))
        (hVamb_reg x hx L hL) (hphys_reg x hx L hL) (hVhat_reg x hx L hL) hhtang
      dsimp only at hcoeff_id
      have hterm_id : h^3 * r^4 * collarDefectCoeff J (F.atParam θ) (φ_s J) (Sf J r w) w r x L =
          (w.sign * h)^3 *
            ((Cubic.defect (Cubic.alpha T_w) (Cubic.beta T_w) (vector J (r^2) (r^2 * L))
                (x, (flow J r).paste U'.δ w x L)).2 -
              derivWithin (fun u => (flow J r).paste U'.δ w u L) (collar U'.δ w ∪ bridge U'.δ w) x *
                (Cubic.defect (Cubic.alpha T_w) (Cubic.beta T_w) (vector J (r^2) (r^2 * L))
                  (x, (flow J r).paste U'.δ w x L)).1) := by
        rw [h_m0_eq, hSm_eq x hx L, h_sl_eq, hT_alpha, hT_beta, show (w.sign * h)^3 = h^3 * (w.sign)^3 by ring,
          mul_assoc, hcoeff_id]
        ring
      rw [hterm_id] at hdef0
      exact hdef0
    · obtain ⟨hIw1, hdef1⟩ := hbr1 out₁ hout₁
      exact ⟨hIw1, hdef1⟩
  · -- Conjunct 9: R04 Part A — universal contraction & first-entry propagation for ANY mapOK m
    intro J hJ θ r h hrect m hm w L hL x hx
    have hr1 : r ≤ 1 := hrect.1.2.trans hr₀_1
    obtain ⟨_, _, hSf_all⟩ := hflow J r hJ hrect.1
    have hfl_J := (hflow J r hJ hrect.1).1
    have hSf_jet := (hSf_all w).1
    have hq0_rm := (hSf_all w).2.1
    have hSm_eq := (hSf_all w).2.2
    obtain ⟨hU_jet, _, hU_pde⟩ := hres J θ r w hJ hrect.1
    have hT₀ := htabs θ
    let T := F.atParam θ
    have hT_alpha : Cubic.alpha (oriented T w) = Cubic.alpha T := by
      cases w; rfl; exact hT₀.2.2.2.2.2.2.1
    have hT_beta : Cubic.beta (oriented T w) = Cubic.beta T := by
      cases w; rfl; exact hT₀.2.2.2.2.2.2.2.1
    obtain ⟨hφ_reg, hcrit_all, hphys_reg, hVamb_reg, hVhat_reg, hV_reg_jet,
      _, hV_fl_bd, hD_bd, hdamp_all⟩ := hpw_bundle (θ := θ) hJ hrect.1 w
    have hprop := collar_mapOK_first_entry_propagation (T₀ := T) (T := T) (U := U') (φ := φ_s J)
      (Sf := Sf J r) (flow := flow J r) (m := m) (collarJet := collarJet J θ r) (w := w)
      (d := d) (K := K_vec) (B_tab := Bt) (H := h₀) (M_v := M_v) (M_vv := M_vv)
      (P_φ := P_7) (A_cub := M_hat) (B_res := B_coeff)
      valid' hstage_eq hgraph_eq hdp hKvec1 hBt1 hh₀_pos hh₀_1 hrect.1.1 hr1 hrect.2
      hMv0 hMvv0 hP_pos.le hMhat0 hBcoeff_pos.le hT₀.1 hT₀.1 hT₀.2.1 hT₀.2.2.2.2.1 hT₀.2.2.1
      hT_alpha hT_beta hfl_J hm (fun u hu μ _ => hSm_eq u hu μ) hφ_reg
      (fun u _ μ _ => hSf_jet.1.contDiffAt.of_le (by decide))
      hcrit_all hphys_reg hVamb_reg hVhat_reg
      (fun μ hμ u hu => (hV_reg_jet μ hμ u hu).1)
      (fun μ hμ u hu => (hV_reg_jet μ hμ u hu).2)
      hq0_rm hV_fl_bd hD_bd (U_corr := collarJet_raw J θ r w) (fun _ _ _ _ => rfl) hU_jet hU_pde
      (fun u hu => hdamp_all u hu L hL)
      small_st stay small_fl hstay_ode hstay_drift hcub_stay hcorr_room hcorr_stay
      h_drift_contr (hr_h_budgets r h hrect.1 hrect.2).1 hL hx
    refine ⟨fun out_m hout_m hout_in => ?_, hprop.1, hprop.2.1, hprop.2.2⟩
    exact collar_mapOK_one_step_contraction (T₀ := T) (T := T) (U := U') (φ := φ_s J)
      (Sf := Sf J r) (flow := flow J r) (m := m) (collarJet := collarJet J θ r) (w := w)
      (d := d) (K := K_vec) (B_tab := Bt) (H := h₀) (M_v := M_v) (M_vv := M_vv)
      (P_φ := P_7) (A_cub := M_hat) (B_res := B_coeff)
      valid' hstage_eq hgraph_eq hdp hKvec1 hBt1 hh₀_pos hh₀_1 hrect.1.1 hr1 hrect.2
      hMv0 hMvv0 hP_pos.le hMhat0 hBcoeff_pos.le hT₀.1 hT₀.1 hT₀.2.1 hT₀.2.2.2.2.1 hT₀.2.2.1
      hT_alpha hT_beta hfl_J hm (fun u hu μ _ => hSm_eq u hu μ) hφ_reg
      (fun u _ μ _ => hSf_jet.1.contDiffAt.of_le (by decide))
      hcrit_all hphys_reg hVamb_reg hVhat_reg
      (fun μ hμ u hu => (hV_reg_jet μ hμ u hu).1)
      (fun μ hμ u hu => (hV_reg_jet μ hμ u hu).2)
      hq0_rm hV_fl_bd hD_bd (U_corr := collarJet_raw J θ r w) (fun _ _ _ _ => rfl) hU_jet hU_pde
      (fun u hu => hdamp_all u hu L hL)
      small_st stay small_fl hstay_ode hstay_drift hcub_stay hcorr_room hcorr_stay
      (hr_h_budgets r h hrect.1 hrect.2).1 hx hL hout_m hout_in
  · -- Conjunct 10: R04 Part B — unconditional two-wing physical RK collar graph m_collar
    intro J hJ θ r h hrect
    have hr1 : r ≤ 1 := hrect.1.2.trans hr₀_1
    have hr_hh := hr_h_budgets r h hrect.1 hrect.2
    obtain ⟨h_ctr, hr_d16, hCh_half, hCh_out, hr_ell, hh_cone, hh_inv, hh_drift,
      h_err_tube, h_opp_tube, h_dv1, h_dv2⟩ := hr_hh
    obtain ⟨_, _, hSf_all⟩ := hflow J r hJ hrect.1
    have hfl_J := (hflow J r hJ hrect.1).1
    have hT₀ := htabs θ
    let T := F.atParam θ
    have hdiv_pts : ∀ w L, L ∈ Icc U'.Llo U'.Lhi →
        let ρ_v := min (min (1 / 2) (2 * U'.graphBound)) (U'.driftLo / (4 * K_vec))
        let C_corr_l := collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff
        DividedStepData w (outerCollarEnd U'.δ w) (innerCollarEnd U'.δ w) r h ρ_v (U'.δ / 4)
          C_inc B_sf B_coeff C_corr_l U'.driftLo U'.driftHi
          (fun x => Sf J r w (x, L)) (fun x => collarJet J θ r w x L)
          (fun x v => (chartOutput (oriented T w) J (φ_s J) d_box (r^2) (w.sign * h) v (x, L)).1)
          (fun x v => dividedHeight (φ_s J) (r^2)
            (chartOutput (oriented T w) J (φ_s J) d_box (r^2) (w.sign * h) v (x, L))) := by
      intro w L hL
      have hSf_jet := (hSf_all w).1
      have hq0_rm := (hSf_all w).2.1
      have hSm_eq := (hSf_all w).2.2
      obtain ⟨hU_jet, _, hU_pde⟩ := hres J θ r w hJ hrect.1
      have hT_row_w : A06.RowBound (oriented T w).1 Bt := by
        cases w; exact hT₀.2.1; exact hT₀.2.2.2.2.1
      have hT_wt_w : ∑ i, |(oriented T w).2.1 i| ≤ Bt := by
        cases w; exact hT₀.2.2.1; exact hT₀.2.2.2.2.2.1
      have hT_alpha : Cubic.alpha (oriented T w) = Cubic.alpha T := by
        cases w; rfl; exact hT₀.2.2.2.2.2.2.1
      have hT_beta : Cubic.beta (oriented T w) = Cubic.beta T := by
        cases w; rfl; exact hT₀.2.2.2.2.2.2.2.1
      obtain ⟨_, hcrit_all, hphys_reg, hVamb_reg, hVhat_reg, hV_reg_jet,
        _, hV_fl_bd, hD_bd, hdamp_all⟩ := hpw_bundle (θ := θ) hJ hrect.1 w
      have hdiv_w := hdiv_jets_all J hJ θ w r ⟨hrect.1.1, hrect.1.2.trans hr₀_RBox⟩ (hrect.1.2.trans hr₀_half)
        h ⟨hrect.2.1.le, hrect.2.2.trans (hh₀_Hbox.trans (by linarith [hHbox_pos]))⟩
      have hbase_w : ∀ u ∈ Icc (-(5 * U'.δ / 2)) (5 * U'.δ / 2), ∀ v, |v| ≤ B_sf + 1 →
          baseCell T J (φ_s J) d_box (r^2) h v C_base w (u, L) := by
        intro u hu v hv
        exact hbase_all J hJ θ r ⟨hrect.1.1, hrect.1.2.trans hr₀_RBox⟩
          h ⟨hrect.2.1.le, hrect.2.2.trans (hh₀_Hbox.trans (half_le_self hHbox_pos.le))⟩
          w (u, L) (abs_le.mpr hu) ⟨by linarith [hL.1], by linarith [hL.2]⟩ v hv
      exact divided_step_data_of_collar valid' hstage_eq hgraph_eq hdp (by linarith [hdp])
        hKvec1 hBt1 hh₀_pos hh₀_1 hrect.1.1 hr1 hrect.2 hP1 (zero_le_one.trans hBsf1) le_rfl hMhat0 hBcoeff_pos.le
        hMv0 hMvv0 hCinc1 hCbase_pos hT₀.1 hT₀.1 hT₀.2.1 hT₀.2.2.2.2.1 hT₀.2.2.1
        hT_row_w hT_wt_w hT_alpha hT_beta ⟨rfl, rfl, rfl⟩ hfl_J hSf_jet
        (fun u hu μ _ => hSm_eq u hu μ)
        (fun t ht => hφ_jet J hJ t (by linarith [hUδ_le_δs2, hδs_pos]))
        hcrit_all hphys_reg hVamb_reg hVhat_reg
        (fun μ hμ u hu => (hV_reg_jet μ hμ u hu).1)
        (fun μ hμ u hu => (hV_reg_jet μ hμ u hu).2)
        hq0_rm hV_fl_bd hD_bd hU_jet hU_pde (fun u hu => hdamp_all u hu L hL) hL
        (fun z hz v hv => hdiv_w z hz v hv)
        hbase_w
        (by linarith) hCh_half hCh_out hUδ_le_8
        small_st stay small_fl hstay_ode hstay_drift hcub_stay hcorr_room h_tube_res hcorr_stay
        h_drift_anch h_ctr ⟨h_dv1, h_dv2⟩
    have hV_reg_all : ∀ μ ∈ Icc U'.Llo U'.Lhi, ∀ u : Plane, ‖u‖ ≤ d → ContDiffAt ℝ ω (vector J (r^2) (r^2 * μ)) u := by
      intro μ hμ u hu
      exact ((hpw_bundle (θ := θ) hJ hrect.1 .attracting).2.2.2.2.2.1 μ hμ u hu).1
    have hV_jet_all : ∀ μ ∈ Icc U'.Llo U'.Lhi, ∀ u : Plane, ‖u‖ ≤ d → JetBound (𝕜 := ℝ) 4 K_vec (vector J (r^2) (r^2 * μ)) u := by
      intro μ hμ u hu
      exact ((hpw_bundle (θ := θ) hJ hrect.1 .attracting).2.2.2.2.2.1 μ hμ u hu).2
    have hU_raw_jet : ∀ w, boundedJointJet 4 B_coeff (collarJet_raw J θ r w) :=
      fun w => (hres J θ r w hJ hrect.1).1
    have hbase_any : ∀ w' u, u ∈ Icc (-(5 * U'.δ / 2)) (5 * U'.δ / 2) → ∀ L ∈ Icc U'.Llo U'.Lhi, ∀ v, |v| ≤ B_sf + 1 →
        baseCell T J (φ_s J) d_box (r^2) h v C_base w' (u, L) := by
      intro w' u hu L hL v hv
      exact hbase_all J hJ θ r ⟨hrect.1.1, hrect.1.2.trans hr₀_RBox⟩
        h ⟨hrect.2.1.le, hrect.2.2.trans (hh₀_Hbox.trans (half_le_self hHbox_pos.le))⟩
        w' (u, L) (abs_le.mpr hu) ⟨by linarith [hL.1], by linarith [hL.2]⟩ v hv
    have h_small_h : h * Bt * K_vec ≤ min (1 / 2) (d / 16) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrect.2.2 (zero_le_one.trans hBt1))
        (zero_le_one.trans hKvec1)).trans h_small_st_r04
    obtain ⟨m_collar, hm_all⟩ := anchored_matched_collar_graph (U_box := U_box) (d_box := d_box)
      (A := B_sf) (M_vv := M_vv) (U_corr := fun w p => collarJet J θ r w p.1 p.2)
      valid' hstage_eq hgraph_eq hdp (by linarith [hdp]) hKvec1 hBt1 hh₀_pos hh₀_1
      hrect.1.1 hr1 hrect.2 hP1 (zero_le_one.trans hBsf1) le_rfl hMhat0 hBcoeff_pos.le
      hMv0 hCinc1 hCbase_pos hT₀.1 hT₀.2.1 hT₀.2.2.2.2.1 hT₀.2.2.1 hfl_J
      (fun w => (hSf_all w).1)
      (fun w u hu μ _ => (hSf_all w).2.2 u hu μ)
      (fun t ht => hφ_jet J hJ t (by linarith [hUδ_le_δs2, hδs_pos]))
      hV_reg_all hV_jet_all
      (fun w => (hSf_all w).2.1)
      (fun w u hu μ hμ => ((hpw_bundle (θ := θ) hJ hrect.1 w).2.2.2.2.2.2.2.1 u hu μ hμ).1)
      (fun w => hU_raw_jet w)
      hbase_any hMvv0 hdiv_pts ⟨rfl, rfl, rfl⟩
      h_small_h hr_d16 h_drift_anch h_tube_res hr_ell hh_cone hh_inv hh_drift h_err_tube h_opp_tube
    refine ⟨m_collar, fun w x hx L hL => ?_⟩
    obtain ⟨herr_val, hgraph_x, _, _, hxlip, hfw1, hbw1, hflw1, hblw1, hfw2, hbw2, hflw2, hblw2⟩ :=
      hm_all w x hx L hL
    have hxlip' : ∀ y ∈ collar U'.δ w, |m_collar w x L - m_collar w y L| ≤ L_lip * |x - y| := fun y hy => by
      have hℓ0 : 0 ≤ ℓ_max := hℓmax_pos.le
      have hr2_1 : r^2 ≤ 1 := pow_le_one₀ hrect.1.1.le hr1
      have hlin : P_7 + ℓ_max * r^2 ≤ L_lip := by
        dsimp [L_lip]
        linarith [mul_le_of_le_one_right hℓ0 hr2_1]
      exact (hxlip y hy).trans (mul_le_mul_of_nonneg_right hlin (abs_nonneg _))
    exact ⟨herr_val, hgraph_x, hxlip', hfw1, hbw1, hflw1, hblw1, hfw2, hbw2, hflw2, hblw2⟩

end MainSynthesis

end
end RKPilot.SmallStep.CompactFold.MatchedCollar

