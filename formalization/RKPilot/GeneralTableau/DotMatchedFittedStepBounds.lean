module
public import RKPilot.GeneralTableau.DotMatchedFittedCubic
public import RKPilot.GeneralTableau.DotMatchedFittedGeometry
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


theorem PhysicalBox.closed_stage_jets {ρ Ω : Radii} {G : Set (Data ρ)} {U : Uniform}
    {φ : Data ρ → ℝ → ℝ} {b K R d : ℝ}
    (box : PhysicalBox Ω G U φ R b K)
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (hd : 0 < d) (region : U.stageRegion = ball 0 d) :
    ∃ K'≥(1:ℝ), ∀ J∈G, ∀ r ∈ Ioc 0 R, r≤1 → ∀ L∈Icc U.Llo U.Lhi,
      ∀ p : Plane, ‖p‖≤d → ContDiffAt ℝ ω (vector J (r^2) (r^2*L)) p ∧
        JetBound (𝕜 := ℝ) 4 K' (vector J (r^2) (r^2*L)) p := by
  obtain ⟨D_phys,hD1,jets⟩ := uniform_rate_jets hΩ hn box.field 7
  let K_vec : ℝ := (4 : ℕ).factorial * D_phys
  have hKvec1 : 1 ≤ K_vec := by
    dsimp [K_vec]
    have : (1 : ℝ) ≤ ((4 : ℕ).factorial : ℝ) := by norm_num
    nlinarith [hD1]
  refine ⟨K_vec,hKvec1,?_⟩
  intro J hj r hr r1 L hl p hp
  apply vector_jet_of_physicalRates hr.1.le r1
  apply jets J hj
  have room : ball (0:Plane) d ⊆ closedBall 0 (b/2) :=
    fun x hx => mem_closedBall_zero_iff.mpr (box.stage x (by rwa [region]))
  have cl := closure_minimal room isClosed_closedBall
  rw [closure_ball (0:Plane) hd.ne'] at cl
  obtain ⟨a,c⟩ := box.params r hr L hl 0 (by rw [region]; exact mem_ball_self hd)
  exact norm_prod_le_iff.mpr ⟨mem_closedBall_zero_iff.mp (cl (mem_closedBall_zero_iff.mpr hp)),
    norm_prod_le_iff.mpr ⟨by simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)] using a,c⟩⟩

set_option maxHeartbeats 1600000 in
/-- Independent step restriction for the literal corrected branch.
The constants are those of MatchedCollarStepCancellation. -/
theorem fitted_step_room {U' : Uniform} {H d K_vec Bt M_v M_vv M_hat B_coeff : ℝ}
    (valid' : U'.valid) (hdp : 0<d) (hHp : 0<H) (hKvec1 : 1≤K_vec) (hBt1 : 1≤Bt)
    (hMv0 : 0≤M_v) (hMvv0 : 0≤M_vv) (hMhat0 : 0≤M_hat) (hBcoeff_pos : 0<B_coeff) :
    ∃ h₀ ∈ Ioc 0 H, 2*h₀*Bt*K_vec≤1/2 ∧ 2*h₀*Bt*K_vec≤d/4 ∧ h₀*K_vec≤1/2 ∧
      3*h₀*K_vec≤d/4 ∧ 2*h₀*U'.driftHi≤U'.δ/4 ∧
      (M_hat + cubicDefectBound K_vec Bt h₀ M_v M_vv * h₀) * h₀^2 ≤ U'.driftLo / 2 ∧
      h₀^2*B_coeff≤d/8 ∧
      (collarStepStepLipBound K_vec h₀ M_v M_vv Bt M_hat * h₀ +
        (K_vec * B_coeff + 6 * Bt^2 * K_vec^2 * h₀ * B_coeff + 4 * Bt * K_vec * h₀^2 * B_coeff^2) * h₀^2) ≤ U'.driftLo / 2 := by
  let H_cub := cubicDefectBound K_vec Bt 1 M_v M_vv
  have hHcub0 : 0 ≤ H_cub := le_trans zero_le_one (le_max_left ..)
  let H_clip := collarStepStepLipBound K_vec 1 M_v M_vv Bt M_hat
  have hHclip0 : 0 ≤ H_clip := by dsimp [H_clip, collarStepStepLipBound]; positivity
  let H_x := K_vec * B_coeff + 6 * Bt^2 * K_vec^2 * 1 * B_coeff + 4 * Bt * K_vec * 1^2 * B_coeff^2
  have hHx0 : 0 ≤ H_x := by dsimp [H_x]; positivity
  let h₀ : ℝ := min H (min 1 (min (1 / (4 * Bt * K_vec)) (min (d / (8 * Bt * K_vec))
    (min (1 / (2 * K_vec)) (min (d / (12 * K_vec)) (min (U'.δ / (8 * U'.driftHi))
    (min (Real.sqrt ((U'.driftLo / 2) / (M_hat + H_cub * 1 + 1)))
    (min (Real.sqrt ((d / 8) / (B_coeff + 1)))
      (min ((U'.driftLo / 4) / (H_clip + 1)) (Real.sqrt ((U'.driftLo / 4) / (H_x + 1))))))))))))
  have hh₀_pos : 0 < h₀ := by
    have hKvec0 : 0 < K_vec := zero_lt_one.trans_le hKvec1
    have hBt0p : 0 < Bt := zero_lt_one.trans_le hBt1
    have hdl0 : 0 < U'.driftLo := valid'.2.2.2.1
    have hdh0 : 0 < U'.driftHi := valid'.2.2.2.2.1
    dsimp [h₀]
    refine lt_min hHp (lt_min zero_lt_one (lt_min (div_pos one_pos (by positivity))
      (lt_min (div_pos hdp (by positivity)) (lt_min (div_pos one_pos (by positivity))
      (lt_min (div_pos hdp (by positivity)) (lt_min (div_pos (by linarith [valid'.1]) (by linarith))
      (lt_min (Real.sqrt_pos.mpr (div_pos (half_pos hdl0) (by linarith)))
      (lt_min (Real.sqrt_pos.mpr (div_pos (by linarith [hdp]) (by linarith [hBcoeff_pos])))
      (lt_min (div_pos (by linarith) (by linarith))
        (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))))))))))))
  have hh₀_H : h₀ ≤ H := min_le_left ..
  have hh₀_1 : h₀ ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have small_st : 2 * h₀ * Bt * K_vec ≤ 1 / 2 := by
    have h1 : h₀ ≤ 1 / (4 * Bt * K_vec) :=
      (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
    have hBK : 0 < 4 * Bt * K_vec := by positivity
    have h2 : h₀ * (4 * Bt * K_vec) ≤ 1 := (le_div_iff₀ hBK).mp h1
    linarith
  have stay : 2 * h₀ * Bt * K_vec ≤ d / 4 := by
    have h1 : h₀ ≤ d / (8 * Bt * K_vec) :=
      (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
    have hBK : 0 < 8 * Bt * K_vec := by positivity
    have h2 : h₀ * (8 * Bt * K_vec) ≤ d := (le_div_iff₀ hBK).mp h1
    linarith
  have small_fl : h₀ * K_vec ≤ 1 / 2 := by
    have h1 : h₀ ≤ 1 / (2 * K_vec) :=
      (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
    have hK : 0 < 2 * K_vec := by positivity
    have h2 : h₀ * (2 * K_vec) ≤ 1 := (le_div_iff₀ hK).mp h1
    linarith
  have hstay_ode : 3 * h₀ * K_vec ≤ d / 4 := by
    have h1 : h₀ ≤ d / (12 * K_vec) :=
      (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans (min_le_left ..)))))
    have hK : 0 < 12 * K_vec := by positivity
    have h2 : h₀ * (12 * K_vec) ≤ d := (le_div_iff₀ hK).mp h1
    linarith
  have hstay_drift : 2 * h₀ * U'.driftHi ≤ U'.δ / 4 := by
    have h1 : h₀ ≤ U'.δ / (8 * U'.driftHi) :=
      (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))))
    have hD : 0 < 8 * U'.driftHi := by linarith [valid'.2.2.2.2.1]
    have h2 : h₀ * (8 * U'.driftHi) ≤ U'.δ := (le_div_iff₀ hD).mp h1
    linarith
  have hcub_stay : (M_hat + cubicDefectBound K_vec Bt h₀ M_v M_vv * h₀) * h₀^2 ≤ U'.driftLo / 2 := by
    have h1 : h₀ ≤ Real.sqrt ((U'.driftLo / 2) / (M_hat + H_cub * 1 + 1)) :=
      (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))))))
    have hden : 0 < M_hat + H_cub * 1 + 1 := by positivity
    have hsq : h₀^2 ≤ (U'.driftLo / 2) / (M_hat + H_cub * 1 + 1) := by
      calc h₀^2 ≤ (Real.sqrt ((U'.driftLo / 2) / (M_hat + H_cub * 1 + 1)))^2 := pow_le_pow_left₀ hh₀_pos.le h1 2
        _ = (U'.driftLo / 2) / (M_hat + H_cub * 1 + 1) := Real.sq_sqrt (div_nonneg (by linarith [valid'.2.2.2.1]) hden.le)
    have h2 : (M_hat + H_cub * 1 + 1) * h₀^2 ≤ U'.driftLo / 2 := by
      have h2' := (le_div_iff₀ hden).mp hsq
      linarith
    have hcb_le := cubicDefectBound_mono (zero_le_one.trans hKvec1) (zero_le_one.trans hBt1) hh₀_pos.le hh₀_1 hMv0 hMvv0
    have hcb0 : 0 ≤ cubicDefectBound K_vec Bt h₀ M_v M_vv := le_trans zero_le_one (le_max_left ..)
    have hcoeff_le : M_hat + cubicDefectBound K_vec Bt h₀ M_v M_vv * h₀ ≤ M_hat + H_cub * 1 + 1 := by
      have := mul_le_mul hcb_le hh₀_1 hh₀_pos.le hHcub0
      linarith
    exact (mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg h₀)).trans h2
  have hcorr_room : h₀^2 * B_coeff ≤ d / 8 := by
    have h1 : h₀ ≤ Real.sqrt ((d / 8) / (B_coeff + 1)) :=
      (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))))))
    have hden : 0 < B_coeff + 1 := by positivity
    have hsq : h₀^2 ≤ (d / 8) / (B_coeff + 1) := by
      calc h₀^2 ≤ (Real.sqrt ((d / 8) / (B_coeff + 1)))^2 := pow_le_pow_left₀ hh₀_pos.le h1 2
        _ = (d / 8) / (B_coeff + 1) := Real.sq_sqrt (div_nonneg (by linarith [hdp]) hden.le)
    have h2 := (le_div_iff₀ hden).mp hsq
    linarith [sq_nonneg h₀]
  have hcorr_stay : (collarStepStepLipBound K_vec h₀ M_v M_vv Bt M_hat * h₀ +
      (K_vec * B_coeff + 6 * Bt^2 * K_vec^2 * h₀ * B_coeff + 4 * Bt * K_vec * h₀^2 * B_coeff^2) * h₀^2) ≤ U'.driftLo / 2 := by
    have h1 : h₀ ≤ (U'.driftLo / 4) / (H_clip + 1) :=
      (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
          ((min_le_right ..).trans (min_le_left ..)))))))))
    have h2 : h₀ ≤ Real.sqrt ((U'.driftLo / 4) / (H_x + 1)) :=
      (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans
          ((min_le_right ..).trans (min_le_right ..)))))))))
    have hden1 : 0 < H_clip + 1 := by positivity
    have hden2 : 0 < H_x + 1 := by positivity
    have hm1 : (H_clip + 1) * h₀ ≤ U'.driftLo / 4 := by
      rw [mul_comm]; exact (le_div_iff₀ hden1).mp h1
    have hsq2 : h₀^2 ≤ (U'.driftLo / 4) / (H_x + 1) := by
      calc h₀^2 ≤ (Real.sqrt ((U'.driftLo / 4) / (H_x + 1)))^2 := pow_le_pow_left₀ hh₀_pos.le h2 2
        _ = (U'.driftLo / 4) / (H_x + 1) := Real.sq_sqrt (div_nonneg (by linarith [valid'.2.2.2.1]) hden2.le)
    have hm2 : (H_x + 1) * h₀^2 ≤ U'.driftLo / 4 := by
      rw [mul_comm]; exact (le_div_iff₀ hden2).mp hsq2
    have hclip_le := collarStepStepLipBound_mono (zero_le_one.trans hKvec1) (zero_le_one.trans hBt1)
      hh₀_pos.le hh₀_1 hMv0 hMvv0 hMhat0
    have hx_le : K_vec * B_coeff + 6 * Bt^2 * K_vec^2 * h₀ * B_coeff + 4 * Bt * K_vec * h₀^2 * B_coeff^2 ≤ H_x := by
      have hh2_1 : h₀^2 ≤ 1^2 := pow_le_pow_left₀ hh₀_pos.le hh₀_1 2
      dsimp [H_x]
      have t2 : 6 * Bt^2 * K_vec^2 * h₀ * B_coeff ≤ 6 * Bt^2 * K_vec^2 * 1 * B_coeff := by
        gcongr
      have t3 : 4 * Bt * K_vec * h₀^2 * B_coeff^2 ≤ 4 * Bt * K_vec * 1^2 * B_coeff^2 := by
        gcongr
      linarith
    have hterm1 : collarStepStepLipBound K_vec h₀ M_v M_vv Bt M_hat * h₀ ≤ U'.driftLo / 4 :=
      (mul_le_mul_of_nonneg_right (by linarith) hh₀_pos.le).trans hm1
    have hterm2 : (K_vec * B_coeff + 6 * Bt^2 * K_vec^2 * h₀ * B_coeff + 4 * Bt * K_vec * h₀^2 * B_coeff^2) * h₀^2 ≤ U'.driftLo / 4 :=
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h₀)).trans hm2
    linarith
  exact ⟨h₀,⟨hh₀_pos,hh₀_H⟩,small_st,stay,small_fl,hstay_ode,hstay_drift,hcub_stay,hcorr_room,hcorr_stay⟩


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
