module
public import RKPilot.GeneralTableau.DotMatchedHighRates
import all RKPilot.GeneralTableau.MatchedCollarDefect
import all RKPilot.GeneralTableau.BaseField
import all RKPilot.GeneralTableau.StageMap
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Eleventh-order bounds for the unaltered divided cubic source,
damping and their cutoff. The formulas are those of MatchedCollarDefect. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets FlowLimit CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings AdmissionJets MatchedCollar
  EnhancedFlow
open scoped ContDiff Topology BigOperators
noncomputable section

private theorem Vamb_uniform_jet_high {ρ : Radii} {J : Data ρ} {d D_phys : ℝ}
    (_dp : 0 < d) (_D1 : 1 ≤ D_phys) {r : ℝ} (rp : 0 < r) (r1 : r ≤ 1)
    (hphys : ∀ q : Plane × Plane, ‖q‖ ≤ d / 2 → JetBound (𝕜 := ℝ) 13 D_phys (physicalRates J) q)
    (y : Plane) (μ : ℝ) (hy : ‖y‖ ≤ d / 2) (hr2 : r^2 ≤ d / 8) (hμ : |μ| ≤ d / 8) :
    FiniteJetBound 13 (((13 : ℕ).factorial : ℝ) * D_phys * (max 1 (d / 2)) ^ 13) (Vamb J r) (y, μ) := by
  let scaleVec : Plane →L[ℝ] Plane :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((r^2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hscale : ‖scaleVec‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    change ‖(w.1, r^2 * w.2)‖ ≤ 1 * ‖w‖
    rw [one_mul, norm_prod_le_iff]
    refine ⟨norm_fst_le w, ?_⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul (pow_le_one₀ rp.le r1) (by simpa [Real.norm_eq_abs] using norm_snd_le w)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  let L_emb : (Plane × ℝ) →L[ℝ] (Plane × Plane) :=
    (ContinuousLinearMap.fst ℝ Plane ℝ).prod
      (((0 : (Plane × ℝ) →L[ℝ] ℝ)).prod (ContinuousLinearMap.snd ℝ Plane ℝ))
  have hL_emb : ‖L_emb‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    change ‖(q.1, ((0 : ℝ), q.2))‖ ≤ 1 * ‖q‖
    rw [one_mul, norm_prod_le_iff]
    exact ⟨norm_fst_le q, norm_prod_le_iff.mpr ⟨by simp, norm_snd_le q⟩⟩
  let M_a := max 1 (d / 2)
  have hMa1 : 1 ≤ M_a := le_max_left ..
  have harg_bd : ‖(y, (r^2, μ))‖ ≤ d / 2 := by
    rw [norm_prod_le_iff]
    refine ⟨hy, norm_prod_le_iff.mpr ⟨?_, hμ.trans (by linarith [_dp])⟩⟩
    change |r^2| ≤ d / 2
    rw [abs_of_nonneg (sq_nonneg r)]
    linarith [_dp]
  have hshift_bd : ‖((0 : Plane), ((r^2 : ℝ), (0 : ℝ)))‖ ≤ r^2 := by
    change max ‖(0 : Plane)‖ (max |r^2| |(0 : ℝ)|) ≤ r^2
    simp [abs_of_nonneg (sq_nonneg r), sq_nonneg r]
  have hL_val : ‖L_emb (y, μ)‖ ≤ d / 2 := by
    change ‖(y, ((0 : ℝ), μ))‖ ≤ d / 2
    rw [norm_prod_le_iff]
    exact ⟨hy, norm_prod_le_iff.mpr ⟨by simp; linarith [_dp], hμ.trans (by linarith)⟩⟩
  have jL : FiniteJetBound 13 M_a L_emb (y, μ) :=
    FiniteJetBound.linear L_emb (hL_emb.trans hMa1) (hL_val.trans (le_max_right 1 (d / 2))) 13
  have jc : FiniteJetBound 13 (d / 8) (fun _ : Plane × ℝ => ((0 : Plane), (r^2, (0 : ℝ)))) (y, μ) :=
    FiniteJetBound.const _ (hshift_bd.trans hr2) 13 (y, μ)
  have jarg : FiniteJetBound 13 M_a (fun q : Plane × ℝ => (q.1, (r^2, q.2))) (y, μ) := by
    have hadd := jc.add jL
    have heq : (fun q : Plane × ℝ => ((0 : Plane), (r^2, (0 : ℝ))) + L_emb q) =
        fun q : Plane × ℝ => (q.1, (r^2, q.2)) := funext fun q => by ext <;> simp [L_emb]
    rw [heq] at hadd
    refine ⟨hadd.regular, fun k hk => ?_⟩
    cases k with
    | zero => simpa only [norm_iteratedFDeriv_zero] using harg_bd.trans (le_max_right 1 (d / 2))
    | succ k =>
      have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have heq_f : (fun q : Plane × ℝ => (q.1, (r^2, q.2))) = fun q => ((0 : Plane), (r^2, (0 : ℝ))) + L_emb q :=
        funext fun q => by ext <;> simp [L_emb]
      rw [heq_f]
      have hc : ContDiffAt ℝ 13 (fun _ : Plane × ℝ => ((0 : Plane), (r^2, (0 : ℝ)))) (y, μ) := contDiffAt_const
      rw [fun_iteratedFDeriv_add_apply (hc.of_le (by exact_mod_cast hk : ((k + 1 : ℕ) : ℕ∞ω) ≤ 13))
          (L_emb.contDiff.contDiffAt.of_le (by exact_mod_cast hk : ((k + 1 : ℕ) : ℕ∞ω) ≤ 13)),
        iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, zero_add]
      exact jL.bound (k + 1) hk
  have j_phys := FiniteJetBound.comp (f := fun q : Plane × ℝ => (q.1, (r^2, q.2)))
    (FiniteJetBound.of_jetBound (hphys _ harg_bd)) jarg hMa1
  have hv_eq : (fun q : Plane × ℝ => scaleVec (physicalRates J (q.1, (r^2, q.2)))) = Vamb J r :=
    funext fun q => by
      simp only [Vamb, scaleVec, vector, parts, smul_eq_mul, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply]
      rfl
  rw [← hv_eq]
  have j_sc := j_phys.clm_comp_left scaleVec hscale zero_le_one
  refine j_sc.mono le_rfl ?_
  rw [one_mul]

theorem collarGraphSlope_uniform_jet_high {U : Uniform} {d P B : ℝ}
    (valid : U.valid) (_P1 : 1 ≤ P) (_B1 : 1 ≤ B) :
    ∃ M_slope ≥ (1 : ℝ), ∀ {φ : ℝ → ℝ} {Sf : Plane → ℝ} {r : ℝ},
      0 < r → r ≤ 1 →
      (∀ x, |x| < 3 * U.δ → JetBound (𝕜 := ℝ) 13 P φ x ∧ |φ x| ≤ d / 4) →
      boundedJointJet 12 B Sf →
      ∀ z ∈ chartRectangle U, FiniteJetBound 11 M_slope (collarGraphSlope φ Sf r) z := by
  let L_max := max |U.Llo - 1| |U.Lhi + 1| + 1
  let B_pt := max 1 (max (3 * U.δ) L_max)
  have hBpt1 : 1 ≤ B_pt := le_max_left ..
  let prjx : Plane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hprjx : ‖prjx‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa [prjx] using norm_fst_le q)
  let M_dφ : ℝ := (11 : ℕ).factorial * (compact_finite_jet_bound
    (isCompact_closedBall (0 : (ℝ →L[ℝ] ℝ) × ℝ) (max 1 (max P 1)))
    (f := fun q : (ℝ →L[ℝ] ℝ) × ℝ => q.1 q.2)
    (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contDiff.contDiffAt)
    11).choose * (max 1 (max P 1)) ^ 11
  let M_dφc : ℝ := ((11 : ℕ).factorial : ℝ) * (max 1 M_dφ) * B_pt ^ 11
  let M_dSf : ℝ := (11 : ℕ).factorial * (compact_finite_jet_bound
    (isCompact_closedBall (0 : (Plane →L[ℝ] ℝ) × Plane) (max 1 (max B 1)))
    (f := fun q : (Plane →L[ℝ] ℝ) × Plane => q.1 q.2)
    (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane) (F := ℝ)).contDiff.contDiffAt)
    11).choose * (max 1 (max B 1)) ^ 11
  let M_slope := max 1 (M_dφc + M_dSf)
  refine ⟨M_slope, le_max_left .., fun {φ Sf r} rp r1 hφ hSf z hz => ?_⟩
  have hzx : |z.1| < 3 * U.δ := by
    have : |z.1| ≤ 5 * U.δ / 2 := abs_le.mpr hz.1
    linarith [valid.1]
  have jx : FiniteJetBound 11 B_pt prjx z :=
    FiniteJetBound.linear prjx (hprjx.trans hBpt1)
      (by change |z.1| ≤ B_pt; exact hzx.le.trans ((le_max_left ..).trans (le_max_right 1 _))) 11
  have jdφ_raw : FiniteJetBound 11 M_dφ (fun x : ℝ => deriv φ x) z.1 := by
    have j1 := (FiniteJetBound.of_jetBound ((hφ z.1 hzx).1.mono (by decide : (12 : ℕ) ≤ 13) le_rfl)).fderiv_jet
    have jc := j1.clm_apply (FiniteJetBound.const (1 : ℝ) (by simp : ‖(1 : ℝ)‖ ≤ 1) 11 z.1)
    have hfun : (fun x : ℝ => fderiv ℝ φ x 1) = deriv φ := funext fun x => rfl
    rw [← hfun]
    exact jc
  have jdφ : FiniteJetBound 11 M_dφc (fun q : Plane => deriv φ (prjx q)) z :=
    FiniteJetBound.comp (f := prjx) (jdφ_raw.mono le_rfl (le_max_right 1 M_dφ)) jx hBpt1
  have jdSf : FiniteJetBound 11 M_dSf (fun q : Plane => fderiv ℝ Sf q (1, 0)) z := by
    have j1 : FiniteJetBound 12 B Sf z :=
      ⟨hSf.1.contDiffAt.of_le (by decide), fun k hk => hSf.2 z k (by omega)⟩
    have j2 := j1.fderiv_jet
    exact j2.clm_apply (FiniteJetBound.const ((1 : ℝ), (0 : ℝ))
      (by simp [Prod.norm_def] : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1) 11 z)
  have h0 : 0 ≤ M_dSf := by
    have hc := (compact_finite_jet_bound
      (isCompact_closedBall (0 : (Plane →L[ℝ] ℝ) × Plane) (max 1 (max B 1)))
      (f := fun q : (Plane →L[ℝ] ℝ) × Plane => q.1 q.2)
      (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane) (F := ℝ)).contDiff.contDiffAt)
      11).choose_spec.1
    positivity
  have jdSf_s : FiniteJetBound 11 M_dSf (fun q : Plane => r^2 • fderiv ℝ Sf q (1, 0)) z :=
    (jdSf.smul (r^2)).mono le_rfl (by
      rw [abs_of_nonneg (sq_nonneg r)]
      exact mul_le_of_le_one_left h0 (pow_le_one₀ rp.le r1))
  exact (jdφ.add jdSf_s).mono le_rfl (le_max_right ..)

theorem collarCubicHat_uniform_jet_high {ρ : Radii} {U : Uniform} {d P B D_phys A_cub : ℝ}
    (valid : U.valid) (δ8 : U.δ ≤ 1 / 8) (dp : 0 < d) (room : 3 * U.δ < d / 2)
    (P1 : 1 ≤ P) (B1 : 1 ≤ B) (D1 : 1 ≤ D_phys) (_Ac1 : 1 ≤ A_cub) :
    ∃ M_hat ≥ (1 : ℝ), ∀ {n : ℕ} {J : Data ρ} {T : Table n} {φ : ℝ → ℝ} {Sf : Plane → ℝ} {r : ℝ},
      0 < r → r ≤ 1 →
      r^2 * (B + 1) ≤ d / 8 →
      r^2 * (max |U.Llo - 1| |U.Lhi + 1| + 1) ≤ d / 8 →
      (|Cubic.alpha T| ≤ A_cub ∧ |Cubic.beta T| ≤ A_cub) →
      (∀ x, |x| < 3 * U.δ → JetBound (𝕜 := ℝ) 13 P φ x ∧ |φ x| ≤ d / 4) →
      boundedJointJet 12 B Sf →
      (∀ q : Plane × Plane, ‖q‖ ≤ d / 2 → JetBound (𝕜 := ℝ) 13 D_phys (physicalRates J) q) →
      ∀ z ∈ chartRectangle U, FiniteJetBound 11 M_hat (collarCubicHat J T φ Sf r) z := by
  obtain ⟨M_flow, hMf1, hflow⟩ :=
    dividedFlowRate_uniform_jet_high valid δ8 dp room P1 B1 D1 (ρ := ρ)
  let L_max := max |U.Llo - 1| |U.Lhi + 1| + 1
  let B_pt := max 1 (max (3 * U.δ) L_max)
  have hBpt1 : 1 ≤ B_pt := le_max_left ..
  let B_Sf := max 1 B
  let B_φ := max 1 P
  let M_φc : ℝ := ((11 : ℕ).factorial : ℝ) * B_φ * B_pt ^ 11
  let M_Sfc : ℝ := ((11 : ℕ).factorial : ℝ) * B_Sf * B_pt ^ 11
  let M_y : ℝ := M_φc + M_Sfc
  let M_z : ℝ := max (max B_pt M_y) B_pt
  have hMz1 : 1 ≤ M_z := hBpt1.trans ((le_max_left ..).trans (le_max_left ..))
  let M_amb := ((13 : ℕ).factorial : ℝ) * D_phys * (max 1 (d / 2)) ^ 13
  let M_z_amb := ((11 : ℕ).factorial : ℝ) * M_amb * M_z ^ 11
  let M_dV : ℝ := 1 * M_z_amb
  let M_d2V : ℝ := M_z_amb
  let M_Vinj : ℝ := 1 * M_flow
  let C1_d2V := (11 : ℕ).factorial * (compact_finite_jet_bound
    (isCompact_closedBall (0 : (Plane × ℝ →L[ℝ] (Plane × ℝ →L[ℝ] Plane)) × (Plane × ℝ)) (max 1 (max M_d2V M_Vinj)))
    (f := fun q : (Plane × ℝ →L[ℝ] (Plane × ℝ →L[ℝ] Plane)) × (Plane × ℝ) => q.1 q.2)
    (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane × ℝ) (F := Plane × ℝ →L[ℝ] Plane)).contDiff.contDiffAt)
    11).choose * (max 1 (max M_d2V M_Vinj)) ^ 11
  let C_br := (11 : ℕ).factorial * (compact_finite_jet_bound
    (isCompact_closedBall (0 : (Plane × ℝ →L[ℝ] Plane) × (Plane × ℝ)) (max 1 (max C1_d2V M_Vinj)))
    (f := fun q : (Plane × ℝ →L[ℝ] Plane) × (Plane × ℝ) => q.1 q.2)
    (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane × ℝ) (F := Plane)).contDiff.contDiffAt)
    11).choose * (max 1 (max C1_d2V M_Vinj)) ^ 11
  let C_dVhat := (11 : ℕ).factorial * (compact_finite_jet_bound
    (isCompact_closedBall (0 : (Plane →L[ℝ] Plane) × Plane) (max 1 (max M_flow 1)))
    (f := fun q : (Plane →L[ℝ] Plane) × Plane => q.1 q.2)
    (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane) (F := Plane)).contDiff.contDiffAt)
    11).choose * (max 1 (max M_flow 1)) ^ 11
  let C_ch0 := (11 : ℕ).factorial * (compact_finite_jet_bound
    (isCompact_closedBall (0 : (Plane →L[ℝ] Plane) × Plane) (max 1 (max M_dV C_dVhat)))
    (f := fun q : (Plane →L[ℝ] Plane) × Plane => q.1 q.2)
    (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane) (F := Plane)).contDiff.contDiffAt)
    11).choose * (max 1 (max M_dV C_dVhat)) ^ 11
  let C_ch1 := (2 : ℝ) ^ 11 * max 0 M_flow * max 0 (1 * C_ch0)
  let C_ch := C_ch1
  let M_hat := max 1 (A_cub * C_br + A_cub * C_ch)
  refine ⟨M_hat, le_max_left .., fun {n J T φ Sf r} rp r1 rbd lbd hT hφ hSf hphys z hz => ?_⟩
  have hflow_all := hflow rp r1 rbd lbd hφ hSf hphys
  have hr2_le1 : r^2 ≤ 1 := pow_le_one₀ rp.le r1
  let zmap : Plane → Plane × ℝ := fun p => ((p.1, φ p.1 + r^2 * Sf p), r^2 * p.2)
  have hzx : |z.1| ≤ 5 * U.δ / 2 := abs_le.mpr hz.1
  have hzl : |z.2| ≤ max |U.Llo - 1| |U.Lhi + 1| := by
    have hz2 := hz.2
    exact abs_le.mpr ⟨by linarith [hz2.1, neg_abs_le (U.Llo - 1), le_max_left |U.Llo - 1| |U.Lhi + 1|],
      by linarith [hz2.2, le_abs_self (U.Lhi + 1), le_max_right |U.Llo - 1| |U.Lhi + 1|]⟩
  let ε := min (U.δ / 4) 1
  have hε : 0 < ε := lt_min (by linarith [valid.1]) zero_lt_one
  have hball_amb : ∀ p ∈ ball z ε,
      |p.1| < 3 * U.δ ∧ |p.2| ≤ L_max ∧
      ‖(p.1, φ p.1 + r^2 * Sf p)‖ ≤ d / 2 ∧ r^2 ≤ d / 8 ∧ |r^2 * p.2| ≤ d / 8 := by
    intro p hp
    rw [mem_ball, dist_eq_norm] at hp
    have hp1 : |p.1| < 3 * U.δ := by
      have hdx : |p.1 - z.1| < ε := (norm_fst_le (p - z)).trans_lt hp
      have tri := abs_add_le (p.1 - z.1) z.1
      rw [sub_add_cancel] at tri
      linarith [tri, hzx, min_le_left (U.δ / 4) 1]
    have hp2 : |p.2| ≤ L_max := by
      have hdl : |p.2 - z.2| ≤ 1 := (norm_snd_le (p - z)).trans (hp.le.trans (min_le_right ..))
      have tri := abs_add_le (p.2 - z.2) z.2
      rw [sub_add_cancel] at tri
      dsimp [L_max]; linarith [tri, hdl, hzl]
    have hSf_bd : |Sf p| ≤ B := by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hSf.2 p 0 (by decide)
    have hprod_d : |r^2 * Sf p| ≤ d / 8 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      calc r^2 * |Sf p| ≤ r^2 * B := mul_le_mul_of_nonneg_left hSf_bd (sq_nonneg r)
        _ ≤ r^2 * (B + 1) := by nlinarith [sq_nonneg r]
        _ ≤ d / 8 := rbd
    have hy_bd : ‖(p.1, φ p.1 + r^2 * Sf p)‖ ≤ d / 2 := by
      rw [norm_prod_le_iff]
      exact ⟨hp1.le.trans (by linarith [room]), (abs_add_le (φ p.1) (r^2 * Sf p)).trans (by linarith [(hφ p.1 hp1).2, hprod_d])⟩
    have hr2_d : r^2 ≤ d / 8 := by
      have h1 : r^2 ≤ r^2 * (B + 1) := le_mul_of_one_le_right (sq_nonneg r) (by linarith)
      linarith
    have hμ_d : |r^2 * p.2| ≤ d / 8 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_mul_of_nonneg_left hp2 (sq_nonneg r)).trans lbd
    exact ⟨hp1, hp2, hy_bd, hr2_d, hμ_d⟩
  obtain ⟨hp1z, hp2z, hy_bdz, hr2_dz, hμ_dz⟩ := hball_amb z (mem_ball_self hε)
  have jVamb_z := Vamb_uniform_jet_high dp D1 rp r1 hphys (z.1, φ z.1 + r^2 * Sf z) (r^2 * z.2) hy_bdz hr2_dz hμ_dz
  have jx : FiniteJetBound 11 B_pt (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    FiniteJetBound.linear (ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_fst_le q)).trans hBpt1)
      (by change |z.1| ≤ B_pt; exact hp1z.le.trans ((le_max_left ..).trans (le_max_right 1 _))) 11
  have jl : FiniteJetBound 11 B_pt (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    FiniteJetBound.linear (ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_snd_le q)).trans hBpt1)
      (by change |z.2| ≤ B_pt; exact hp2z.trans ((le_max_right ..).trans (le_max_right 1 _))) 11
  have jid : FiniteJetBound 11 B_pt (ContinuousLinearMap.id ℝ Plane) z :=
    FiniteJetBound.linear (ContinuousLinearMap.id ℝ Plane)
      (ContinuousLinearMap.norm_id_le.trans hBpt1)
      (by change ‖z‖ ≤ B_pt; rw [norm_prod_le_iff]; exact ⟨hp1z.le.trans ((le_max_left ..).trans (le_max_right 1 _)),
        hp2z.trans ((le_max_right ..).trans (le_max_right 1 _))⟩) 11
  have jφx : FiniteJetBound 11 M_φc (fun q : Plane => φ q.1) z :=
    FiniteJetBound.comp (f := ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((FiniteJetBound.of_jetBound ((hφ z.1 hp1z).1.mono (by decide : (11 : ℕ) ≤ 13) le_rfl)).mono le_rfl (le_max_right 1 P))
      jx hBpt1
  have jSfz : FiniteJetBound 11 M_Sfc Sf z := by
    have jid' : FiniteJetBound 11 B_Sf Sf z :=
      ⟨hSf.1.contDiffAt.of_le (by decide), fun k hk => (hSf.2 z k (by omega)).trans (le_max_right 1 B)⟩
    exact jid'.comp jid hBpt1
  have hM_Sfc0 : 0 ≤ M_Sfc := by dsimp [M_Sfc, B_Sf]; positivity
  have hB_pt0 : 0 ≤ B_pt := by positivity
  have jzmap : FiniteJetBound 11 M_z zmap z :=
    ((jx.mono le_rfl (le_max_left ..)).prodMk
      ((jφx.add ((jSfz.smul (r^2)).mono le_rfl (by
        rw [abs_of_nonneg (sq_nonneg r)]
        exact mul_le_of_le_one_left hM_Sfc0 hr2_le1))).mono le_rfl (le_max_right ..))).mono le_rfl (le_max_left ..)
      |>.prodMk ((jl.smul (r^2)).mono le_rfl (by
        rw [abs_of_nonneg (sq_nonneg r)]
        exact (mul_le_of_le_one_left hB_pt0 hr2_le1).trans (le_max_right (max B_pt M_y) B_pt)))
  have hdV_amb : FiniteJetBound 11 M_dV (fun p => precompFirst (fderiv ℝ (Vamb J r) (zmap p))) z :=
    (FiniteJetBound.comp (f := zmap)
      (jVamb_z.mono (by omega : 12 ≤ 13) le_rfl).fderiv_jet jzmap hMz1).clm_comp_left
      precompFirst norm_precompFirst zero_le_one
  have hdV : FiniteJetBound 11 M_dV
      (fun p => fderiv ℝ (vector J (r^2) (r^2 * p.2)) (p.1, φ p.1 + r^2 * Sf p)) z := by
    refine hdV_amb.congr_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε)] with p hp
    obtain ⟨_, _, hy_bdp, hr2_dp, hμ_dp⟩ := hball_amb p hp
    exact (fderiv_vector_eq J r (r^2 * p.2) (p.1, φ p.1 + r^2 * Sf p)
      ((Vamb_uniform_jet_high dp D1 rp r1 hphys _ _ hy_bdp hr2_dp hμ_dp).regular.of_le (by decide))).symm
  have hd2V_amb : FiniteJetBound 11 M_d2V (fun p => fderiv ℝ (fderiv ℝ (Vamb J r)) (zmap p)) z :=
    FiniteJetBound.comp (f := zmap) jVamb_z.fderiv_jet.fderiv_jet jzmap hMz1
  have jVhat : FiniteJetBound 11 M_flow (dividedFlowRate J φ Sf r) z :=
    (hflow_all z hz).mono (by omega : 11 ≤ 12) le_rfl
  have jVhat_inj : FiniteJetBound 11 M_Vinj (fun p => injPlane (dividedFlowRate J φ Sf r p)) z :=
    jVhat.clm_comp_left injPlane norm_injPlane zero_le_one
  have j_br : FiniteJetBound 11 C_br
      (fun p => iteratedFDeriv ℝ 2 (vector J (r^2) (r^2 * p.2)) (p.1, φ p.1 + r^2 * Sf p)
        (fun _ => dividedFlowRate J φ Sf r p)) z := by
    have jstep := (hd2V_amb.clm_apply jVhat_inj).clm_apply jVhat_inj
    refine jstep.congr_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε)] with p hp
    obtain ⟨_, _, hy_bdp, hr2_dp, hμ_dp⟩ := hball_amb p hp
    exact (iteratedFDeriv_two_diag_vector_eq J r (r^2 * p.2) (p.1, φ p.1 + r^2 * Sf p)
      (dividedFlowRate J φ Sf r p)
      ((Vamb_uniform_jet_high dp D1 rp r1 hphys _ _ hy_bdp hr2_dp hμ_dp).regular.of_le (by decide : (2 : ℕ∞ω) ≤ 13))).symm
  have jdVhat : FiniteJetBound 11 C_dVhat (fun p => fderiv ℝ (dividedFlowRate J φ Sf r) p (1, 0)) z :=
    (hflow_all z hz).fderiv_jet.clm_apply (FiniteJetBound.const ((1 : ℝ), (0 : ℝ)) (by norm_num) 11 z)
  have j_ch0 := hdV.clm_apply jdVhat
  have j_Vhat1_raw := jVhat.clm_comp_left (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_fst_le q)) zero_le_one
  have j_Vhat1 : FiniteJetBound 11 M_flow (fun p => (dividedFlowRate J φ Sf r p).1) z := by
    rwa [one_mul] at j_Vhat1_raw
  have j_ch1 := j_Vhat1.mul (j_ch0.clm_comp_left (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_fst_le q)) zero_le_one)
  have j_ch2 := j_Vhat1.mul (j_ch0.clm_comp_left (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_snd_le q)) zero_le_one)
  have j_ch : FiniteJetBound 11 C_ch
      (fun p => (dividedFlowRate J φ Sf r p).1 •
        fderiv ℝ (vector J (r^2) (r^2 * p.2)) (p.1, φ p.1 + r^2 * Sf p)
          (fderiv ℝ (dividedFlowRate J φ Sf r) p (1, 0))) z := by
    have heq : (fun p => ((dividedFlowRate J φ Sf r p).1 * (ContinuousLinearMap.fst ℝ ℝ ℝ)
        (fderiv ℝ (vector J (r^2) (r^2 * p.2))
          (p.1, φ p.1 + r^2 * Sf p) (fderiv ℝ (dividedFlowRate J φ Sf r) p (1, 0))),
        (dividedFlowRate J φ Sf r p).1 * (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (fderiv ℝ (vector J (r^2) (r^2 * p.2))
          (p.1, φ p.1 + r^2 * Sf p) (fderiv ℝ (dividedFlowRate J φ Sf r) p (1, 0))))) =
      (fun p => (dividedFlowRate J φ Sf r p).1 •
        fderiv ℝ (vector J (r^2) (r^2 * p.2)) (p.1, φ p.1 + r^2 * Sf p)
          (fderiv ℝ (dividedFlowRate J φ Sf r) p (1, 0))) :=
      funext fun p => by ext <;> simp [smul_eq_mul]
    rw [← heq]
    exact j_ch1.prodMk j_ch2
  have hCbr0 : 0 ≤ C_br := by
    have hc := (compact_finite_jet_bound
      (isCompact_closedBall (0 : (Plane × ℝ →L[ℝ] Plane) × (Plane × ℝ)) (max 1 (max C1_d2V M_Vinj)))
      (f := fun q : (Plane × ℝ →L[ℝ] Plane) × (Plane × ℝ) => q.1 q.2)
      (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane × ℝ) (F := Plane)).contDiff.contDiffAt)
      11).choose_spec.1
    positivity
  have hCch0 : 0 ≤ C_ch := by
    have h0 : 0 ≤ M_flow := by linarith [hMf1]
    dsimp [C_ch, C_ch1]; positivity
  have ht1 := (j_br.smul (Cubic.alpha T)).mono le_rfl (mul_le_mul_of_nonneg_right hT.1 hCbr0)
  have ht2 := (j_ch.smul (Cubic.beta T)).mono le_rfl (mul_le_mul_of_nonneg_right hT.2 hCch0)
  exact (ht1.add ht2).mono le_rfl (le_max_right ..)

theorem collarDefectCoeff_uniform_jet_high {ρ : Radii} {U : Uniform} {d P B D_phys A_cub : ℝ}
    (valid : U.valid) (δ8 : U.δ ≤ 1 / 8) (dp : 0 < d) (room : 3 * U.δ < d / 2)
    (P1 : 1 ≤ P) (B1 : 1 ≤ B) (D1 : 1 ≤ D_phys) (Ac1 : 1 ≤ A_cub) :
    ∃ M_def ≥ (1 : ℝ), ∀ {n : ℕ} {J : Data ρ} {T : Table n} {φ : ℝ → ℝ} {Sf : Plane → ℝ}
      {w : Wing} {r : ℝ},
      0 < r → r ≤ 1 →
      r^2 * (B + 1) ≤ d / 8 →
      r^2 * (max |U.Llo - 1| |U.Lhi + 1| + 1) ≤ d / 8 →
      (|Cubic.alpha T| ≤ A_cub ∧ |Cubic.beta T| ≤ A_cub) →
      (∀ x, |x| < 3 * U.δ → JetBound (𝕜 := ℝ) 13 P φ x ∧ |φ x| ≤ d / 4) →
      boundedJointJet 12 B Sf →
      (∀ q : Plane × Plane, ‖q‖ ≤ d / 2 → JetBound (𝕜 := ℝ) 13 D_phys (physicalRates J) q) →
      ∀ z ∈ chartRectangle U, FiniteJetBound 11 M_def (fun p => collarDefectCoeff J T φ Sf w r p.1 p.2) z := by
  obtain ⟨M_slope, _hMs1, hslope⟩ := collarGraphSlope_uniform_jet_high (d := d) valid P1 B1
  obtain ⟨M_hat, _hMh1, hhat⟩ :=
    collarCubicHat_uniform_jet_high valid δ8 dp room P1 B1 D1 Ac1 (ρ := ρ)
  let M_def := max 1 (1 * M_hat + (2 : ℝ) ^ 11 * max 0 M_slope * max 0 (1 * M_hat))
  refine ⟨M_def, le_max_left .., fun {n J T φ Sf w r} rp r1 rbd lbd hT hφ hSf hphys z hz => ?_⟩
  have h1 := (hhat rp r1 rbd lbd hT hφ hSf hphys z hz).clm_comp_left (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_fst_le q)) zero_le_one
  have h2 := (hhat rp r1 rbd lbd hT hφ hSf hphys z hz).clm_comp_left (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_snd_le q)) zero_le_one
  have hdiff := h2.sub ((hslope rp r1 hφ hSf z hz).mul h1)
  have hsign : |(w.sign) ^ 3| = 1 := by cases w <;> simp [Wing.sign]
  have hsmul := hdiff.smul ((w.sign) ^ 3)
  rw [hsign, one_mul] at hsmul
  have heq : (fun p : Plane => (w.sign) ^ 3 • ((collarCubicHat J T φ Sf r p).2 -
      collarGraphSlope φ Sf r p * (collarCubicHat J T φ Sf r p).1)) =
      fun p => collarDefectCoeff J T φ Sf w r p.1 p.2 :=
    funext fun p => by simp [collarDefectCoeff, smul_eq_mul]
  have hsmul' : FiniteJetBound 11 (1 * M_hat + 2 ^ 11 * max 0 M_slope * max 0 (1 * M_hat))
      (fun p : Plane => (w.sign) ^ 3 • ((collarCubicHat J T φ Sf r p).2 -
        collarGraphSlope φ Sf r p * (collarCubicHat J T φ Sf r p).1)) z := by
    simpa only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] using hsmul
  rw [heq] at hsmul'
  exact hsmul'.mono le_rfl (le_max_right ..)

theorem chart_cutoff_finite_jet_high {U : Uniform} {w : Wing} {χ : Plane → ℝ} {K M : ℝ}
    (cut : ChartCutoff U w χ K) (_hM : 0 ≤ M) :
    ∃ B_cut ≥ (1 : ℝ), ∀ {f : Plane → ℝ},
      (∀ z ∈ chartRectangle U, FiniteJetBound 11 M f z) →
      boundedJointJet 11 B_cut (fun p => χ p * f p) := by
  have kc : IsCompact (chartRectangle U) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M_χ, _hMχ1, hχ⟩ := compact_finite_jet_bound kc (fun _ _ => cut.smooth.contDiffAt) 11
  let B_cut := max 1 ((2 : ℝ) ^ 11 * max 0 M_χ * max 0 M)
  have hBc1 : 1 ≤ B_cut := le_max_left ..
  refine ⟨B_cut, hBc1, fun {f} hf => ?_⟩
  have hall : ∀ z : Plane, FiniteJetBound 11 B_cut (fun p => χ p * f p) z := by
    intro z
    by_cases hz : z ∈ chartRectangle U
    · exact ((hχ z hz).mul (hf z hz)).mono le_rfl (le_max_right ..)
    · have hclosed : IsClosed (chartRectangle U) := isClosed_Icc.prod isClosed_Icc
      have hzero : (fun y => χ y * f y) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
        filter_upwards [hclosed.isOpen_compl.mem_nhds hz] with y hy
        have hχy : χ y = 0 := by
          by_contra h
          obtain ⟨hx, hl⟩ := cut.support y h
          exact hy ⟨abs_le.mp hx.1, hl⟩
        rw [hχy, zero_mul]
      exact (FiniteJetBound.const (0 : ℝ) (by simp; linarith [hBc1]) 11 z).congr_eventuallyEq hzero.symm
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => (hall z).regular, ?_⟩
  intro z k hk
  exact (hall z).bound k hk

theorem collarDampingCoeff_uniform_jet_high {ρ : Radii} {U : Uniform} {d P B D_phys : ℝ}
    (valid : U.valid) (_δ8 : U.δ ≤ 1 / 8) (dp : 0 < d) (room : 3 * U.δ < d / 2)
    (P1 : 1 ≤ P) (B1 : 1 ≤ B) (D1 : 1 ≤ D_phys) :
    ∃ M_damp ≥ (1 : ℝ), ∀ {J : Data ρ} {φ : ℝ → ℝ} {Sf : Plane → ℝ} {w : Wing} {r : ℝ},
      0 < r → r ≤ 1 →
      r^2 * (B + 1) ≤ d / 8 →
      r^2 * (max |U.Llo - 1| |U.Lhi + 1| + 1) ≤ d / 8 →
      (∀ x, |x| < 3 * U.δ → JetBound (𝕜 := ℝ) 13 P φ x ∧ |φ x| ≤ d / 4) →
      boundedJointJet 12 B Sf →
      (∀ q : Plane × Plane, ‖q‖ ≤ d / 2 → JetBound (𝕜 := ℝ) 13 D_phys (physicalRates J) q) →
      ∀ z ∈ chartRectangle U, FiniteJetBound 11 M_damp (collarDampingCoeff J φ Sf w r) z := by
  obtain ⟨M_slope, _hMs1, hslope⟩ := collarGraphSlope_uniform_jet_high (d := d) valid P1 B1
  let L_max := max |U.Llo - 1| |U.Lhi + 1| + 1
  let B_pt := max 1 (max (3 * U.δ) L_max)
  have hBpt1 : 1 ≤ B_pt := le_max_left ..
  let B_Sf := max 1 B
  let B_φ := max 1 P
  let M_φc : ℝ := ((11 : ℕ).factorial : ℝ) * B_φ * B_pt ^ 11
  let M_Sfc : ℝ := ((11 : ℕ).factorial : ℝ) * B_Sf * B_pt ^ 11
  let M_y : ℝ := M_φc + M_Sfc
  let M_z : ℝ := max (max B_pt M_y) B_pt
  have hMz1 : 1 ≤ M_z := hBpt1.trans ((le_max_left ..).trans (le_max_left ..))
  let M_amb := ((13 : ℕ).factorial : ℝ) * D_phys * (max 1 (d / 2)) ^ 13
  let M_dV : ℝ := ((11 : ℕ).factorial : ℝ) * M_amb * M_z ^ 11
  let M_vd := (11 : ℕ).factorial * (compact_finite_jet_bound
    (isCompact_closedBall (0 : (Plane × ℝ →L[ℝ] Plane) × (Plane × ℝ)) (max 1 (max M_dV 1)))
    (f := fun q : (Plane × ℝ →L[ℝ] Plane) × (Plane × ℝ) => q.1 q.2)
    (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane × ℝ) (F := Plane)).contDiff.contDiffAt)
    11).choose * (max 1 (max M_dV 1)) ^ 11
  let M_damp := max 1 ((2 : ℝ) ^ 11 * max 0 M_slope * max 0 (1 * M_vd) + 1 * M_vd)
  refine ⟨M_damp, le_max_left .., fun {J φ Sf w r} rp r1 rbd lbd hφ hSf hphys z hz => ?_⟩
  have hzx : |z.1| ≤ 5 * U.δ / 2 := abs_le.mpr hz.1
  have hzl : |z.2| ≤ max |U.Llo - 1| |U.Lhi + 1| := by
    have hz2 := hz.2
    exact abs_le.mpr ⟨by linarith [hz2.1, neg_abs_le (U.Llo - 1), le_max_left |U.Llo - 1| |U.Lhi + 1|],
      by linarith [hz2.2, le_abs_self (U.Lhi + 1), le_max_right |U.Llo - 1| |U.Lhi + 1|]⟩
  have hp1z : |z.1| < 3 * U.δ := by linarith [hzx, valid.1]
  have hp2z : |z.2| ≤ L_max := by dsimp [L_max]; linarith [hzl]
  have hSf_bd : |Sf z| ≤ B := by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hSf.2 z 0 (by decide)
  have hr2_le1 : r^2 ≤ 1 := pow_le_one₀ rp.le r1
  have hprod_d : |r^2 * Sf z| ≤ d / 8 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    calc r^2 * |Sf z| ≤ r^2 * B := mul_le_mul_of_nonneg_left hSf_bd (sq_nonneg r)
      _ ≤ r^2 * (B + 1) := by nlinarith [sq_nonneg r]
      _ ≤ d / 8 := rbd
  have hy_bdz : ‖(z.1, φ z.1 + r^2 * Sf z)‖ ≤ d / 2 := by
    rw [norm_prod_le_iff]
    exact ⟨hp1z.le.trans (by linarith [room]), (abs_add_le (φ z.1) (r^2 * Sf z)).trans (by linarith [(hφ z.1 hp1z).2, hprod_d])⟩
  have hr2_dz : r^2 ≤ d / 8 := by
    have h1 : r^2 ≤ r^2 * (B + 1) := le_mul_of_one_le_right (sq_nonneg r) (by linarith)
    linarith
  have hμ_dz : |r^2 * z.2| ≤ d / 8 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left hp2z (sq_nonneg r)).trans lbd
  have jVamb_z := Vamb_uniform_jet_high dp D1 rp r1 hphys (z.1, φ z.1 + r^2 * Sf z) (r^2 * z.2) hy_bdz hr2_dz hμ_dz
  have jx : FiniteJetBound 11 B_pt (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    FiniteJetBound.linear (ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_fst_le q)).trans hBpt1)
      (by change |z.1| ≤ B_pt; exact hp1z.le.trans ((le_max_left ..).trans (le_max_right 1 _))) 11
  have jl : FiniteJetBound 11 B_pt (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    FiniteJetBound.linear (ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_snd_le q)).trans hBpt1)
      (by change |z.2| ≤ B_pt; exact hp2z.trans ((le_max_right ..).trans (le_max_right 1 _))) 11
  have jid : FiniteJetBound 11 B_pt (ContinuousLinearMap.id ℝ Plane) z :=
    FiniteJetBound.linear (ContinuousLinearMap.id ℝ Plane)
      (ContinuousLinearMap.norm_id_le.trans hBpt1)
      (by change ‖z‖ ≤ B_pt; rw [norm_prod_le_iff]; exact ⟨hp1z.le.trans ((le_max_left ..).trans (le_max_right 1 _)),
        hp2z.trans ((le_max_right ..).trans (le_max_right 1 _))⟩) 11
  have jφx : FiniteJetBound 11 M_φc (fun q : Plane => φ q.1) z :=
    FiniteJetBound.comp (f := ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((FiniteJetBound.of_jetBound ((hφ z.1 hp1z).1.mono (by decide : (11 : ℕ) ≤ 13) le_rfl)).mono le_rfl (le_max_right 1 P))
      jx hBpt1
  have jSfz : FiniteJetBound 11 M_Sfc Sf z := by
    have jid' : FiniteJetBound 11 B_Sf Sf z :=
      ⟨hSf.1.contDiffAt.of_le (by decide), fun k hk => (hSf.2 z k (by omega)).trans (le_max_right 1 B)⟩
    exact jid'.comp jid hBpt1
  let zmap : Plane → Plane × ℝ := fun p => ((p.1, φ p.1 + r^2 * Sf p), r^2 * p.2)
  have hM_Sfc0 : 0 ≤ M_Sfc := by dsimp [M_Sfc, B_Sf]; positivity
  have hB_pt0 : 0 ≤ B_pt := by positivity
  have jzmap : FiniteJetBound 11 M_z zmap z :=
    ((jx.mono le_rfl (le_max_left ..)).prodMk
      ((jφx.add ((jSfz.smul (r^2)).mono le_rfl (by
        rw [abs_of_nonneg (sq_nonneg r)]
        exact mul_le_of_le_one_left hM_Sfc0 hr2_le1))).mono le_rfl (le_max_right ..))).mono le_rfl (le_max_left ..)
      |>.prodMk ((jl.smul (r^2)).mono le_rfl (by
        rw [abs_of_nonneg (sq_nonneg r)]
        exact (mul_le_of_le_one_left hB_pt0 hr2_le1).trans (le_max_right (max B_pt M_y) B_pt)))
  have jdf : FiniteJetBound 11 M_dV (fun p => fderiv ℝ (Vamb J r) (zmap p)) z :=
    FiniteJetBound.comp (f := zmap) (jVamb_z.mono (by omega : 12 ≤ 13) le_rfl).fderiv_jet jzmap hMz1
  have jvd : FiniteJetBound 11 M_vd (collarVerticalDeriv J φ Sf r) z :=
    jdf.clm_apply (FiniteJetBound.const (((0 : ℝ), (1 : ℝ)), (0 : ℝ))
      (by simp [Prod.norm_def]) 11 z)
  have j1 := jvd.clm_comp_left (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_fst_le q)) zero_le_one
  have j2 := jvd.clm_comp_left (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_snd_le q)) zero_le_one
  have jdiff := ((hslope rp r1 hφ hSf z hz).mul j1).sub j2
  have hsign : |w.sign| = 1 := by cases w <;> simp [Wing.sign]
  have jsm := jdiff.smul w.sign
  rw [hsign, one_mul] at jsm
  have heq : (fun p : Plane => w.sign • (collarGraphSlope φ Sf r p * (ContinuousLinearMap.fst ℝ ℝ ℝ) (collarVerticalDeriv J φ Sf r p) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (collarVerticalDeriv J φ Sf r p))) = collarDampingCoeff J φ Sf w r :=
    funext fun p => by simp [collarDampingCoeff, smul_eq_mul]
  rw [heq] at jsm
  exact jsm.mono le_rfl (le_max_right ..)

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
