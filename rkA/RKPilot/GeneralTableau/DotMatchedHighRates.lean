module
public import RKPilot.GeneralTableau.MatchedCollarDefect
import all RKPilot.GeneralTableau.MatchedCollarDefect
import all RKPilot.GeneralTableau.BaseField
import all RKPilot.GeneralTableau.StageMap
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Higher order estimates for the same Hadamard integral and physical rates
as MatchedCollarDefect. The loss from differentiation is paid before
the parameter integral and before applying the vertical derivative. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets FlowLimit CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings AdmissionJets MatchedCollar
  EnhancedFlow
open scoped ContDiff Topology BigOperators
noncomputable section

theorem dividedFastRate_uniform_jet_high {ρ : Radii} {U : Uniform} {d P B D_phys : ℝ}
    (valid : U.valid) (_δ8 : U.δ ≤ 1 / 8) (_dp : 0 < d) (room : 3 * U.δ < d / 2)
    (_P1 : 1 ≤ P) (_B1 : 1 ≤ B) (_D1 : 1 ≤ D_phys) :
    ∃ M_div ≥ (1 : ℝ), ∀ {J : Data ρ} {φ : ℝ → ℝ} {Sf : Plane → ℝ} {r : ℝ},
      0 < r → r ≤ 1 →
      r^2 * (B + 1) ≤ d / 8 →
      r^2 * (max |U.Llo - 1| |U.Lhi + 1| + 1) ≤ d / 8 →
      (∀ x, |x| < 3 * U.δ → JetBound (𝕜 := ℝ) 13 P φ x ∧ |φ x| ≤ d / 4) →
      boundedJointJet 12 B Sf →
      (∀ q : Plane × Plane, ‖q‖ ≤ d / 2 → JetBound (𝕜 := ℝ) 13 D_phys (physicalRates J) q) →
      ∀ z ∈ chartRectangle U, FiniteJetBound 12 M_div (dividedFastRate J φ Sf r) z := by
  let L_max := max |U.Llo - 1| |U.Lhi + 1| + 1
  let prj1 : (Plane × ℝ) →L[ℝ] Plane := ContinuousLinearMap.fst ℝ Plane ℝ
  let prj2 : (Plane × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ Plane ℝ
  let prjx : (Plane × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp prj1
  let prjl : (Plane × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp prj1
  have hprjx : ‖prjx‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun q => by simpa [prjx, prj1] using (norm_fst_le q.1).trans (norm_fst_le q))
  have hprjl : ‖prjl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun q => by simpa [prjl, prj1] using (norm_snd_le q.1).trans (norm_fst_le q))
  have hprj1 : ‖prj1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun q => by simpa [prj1] using norm_fst_le q)
  have hprj2 : ‖prj2‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun q => by simpa [prj2] using norm_snd_le q)
  have hfst_norm : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_fst_le q)
  let B_pt := max 1 (max (3 * U.δ) L_max)
  have hBpt1 : 1 ≤ B_pt := le_max_left ..
  let B_Sf := max 1 B
  have hBSf1 : 1 ≤ B_Sf := le_max_left ..
  let B_φ := max 1 P
  have hBφ1 : 1 ≤ B_φ := le_max_left ..
  let M_φc : ℝ := ((12 : ℕ).factorial : ℝ) * B_φ * B_pt ^ 12
  let M_Sfc : ℝ := ((12 : ℕ).factorial : ℝ) * B_Sf * B_pt ^ 12
  let M_prod : ℝ := (2 : ℝ) ^ 12 * max 0 1 * max 0 M_Sfc
  let M_y : ℝ := M_φc + M_prod
  let M_arg : ℝ := max (max B_pt M_y) (max 1 ((2 : ℝ) ^ 12 * max 0 1 * max 0 B_pt))
  have hMarg1 : 1 ≤ M_arg := (le_max_left 1 _).trans (le_max_right ..)
  let M_df : ℝ := ((12 : ℕ).factorial : ℝ) * D_phys * M_arg ^ 12
  let M_dir : ℝ := max (max 0 M_Sfc) (max 1 B_pt)
  let C_op := (compact_finite_jet_bound (isCompact_closedBall (0 : (Plane × Plane →L[ℝ] Plane) × (Plane × Plane))
    (max 1 (max M_df M_dir)))
    (f := fun q : (Plane × Plane →L[ℝ] Plane) × (Plane × Plane) => q.1 q.2)
    (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane × Plane) (F := Plane)).contDiff.contDiffAt)
    12).choose
  let C_int := 1 * (((12 : ℕ).factorial : ℝ) * C_op * (max 1 (max M_df M_dir)) ^ 12)
  have hC_int0 : 0 ≤ C_int := by
    have hc1 := (compact_finite_jet_bound (isCompact_closedBall (0 : (Plane × Plane →L[ℝ] Plane) × (Plane × Plane))
      (max 1 (max M_df M_dir)))
      (f := fun q : (Plane × Plane →L[ℝ] Plane) × (Plane × Plane) => q.1 q.2)
      (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane × Plane) (F := Plane)).contDiff.contDiffAt)
      12).choose_spec.1
    positivity
  refine ⟨max 1 C_int, le_max_left .., fun {J φ Sf r} rp r1 rbd lbd hφ hSf hphys z hz => ?_⟩
  let u_arg : Plane × ℝ → Plane × Plane := fun q =>
    ((q.1.1, φ q.1.1 + q.2 * r^2 * Sf q.1), (q.2 * r^2, q.2 * r^2 * q.1.2))
  let dir_arg : Plane × ℝ → (Plane × Plane) := fun q => ((0, Sf q.1), (1, q.1.2))
  have h_in_ball : ∀ z ∈ chartRectangle U, ∃ ε > (0 : ℝ),
      ∀ p ∈ ball z ε, ∀ t ∈ Icc (0 : ℝ) 1,
        |p.1| < 3 * U.δ ∧ |p.2| ≤ L_max ∧ ‖collarPathArg φ Sf r p t‖ ≤ d / 2 := by
    intro z hz
    have hzx : |z.1| ≤ 5 * U.δ / 2 := abs_le.mpr hz.1
    have hzl : |z.2| ≤ max |U.Llo - 1| |U.Lhi + 1| := by
      have hz2 := hz.2
      exact abs_le.mpr ⟨by linarith [hz2.1, neg_abs_le (U.Llo - 1), le_max_left |U.Llo - 1| |U.Lhi + 1|],
        by linarith [hz2.2, le_abs_self (U.Lhi + 1), le_max_right |U.Llo - 1| |U.Lhi + 1|]⟩
    let ε := min (U.δ / 4) 1
    have hε : 0 < ε := lt_min (by linarith [valid.1]) zero_lt_one
    refine ⟨ε, hε, fun p hp t ht => ?_⟩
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
      dsimp [L_max]
      linarith [tri, hdl, hzl]
    have hSf_bd : |Sf p| ≤ B := by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hSf.2 p 0 (by decide)
    have harg_bd : ‖collarPathArg φ Sf r p t‖ ≤ d / 2 := by
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have htr2_d : t * r^2 ≤ d / 8 := by
        have h1 : r^2 ≤ r^2 * (B + 1) := le_mul_of_one_le_right (sq_nonneg r) (by linarith)
        have h2 : t * r^2 ≤ 1 * r^2 := mul_le_mul_of_nonneg_right ht1 (sq_nonneg r)
        linarith
      have hprod_d : |t * r^2 * Sf p| ≤ d / 8 := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sq_nonneg r)]
        calc t * r^2 * |Sf p| ≤ (1 * r^2) * B :=
              mul_le_mul (mul_le_mul_of_nonneg_right ht1 (sq_nonneg r)) hSf_bd (abs_nonneg _) (by positivity)
          _ ≤ r^2 * (B + 1) := by nlinarith [sq_nonneg r]
          _ ≤ d / 8 := rbd
      have hlam_d : |t * r^2 * p.2| ≤ d / 8 := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sq_nonneg r)]
        calc t * r^2 * |p.2| ≤ (1 * r^2) * L_max :=
              mul_le_mul (mul_le_mul_of_nonneg_right ht1 (sq_nonneg r)) hp2 (abs_nonneg _) (by positivity)
          _ ≤ d / 8 := by simpa [one_mul] using lbd
      rw [norm_prod_le_iff, norm_prod_le_iff, norm_prod_le_iff]
      refine ⟨⟨hp1.le.trans (by linarith [room]), ?_⟩,
        ⟨by
          change |t * r^2| ≤ d / 2
          rw [abs_of_nonneg (mul_nonneg ht0 (sq_nonneg r))]
          linarith,
         hlam_d.trans (by linarith)⟩⟩
      exact (abs_add_le (φ p.1) (t * r^2 * Sf p)).trans (by linarith [(hφ p.1 hp1).2, hprod_d])
    exact ⟨hp1, hp2, harg_bd⟩
  let F_int : Plane → ℝ → ℝ := fun p t =>
    (fderiv ℝ (physicalRates J) (collarPathArg φ Sf r p t) ((0, Sf p), (1, p.2))).1
  obtain ⟨ε, hε, hin⟩ := h_in_ball z hz
  have hF_bd : ∀ p ∈ ball z ε, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ (12 : ℕ∞ω) F_int.uncurry (p, t) ∧
      ∀ k ≤ 12, ‖iteratedFDeriv ℝ k F_int.uncurry (p, t)‖ ≤ C_int := by
    intro p hp t ht
    obtain ⟨hp1, hp2, harg_bd⟩ := hin p hp t ht
    have hpt_bd : ‖((p, t) : Plane × ℝ)‖ ≤ B_pt := by
      rw [norm_prod_le_iff, norm_prod_le_iff]
      exact ⟨⟨hp1.le.trans ((le_max_left ..).trans (le_max_right 1 _)),
        hp2.trans ((le_max_right ..).trans (le_max_right 1 _))⟩,
        (Real.norm_eq_abs t ▸ abs_le.mpr ⟨by linarith [ht.1], ht.2⟩).trans hBpt1⟩
    have jx : FiniteJetBound 12 B_pt prjx (p, t) :=
      FiniteJetBound.linear prjx (hprjx.trans hBpt1)
        (by
          change |p.1| ≤ B_pt
          exact hp1.le.trans ((le_max_left ..).trans (le_max_right 1 _))) 12
    have jl : FiniteJetBound 12 B_pt prjl (p, t) :=
      FiniteJetBound.linear prjl (hprjl.trans hBpt1)
        (by
          change |p.2| ≤ B_pt
          exact hp2.trans ((le_max_right ..).trans (le_max_right 1 _))) 12
    have jp1 : FiniteJetBound 12 B_pt prj1 (p, t) :=
      FiniteJetBound.linear prj1 (hprj1.trans hBpt1)
        (by
          change ‖p‖ ≤ B_pt
          rw [norm_prod_le_iff]
          exact ⟨hp1.le.trans ((le_max_left ..).trans (le_max_right 1 _)),
            hp2.trans ((le_max_right ..).trans (le_max_right 1 _))⟩) 12
    have jt : FiniteJetBound 12 1 prj2 (p, t) :=
      FiniteJetBound.linear prj2 hprj2
        (by
          change |t| ≤ 1
          exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) 12
    have jφx : FiniteJetBound 12 M_φc (fun q : Plane × ℝ => φ (prjx q)) (p, t) :=
      FiniteJetBound.comp (f := prjx)
        ((FiniteJetBound.of_jetBound ((hφ p.1 hp1).1.mono (by decide : (12 : ℕ) ≤ 13) le_rfl)).mono le_rfl
          (le_max_right 1 P)) jx hBpt1
    have jSfp : FiniteJetBound 12 M_Sfc (fun q : Plane × ℝ => Sf (prj1 q)) (p, t) :=
      (⟨hSf.1.contDiffAt.of_le (by decide), fun k hk => (hSf.2 p k (by omega)).trans (le_max_right 1 B)⟩ :
        FiniteJetBound 12 B_Sf Sf p).comp jp1 hBpt1
    have jtr2 : FiniteJetBound 12 1 (fun q : Plane × ℝ => q.2 * r^2) (p, t) := by
      have hlin : (fun q : Plane × ℝ => q.2 * r^2) = fun q => r^2 • prj2 q :=
        funext fun q => mul_comm q.2 (r^2)
      rw [hlin]
      exact (jt.smul (r^2)).mono le_rfl
        (by rw [abs_of_nonneg (sq_nonneg r), mul_one]; exact pow_le_one₀ rp.le r1)
    have jy : FiniteJetBound 12 M_y (fun q : Plane × ℝ => φ (prjx q) + (q.2 * r^2) * Sf (prj1 q)) (p, t) :=
      jφx.add (jtr2.mul jSfp)
    have ju : FiniteJetBound 12 M_arg u_arg (p, t) := by
      have ju1 : FiniteJetBound 12 (max B_pt M_y) (fun q : Plane × ℝ => (q.1.1, φ q.1.1 + q.2 * r^2 * Sf q.1)) (p, t) := by
        have hpair := (jx.mono le_rfl (le_max_left ..)).prodMk (jy.mono le_rfl (le_max_right ..))
        simpa only [prjx, prj1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', mul_assoc] using hpair
      have ju2 : FiniteJetBound 12 (max 1 ((2 : ℝ) ^ 12 * max 0 1 * max 0 B_pt))
          (fun q : Plane × ℝ => (q.2 * r^2, q.2 * r^2 * q.1.2)) (p, t) :=
        (jtr2.mono le_rfl (le_max_left ..)).prodMk ((jtr2.mul jl).mono le_rfl (le_max_right ..))
      exact (ju1.mono le_rfl (le_max_left ..)).prodMk (ju2.mono le_rfl (le_max_right ..))
    have j_df : FiniteJetBound 12 M_df (fun q => fderiv ℝ (physicalRates J) (u_arg q)) (p, t) :=
      FiniteJetBound.comp (f := u_arg)
        (FiniteJetBound.of_jetBound (hphys (collarPathArg φ Sf r p t) harg_bd)).fderiv_jet ju hMarg1
    have j_dir : FiniteJetBound 12 M_dir dir_arg (p, t) := by
      have jd1 : FiniteJetBound 12 (max 0 M_Sfc) (fun q : Plane × ℝ => ((0 : ℝ), Sf q.1)) (p, t) :=
        ((FiniteJetBound.const (0 : ℝ) (by simp) 12 (p, t)).mono le_rfl (le_max_left ..)).prodMk
          (jSfp.mono le_rfl (le_max_right ..))
      have jd2 : FiniteJetBound 12 (max 1 B_pt) (fun q : Plane × ℝ => ((1 : ℝ), q.1.2)) (p, t) :=
        ((FiniteJetBound.const (1 : ℝ) (by simp) 12 (p, t)).mono le_rfl (le_max_left ..)).prodMk
          (jl.mono le_rfl (le_max_right ..))
      exact (jd1.mono le_rfl (le_max_left ..)).prodMk (jd2.mono le_rfl (le_max_right ..))
    have j_app := (j_df.clm_apply j_dir).clm_comp_left (ContinuousLinearMap.fst ℝ ℝ ℝ) hfst_norm zero_le_one
    have hfun : (fun q : Plane × ℝ => (ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((fderiv ℝ (physicalRates J) (u_arg q)) (dir_arg q))) = F_int.uncurry := funext fun _ => rfl
    rw [hfun] at j_app
    exact ⟨j_app.regular, fun k hk => j_app.bound k hk⟩
  have hparam := FiniteJetBound.parametric_interval_01 isOpen_ball z (mem_ball_self hε) F_int 12 C_int hC_int0 hF_bd
  have hdiv_eq : (fun p => ∫ t in (0 : ℝ)..1, F_int p t) = dividedFastRate J φ Sf r := rfl
  rw [hdiv_eq] at hparam
  exact hparam.mono le_rfl (le_max_right ..)

theorem dividedFlowRate_uniform_jet_high {ρ : Radii} {U : Uniform} {d P B D_phys : ℝ}
    (valid : U.valid) (_δ8 : U.δ ≤ 1 / 8) (dp : 0 < d) (room : 3 * U.δ < d / 2)
    (_P1 : 1 ≤ P) (_B1 : 1 ≤ B) (D1 : 1 ≤ D_phys) :
    ∃ M_flow ≥ (1 : ℝ), ∀ {J : Data ρ} {φ : ℝ → ℝ} {Sf : Plane → ℝ} {r : ℝ},
      0 < r → r ≤ 1 →
      r^2 * (B + 1) ≤ d / 8 →
      r^2 * (max |U.Llo - 1| |U.Lhi + 1| + 1) ≤ d / 8 →
      (∀ x, |x| < 3 * U.δ → JetBound (𝕜 := ℝ) 13 P φ x ∧ |φ x| ≤ d / 4) →
      boundedJointJet 12 B Sf →
      (∀ q : Plane × Plane, ‖q‖ ≤ d / 2 → JetBound (𝕜 := ℝ) 13 D_phys (physicalRates J) q) →
      ∀ z ∈ chartRectangle U, FiniteJetBound 12 M_flow (dividedFlowRate J φ Sf r) z := by
  obtain ⟨M_div, hM_div1, hdiv⟩ :=
    dividedFastRate_uniform_jet_high valid _δ8 dp room _P1 _B1 D1 (ρ := ρ)
  let L_max := max |U.Llo - 1| |U.Lhi + 1| + 1
  let B_pt := max 1 (max (3 * U.δ) L_max)
  have hBpt1 : 1 ≤ B_pt := le_max_left ..
  let B_Sf := max 1 B
  let B_φ := max 1 P
  let M_φc : ℝ := ((12 : ℕ).factorial : ℝ) * B_φ * B_pt ^ 12
  let M_Sfc : ℝ := ((12 : ℕ).factorial : ℝ) * B_Sf * B_pt ^ 12
  let M_y : ℝ := M_φc + 1 * M_Sfc
  let M_arg : ℝ := max (max B_pt M_y) (max 1 (1 * B_pt))
  have hMarg1 : 1 ≤ M_arg := by
    have : 1 ≤ B_pt := hBpt1
    exact this.trans ((le_max_left ..).trans (le_max_left ..))
  let M_part2 : ℝ := 1 * (((12 : ℕ).factorial : ℝ) * D_phys * M_arg ^ 12)
  let M_flow := max M_div M_part2
  refine ⟨M_flow, hM_div1.trans (le_max_left ..), fun {J φ Sf r} rp r1 rbd lbd hφ hSf hphys z hz => ?_⟩
  have hdiv_z := hdiv rp r1 rbd lbd hφ hSf hphys z hz
  have hr2_le1 : r^2 ≤ 1 := pow_le_one₀ rp.le r1
  have hr2_norm : ‖r^2‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]; exact hr2_le1
  have hzx : |z.1| < 3 * U.δ := by
    have : |z.1| ≤ 5 * U.δ / 2 := abs_le.mpr hz.1
    linarith [valid.1]
  have hzl : |z.2| ≤ L_max := by
    have hz2 := hz.2
    have h0 : |z.2| ≤ max |U.Llo - 1| |U.Lhi + 1| :=
      abs_le.mpr ⟨by linarith [hz2.1, neg_abs_le (U.Llo - 1), le_max_left |U.Llo - 1| |U.Lhi + 1|],
        by linarith [hz2.2, le_abs_self (U.Lhi + 1), le_max_right |U.Llo - 1| |U.Lhi + 1|]⟩
    dsimp [L_max]; linarith
  have hSf_bd : |Sf z| ≤ B := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hSf.2 z 0 (by decide)
  have harg_bd : ‖((z.1, φ z.1 + r^2 * Sf z), (r^2, r^2 * z.2))‖ ≤ d / 2 := by
    have hr2_d : r^2 ≤ d / 8 := by
      have h1 : r^2 ≤ r^2 * (B + 1) := le_mul_of_one_le_right (sq_nonneg r) (by linarith)
      linarith
    have hprod_d : |r^2 * Sf z| ≤ d / 8 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      calc r^2 * |Sf z| ≤ r^2 * B := mul_le_mul_of_nonneg_left hSf_bd (sq_nonneg r)
        _ ≤ r^2 * (B + 1) := by nlinarith [sq_nonneg r]
        _ ≤ d / 8 := rbd
    have hlam_d : |r^2 * z.2| ≤ d / 8 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_mul_of_nonneg_left hzl (sq_nonneg r)).trans lbd
    rw [norm_prod_le_iff, norm_prod_le_iff, norm_prod_le_iff]
    refine ⟨⟨hzx.le.trans (by linarith [room]), ?_⟩,
      ⟨by simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)] using hr2_d.trans (by linarith),
       hlam_d.trans (by linarith)⟩⟩
    exact (abs_add_le (φ z.1) (r^2 * Sf z)).trans (by linarith [(hφ z.1 hzx).2, hprod_d])
  have jx : FiniteJetBound 12 B_pt (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    FiniteJetBound.linear (ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_fst_le q)).trans hBpt1)
      (by
        change |z.1| ≤ B_pt
        exact hzx.le.trans ((le_max_left ..).trans (le_max_right 1 _))) 12
  have jl : FiniteJetBound 12 B_pt (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    FiniteJetBound.linear (ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_snd_le q)).trans hBpt1)
      (by
        change |z.2| ≤ B_pt
        exact hzl.trans ((le_max_right ..).trans (le_max_right 1 _))) 12
  have jid : FiniteJetBound 12 B_pt (ContinuousLinearMap.id ℝ Plane) z :=
    FiniteJetBound.linear (ContinuousLinearMap.id ℝ Plane)
      (ContinuousLinearMap.norm_id_le.trans hBpt1)
      (by
        change ‖z‖ ≤ B_pt
        rw [norm_prod_le_iff]
        exact ⟨hzx.le.trans ((le_max_left ..).trans (le_max_right 1 _)),
          hzl.trans ((le_max_right ..).trans (le_max_right 1 _))⟩) 12
  have jφx : FiniteJetBound 12 M_φc (fun q : Plane => φ q.1) z :=
    ((FiniteJetBound.of_jetBound ((hφ z.1 hzx).1.mono (by decide) le_rfl)).mono le_rfl
      (le_max_right 1 P)).comp jx hBpt1
  have jSfz : FiniteJetBound 12 M_Sfc Sf z := by
    have jid' : FiniteJetBound 12 B_Sf Sf z :=
      ⟨hSf.1.contDiffAt.of_le (by decide), fun k hk => (hSf.2 z k (by omega)).trans (le_max_right 1 B)⟩
    exact jid'.comp jid hBpt1
  have jy : FiniteJetBound 12 M_y (fun q : Plane => φ q.1 + r^2 * Sf q) z :=
    jφx.add ((jSfz.smul (r^2)).mono le_rfl (by
      rw [abs_of_nonneg (sq_nonneg r)]
      exact mul_le_mul_of_nonneg_right hr2_le1 (by positivity)))
  have jarg : FiniteJetBound 12 M_arg (fun q : Plane => ((q.1, φ q.1 + r^2 * Sf q), (r^2, r^2 * q.2))) z :=
    (((jx.mono le_rfl (le_max_left ..)).prodMk (jy.mono le_rfl (le_max_right ..))).mono le_rfl (le_max_left ..)).prodMk
      (((FiniteJetBound.const (r^2) hr2_norm 12 z).mono le_rfl (le_max_left ..)).prodMk
        (((jl.smul (r^2)).mono le_rfl (by
          rw [abs_of_nonneg (sq_nonneg r)]
          exact mul_le_mul_of_nonneg_right hr2_le1 (by positivity))).mono le_rfl (le_max_right ..))
          |>.mono le_rfl (le_max_right ..))
  have jp2 : FiniteJetBound 12 M_part2
      (fun q : Plane => (parts J (r^2) (r^2 * q.2) (q.1, φ q.1 + r^2 * Sf q)).2) z :=
    (FiniteJetBound.comp (f := fun q : Plane => ((q.1, φ q.1 + r^2 * Sf q), (r^2, r^2 * q.2)))
      (FiniteJetBound.of_jetBound ((hphys _ harg_bd).mono (by decide : (12 : ℕ) ≤ 13) le_rfl))
      jarg hMarg1).clm_comp_left
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_snd_le q))
      zero_le_one
  exact (hdiv_z.mono le_rfl (le_max_left ..)).prodMk (jp2.mono le_rfl (le_max_right ..))

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
