module
public import RKPilot.GeneralTableau.MatchedCollarContraction
public import RKPilot.GeneralTableau.AdmissionDividedJets
public import RKPilot.GeneralTableau.BaseChart

/-! Boundary-anchored physical-collar pushforward construction and unconditional
`O(h^3 r^4)` value error on both wings for the literal common `(U', φ)` geometry.

Constructs:
1. `critical_second_deriv_at_zero`, `critical_slope_quadratic_bound`, `fieldBox_shrink`,
   and `collarChartBounds_of_critical` on `(U_box, φ_s, d_box = 2 * d)`;
2. Divided-height step bounds `(E-lip)`, `(P-x-lip)`, `(P-v-lower)`, `(P-v-contract)`, `(Drift)`
   and standalone pointwise contraction `collar_point_one_step_contraction`;
3. 1D boundary-anchored inductive `CollarPartial` pushforward engine from `outerCollarEnd U'.δ w`
   to `innerCollarEnd U'.δ w` covering `collar U'.δ w`;
4. `anchored_matched_collar_graph`: physical two-wing invariant RK collar graph `m_collar` on
   `collar U'.δ w ×ˢ Icc U'.Llo U'.Lhi` (forward/backward `branch` invariance, drift,
   `U'.graphRegion` containment, uniform `x`-Lipschitz regularity, and unconditional
   `|m_collar w x L - flow.m w x L - h^2 * r^4 * collarJet w x L| ≤ C_val * h^3 * r^4`). -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar

open Set Filter Metric Physical ReferenceJets AdmissionJets BridgeDetuning
open scoped ContDiff Topology BigOperators
noncomputable section

section CriticalSecondDeriv

private theorem abs_iteratedDeriv_le_norm_iteratedFDeriv {f : ℝ → ℝ} (k : ℕ) (x : ℝ) :
    |iteratedDeriv k f x| ≤ ‖iteratedFDeriv ℝ k f x‖ := by
  rw [← Real.norm_eq_abs, iteratedDeriv_eq_iteratedFDeriv]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans_eq (by simp)

private theorem c4_comp_ofReal_eq {ρ : Radii} (J : Data ρ) (c : ℝ) :
    (fun t : ℝ => extend J.2.1 ![(t : ℂ), ((c : ℂ) * (t : ℂ)^2), 0, 0]) =
      (fun t : ℂ => extend J.2.1 (fun i : Fin 4 =>
        t^(if i = 0 then 1 else 2 : ℕ) * ![(1 : ℂ), (c : ℂ), 0, 0] i)) ∘ Complex.ofReal := by
  funext t
  congr 1
  ext i
  fin_cases i <;> simp [mul_comm]

private theorem hasDerivAt_comp_ofReal {f : ℂ → ℂ} {t : ℝ} {L : ℂ}
    (hf : HasDerivAt f L (t : ℂ)) :
    HasDerivAt (f ∘ Complex.ofReal) L t := by
  have h1 : HasFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) L).restrictScalars ℝ) (t : ℂ) :=
    hf.hasFDerivAt.restrictScalars ℝ
  have h2 : HasDerivAt (Complex.ofReal : ℝ → ℂ) (1 : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
  simpa using h1.comp_hasDerivAt t h2

private theorem deriv_two_comp_ofReal {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    iteratedDeriv 2 (f ∘ Complex.ofReal) (0 : ℝ) = iteratedDeriv 2 f (0 : ℂ) := by
  have hnear : ∀ᶠ z : ℂ in 𝓝 0, DifferentiableAt ℂ f z :=
    ((hf.contDiffAt.of_le (by decide : (1 : ℕ∞ω) ≤ ω)).eventually (by decide : (1 : ℕ∞ω) ≠ ∞)).mono
      fun z hz => hz.differentiableAt (by decide)
  have hnearR : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), deriv (f ∘ Complex.ofReal) t = deriv f (t : ℂ) := by
    have hcont : ContinuousAt (Complex.ofReal : ℝ → ℂ) 0 := Complex.continuous_ofReal.continuousAt
    filter_upwards [hcont.preimage_mem_nhds hnear] with t ht
    exact (hasDerivAt_comp_ofReal ht.hasDerivAt).deriv
  have hderiv_at : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
    hf.deriv.differentiableAt.hasDerivAt
  have hderivR : HasDerivAt (fun t : ℝ => deriv f (t : ℂ)) (deriv (deriv f) 0) 0 :=
    hasDerivAt_comp_ofReal hderiv_at
  have hderiv_eq : HasDerivAt (deriv (f ∘ Complex.ofReal)) (deriv (deriv f) 0) 0 :=
    hderivR.congr_of_eventuallyEq hnearR
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  exact hderiv_eq.deriv

private theorem second_deriv_comp_c4 {F : C4 → ℂ} (hF : ContDiffAt ℝ 2 F 0)
    {u₁ u₂ : ℝ → C4}
    (hu₁ : ContDiffAt ℝ 2 u₁ 0) (hu₂ : ContDiffAt ℝ 2 u₂ 0)
    (h0 : u₁ 0 = 0) (h0' : u₂ 0 = 0)
    (h1 : deriv u₁ 0 = deriv u₂ 0)
    (h2 : iteratedDeriv 2 u₁ 0 = iteratedDeriv 2 u₂ 0) :
    iteratedDeriv 2 (F ∘ u₁) 0 = iteratedDeriv 2 (F ∘ u₂) 0 := by
  have h_formula (u : ℝ → C4) (hu : ContDiffAt ℝ 2 u 0) (huz : u 0 = 0) :
      iteratedDeriv 2 (F ∘ u) 0 =
        (fderiv ℝ (fderiv ℝ F) (u 0) (deriv u 0)) (deriv u 0) + fderiv ℝ F (u 0) (iteratedDeriv 2 u 0) := by
    have hF_u : ContDiffAt ℝ 2 F (u 0) := by simpa [huz] using hF
    have hnear_u : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ u t :=
      (hu.eventually (by decide : (2 : ℕ∞ω) ≠ ∞)).mono fun t ht => ht.differentiableAt (by decide)
    have hnear_F : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F (u t) :=
      hu.continuousAt.preimage_mem_nhds
        ((hF_u.eventually (by decide : (2 : ℕ∞ω) ≠ ∞)).mono fun z hz => hz.differentiableAt (by decide))
    have h_deriv_near : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (F ∘ u) t = fderiv ℝ F (u t) (deriv u t) := by
      filter_upwards [hnear_u, hnear_F] with t htu htF
      exact (htF.hasFDerivAt.comp_hasDerivAt t htu.hasDerivAt).deriv
    have hF1 : DifferentiableAt ℝ (fderiv ℝ F) (u 0) :=
      (hF_u.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have hg : HasDerivAt (fun t => fderiv ℝ F (u t)) (fderiv ℝ (fderiv ℝ F) (u 0) (deriv u 0)) 0 :=
      hF1.hasFDerivAt.comp_hasDerivAt 0 (hu.differentiableAt (by decide)).hasDerivAt
    have hu1_diff : DifferentiableAt ℝ (deriv u) 0 := by
      have h : ContDiffAt ℝ 1 (deriv u) 0 := by
        rw [show deriv u = fun t => fderiv ℝ u t 1 from funext fun t => by
          rw [fderiv_eq_smul_deriv, one_smul]]
        exact (ContinuousLinearMap.apply ℝ C4 (1 : ℝ)).contDiff.contDiffAt.comp 0
          (hu.fderiv_right (m := 1) (by decide))
      exact h.differentiableAt (by decide)
    have hv : HasDerivAt (deriv u) (iteratedDeriv 2 u 0) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hu1_diff.hasDerivAt
    have hprod : HasDerivAt (fun t => fderiv ℝ F (u t) (deriv u t))
        (fderiv ℝ (fderiv ℝ F) (u 0) (deriv u 0) (deriv u 0) + fderiv ℝ F (u 0) (iteratedDeriv 2 u 0)) 0 :=
      hg.clm_apply hv
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hprod.congr_of_eventuallyEq h_deriv_near).deriv
  rw [h_formula u₁ hu₁ h0, h_formula u₂ hu₂ h0', h0, h0', h1, h2]

/-- Exact critical curvature at the origin: `φ''(0) = 2` for every normalized fold datum `J ∈ G`. -/
theorem critical_second_deriv_at_zero {ρ : Radii} {G : Set (Data ρ)} (hn : normalized G)
    {J : Data ρ} (hJ : J ∈ G) {φ : ℝ → ℝ} (h0 : φ 0 = 0) (hd0 : deriv φ 0 = 0)
    (hreg : ContDiffAt ℝ ω φ 0) (hzero : ∀ᶠ t in 𝓝 (0 : ℝ), (parts J 0 0 (t, φ t)).1 = 0)
    (h0_disc : (0 : C4) ∈ disc ρ) :
    iteratedDeriv 2 φ 0 = 2 := by
  let c : ℝ := iteratedDeriv 2 φ 0 / 2
  let u₁ : ℝ → C4 := fun t => ![(t : ℂ), (φ t : ℂ), 0, 0]
  let u₂ : ℝ → C4 := fun t => ![(t : ℂ), ((c : ℂ) * (t : ℂ)^2), 0, 0]
  have hu_reg {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) : ContDiffAt ℝ 2 (fun t : ℝ => (![(t : ℂ), (f t : ℂ), 0, 0] : C4)) 0 := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp 0 contDiffAt_id
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hf
    · exact contDiffAt_const
    · exact contDiffAt_const
  have hu₁_reg : ContDiffAt ℝ 2 u₁ 0 := hu_reg (hreg.of_le (by decide))
  have hu₂_eq : u₂ = fun t : ℝ => (![(t : ℂ), ((c * t^2 : ℝ) : ℂ), 0, 0] : C4) := by
    funext t; ext i; fin_cases i <;> simp [u₂]
  have hu₂_reg : ContDiffAt ℝ 2 u₂ 0 := by
    rw [hu₂_eq]
    exact hu_reg (by fun_prop : ContDiffAt ℝ 2 (fun t : ℝ => c * t^2) 0)
  have hu₁_0 : u₁ 0 = 0 := by ext i; fin_cases i <;> simp [u₁, h0]
  have hu₂_0 : u₂ 0 = 0 := by ext i; fin_cases i <;> simp [u₂]
  have h_drv (f : ℝ → ℝ) (hf : ContDiffAt ℝ 2 f (0 : ℝ)) :
      HasDerivAt (fun t : ℝ => (![(t : ℂ), (f t : ℂ), 0, 0] : C4))
        ![(1 : ℂ), Complex.ofReal (deriv f (0 : ℝ)), 0, 0] (0 : ℝ) ∧
      iteratedDeriv 2 (fun t : ℝ => (![(t : ℂ), (f t : ℂ), 0, 0] : C4)) (0 : ℝ) =
        ![(0 : ℂ), Complex.ofReal (iteratedDeriv 2 f (0 : ℝ)), 0, 0] := by
    let g : ℝ → C4 := fun t => ![(t : ℂ), (f t : ℂ), 0, 0]
    let e₁ : C4 := ![(1 : ℂ), 0, 0, 0]
    let e₂ : C4 := ![0, (1 : ℂ), 0, 0]
    have hg_re : g = fun t => t • e₁ + f t • e₂ := by
      funext t; ext i; fin_cases i <;> simp [g, e₁, e₂]
    have hd1 : HasDerivAt g ((1 : ℝ) • e₁ + deriv f (0 : ℝ) • e₂) (0 : ℝ) := by
      rw [hg_re]
      exact ((hasDerivAt_id (0 : ℝ)).smul_const e₁).add
        ((hf.differentiableAt (by decide)).hasDerivAt.smul_const e₂)
    have hd1_eq : (1 : ℝ) • e₁ + deriv f (0 : ℝ) • e₂ = ![(1 : ℂ), Complex.ofReal (deriv f (0 : ℝ)), 0, 0] := by
      ext i; fin_cases i <;> simp [e₁, e₂]
    have h_near : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t :=
      (hf.eventually (by decide : (2 : ℕ∞ω) ≠ ∞)).mono fun t ht => ht.differentiableAt (by decide)
    have h_deriv_near : ∀ᶠ t in 𝓝 (0 : ℝ), deriv g t = e₁ + deriv f t • e₂ := by
      filter_upwards [h_near] with t ht
      have h1 : HasDerivAt g ((1 : ℝ) • e₁ + deriv f t • e₂) t := by
        rw [hg_re]
        exact ((hasDerivAt_id t).smul_const e₁).add (ht.hasDerivAt.smul_const e₂)
      simpa using h1.deriv
    have hf1_diff : DifferentiableAt ℝ (deriv f) (0 : ℝ) := by
      have h : ContDiffAt ℝ 1 (deriv f) (0 : ℝ) := by
        rw [show deriv f = fun t => fderiv ℝ f t 1 from funext fun t => by
          rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]]
        exact (ContinuousLinearMap.apply ℝ ℝ 1).contDiff.contDiffAt.comp (0 : ℝ)
          (hf.fderiv_right (m := 1) (by decide))
      exact h.differentiableAt (by decide)
    have hd2 : HasDerivAt (fun t => e₁ + deriv f t • e₂) (iteratedDeriv 2 f (0 : ℝ) • e₂) (0 : ℝ) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have h := (hasDerivAt_const (0 : ℝ) e₁).add (hf1_diff.hasDerivAt.smul_const e₂)
      rw [zero_add] at h
      exact h
    have hd2_eq : iteratedDeriv 2 f (0 : ℝ) • e₂ = ![(0 : ℂ), Complex.ofReal (iteratedDeriv 2 f (0 : ℝ)), 0, 0] := by
      ext i; fin_cases i <;> simp [e₂]
    refine ⟨hd1_eq ▸ hd1, ?_⟩
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hd2.congr_of_eventuallyEq h_deriv_near).deriv).trans hd2_eq
  have hu1_drvs := h_drv φ (hreg.of_le (by decide))
  have hu2_drvs := h_drv (fun t : ℝ => c * t^2) (by fun_prop)
  have hu2_d0 : deriv (fun t : ℝ => c * t^2) 0 = 0 := by
    have h : HasDerivAt (fun t : ℝ => c * t^2) (2 * c * 0) 0 := by
      simpa [mul_assoc] using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c)
    exact h.deriv.trans (by ring)
  have hu2_d2 : iteratedDeriv 2 (fun t : ℝ => c * t^2) 0 = 2 * c := by
    have hd_all : deriv (fun t : ℝ => c * t^2) = fun t => 2 * c * t := by
      funext t
      have h : HasDerivAt (fun s : ℝ => c * s^2) (2 * c * t) t := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using ((hasDerivAt_pow 2 t).const_mul c)
      exact h.deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_all]
    have h2 : HasDerivAt (fun t : ℝ => (2 * c) * t) (2 * c) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * c)
    exact h2.deriv
  have h1_eq : deriv u₁ 0 = deriv u₂ 0 := by
    rw [hu₂_eq, hu1_drvs.1.deriv, hu2_drvs.1.deriv, hd0, hu2_d0]
  have h2_eq : iteratedDeriv 2 u₁ 0 = iteratedDeriv 2 u₂ 0 := by
    rw [hu₂_eq, hu1_drvs.2, hu2_drvs.2, hu2_d2]
    dsimp [c]
    ring_nf
  have hF_an : AnalyticAt ℝ (extend J.2.1) 0 :=
    ((hn.2.2.2 J hJ).1.1 0 h0_disc).restrictScalars
  have h_comp_eq := second_deriv_comp_c4 (hF_an.contDiffAt (n := 2))
    hu₁_reg hu₂_reg hu₁_0 hu₂_0 h1_eq h2_eq
  have hR_zero : iteratedDeriv 2 (extend J.2.1 ∘ u₂) 0 = 0 := by
    have h_eq : (extend J.2.1 ∘ u₂) =
        (fun t : ℂ => extend J.2.1 (fun i : Fin 4 =>
          t^(if i = 0 then 1 else 2 : ℕ) * ![(1 : ℂ), (c : ℂ), 0, 0] i)) ∘ Complex.ofReal := by
      simpa [Function.comp_def, u₂] using c4_comp_ofReal_eq J c
    have ha_c : AnalyticAt ℂ
        (fun t : ℂ => extend J.2.1 (fun i : Fin 4 =>
          t^(if i = 0 then 1 else 2 : ℕ) * ![(1 : ℂ), (c : ℂ), 0, 0] i)) 0 := by
      have hz0 : (fun i : Fin 4 => (0 : ℂ)^(if i = 0 then 1 else 2 : ℕ) * ![(1 : ℂ), (c : ℂ), 0, 0] i) = 0 := by
        ext i; fin_cases i <;> simp
      have harg : ContDiffAt ℂ ω (fun t : ℂ => fun i : Fin 4 =>
          t^(if i = 0 then 1 else 2 : ℕ) * ![(1 : ℂ), (c : ℂ), 0, 0] i) 0 := by
        apply contDiffAt_pi.mpr
        intro i; fin_cases i <;> fun_prop
      exact ((hn.2.2.2 J hJ).1.1 0 h0_disc).comp_of_eq harg.analyticAt hz0
    rw [h_eq, deriv_two_comp_ofReal ha_c]
    exact (hn.2.2.2 J hJ).1.2.2 ![(1 : ℂ), (c : ℂ), 0, 0] 2 (by decide)
  have hRu1_zero : iteratedDeriv 2 (extend J.2.1 ∘ u₁) 0 = 0 := h_comp_eq.trans hR_zero
  have hre_zero : iteratedDeriv 2 (fun t : ℝ => (extend J.2.1 (u₁ t)).re) 0 = 0 := by
    have hC2 : ContDiffAt ℝ 2 (extend J.2.1 ∘ u₁) 0 :=
      (hu₁_0 ▸ (hF_an.contDiffAt (n := 2))).comp 0 hu₁_reg
    have hre_deriv : ∀ᶠ t in 𝓝 (0 : ℝ),
        deriv (fun s => (extend J.2.1 (u₁ s)).re) t = (deriv (extend J.2.1 ∘ u₁) t).re := by
      filter_upwards [hC2.eventually (by decide : (2 : ℕ∞ω) ≠ ∞)] with t ht
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (ht.differentiableAt (by decide)).hasDerivAt).deriv
    have hre1 : ContDiffAt ℝ 1 (deriv (extend J.2.1 ∘ u₁)) 0 := by
      rw [show deriv (extend J.2.1 ∘ u₁) = fun t => fderiv ℝ (extend J.2.1 ∘ u₁) t 1 from funext fun t => by
        rw [fderiv_eq_smul_deriv, one_smul]]
      exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.contDiffAt.comp 0 (hC2.fderiv_right (m := 1) (by decide))
    have h2 : HasDerivAt (fun t => (deriv (extend J.2.1 ∘ u₁) t).re)
        ((iteratedDeriv 2 (extend J.2.1 ∘ u₁) 0).re) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hre1.differentiableAt (by decide)).hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [(h2.congr_of_eventuallyEq hre_deriv).deriv, hRu1_zero]
    simp
  have h_id_parts : ∀ᶠ t in 𝓝 (0 : ℝ),
      (t^2 - φ t + J.1 0 * t^3 + J.1 1 * t * φ t) + (extend J.2.1 (u₁ t)).re = 0 := by
    filter_upwards [hzero] with t ht
    simpa [parts, u₁, add_assoc] using ht
  have hpoly_reg : ContDiffAt ℝ 2 (fun t : ℝ => t^2 - φ t + J.1 0 * t^3 + J.1 1 * t * φ t) 0 := by
    have hf2 := hreg.of_le (by decide : (2 : ℕ∞ω) ≤ ω)
    fun_prop
  have hre_reg : ContDiffAt ℝ 2 (fun t : ℝ => (extend J.2.1 (u₁ t)).re) 0 := by
    have hC2 : ContDiffAt ℝ 2 (extend J.2.1 ∘ u₁) 0 :=
      (hu₁_0 ▸ (hF_an.contDiffAt (n := 2))).comp 0 hu₁_reg
    exact Complex.reCLM.contDiff.contDiffAt.comp 0 hC2
  have h_sum_zero : iteratedDeriv 2 (fun t : ℝ =>
      (t^2 - φ t + J.1 0 * t^3 + J.1 1 * t * φ t) + (extend J.2.1 (u₁ t)).re) 0 = 0 := by
    have h_eq : (fun t => (t^2 - φ t + J.1 0 * t^3 + J.1 1 * t * φ t) + (extend J.2.1 (u₁ t)).re) =ᶠ[𝓝 0] 0 :=
      h_id_parts
    exact (h_eq.iteratedDeriv_eq 2).trans (by simp)
  rw [show (fun t : ℝ => (t^2 - φ t + J.1 0 * t^3 + J.1 1 * t * φ t) + (extend J.2.1 (u₁ t)).re) =
        (fun t : ℝ => t^2 - φ t + J.1 0 * t^3 + J.1 1 * t * φ t) + (fun t : ℝ => (extend J.2.1 (u₁ t)).re) from rfl,
    iteratedDeriv_add hpoly_reg hre_reg, hre_zero, add_zero] at h_sum_zero
  -- Compute iteratedDeriv 2 of the polynomial-plus-`φ` combination at `0`
  have ht2 : iteratedDeriv 2 (fun t : ℝ => t^2) 0 = 2 := by
    have hd : deriv (fun t : ℝ => t^2) = fun t => 2 * t := funext fun t => by
      simp
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
    simp
  have ht3 : iteratedDeriv 2 (fun t : ℝ => J.1 0 * t^3) 0 = 0 := by
    have hd : deriv (fun t : ℝ => J.1 0 * t^3) = fun t => 3 * J.1 0 * t^2 := funext fun t => by
      simp [mul_assoc, mul_comm, mul_left_comm]
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
    have h0' : HasDerivAt (fun t : ℝ => 3 * J.1 0 * t^2) (2 * (3 * J.1 0) * 0) 0 := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * J.1 0))
    simp [h0'.deriv]
  have hprod_tφ : iteratedDeriv 2 (fun t : ℝ => J.1 1 * t * φ t) 0 = 0 := by
    have hf2 := hreg.of_le (by decide : (2 : ℕ∞ω) ≤ ω)
    have h_near : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ t :=
      (hf2.eventually (by decide : (2 : ℕ∞ω) ≠ ∞)).mono fun t ht => ht.differentiableAt (by decide)
    have h_deriv_near : ∀ᶠ t in 𝓝 (0 : ℝ),
        deriv (fun s : ℝ => J.1 1 * s * φ s) t = J.1 1 * φ t + J.1 1 * t * deriv φ t := by
      filter_upwards [h_near] with t ht
      have hp1 : HasDerivAt (fun s => J.1 1 * s) (J.1 1) t := by
        simpa using (hasDerivAt_id t).const_mul (J.1 1)
      have hpr := hp1.mul ht.hasDerivAt
      have heq : (fun s => J.1 1 * s * φ s) = (fun s => J.1 1 * s) * φ := rfl
      rw [heq, hpr.deriv]
    have h_rhs1 : HasDerivAt (fun t : ℝ => J.1 1 * φ t + J.1 1 * t * deriv φ t)
        (J.1 1 * deriv φ 0 + (J.1 1 * deriv φ 0 + J.1 1 * 0 * iteratedDeriv 2 φ 0)) 0 := by
      have ha : HasDerivAt (fun t => J.1 1 * φ t) (J.1 1 * deriv φ 0) 0 :=
        (hf2.differentiableAt (by decide)).hasDerivAt.const_mul (J.1 1)
      have hb1 : HasDerivAt (fun t => J.1 1 * t) (J.1 1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (J.1 1)
      have hφ1_diff : DifferentiableAt ℝ (deriv φ) 0 := by
        have h : ContDiffAt ℝ 1 (deriv φ) 0 := by
          rw [show deriv φ = fun t => fderiv ℝ φ t 1 from funext fun t => by
            rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]]
          exact (ContinuousLinearMap.apply ℝ ℝ 1).contDiff.contDiffAt.comp 0
            (hf2.fderiv_right (m := 1) (by decide))
        exact h.differentiableAt (by decide)
      have hb2 : HasDerivAt (deriv φ) (iteratedDeriv 2 φ 0) 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hφ1_diff.hasDerivAt
      exact ha.add (hb1.mul hb2)
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [(h_rhs1.congr_of_eventuallyEq h_deriv_near).deriv, hd0]
    ring
  have hf2 := hreg.of_le (by decide : (2 : ℕ∞ω) ≤ ω)
  have hp1 : ContDiffAt ℝ 2 (fun t : ℝ => t^2) 0 := by fun_prop
  have hp2 : ContDiffAt ℝ 2 (fun t : ℝ => J.1 0 * t^3) 0 := by fun_prop
  have hp3 : ContDiffAt ℝ 2 (fun t : ℝ => J.1 1 * t * φ t) 0 := by fun_prop
  have hp12 : ContDiffAt ℝ 2 (fun t : ℝ => t^2 - φ t) 0 := hp1.sub hf2
  have hp123 : ContDiffAt ℝ 2 (fun t : ℝ => t^2 - φ t + J.1 0 * t^3) 0 := hp12.add hp2
  rw [show (fun t : ℝ => t^2 - φ t + J.1 0 * t^3 + J.1 1 * t * φ t) =
        (fun t : ℝ => t^2 - φ t + J.1 0 * t^3) + (fun t : ℝ => J.1 1 * t * φ t) from rfl,
    iteratedDeriv_add hp123 hp3,
    show (fun t : ℝ => t^2 - φ t + J.1 0 * t^3) =
        (fun t : ℝ => t^2 - φ t) + (fun t : ℝ => J.1 0 * t^3) from rfl,
    iteratedDeriv_add hp12 hp2,
    show (fun t : ℝ => t^2 - φ t) = (fun t : ℝ => t^2) - φ from rfl,
    iteratedDeriv_sub hp1 hf2,
    ht2, ht3, hprod_tφ] at h_sum_zero
  linarith

/-- Quadratic Taylor estimate around `x = 0` for `φ'`: `|deriv φ x - 2 * x| ≤ P_7 * |x|^2`. -/
theorem critical_slope_quadratic_bound {P_7 δ_s : ℝ} (hP1 : 1 ≤ P_7) (_hδs : 0 < δ_s)
    {φ : ℝ → ℝ}
    (h0 : deriv φ 0 = 0) (h2 : iteratedDeriv 2 φ 0 = 2)
    (hφ_jet : ∀ x, |x| < 3 * δ_s → JetBound (𝕜 := ℝ) 7 P_7 φ x)
    {x : ℝ} (hx : |x| < 3 * δ_s) :
    |deriv φ x - 2 * x| ≤ P_7 * |x|^2 := by
  rcases eq_or_ne x 0 with rfl | hne
  · simp [h0]
  have hx_pos : 0 < |x| := abs_pos.mpr hne
  have hconv : Convex ℝ (Icc (-|x|) |x|) := convex_Icc (-|x|) |x|
  have hderiv_at : ∀ t ∈ Icc (-|x|) |x|,
      HasFDerivWithinAt (deriv φ) (ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv 2 φ t))
        (Icc (-|x|) |x|) t := by
    intro t ht
    have hts : |t| < 3 * δ_s := (abs_le.mpr ht).trans_lt hx
    have hreg := (hφ_jet t hts).regular.of_le (by decide : (3 : ℕ∞ω) ≤ ω)
    have hd1_da : DifferentiableAt ℝ (deriv φ) t := by
      have h1 : ContDiffAt ℝ 2 (deriv φ) t := by
        rw [show deriv φ = fun u => fderiv ℝ φ u 1 from funext fun u => by
          rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]]
        exact (ContinuousLinearMap.apply ℝ ℝ 1).contDiff.contDiffAt.comp t
          (hreg.fderiv_right (m := 2) (by decide))
      exact h1.differentiableAt (by decide)
    have hdrv_eq : deriv (deriv φ) t = iteratedDeriv 2 φ t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [← hdrv_eq]
    exact hd1_da.hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt
  have hderiv2_lip : ∀ a ∈ Icc (-|x|) |x|, ∀ c ∈ Icc (-|x|) |x|,
      ‖ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv 2 φ c) -
        ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv 2 φ a)‖ ≤ P_7 * ‖c - a‖ := by
    intro a ha c hc
    have eq_clm : ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv 2 φ c) -
        ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv 2 φ a) =
        ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv 2 φ c - iteratedDeriv 2 φ a) := by
      ext; simp [ContinuousLinearMap.toSpanSingleton_apply]
    rw [eq_clm, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, Real.norm_eq_abs]
    have hd2_diff : ∀ t ∈ Icc (-|x|) |x|,
        DifferentiableWithinAt ℝ (iteratedDeriv 2 φ) (Icc (-|x|) |x|) t ∧
        |derivWithin (iteratedDeriv 2 φ) (Icc (-|x|) |x|) t| ≤ P_7 := by
      intro t ht
      have hts : |t| < 3 * δ_s := (abs_le.mpr ht).trans_lt hx
      have hjet := hφ_jet t hts
      have hc3 : ContDiffAt ℝ 3 φ t := hjet.regular.of_le (by decide)
      have hda : DifferentiableAt ℝ (iteratedDeriv 2 φ) t := by
        rw [show iteratedDeriv 2 φ = fun u => iteratedFDeriv ℝ 2 φ u (fun _ => 1) from
          funext fun u => iteratedDeriv_eq_iteratedFDeriv]
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ) ℝ (fun _ => 1)).differentiableAt.comp t
          ((hc3.iteratedFDeriv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
      refine ⟨hda.differentiableWithinAt, ?_⟩
      rw [hda.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (by linarith [hx_pos] : -|x| < |x|) t ht)]
      have h3 : deriv (iteratedDeriv 2 φ) t = iteratedDeriv 3 φ t := by
        conv_rhs => rw [iteratedDeriv_succ]
      rw [h3]
      exact (abs_iteratedDeriv_le_norm_iteratedFDeriv 3 t).trans (hjet.bound 3 (by decide))
    exact hconv.norm_image_sub_le_of_norm_derivWithin_le
      (fun t ht => (hd2_diff t ht).1) (fun t ht => (hd2_diff t ht).2) ha hc
  have hrem := NumericRoot.vector_quadratic_remainder hconv (zero_le_one.trans hP1)
    hderiv_at hderiv2_lip ⟨by linarith, hx_pos.le⟩ (abs_le.mp le_rfl)
  rw [h0, sub_zero, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, h2, mul_comm x] at hrem
  exact hrem

/-- Shrink a `FieldBox` from radius `b` to any positive subradius `d_box ≤ b`. -/
theorem fieldBox_shrink {Ω ρ : Radii} {G : Set (Data ρ)} {b d_box Kb η : ℝ}
    (box : FieldBox Ω ρ G b Kb η) (hd_pos : 0 < d_box) (hd_le : d_box ≤ b) :
    FieldBox Ω ρ G d_box Kb η where
  radius_pos := hd_pos
  radius_le_one := hd_le.trans box.radius_le_one
  bound_one := box.bound_one
  contained z hz := box.contained z (hz.trans hd_le)
  bounded J hJ p ε lam hz := box.bounded J hJ p ε lam (hz.trans hd_le)
  lipschitz J hJ p q ε η' lam μ hp hq := box.lipschitz J hJ p q ε η' lam μ (hp.trans hd_le) (hq.trans hd_le)
  origin := box.origin
  transverse J hJ p q ε e lam l hp hq1 hq2 :=
    box.transverse J hJ p q ε e lam l hp (hq1.trans hd_le) (hq2.trans hd_le)

end CriticalSecondDeriv

section DividedStepBounds

private theorem branch_mono_domain {n : ℕ} {T : Table n} {F : Plane → Plane} {D₁ D₂ : Set Plane}
    {dir h : ℝ} {q out : Plane} (hsub : D₁ ⊆ D₂) (hbr : branch T F D₁ dir h q out) :
    branch T F D₂ dir h q out := by
  rcases hbr with ⟨s, hs0, hs_init, hs_st, hs_out⟩
  exact ⟨s, hs0, hs_init, fun τ hτ => ⟨(hs_st τ hτ).1, fun i => hsub ((hs_st τ hτ).2.1 i), (hs_st τ hτ).2.2⟩, hs_out⟩

set_option maxHeartbeats 800000 in
/-- Standalone pointwise one-step contraction along the physical RK collar branch,
requiring only a single point `(x, y_in)` rather than a global `mapOK` selection. -/
theorem collar_point_one_step_contraction {ρ : Radii} {n₀ n : ℕ} {J : Data ρ}
    {T₀ : Table n₀} {T : Table n} {U : Uniform} {φ : ℝ → ℝ}
    {Sf : Wing → Plane → ℝ} {flow : Selection}
    {w : Wing} {d K B_tab H M_v M_vv P_φ A_cub B_res r h L y_in : ℝ}
    (valid : U.valid) (hstage : U.stageRegion = ball 0 d) (hgraph : U.graphRegion = ball 0 (d / 2))
    (hd : 0 < d) (hK : 1 ≤ K) (hBt1 : 1 ≤ B_tab) (hH : 0 < H) (hH1 : H ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hh : h ∈ Ioc 0 H)
    (hMv0 : 0 ≤ M_v) (hMvv0 : 0 ≤ M_vv) (hP0 : 0 ≤ P_φ) (hAc0 : 0 ≤ A_cub) (hBr0 : 0 ≤ B_res)
    (hT_ord : orderTwo T)
    (hrow : A06.RowBound T.1 B_tab) (hinv : A06.RowBound (inverseTable T).1 B_tab)
    (hwt : ∑ i, |T.2.1 i| ≤ B_tab)
    (halpha : Cubic.alpha (oriented T w) = Cubic.alpha T₀)
    (hbeta : Cubic.beta (oriented T w) = Cubic.beta T₀)
    (hflow : flowOK U φ J r flow)
    (hSm_eq : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi, flow.m w u μ = φ u + r^2 * Sf w (u, μ))
    (hφ_reg : ∀ u ∈ collar U.δ w, ContDiffAt ℝ 4 φ u ∧ |deriv φ u| ≤ P_φ ∧ |iteratedDeriv 2 φ u| ≤ P_φ)
    (hSf_reg : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi, ContDiffAt ℝ 1 (Sf w) (u, μ))
    (hcrit : ∀ u ∈ collar U.δ w, ∀ᶠ t in 𝓝 u, (parts J 0 0 (t, φ t)).1 = 0)
    (hphys_reg : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi, ∀ᶠ t in 𝓝 u, ∀ s ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (physicalRates J) (collarPathArg φ (Sf w) r (t, μ) s))
    (hVamb_reg : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi,
      ContDiffAt ℝ 2 (Vamb J r) ((u, φ u + r^2 * Sf w (u, μ)), r^2 * μ))
    (hVhat_reg : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi,
      ContDiffAt ℝ 1 (dividedFlowRate J φ (Sf w) r) (u, μ))
    (hreg_V : ∀ μ ∈ Icc U.Llo U.Lhi, ∀ u : Plane, ‖u‖ ≤ d → ContDiffAt ℝ ω (vector J (r^2) (r^2 * μ)) u)
    (hjet_V : ∀ μ ∈ Icc U.Llo U.Lhi, ∀ u : Plane, ‖u‖ ≤ d → JetBound (𝕜 := ℝ) 4 K (vector J (r^2) (r^2 * μ)) u)
    (hq0_room : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi, ‖(u, flow.m w u μ)‖ ≤ 3 * d / 8)
    (hV_fl_bd : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi,
      ‖vector J (r^2) (r^2 * μ) (u, flow.m w u μ)‖ ≤ M_v * r^2 ∧
      ‖fderiv ℝ (vector J (r^2) (r^2 * μ)) (u, flow.m w u μ)
        (vector J (r^2) (r^2 * μ) (u, flow.m w u μ))‖ ≤ M_vv * r^4)
    (hD_bd : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi,
      ‖Cubic.defect (Cubic.alpha (oriented T w)) (Cubic.beta (oriented T w))
        (vector J (r^2) (r^2 * μ)) (u, flow.m w u μ)‖ ≤ A_cub * r^4)
    {U_corr : Plane → ℝ}
    (hU_jet : boundedJointJet 4 B_res U_corr)
    (hU_pde : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi,
      w.sign * (vector J (r^2) (r^2 * μ) (u, flow.m w u μ)).1 * fderiv ℝ U_corr (u, μ) (1, 0) +
        w.sign * (collarGraphSlope φ (Sf w) r (u, μ) *
          (fderiv ℝ (vector J (r^2) (r^2 * μ)) (u, flow.m w u μ) (0, 1)).1 -
          (fderiv ℝ (vector J (r^2) (r^2 * μ)) (u, flow.m w u μ) (0, 1)).2) * U_corr (u, μ) =
        collarDefectCoeff J T₀ φ (Sf w) w r u μ)
    (hdamp : ∀ u ∈ collar U.δ w, U.δ / 2 ≤ collarDampingCoeff J φ (Sf w) w r (u, L))
    (small_st : 2 * H * B_tab * K ≤ 1 / 2) (stay : 2 * H * B_tab * K ≤ d / 4) (small_fl : H * K ≤ 1 / 2)
    (hstay_ode : 3 * H * K ≤ d / 4) (hstay_drift : 2 * H * U.driftHi ≤ U.δ / 4)
    (hcub_stay : (A_cub + cubicDefectBound K B_tab H M_v M_vv * H) * H^2 ≤ U.driftLo / 2)
    (hcorr_room : H^2 * B_res ≤ d / 8)
    (hcorr_stay : collarStepStepLipBound K H M_v M_vv B_tab A_cub * H +
      (K * B_res + 6 * B_tab^2 * K^2 * H * B_res + 4 * B_tab * K * H^2 * B_res^2) * H^2 ≤ U.driftLo / 2)
    (hcontract_small : collarContractCheck U.δ K B_tab H P_φ U.graphBound B_res U.driftHi r)
    {x : ℝ} (hx : x ∈ collar U.δ w) (hL : L ∈ Icc U.Llo U.Lhi)
    (hy_norm : ‖(x, y_in)‖ ≤ d / 2)
    (hy_init : |y_in - (flow.m w x L + h^2 * r^4 * U_corr (x, L))| ≤ (2 * U.graphBound + H^2 * B_res) * r^2)
    {out_m : Plane} (hout_m : branch (oriented T w) (vector J (r^2) (r^2 * L)) U.stageRegion w.sign h (x, y_in) out_m)
    (hout_in : out_m.1 ∈ collar U.δ w) :
    |out_m.2 - (flow.m w out_m.1 L + h^2 * r^4 * U_corr (out_m.1, L))| ≤
      (1 - (U.δ / 4) * h) * |y_in - (flow.m w x L + h^2 * r^4 * U_corr (x, L))| +
      collarCorrDefectBound K B_tab H M_v M_vv P_φ U.graphBound U.driftHi A_cub B_res * h^4 * r^4 := by
  let V := vector J (r^2) (r^2 * L)
  let T_w := oriented T w
  let I_w := collar U.δ w ∪ bridge U.δ w
  let m0 := fun u => flow.paste U.δ w u L
  let m_corr := fun u => m0 u + h^2 * r^4 * U_corr (u, L)
  let q₀' : Plane := (x, flow.m w x L)
  let q₁ : Plane := (x, m_corr x)
  let q_m : Plane := (x, y_in)
  have hm0x : m0 x = flow.m w x L := by dsimp [m0, Selection.paste]; split_ifs; rfl
  have hm0_out : m0 out_m.1 = flow.m w out_m.1 L := by dsimp [m0, Selection.paste]; split_ifs; rfl
  have hT_w_row : A06.RowBound T_w.1 B_tab := by cases w; exact hrow; exact hinv
  have hT_w_wt : ∑ i, |T_w.2.1 i| ≤ B_tab := by
    cases w
    · exact hwt
    · simpa [T_w, oriented, inverseTable] using hwt
  have hT_w_ord : orderTwo T_w := by
    cases w
    · exact hT_ord
    · exact (Cubic.inverse_coordinates hT_ord).1
  have hV_bd : ∀ u, ‖u‖ ≤ d → ‖V u‖ ≤ K := fun u hu => by
    simpa only [norm_iteratedFDeriv_zero] using (hjet_V L hL u hu).2 0 (by decide)
  have hV_lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u - V v‖ ≤ K * ‖u - v‖ := fun u v hu hv => by
    have hconv : Convex ℝ (closedBall (0 : Plane) d) := convex_closedBall 0 d
    exact hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hreg_V L hL z (mem_closedBall_zero_iff.mp hz)).differentiableAt (by decide))
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact (hjet_V L hL z (mem_closedBall_zero_iff.mp hz)).2 1 (by decide))
      (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
  have hDf_lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖fderiv ℝ V v - fderiv ℝ V u‖ ≤ K * ‖v - u‖ := fun u v hu hv => by
    have hconv : Convex ℝ (closedBall (0 : Plane) d) := convex_closedBall 0 d
    exact hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hreg_V L hL z (mem_closedBall_zero_iff.mp hz)).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
      (fun z hz => by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact (hjet_V L hL z (mem_closedBall_zero_iff.mp hz)).2 2 (by decide))
      (mem_closedBall_zero_iff.mpr hu) (mem_closedBall_zero_iff.mpr hv)
  have hgraph_bd : ∀ p ∈ U.graphRegion, ‖p‖ ≤ d / 2 := fun p hp => by
    rw [hgraph, mem_ball_zero_iff] at hp; exact hp.le
  have hcorr_step := corrected_collar_one_step_defect (T₀ := T₀) (T_w := T_w) (S := flow)
    (U_corr := U_corr) valid hd hK hBt1 hH hr0 hr1 hMv0 hMvv0 hP0 hAc0 hBr0 hT_w_ord hT_w_row hT_w_wt
    halpha hbeta hflow hSm_eq hφ_reg hSf_reg hcrit hphys_reg hVamb_reg hVhat_reg
    hreg_V hjet_V hgraph_bd hq0_room hV_fl_bd hD_bd hU_jet hU_pde
    small_st stay small_fl hstay_ode hstay_drift hcub_stay hcorr_room hcorr_stay hx hL hh
  rcases hcorr_step with ⟨_, _, ⟨out₁, hout₁_br, _⟩, hbr1⟩
  have ⟨hout₁_Iw, hdef1⟩ := hbr1 out₁ hout₁_br
  have hU_bd_x : |U_corr (x, L)| ≤ B_res := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hU_jet.2 (x, L) 0 (by decide)
  have hr4_le1 : r^4 ≤ 1 := pow_le_one₀ hr0.le hr1
  have hr2_le1 : r^2 ≤ 1 := pow_le_one₀ hr0.le hr1
  have hδy_bd : |h^2 * r^4 * U_corr (x, L)| ≤ h^2 * r^4 * B_res := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^2 * r^4)]
    exact mul_le_mul_of_nonneg_left hU_bd_x (by positivity)
  have hq0_norm : ‖q₀'‖ ≤ 3 * d / 8 := hq0_room x hx L hL
  have hh2_H2 : h^2 ≤ H^2 := pow_le_pow_left₀ hh.1.le hh.2 2
  have hq1_norm : ‖q₁‖ ≤ d / 2 := by
    have hdiff : q₁ - q₀' = (h^2 * r^4 * U_corr (x, L)) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [q₁, q₀', m_corr, hm0x]
    have hnd : ‖q₁ - q₀'‖ ≤ h^2 * r^4 * B_res := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one]
      exact hδy_bd
    have h12 : h^2 * r^4 * B_res ≤ H^2 * B_res := by
      calc h^2 * r^4 * B_res ≤ H^2 * 1 * B_res :=
            mul_le_mul_of_nonneg_right (mul_le_mul hh2_H2 hr4_le1 (by positivity) (by positivity)) hBr0
        _ = H^2 * B_res := by ring
    have hq1_sum : q₁ = q₀' + (q₁ - q₀') := by abel
    rw [hq1_sum]
    linarith [norm_add_le q₀' (q₁ - q₀'), hq0_norm, h12, hcorr_room]
  let err_x : ℝ := y_in - m_corr x
  let err_out : ℝ := out_m.2 - m_corr out_m.1
  have herr_x_eq : err_x = y_in - m_corr x := rfl
  have herr_x_init : |err_x| ≤ (2 * U.graphBound + H^2 * B_res) * r^2 := by
    simpa [err_x, m_corr, hm0x] using hy_init
  let C_init : ℝ := 2 * U.graphBound + H^2 * B_res
  have hCinit0 : 0 ≤ C_init := by dsimp [C_init]; positivity [valid.2.2.1]
  have hK0 : 0 ≤ K := by linarith
  have hBt0 : 0 ≤ B_tab := by linarith
  obtain ⟨s₁⟩ := stage_path T_w V hd (by linarith : 0 ≤ 2 * H) hBt1 hK hT_w_row
    small_st stay hV_bd hV_lip q₁ hq1_norm
  obtain ⟨s_m⟩ := stage_path T_w V hd (by linarith : 0 ≤ 2 * H) hBt1 hK hT_w_row
    small_st stay hV_bd hV_lip q_m hy_norm
  have hsign1 : |w.sign| = 1 := by cases w <;> simp [Wing.sign]
  have h_2H : h ≤ 2 * H := hh.2.trans (by linarith [hH])
  have hout₁_eq : out₁ = s₁.out (w.sign * h) := (s₁.branch_iff hsign1 hh.1.le h_2H out₁).mp (hstage ▸ hout₁_br)
  have houtm_eq : out_m = s_m.out (w.sign * h) := (s_m.branch_iff hsign1 hh.1.le h_2H out_m).mp (hstage ▸ hout_m)
  let τ : ℝ := w.sign * h
  have hτ_abs : |τ| = h := by cases w <;> simp [τ, Wing.sign, abs_of_pos hh.1]
  have hτ_mem : τ ∈ Icc (-H) H := abs_le.mp (by rw [hτ_abs]; exact hh.2)
  have hout1_dx : |out₁.1 - x| ≤ 2 * U.driftHi * h * r^2 := by
    have hV_q0 := hV_fl_bd x hx L hL
    have hs0 := collar_rk_graph_defect_expansion valid hd hK hBt1 hH hr0 hr1 hMv0 hMvv0 hP0 hAc0
      hT_w_ord hT_w_row hT_w_wt hflow hSm_eq hφ_reg hSf_reg hcrit hphys_reg hVamb_reg hVhat_reg
      hreg_V hjet_V hgraph_bd hV_fl_bd hD_bd small_st stay small_fl hstay_ode
      hstay_drift hcub_stay hx hL hh
    rcases hs0 with ⟨s₀, _, _, hs0_lip⟩
    have hp01 := real_stage_vertical_perturbation hT_w_ord hd hK hBt1 hH hT_w_row hT_w_wt
      (hreg_V L hL) (hjet_V L hL) small_st (hq0_norm.trans (by linarith [hd])) s₀ s₁ hτ_mem
    have hq10 : q₁ - q₀' = (h^2 * r^4 * U_corr (x, L)) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [q₁, q₀', m_corr, hm0x]
    have hq10_norm : ‖q₁ - q₀'‖ = |h^2 * r^4 * U_corr (x, L)| := by
      rw [hq10, norm_smul, Real.norm_eq_abs, show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one]
    have hpert01 := hp01.2.2
    rw [hτ_abs, hq10_norm] at hpert01
    have h1_fst := (norm_fst_le _).trans hpert01
    have hq10_1 : (q₁ - q₀').1 = 0 := by simp [q₁, q₀']
    rw [Prod.fst_sub, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, hq10_1, sub_zero, Real.norm_eq_abs] at h1_fst
    rw [← hout₁_eq] at h1_fst
    have hlin0 : |τ * (fderiv ℝ V q₀' (q₁ - q₀')).1| ≤ K * B_res * h^3 * r^4 := by
      have hfd0 : ‖fderiv ℝ V q₀'‖ ≤ K := by
        rw [← norm_iteratedFDeriv_one]; exact (hjet_V L hL q₀' (hq0_norm.trans (by linarith [hd]))).2 1 (by decide)
      have hfd1 : |(fderiv ℝ V q₀' (q₁ - q₀')).1| ≤ K * (h^2 * r^4 * B_res) := by
        calc |(fderiv ℝ V q₀' (q₁ - q₀')).1| ≤ ‖fderiv ℝ V q₀' (q₁ - q₀')‖ := Real.norm_eq_abs _ ▸ norm_fst_le _
          _ ≤ ‖fderiv ℝ V q₀'‖ * ‖q₁ - q₀'‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ K * (h^2 * r^4 * B_res) := by
              rw [hq10_norm]; exact mul_le_mul hfd0 hδy_bd (abs_nonneg _) hK0
      rw [abs_mul, hτ_abs]
      exact (mul_le_mul_of_nonneg_left hfd1 hh.1.le).trans_eq (by ring)
    have hrem01 : 6 * B_tab^2 * K^2 * h^2 * |h^2 * r^4 * U_corr (x, L)| +
        4 * B_tab * K * h * |h^2 * r^4 * U_corr (x, L)|^2 ≤
        (6 * B_tab^2 * K^2 * H * B_res + 4 * B_tab * K * H^2 * B_res^2) * h^3 * r^4 := by
      have htA : 6 * B_tab^2 * K^2 * h^2 * |h^2 * r^4 * U_corr (x, L)| ≤
          6 * B_tab^2 * K^2 * H * B_res * h^3 * r^4 := by
        calc 6 * B_tab^2 * K^2 * h^2 * |h^2 * r^4 * U_corr (x, L)|
            ≤ 6 * B_tab^2 * K^2 * h^2 * (h^2 * r^4 * B_res) :=
              mul_le_mul_of_nonneg_left hδy_bd (by positivity [hBt0, hK0, hh.1.le])
          _ = (6 * B_tab^2 * K^2 * B_res * h^3 * r^4) * h := by ring
          _ ≤ (6 * B_tab^2 * K^2 * B_res * h^3 * r^4) * H :=
              mul_le_mul_of_nonneg_left hh.2 (by positivity [hBt0, hK0, hBr0, hh.1.le, hr0.le])
          _ = 6 * B_tab^2 * K^2 * H * B_res * h^3 * r^4 := by ring
      have htB : 4 * B_tab * K * h * |h^2 * r^4 * U_corr (x, L)|^2 ≤
          4 * B_tab * K * H^2 * B_res^2 * h^3 * r^4 := by
        have hsq : |h^2 * r^4 * U_corr (x, L)|^2 ≤ (h^2 * r^4 * B_res)^2 :=
          pow_le_pow_left₀ (abs_nonneg _) hδy_bd 2
        have hr84 : r^8 ≤ r^4 := by
          calc r^8 = r^4 * r^4 := by ring
            _ ≤ 1 * r^4 := mul_le_mul_of_nonneg_right hr4_le1 (pow_nonneg hr0.le 4)
            _ = r^4 := one_mul _
        calc 4 * B_tab * K * h * |h^2 * r^4 * U_corr (x, L)|^2
            ≤ 4 * B_tab * K * h * (h^2 * r^4 * B_res)^2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity [hBt0, hK0, hh.1.le])
          _ = (4 * B_tab * K * B_res^2 * h^3) * (h^2 * r^8) := by ring
          _ ≤ (4 * B_tab * K * B_res^2 * h^3) * (H^2 * r^4) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hh2_H2 hr84 (pow_nonneg hr0.le 8) (sq_nonneg H))
                (by positivity [hBt0, hK0, hBr0, hh.1.le])
          _ = 4 * B_tab * K * H^2 * B_res^2 * h^3 * r^4 := by ring
      linarith
    have hout10_x : |out₁.1 - (s₀.out τ).1| ≤
        (K * B_res + 6 * B_tab^2 * K^2 * H * B_res + 4 * B_tab * K * H^2 * B_res^2) * h^3 * r^4 := by
      have htri : |out₁.1 - (s₀.out τ).1| ≤
          |out₁.1 - (s₀.out τ).1 - τ * (fderiv ℝ V q₀' (q₁ - q₀')).1| +
          |τ * (fderiv ℝ V q₀' (q₁ - q₀')).1| := by
        simpa only [sub_add_cancel] using abs_add_le ((out₁.1 - (s₀.out τ).1) - τ * (fderiv ℝ V q₀' (q₁ - q₀')).1)
          (τ * (fderiv ℝ V q₀' (q₁ - q₀')).1)
      have hsum_bd := add_le_add (h1_fst.trans hrem01) hlin0
      exact (htri.trans hsum_bd).trans_eq (by ring)
    have hs0_x : |(s₀.out τ).1 - x - τ * (V q₀').1| ≤
        collarStepStepLipBound K H M_v M_vv B_tab A_cub * h^2 * r^4 := by
      simpa [q₀', smul_eq_mul] using (norm_fst_le _).trans hs0_lip
    have hfl_paste : flow.paste U.δ w x L = flow.m w x L := by
      dsimp [Selection.paste]; split_ifs; rfl
    have hV_dr : |(V q₀').1| ≤ U.driftHi * r^2 := by
      have hfl := (hflow.2 w x (Or.inl hx) L hL).2
      rw [hfl_paste] at hfl
      have hpos : 0 ≤ (V q₀').1 := (mul_nonneg valid.2.2.2.1.le (sq_nonneg r)).trans hfl.1
      rw [abs_of_nonneg hpos]; exact hfl.2
    have hdx_err : |out₁.1 - x - τ * (V q₀').1| ≤ (U.driftLo / 2) * h * r^2 := by
      have h_hr : h^2 * r^2 ≤ H^2 * 1 := mul_le_mul hh2_H2 hr2_le1 (by positivity) (by positivity)
      have ht1 : |out₁.1 - (s₀.out τ).1| ≤
          (K * B_res + 6 * B_tab^2 * K^2 * H * B_res + 4 * B_tab * K * H^2 * B_res^2) * H^2 * h * r^2 := by
        have hcoef : 0 ≤ (K * B_res + 6 * B_tab^2 * K^2 * H * B_res + 4 * B_tab * K * H^2 * B_res^2) * h * r^2 := by
          positivity [hK0, hBr0, hBt0, hH.le, hh.1.le, hr0.le]
        calc |out₁.1 - (s₀.out τ).1|
            ≤ (K * B_res + 6 * B_tab^2 * K^2 * H * B_res + 4 * B_tab * K * H^2 * B_res^2) * h^3 * r^4 := hout10_x
          _ = ((K * B_res + 6 * B_tab^2 * K^2 * H * B_res + 4 * B_tab * K * H^2 * B_res^2) * h * r^2) * (h^2 * r^2) := by ring
          _ ≤ ((K * B_res + 6 * B_tab^2 * K^2 * H * B_res + 4 * B_tab * K * H^2 * B_res^2) * h * r^2) * (H^2 * 1) :=
              mul_le_mul_of_nonneg_left h_hr hcoef
          _ = _ := by ring
      have ht2 : |(s₀.out τ).1 - x - τ * (V q₀').1| ≤
          collarStepStepLipBound K H M_v M_vv B_tab A_cub * H * h * r^2 := by
        have hCcd0 : 0 ≤ collarStepStepLipBound K H M_v M_vv B_tab A_cub := by
          have : 0 ≤ cubicDefectBound K B_tab H M_v M_vv := le_trans zero_le_one (le_max_left ..)
          dsimp [collarStepStepLipBound]; positivity
        have h_hr1 : h * r^2 ≤ H * 1 := mul_le_mul hh.2 hr2_le1 (by positivity) hH.le
        calc |(s₀.out τ).1 - x - τ * (V q₀').1|
            ≤ collarStepStepLipBound K H M_v M_vv B_tab A_cub * h^2 * r^4 := hs0_x
          _ = (collarStepStepLipBound K H M_v M_vv B_tab A_cub * h * r^2) * (h * r^2) := by ring
          _ ≤ (collarStepStepLipBound K H M_v M_vv B_tab A_cub * h * r^2) * (H * 1) :=
              mul_le_mul_of_nonneg_left h_hr1 (mul_nonneg (mul_nonneg hCcd0 hh.1.le) (sq_nonneg r))
          _ = _ := by ring
      have htri : |out₁.1 - x - τ * (V q₀').1| ≤
          |out₁.1 - (s₀.out τ).1| + |(s₀.out τ).1 - x - τ * (V q₀').1| := by
        have heq : out₁.1 - x - τ * (V q₀').1 = (out₁.1 - (s₀.out τ).1) + ((s₀.out τ).1 - x - τ * (V q₀').1) := by ring
        rw [heq]; exact abs_add_le _ _
      calc |out₁.1 - x - τ * (V q₀').1|
          ≤ (collarStepStepLipBound K H M_v M_vv B_tab A_cub * H +
              (K * B_res + 6 * B_tab^2 * K^2 * H * B_res + 4 * B_tab * K * H^2 * B_res^2) * H^2) * h * r^2 := by
            linarith [htri, ht1, ht2]
        _ ≤ (U.driftLo / 2) * h * r^2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcorr_stay hh.1.le) (sq_nonneg r)
    have htri2 : |out₁.1 - x| ≤ |out₁.1 - x - τ * (V q₀').1| + |τ * (V q₀').1| := by
      simpa only [sub_add_cancel] using abs_add_le (out₁.1 - x - τ * (V q₀').1) (τ * (V q₀').1)
    have hlo_hi : U.driftLo ≤ U.driftHi := by
      have hfl := (hflow.2 w x (Or.inl hx) L hL).2
      rw [hfl_paste] at hfl
      exact (mul_le_mul_iff_left₀ (pow_pos hr0 2)).mp (hfl.1.trans hfl.2)
    have hτV : |τ * (V q₀').1| ≤ U.driftHi * h * r^2 := by
      rw [abs_mul, hτ_abs]
      exact (mul_le_mul_of_nonneg_left hV_dr hh.1.le).trans_eq (by ring)
    have hdr_comb : (U.driftLo / 2 + U.driftHi) * (h * r^2) ≤ (2 * U.driftHi) * (h * r^2) :=
      mul_le_mul_of_nonneg_right (by linarith [hlo_hi, valid.2.2.2.1]) (mul_nonneg hh.1.le (sq_nonneg r))
    linarith [htri2, hdx_err, hτV, hdr_comb]
  have hpert := real_stage_vertical_perturbation hT_w_ord hd hK hBt1 hH hT_w_row hT_w_wt
    (hreg_V L hL) (hjet_V L hL) small_st hq1_norm s₁ s_m hτ_mem
  have hpert_out := hpert.2.2
  rw [← hout₁_eq, ← houtm_eq, hτ_abs] at hpert_out
  have hqm1 : q_m - q₁ = err_x • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [q_m, q₁, err_x]
  have hqm1_norm : ‖q_m - q₁‖ = |err_x| := by
    rw [hqm1, norm_smul, Real.norm_eq_abs, show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one]
  rw [hqm1_norm] at hpert_out
  have hqm1_smul : fderiv ℝ (vector J (r^2) (r^2 * L)) q₁ (err_x • ((0 : ℝ), (1 : ℝ))) =
      err_x • fderiv ℝ V q₁ ((0 : ℝ), (1 : ℝ)) :=
    (fderiv ℝ V q₁).map_smul err_x ((0 : ℝ), (1 : ℝ))
  have hDf_diff : ‖fderiv ℝ V q₁ (0, 1) - fderiv ℝ V q₀' (0, 1)‖ ≤ K * H^2 * B_res := by
    have h01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have hq0d : ‖q₀'‖ ≤ d := hq0_norm.trans (by linarith [hd])
    have hq1d : ‖q₁‖ ≤ d := hq1_norm.trans (by linarith [hd])
    have hnd : ‖q₁ - q₀'‖ ≤ H^2 * B_res := by
      have hdiff : q₁ - q₀' = (h^2 * r^4 * U_corr (x, L)) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp [q₁, q₀', m_corr, hm0x]
      rw [hdiff, norm_smul, Real.norm_eq_abs, show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one]
      calc |h^2 * r^4 * U_corr (x, L)| ≤ h^2 * r^4 * B_res := hδy_bd
        _ ≤ H^2 * 1 * B_res :=
            mul_le_mul_of_nonneg_right (mul_le_mul hh2_H2 hr4_le1 (by positivity) (by positivity)) hBr0
        _ = H^2 * B_res := by ring
    calc ‖fderiv ℝ V q₁ (0, 1) - fderiv ℝ V q₀' (0, 1)‖
        = ‖(fderiv ℝ V q₁ - fderiv ℝ V q₀') (0, 1)‖ := by simp
      _ ≤ ‖fderiv ℝ V q₁ - fderiv ℝ V q₀'‖ * ‖((0 : ℝ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * ‖q₁ - q₀'‖) * 1 := mul_le_mul (hDf_lip q₀' q₁ hq0d hq1d) h01 (norm_nonneg _) (by positivity)
      _ ≤ K * H^2 * B_res := by
          rw [mul_one]
          calc K * ‖q₁ - q₀'‖ ≤ K * (H^2 * B_res) := mul_le_mul_of_nonneg_left hnd hK0
            _ = K * H^2 * B_res := by ring
  let P_c : ℝ := P_φ + U.graphBound + H^2 * B_res
  have hPc0 : 0 ≤ P_c := by dsimp [P_c]; positivity [valid.2.2.1]
  have hDf_bd_q1 : ‖fderiv ℝ V q₁ (0, 1)‖ ≤ K := by
    have h01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have hfd : ‖fderiv ℝ V q₁‖ ≤ K := by
      rw [← norm_iteratedFDeriv_one]
      exact (hjet_V L hL q₁ (hq1_norm.trans (by linarith [hd]))).2 1 (by decide)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by
      calc ‖fderiv ℝ V q₁‖ * ‖((0 : ℝ), (1 : ℝ))‖ ≤ K * 1 := mul_le_mul hfd h01 (norm_nonneg _) hK0
        _ = K := mul_one _)
  let D_dx : ℝ := 2 * K + 6 * B_tab^2 * K^2 * H + 4 * B_tab * K * C_init
  have hDdx0 : 0 ≤ D_dx := by dsimp [D_dx]; positivity
  have hout_m1_dx : |out_m.1 - out₁.1| ≤ D_dx * h * |err_x| := by
    have h1 := (norm_fst_le _).trans hpert_out
    rw [hqm1, hqm1_smul] at h1
    simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, mul_zero, sub_zero, Real.norm_eq_abs] at h1
    have hlin : |τ * (err_x * (fderiv ℝ V q₁ (0, 1)).1)| ≤ K * h * |err_x| := by
      rw [abs_mul, hτ_abs, abs_mul]
      have hfd1 : |(fderiv ℝ V q₁ (0, 1)).1| ≤ K := (norm_fst_le _).trans hDf_bd_q1
      calc h * (|err_x| * |(fderiv ℝ V q₁ (0, 1)).1|)
          ≤ h * (|err_x| * K) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfd1 (abs_nonneg _)) hh.1.le
        _ = K * h * |err_x| := by ring
    have htri : |out_m.1 - out₁.1| ≤ |out_m.1 - out₁.1 - τ * (err_x * (fderiv ℝ V q₁ (0, 1)).1)| +
        |τ * (err_x * (fderiv ℝ V q₁ (0, 1)).1)| := by
      simpa only [sub_add_cancel] using abs_add_le (out_m.1 - out₁.1 - τ * (err_x * (fderiv ℝ V q₁ (0, 1)).1))
        (τ * (err_x * (fderiv ℝ V q₁ (0, 1)).1))
    have hh2_le : h^2 * |err_x| ≤ H * h * |err_x| := by
      calc h^2 * |err_x| = h * (h * |err_x|) := by ring
        _ ≤ H * (h * |err_x|) := mul_le_mul_of_nonneg_right hh.2 (mul_nonneg hh.1.le (abs_nonneg _))
        _ = H * h * |err_x| := by ring
    have hquad_le : |err_x|^2 ≤ C_init * r^2 * |err_x| := by
      calc |err_x|^2 = |err_x| * |err_x| := by ring
        _ ≤ (C_init * r^2) * |err_x| := mul_le_mul_of_nonneg_right herr_x_init (abs_nonneg _)
        _ = C_init * r^2 * |err_x| := by ring
    have h4_le : 4 * B_tab * K * h * |err_x|^2 ≤ 4 * B_tab * K * h * (C_init * 1 * |err_x|) := by
      have hq1 : |err_x|^2 ≤ C_init * 1 * |err_x| :=
        hquad_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2_le1 hCinit0) (abs_nonneg _))
      exact mul_le_mul_of_nonneg_left hq1 (by positivity [hBt0, hK0, hh.1.le])
    have h6_le : 6 * B_tab^2 * K^2 * h^2 * |err_x| ≤ 6 * B_tab^2 * K^2 * H * h * |err_x| := by
      calc 6 * B_tab^2 * K^2 * h^2 * |err_x|
          = 6 * B_tab^2 * K^2 * (h^2 * |err_x|) := by ring
        _ ≤ 6 * B_tab^2 * K^2 * (H * h * |err_x|) := mul_le_mul_of_nonneg_left hh2_le (by positivity [hBt0, hK0])
        _ = 6 * B_tab^2 * K^2 * H * h * |err_x| := by ring
    dsimp [D_dx]
    linarith [htri, h1, hlin, h4_le, h6_le, show 0 ≤ K * h * |err_x| by positivity [hK0, hh.1.le]]
  have hφ_on : ContDiffOn ℝ (4 : ℕ∞ω) φ (collar U.δ w) := fun u hu => (hφ_reg u hu).1.contDiffWithinAt
  have hφ1 : ∀ u ∈ collar U.δ w, |derivWithin φ (collar U.δ w) u| ≤ P_φ := fun u hu => by
    rw [((hφ_reg u hu).1.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt.derivWithin
      (collar_uniqueDiff valid w u hu)]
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
  have hIw_uni : UniqueDiffOn ℝ I_w := by
    rw [show I_w = wingInterval U.δ w from collar_union_bridge_eq_Icc valid.1 w]
    cases w <;> apply uniqueDiffOn_Icc <;> linarith [valid.1]
  have hm_corr_reg : ContDiffOn ℝ 2 m_corr I_w := by
    refine hg_reg.add ?_
    have hU_c2 : ContDiff ℝ 2 (fun u : ℝ => U_corr (u, L)) :=
      (hU_jet.1.of_le (by decide : (2 : ℕ∞ω) ≤ 4)).comp (contDiff_id.prodMk contDiff_const)
    exact (contDiff_const.mul hU_c2).contDiffOn
  have hm_corr_d1_eq : ∀ u ∈ I_w,
      derivWithin m_corr I_w u = derivWithin m0 I_w u + h^2 * r^4 * fderiv ℝ U_corr (u, L) (1, 0) := by
    intro u hu
    have hd_m0 : HasDerivWithinAt m0 (derivWithin m0 I_w u) I_w u :=
      (hg_reg.differentiableOn (by decide) u hu).hasDerivWithinAt
    have hd_U : HasDerivAt (fun v => h^2 * r^4 * U_corr (v, L)) (h^2 * r^4 * fderiv ℝ U_corr (u, L) (1, 0)) u :=
      ((hU_jet.1.differentiable (by decide) (u, L)).hasFDerivAt.comp_hasDerivAt u
        ((hasDerivAt_id u).prodMk (hasDerivAt_const u L))).const_mul (h^2 * r^4)
    exact (hd_m0.add hd_U.hasDerivWithinAt).derivWithin (hIw_uni u hu)
  have hm_corr_d1_bd : ∀ u ∈ I_w, |derivWithin m_corr I_w u| ≤ P_c := by
    intro u hu
    rw [hm_corr_d1_eq u hu]
    have hU1 : |fderiv ℝ U_corr (u, L) (1, 0)| ≤ B_res := by
      have h10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
      have hfd : ‖fderiv ℝ U_corr (u, L)‖ ≤ B_res := by
        rw [← norm_iteratedFDeriv_one]; exact hU_jet.2 (u, L) 1 (by decide)
      exact (Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _).trans (by
        calc ‖fderiv ℝ U_corr (u, L)‖ * ‖((1 : ℝ), (0 : ℝ))‖ ≤ B_res * 1 := mul_le_mul hfd h10 (norm_nonneg _) hBr0
          _ = B_res := mul_one _)
    have h2 : |h^2 * r^4 * fderiv ℝ U_corr (u, L) (1, 0)| ≤ H^2 * B_res := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^2 * r^4)]
      calc h^2 * r^4 * |fderiv ℝ U_corr (u, L) (1, 0)| ≤ H^2 * 1 * B_res :=
            mul_le_mul (mul_le_mul hh2_H2 hr4_le1 (by positivity) (by positivity)) hU1 (abs_nonneg _) (by positivity)
        _ = H^2 * B_res := by ring
    exact (abs_add_le _ _).trans (add_le_add (hg_d1 u hu) h2)
  have hm_corr_lip : ∀ u ∈ I_w, ∀ v ∈ I_w, |derivWithin m_corr I_w u - derivWithin m_corr I_w v| ≤ P_c * |u - v| := by
    intro u hu v hv
    rw [hm_corr_d1_eq u hu, hm_corr_d1_eq v hv,
      show (derivWithin m0 I_w u + h^2 * r^4 * fderiv ℝ U_corr (u, L) (1, 0)) -
           (derivWithin m0 I_w v + h^2 * r^4 * fderiv ℝ U_corr (v, L) (1, 0)) =
        (derivWithin m0 I_w u - derivWithin m0 I_w v) +
          h^2 * r^4 * (fderiv ℝ U_corr (u, L) (1, 0) - fderiv ℝ U_corr (v, L) (1, 0)) by ring]
    have hU_lip : |fderiv ℝ U_corr (u, L) (1, 0) - fderiv ℝ U_corr (v, L) (1, 0)| ≤ B_res * |u - v| := by
      have hfd_lip : ‖fderiv ℝ U_corr (u, L) - fderiv ℝ U_corr (v, L)‖ ≤ B_res * ‖((u, L) : Plane) - (v, L)‖ :=
        (convex_univ : Convex ℝ univ).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => (hU_jet.1.fderiv_right (by decide)).differentiable one_ne_zero z)
          (fun z _ => by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hU_jet.2 z 2 (by decide))
          (mem_univ (v, L)) (mem_univ (u, L))
      have h10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
      have hdiff_n : ‖((u, L) : Plane) - (v, L)‖ = |u - v| := by
        simp [Prod.norm_def, Real.norm_eq_abs]
      rw [hdiff_n] at hfd_lip
      exact (Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm (fderiv ℝ U_corr (u, L) - fderiv ℝ U_corr (v, L)) (1, 0)).trans (by
        calc ‖fderiv ℝ U_corr (u, L) - fderiv ℝ U_corr (v, L)‖ * ‖((1 : ℝ), (0 : ℝ))‖
            ≤ (B_res * |u - v|) * 1 := mul_le_mul hfd_lip h10 (norm_nonneg _) (by positivity)
          _ = B_res * |u - v| := mul_one _)
    have h2 : |h^2 * r^4 * (fderiv ℝ U_corr (u, L) (1, 0) - fderiv ℝ U_corr (v, L) (1, 0))| ≤ H^2 * B_res * |u - v| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^2 * r^4)]
      calc h^2 * r^4 * |fderiv ℝ U_corr (u, L) (1, 0) - fderiv ℝ U_corr (v, L) (1, 0)|
          ≤ H^2 * 1 * (B_res * |u - v|) :=
            mul_le_mul (mul_le_mul hh2_H2 hr4_le1 (by positivity) (by positivity)) hU_lip (abs_nonneg _) (by positivity)
        _ = H^2 * B_res * |u - v| := by ring
    exact (abs_add_le _ _).trans (add_le_add (hg_lip u hu v hv) h2 |>.trans_eq (by dsimp [P_c]; ring))
  have hm_corr_quad : |m_corr out_m.1 - m_corr out₁.1 - derivWithin m_corr I_w out₁.1 * (out_m.1 - out₁.1)| ≤
      P_c * |out_m.1 - out₁.1|^2 := by
    have hm_conv : Convex ℝ I_w := by
      rw [show I_w = wingInterval U.δ w from collar_union_bridge_eq_Icc valid.1 w]
      cases w <;> exact convex_Icc ..
    have hrem := NumericRoot.vector_quadratic_remainder (E := ℝ) (F := ℝ) hm_conv hPc0
      (D := fun z => ContinuousLinearMap.toSpanSingleton ℝ (derivWithin m_corr I_w z))
      (fun z hz => ((hm_corr_reg.differentiableOn (by decide) z hz).hasDerivWithinAt).hasFDerivWithinAt)
      (fun a ha b hb => by
        have eq : ContinuousLinearMap.toSpanSingleton ℝ (derivWithin m_corr I_w b) -
            ContinuousLinearMap.toSpanSingleton ℝ (derivWithin m_corr I_w a) =
            ContinuousLinearMap.toSpanSingleton ℝ (derivWithin m_corr I_w b - derivWithin m_corr I_w a) := by
          ext; simp [ContinuousLinearMap.toSpanSingleton_apply]
        rw [eq, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, Real.norm_eq_abs]
        exact hm_corr_lip b hb a ha) hout₁_Iw (Or.inl hout_in)
    rw [mul_comm (derivWithin m_corr I_w out₁.1)]
    simpa only [Real.norm_eq_abs, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using hrem
  have h_slope_x : derivWithin m0 I_w x = collarGraphSlope φ (Sf w) r (x, L) := by
    have hIc_uni := collar_uniqueDiff valid w
    have hgm_eq : ∀ u ∈ collar U.δ w, m0 u = φ u + r^2 * Sf w (u, L) := fun u hu => by
      dsimp [m0, Selection.paste]; split_ifs; exact hSm_eq u hu L hL
    have hd_sub : derivWithin m0 I_w x = derivWithin m0 (collar U.δ w) x :=
      (((hg_reg.differentiableOn (by decide) x (Or.inl hx)).hasDerivWithinAt.mono
        subset_union_left).derivWithin (hIc_uni x hx)).symm
    rw [hd_sub, derivWithin_congr hgm_eq (hgm_eq x hx)]
    have hSf1 : HasDerivAt (fun u => Sf w (u, L)) (fderiv ℝ (Sf w) (x, L) (1, 0)) x :=
      ((hSf_reg x hx L hL).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x L))
    have hφ1' : HasDerivAt φ (deriv φ x) x := ((hφ_reg x hx).1.differentiableAt (by decide)).hasDerivAt
    exact (hφ1'.add (hSf1.const_mul (r^2))).hasDerivWithinAt.derivWithin (hIc_uni x hx)
  have hvd_eq : collarVerticalDeriv J φ (Sf w) r (x, L) = fderiv ℝ V q₀' (0, 1) := by
    have df := ((hVamb_reg x hx L hL).differentiableAt (by decide)).hasFDerivAt
    have harg_line : HasFDerivAt (fun v : Plane => (v, r^2 * L))
        (ContinuousLinearMap.inl ℝ Plane ℝ) q₀' :=
      (hasFDerivAt_id q₀').prodMk (hasFDerivAt_const (r^2 * L) q₀')
    have hV_eq : V = (Vamb J r) ∘ (fun v => (v, r^2 * L)) := funext fun _ => rfl
    have hSm' : φ x + r^2 * Sf w (x, L) = flow.m w x L := (hSm_eq x hx L hL).symm
    have df' : HasFDerivAt (Vamb J r) (fderiv ℝ (Vamb J r) (q₀', r^2 * L)) (q₀', r^2 * L) := by
      simpa only [q₀', hSm'] using df
    change fderiv ℝ (Vamb J r) ((x, φ x + r^2 * Sf w (x, L)), r^2 * L) ((0, 1), 0) = fderiv ℝ V q₀' (0, 1)
    rw [hSm', hV_eq, (df'.comp q₀' harg_line).fderiv]
    rfl
  have hdamp_eq : collarDampingCoeff J φ (Sf w) w r (x, L) =
      w.sign * (derivWithin m0 I_w x * (fderiv ℝ V q₀' (0, 1)).1 - (fderiv ℝ V q₀' (0, 1)).2) := by
    dsimp [collarDampingCoeff]
    rw [h_slope_x, hvd_eq]
  have hdamp_x : U.δ / 2 ≤ collarDampingCoeff J φ (Sf w) w r (x, L) := hdamp x hx
  have hDf_bd_q0 : ‖fderiv ℝ V q₀' (0, 1)‖ ≤ K := by
    have h01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have hfd : ‖fderiv ℝ V q₀'‖ ≤ K := by
      rw [← norm_iteratedFDeriv_one]
      exact (hjet_V L hL q₀' (hq0_norm.trans (by linarith [hd]))).2 1 (by decide)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by
      calc ‖fderiv ℝ V q₀'‖ * ‖((0 : ℝ), (1 : ℝ))‖ ≤ K * 1 := mul_le_mul hfd h01 (norm_nonneg _) hK0
        _ = K := mul_one _)
  have hdamp_upper : collarDampingCoeff J φ (Sf w) w r (x, L) ≤ (1 + P_φ + U.graphBound) * K := by
    rw [hdamp_eq]
    have h1 : |derivWithin m0 I_w x| ≤ P_φ + U.graphBound := hg_d1 x (Or.inl hx)
    have h2 : |(fderiv ℝ V q₀' (0, 1)).1| ≤ K := (norm_fst_le _).trans hDf_bd_q0
    have h3 : |(fderiv ℝ V q₀' (0, 1)).2| ≤ K := (norm_snd_le _).trans hDf_bd_q0
    have h_abs : |w.sign * (derivWithin m0 I_w x * (fderiv ℝ V q₀' (0, 1)).1 - (fderiv ℝ V q₀' (0, 1)).2)| ≤
        (1 + P_φ + U.graphBound) * K := by
      rw [abs_mul, hsign1, one_mul]
      calc |derivWithin m0 I_w x * (fderiv ℝ V q₀' (0, 1)).1 - (fderiv ℝ V q₀' (0, 1)).2|
          ≤ |derivWithin m0 I_w x| * |(fderiv ℝ V q₀' (0, 1)).1| + |(fderiv ℝ V q₀' (0, 1)).2| := by
            simpa [abs_mul] using abs_sub (derivWithin m0 I_w x * (fderiv ℝ V q₀' (0, 1)).1) (fderiv ℝ V q₀' (0, 1)).2
        _ ≤ (P_φ + U.graphBound) * K + K := add_le_add (mul_le_mul h1 h2 (abs_nonneg _) hPB0) h3
        _ = (1 + P_φ + U.graphBound) * K := by ring
    exact (le_abs_self _).trans h_abs
  have hcontract_factor_pos : 0 ≤ 1 - h * collarDampingCoeff J φ (Sf w) w r (x, L) := by
    have h1 : h * collarDampingCoeff J φ (Sf w) w r (x, L) ≤ H * ((1 + P_φ + U.graphBound) * K) :=
      mul_le_mul hh.2 hdamp_upper ((half_pos valid.1).le.trans hdamp_x) hH.le
    linarith [hcontract_small.1]
  have herr_decomp : err_out =
      (1 - h * collarDampingCoeff J φ (Sf w) w r (x, L)) * err_x +
      (out₁.2 - m_corr out₁.1) +
      ((out_m.2 - out₁.2 - err_x) - τ * (err_x * (fderiv ℝ V q₁ (0, 1)).2)) +
      τ * err_x * (fderiv ℝ V q₁ (0, 1) - fderiv ℝ V q₀' (0, 1)).2 -
      derivWithin m_corr I_w out₁.1 * ((out_m.1 - out₁.1) - τ * (err_x * (fderiv ℝ V q₁ (0, 1)).1)) -
      derivWithin m_corr I_w out₁.1 * (τ * err_x * (fderiv ℝ V q₁ (0, 1) - fderiv ℝ V q₀' (0, 1)).1) -
      (derivWithin m_corr I_w out₁.1 - derivWithin m0 I_w x) * (τ * err_x * (fderiv ℝ V q₀' (0, 1)).1) -
      (m_corr out_m.1 - m_corr out₁.1 - derivWithin m_corr I_w out₁.1 * (out_m.1 - out₁.1)) := by
    change out_m.2 - m_corr out_m.1 = _
    rw [hdamp_eq]
    dsimp [τ]
    have hlin_id : (1 - h * (w.sign * (derivWithin m0 I_w x * (fderiv ℝ V q₀' (0, 1)).1 -
          (fderiv ℝ V q₀' (0, 1)).2))) * err_x =
        err_x + (w.sign * h) * err_x * (fderiv ℝ V q₀' (0, 1)).2 -
          derivWithin m0 I_w x * ((w.sign * h) * err_x * (fderiv ℝ V q₀' (0, 1)).1) := by
      calc (1 - h * (w.sign * (derivWithin m0 I_w x * (fderiv ℝ V q₀' (0, 1)).1 -
            (fderiv ℝ V q₀' (0, 1)).2))) * err_x
          = err_x + h * w.sign * err_x * (fderiv ℝ V q₀' (0, 1)).2 -
            derivWithin m0 I_w x * (h * w.sign * err_x * (fderiv ℝ V q₀' (0, 1)).1) := by ring
        _ = _ := by ring
    rw [hlin_id]
    ring
  have ht0 : |1 - h * collarDampingCoeff J φ (Sf w) w r (x, L)| * |err_x| ≤
      (1 - (U.δ / 2) * h) * |err_x| := by
    rw [abs_of_nonneg hcontract_factor_pos]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_left hdamp_x hh.1.le) 1 |>.trans_eq (by ring)) (abs_nonneg _)
  have ht1 : |out₁.2 - m_corr out₁.1| ≤
      collarCorrDefectBound K B_tab H M_v M_vv P_φ U.graphBound U.driftHi A_cub B_res * h^4 * r^4 := hdef1
  have h6c0 : 0 ≤ 6 * B_tab^2 * K^2 := by positivity [hBt0, hK0]
  have h4c0 : 0 ≤ 4 * B_tab * K * h := by positivity [hBt0, hK0, hh.1.le]
  have ht2 : |(out_m.2 - out₁.2 - err_x) - τ * (err_x * (fderiv ℝ V q₁ (0, 1)).2)| ≤
      (6 * B_tab^2 * K^2 * H + 4 * B_tab * K * C_init * r^2) * h * |err_x| := by
    have h1 := (norm_snd_le _).trans hpert_out
    rw [hqm1, hqm1_smul] at h1
    simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, mul_one, Real.norm_eq_abs] at h1
    have hh2_le : h^2 ≤ H * h := by
      calc h^2 = h * h := by ring
        _ ≤ H * h := mul_le_mul_of_nonneg_right hh.2 hh.1.le
    have hsq_le : |err_x|^2 ≤ C_init * r^2 * |err_x| := by
      calc |err_x|^2 = |err_x| * |err_x| := by ring
        _ ≤ (C_init * r^2) * |err_x| := mul_le_mul_of_nonneg_right herr_x_init (abs_nonneg _)
    calc |out_m.2 - out₁.2 - err_x - τ * (err_x * (fderiv ℝ V q₁ (0, 1)).2)|
        ≤ 6 * B_tab^2 * K^2 * h^2 * |err_x| + 4 * B_tab * K * h * |err_x|^2 := h1
      _ ≤ 6 * B_tab^2 * K^2 * (H * h) * |err_x| + 4 * B_tab * K * h * (C_init * r^2 * |err_x|) :=
          add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh2_le h6c0) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hsq_le h4c0)
      _ = (6 * B_tab^2 * K^2 * H + 4 * B_tab * K * C_init * r^2) * h * |err_x| := by ring
  have ht3 : |τ * err_x * (fderiv ℝ V q₁ (0, 1) - fderiv ℝ V q₀' (0, 1)).2| ≤
      (K * H^2 * B_res) * h * |err_x| := by
    rw [abs_mul, abs_mul, hτ_abs]
    have h2 : |(fderiv ℝ V q₁ (0, 1) - fderiv ℝ V q₀' (0, 1)).2| ≤ K * H^2 * B_res :=
      (norm_snd_le _).trans hDf_diff
    calc h * |err_x| * |(fderiv ℝ V q₁ (0, 1) - fderiv ℝ V q₀' (0, 1)).2|
        ≤ h * |err_x| * (K * H^2 * B_res) := mul_le_mul_of_nonneg_left h2 (mul_nonneg hh.1.le (abs_nonneg _))
      _ = (K * H^2 * B_res) * h * |err_x| := by ring
  have hm_corr_out1_bd : |derivWithin m_corr I_w out₁.1| ≤ P_c := hm_corr_d1_bd out₁.1 hout₁_Iw
  have ht4 : |derivWithin m_corr I_w out₁.1 * ((out_m.1 - out₁.1) - τ * (err_x * (fderiv ℝ V q₁ (0, 1)).1))| ≤
      P_c * (6 * B_tab^2 * K^2 * H + 4 * B_tab * K * C_init * r^2) * h * |err_x| := by
    have h1 := (norm_fst_le _).trans hpert_out
    rw [hqm1, hqm1_smul] at h1
    simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, mul_zero, sub_zero, Real.norm_eq_abs] at h1
    have hh2_le : h^2 ≤ H * h := by
      calc h^2 = h * h := by ring
        _ ≤ H * h := mul_le_mul_of_nonneg_right hh.2 hh.1.le
    have hsq_le : |err_x|^2 ≤ C_init * r^2 * |err_x| := by
      calc |err_x|^2 = |err_x| * |err_x| := by ring
        _ ≤ (C_init * r^2) * |err_x| := mul_le_mul_of_nonneg_right herr_x_init (abs_nonneg _)
    have hsub : |(out_m.1 - out₁.1) - τ * (err_x * (fderiv ℝ V q₁ (0, 1)).1)| ≤
        (6 * B_tab^2 * K^2 * H + 4 * B_tab * K * C_init * r^2) * h * |err_x| := by
      calc |(out_m.1 - out₁.1) - τ * (err_x * (fderiv ℝ V q₁ (0, 1)).1)|
          ≤ 6 * B_tab^2 * K^2 * h^2 * |err_x| + 4 * B_tab * K * h * |err_x|^2 := h1
        _ ≤ 6 * B_tab^2 * K^2 * (H * h) * |err_x| + 4 * B_tab * K * h * (C_init * r^2 * |err_x|) :=
            add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh2_le h6c0) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hsq_le h4c0)
        _ = _ := by ring
    rw [abs_mul]
    exact (mul_le_mul hm_corr_out1_bd hsub (abs_nonneg _) hPc0).trans_eq (by ring)
  have ht5 : |derivWithin m_corr I_w out₁.1 * (τ * err_x * (fderiv ℝ V q₁ (0, 1) - fderiv ℝ V q₀' (0, 1)).1)| ≤
      P_c * (K * H^2 * B_res) * h * |err_x| := by
    rw [abs_mul, abs_mul, abs_mul, hτ_abs]
    have h1 : |(fderiv ℝ V q₁ (0, 1) - fderiv ℝ V q₀' (0, 1)).1| ≤ K * H^2 * B_res :=
      (norm_fst_le _).trans hDf_diff
    calc |derivWithin m_corr I_w out₁.1| * (h * |err_x| * |(fderiv ℝ V q₁ (0, 1) - fderiv ℝ V q₀' (0, 1)).1|)
        ≤ P_c * (h * |err_x| * (K * H^2 * B_res)) :=
          mul_le_mul hm_corr_out1_bd (mul_le_mul_of_nonneg_left h1 (mul_nonneg hh.1.le (abs_nonneg _)))
            (by positivity [hh.1.le]) hPc0
      _ = P_c * (K * H^2 * B_res) * h * |err_x| := by ring
  have ht6 : |(derivWithin m_corr I_w out₁.1 - derivWithin m0 I_w x) * (τ * err_x * (fderiv ℝ V q₀' (0, 1)).1)| ≤
      ((P_φ + U.graphBound) * (2 * U.driftHi * h * r^2) + H^2 * B_res) * K * h * |err_x| := by
    have hslope_diff : |derivWithin m_corr I_w out₁.1 - derivWithin m0 I_w x| ≤
        (P_φ + U.graphBound) * (2 * U.driftHi * h * r^2) + H^2 * B_res := by
      rw [hm_corr_d1_eq out₁.1 hout₁_Iw,
        show (derivWithin m0 I_w out₁.1 + h^2 * r^4 * fderiv ℝ U_corr (out₁.1, L) (1, 0)) - derivWithin m0 I_w x =
          (derivWithin m0 I_w out₁.1 - derivWithin m0 I_w x) + h^2 * r^4 * fderiv ℝ U_corr (out₁.1, L) (1, 0) by ring]
      have hU1 : |h^2 * r^4 * fderiv ℝ U_corr (out₁.1, L) (1, 0)| ≤ H^2 * B_res := by
        have h10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
        have hfd : ‖fderiv ℝ U_corr (out₁.1, L)‖ ≤ B_res := by
          rw [← norm_iteratedFDeriv_one]; exact hU_jet.2 (out₁.1, L) 1 (by decide)
        have hfd1 : |fderiv ℝ U_corr (out₁.1, L) (1, 0)| ≤ B_res :=
          (Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _).trans (by
            calc ‖fderiv ℝ U_corr (out₁.1, L)‖ * ‖((1 : ℝ), (0 : ℝ))‖ ≤ B_res * 1 := mul_le_mul hfd h10 (norm_nonneg _) hBr0
              _ = B_res := mul_one _)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^2 * r^4)]
        calc h^2 * r^4 * |fderiv ℝ U_corr (out₁.1, L) (1, 0)| ≤ H^2 * 1 * B_res :=
              mul_le_mul (mul_le_mul hh2_H2 hr4_le1 (by positivity) (by positivity)) hfd1 (abs_nonneg _) (by positivity)
          _ = H^2 * B_res := by ring
      have hlip0 : |derivWithin m0 I_w out₁.1 - derivWithin m0 I_w x| ≤ (P_φ + U.graphBound) * |out₁.1 - x| :=
        hg_lip out₁.1 hout₁_Iw x (Or.inl hx)
      exact (abs_add_le _ _).trans (add_le_add (hlip0.trans (mul_le_mul_of_nonneg_left hout1_dx hPB0)) hU1)
    have hV01 : |(fderiv ℝ V q₀' (0, 1)).1| ≤ K := (norm_fst_le _).trans hDf_bd_q0
    rw [abs_mul, abs_mul, abs_mul, hτ_abs]
    calc |derivWithin m_corr I_w out₁.1 - derivWithin m0 I_w x| * (h * |err_x| * |(fderiv ℝ V q₀' (0, 1)).1|)
        ≤ ((P_φ + U.graphBound) * (2 * U.driftHi * h * r^2) + H^2 * B_res) * (h * |err_x| * K) :=
          mul_le_mul hslope_diff (mul_le_mul_of_nonneg_left hV01 (mul_nonneg hh.1.le (abs_nonneg _)))
            (by positivity [hh.1.le]) (by positivity [hPB0, valid.2.2.2.2.1.le, hh.1.le, hH.le, hBr0])
      _ = _ := by ring
  have ht7 : |m_corr out_m.1 - m_corr out₁.1 - derivWithin m_corr I_w out₁.1 * (out_m.1 - out₁.1)| ≤
      (P_c * D_dx^2 * H * C_init * r^2) * h * |err_x| := by
    have hdx2 : |out_m.1 - out₁.1|^2 ≤ (D_dx * h * |err_x|) * (D_dx * H * C_init * r^2) := by
      have h1 : |out_m.1 - out₁.1| ≤ D_dx * h * |err_x| := hout_m1_dx
      have h2 : |out_m.1 - out₁.1| ≤ D_dx * H * C_init * r^2 := by
        calc |out_m.1 - out₁.1| ≤ D_dx * h * |err_x| := hout_m1_dx
          _ ≤ D_dx * H * (C_init * r^2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hh.2 hDdx0) herr_x_init (abs_nonneg _) (mul_nonneg hDdx0 hH.le)
          _ = D_dx * H * C_init * r^2 := by ring
      calc |out_m.1 - out₁.1|^2 = |out_m.1 - out₁.1| * |out_m.1 - out₁.1| := by ring
        _ ≤ (D_dx * h * |err_x|) * (D_dx * H * C_init * r^2) :=
            mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (mul_nonneg hDdx0 hh.1.le) (abs_nonneg _))
    exact hm_corr_quad.trans ((mul_le_mul_of_nonneg_left hdx2 hPc0).trans_eq (by ring))
  have htri_all : |err_out| ≤
      |1 - h * collarDampingCoeff J φ (Sf w) w r (x, L)| * |err_x| +
      |out₁.2 - m_corr out₁.1| +
      |(out_m.2 - out₁.2 - err_x) - τ * (err_x * (fderiv ℝ V q₁ (0, 1)).2)| +
      |τ * err_x * (fderiv ℝ V q₁ (0, 1) - fderiv ℝ V q₀' (0, 1)).2| +
      |derivWithin m_corr I_w out₁.1 * ((out_m.1 - out₁.1) - τ * (err_x * (fderiv ℝ V q₁ (0, 1)).1))| +
      |derivWithin m_corr I_w out₁.1 * (τ * err_x * (fderiv ℝ V q₁ (0, 1) - fderiv ℝ V q₀' (0, 1)).1)| +
      |(derivWithin m_corr I_w out₁.1 - derivWithin m0 I_w x) * (τ * err_x * (fderiv ℝ V q₀' (0, 1)).1)| +
      |m_corr out_m.1 - m_corr out₁.1 - derivWithin m_corr I_w out₁.1 * (out_m.1 - out₁.1)| := by
    rw [herr_decomp]
    simp only [sub_eq_add_neg]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) le_rfl)) le_rfl)) le_rfl)) (by rw [abs_neg])))
      (by rw [abs_neg]))) (by rw [abs_neg]))) (by rw [abs_neg]))
  have hh_r2_le : h ≤ 1 := hh.2.trans hH1
  have h_rem_sum :
      (6 * B_tab^2 * K^2 * H + 4 * B_tab * K * C_init * r^2) +
      K * H^2 * B_res +
      P_c * (6 * B_tab^2 * K^2 * H + 4 * B_tab * K * C_init * r^2) +
      P_c * (K * H^2 * B_res) +
      ((P_φ + U.graphBound) * (2 * U.driftHi * h * r^2) + H^2 * B_res) * K +
      P_c * D_dx^2 * H * C_init * r^2 ≤ U.δ / 4 := by
    have ht6_le : ((P_φ + U.graphBound) * (2 * U.driftHi * h * r^2) + H^2 * B_res) * K ≤
        (P_φ + U.graphBound) * (2 * U.driftHi) * K * r^2 + H * (K * H * B_res) := by
      have hh1 : 2 * U.driftHi * h * r^2 ≤ 2 * U.driftHi * 1 * r^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_r2_le (by linarith [valid.2.2.2.2.1])) (sq_nonneg r)
      exact (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hh1 hPB0) le_rfl) hK0).trans_eq (by ring)
    have hc := hcontract_small.2
    have hh2_le1 : H^2 ≤ H := by
      calc H^2 = H * H := by ring
        _ ≤ H * 1 := mul_le_mul_of_nonneg_left hH1 hH.le
        _ = H := mul_one _
    have hKHB : K * H^2 * B_res ≤ K * H * B_res :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh2_le1 hK0) hBr0
    have hPcKHB : P_c * (K * H^2 * B_res) ≤ P_c * (K * H * B_res) :=
      mul_le_mul_of_nonneg_left hKHB hPc0
    linarith [ht6_le, hKHB, hPcKHB, hc]
  have hcomb :
      |1 - h * collarDampingCoeff J φ (Sf w) w r (x, L)| * |err_x| +
      |(out_m.2 - out₁.2 - err_x) - τ * (err_x * (fderiv ℝ V q₁ (0, 1)).2)| +
      |τ * err_x * (fderiv ℝ V q₁ (0, 1) - fderiv ℝ V q₀' (0, 1)).2| +
      |derivWithin m_corr I_w out₁.1 * ((out_m.1 - out₁.1) - τ * (err_x * (fderiv ℝ V q₁ (0, 1)).1))| +
      |derivWithin m_corr I_w out₁.1 * (τ * err_x * (fderiv ℝ V q₁ (0, 1) - fderiv ℝ V q₀' (0, 1)).1)| +
      |(derivWithin m_corr I_w out₁.1 - derivWithin m0 I_w x) * (τ * err_x * (fderiv ℝ V q₀' (0, 1)).1)| +
      |m_corr out_m.1 - m_corr out₁.1 - derivWithin m_corr I_w out₁.1 * (out_m.1 - out₁.1)| ≤
      (1 - (U.δ / 4) * h) * |err_x| := by
    have h1 := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ht0 ht2) ht3) ht4) ht5) ht6) ht7
    have hmul : _ ≤ (U.δ / 4) * (h * |err_x|) :=
      mul_le_mul_of_nonneg_right h_rem_sum (mul_nonneg hh.1.le (abs_nonneg _))
    linarith [h1, hmul]
  rw [← hm0x, ← hm0_out]
  change |err_out| ≤ _
  linarith [htri_all, ht1, hcomb]

/-- Vertical divided-height contraction along the actual physical RK branch. -/
private theorem divided_step_vertical_contraction {ρ : Radii} {n : ℕ} {J : Data ρ} {T : Table n}
    {U : Uniform} {φ : ℝ → ℝ} {Sf : Plane → ℝ} {w : Wing}
    {d d_box K B_tab H P_7 B_sf C_inc r h L x v₁ v₂ : ℝ}
    (valid : U.valid)
    (hd : 0 < d) (hK : 1 ≤ K) (hBt1 : 1 ≤ B_tab) (hH : 0 < H) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hh : h ∈ Ioc 0 H) (hP7 : 1 ≤ P_7) (hBsf : 0 ≤ B_sf) (hCinc : 1 ≤ C_inc)
    (hT_ord : orderTwo T) (hrow : A06.RowBound (oriented T w).1 B_tab)
    (hwt : ∑ i, |(oriented T w).2.1 i| ≤ B_tab)
    (hreg_V : ∀ u : Plane, ‖u‖ ≤ d → ContDiffAt ℝ ω (vector J (r^2) (r^2 * L)) u)
    (hjet_V : ∀ u : Plane, ‖u‖ ≤ d → JetBound (𝕜 := ℝ) 4 K (vector J (r^2) (r^2 * L)) u)
    (small_st : 2 * H * B_tab * K ≤ 1 / 2) (stay : 2 * H * B_tab * K ≤ d / 4)
    (hφ_reg : ∀ t, |t| ≤ 3 * U.δ → JetBound (𝕜 := ℝ) 7 P_7 φ t)
    (hSf_bd : boundedJointJet 6 B_sf Sf)
    (hdamp : U.δ / 2 ≤ collarDampingCoeff J φ Sf w r (x, L))
    (hx : x ∈ collar U.δ w) (hq0_room : ‖(x, φ x + r^2 * Sf (x, L))‖ ≤ 3 * d / 8)
    (hv₁ : |v₁ - Sf (x, L)| ≤ 1) (hv₂ : |v₂ - Sf (x, L)| ≤ 1)
    (hr_vroom : r^2 ≤ d / 8)
    (hp₁_br : branch (oriented T w) (vector J (r^2) (r^2 * L)) (ball 0 d) w.sign h (x, φ x + r^2 * v₁)
      (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v₁ (x, L)))
    (hp₂_br : branch (oriented T w) (vector J (r^2) (r^2 * L)) (ball 0 d) w.sign h (x, φ x + r^2 * v₂)
      (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v₂ (x, L)))
    (hp₂_dx : |(chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v₂ (x, L)).1 - x| ≤ C_inc * h * r^2)
    (hVamb_reg : ContDiffAt ℝ 2 (Vamb J r) ((x, φ x + r^2 * Sf (x, L)), r^2 * L))
    (hp_out_in : |(chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v₁ (x, L)).1| ≤ 3 * U.δ ∧
      |(chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v₂ (x, L)).1| ≤ 3 * U.δ)
    (h_small_dv :
      let D_p := K + 6 * B_tab^2 * K^2 * H + 8 * B_tab * K
      r^2 * (B_sf * K + 8 * B_tab * K * (1 + P_7) + K * (1 + P_7) + P_7 * C_inc * D_p * H) +
        (6 * B_tab^2 * K^2 * (1 + P_7) + 2 * P_7 * D_p^2) * h ≤ U.δ / 4 ∧
      h * ((1 + P_7) * K) ≤ 1 / 2) :
    |dividedHeight φ (r^2) (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v₁ (x, L)) -
      dividedHeight φ (r^2) (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v₂ (x, L))| ≤
      (1 - (U.δ / 4) * h) * |v₁ - v₂| := by
  let T_w := oriented T w
  let V := vector J (r^2) (r^2 * L)
  let q₀' : Plane := (x, φ x + r^2 * Sf (x, L))
  let q₁ : Plane := (x, φ x + r^2 * v₁)
  let q₂ : Plane := (x, φ x + r^2 * v₂)
  let p₁ := chartOutput T_w J φ d_box (r^2) (w.sign * h) v₁ (x, L)
  let p₂ := chartOutput T_w J φ d_box (r^2) (w.sign * h) v₂ (x, L)
  have hT_w_ord : orderTwo T_w := by
    cases w
    · exact hT_ord
    · exact (Cubic.inverse_coordinates hT_ord).1
  have hK0 : 0 ≤ K := by linarith
  have hBt0 : 0 ≤ B_tab := by linarith
  have hP0 : 0 ≤ P_7 := by linarith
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
  have hq_norm {v : ℝ} (hv : |v - Sf (x, L)| ≤ 1) : ‖(x, φ x + r^2 * v)‖ ≤ d / 2 := by
    have heq : (x, φ x + r^2 * v) = q₀' + (r^2 * (v - Sf (x, L))) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [q₀']; ring
    rw [heq]
    have hn : ‖(r^2 * (v - Sf (x, L))) • ((0 : ℝ), (1 : ℝ))‖ ≤ r^2 := by
      rw [norm_smul, Real.norm_eq_abs, show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one,
        abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_of_le_one_right (sq_nonneg r) hv)
    exact (norm_add_le ..).trans (by linarith [hq0_room, hr_vroom])
  have hq1_norm : ‖q₁‖ ≤ d / 2 := hq_norm hv₁
  have hq2_norm : ‖q₂‖ ≤ d / 2 := hq_norm hv₂
  obtain ⟨s₁⟩ := stage_path T_w V hd (by linarith : 0 ≤ 2 * H) hBt1 hK hrow
    small_st stay hV_bd hV_lip q₁ hq1_norm
  obtain ⟨s₂⟩ := stage_path T_w V hd (by linarith : 0 ≤ 2 * H) hBt1 hK hrow
    small_st stay hV_bd hV_lip q₂ hq2_norm
  have hsign1 : |w.sign| = 1 := by cases w <;> simp [Wing.sign]
  have h_2H : h ≤ 2 * H := hh.2.trans (by linarith [hH])
  have hp1_eq : p₁ = s₁.out (w.sign * h) := (s₁.branch_iff hsign1 hh.1.le h_2H p₁).mp hp₁_br
  have hp2_eq : p₂ = s₂.out (w.sign * h) := (s₂.branch_iff hsign1 hh.1.le h_2H p₂).mp hp₂_br
  let τ : ℝ := w.sign * h
  have hτ_abs : |τ| = h := by cases w <;> simp [τ, Wing.sign, abs_of_pos hh.1]
  have hτ_mem : τ ∈ Icc (-H) H := abs_le.mp (by rw [hτ_abs]; exact hh.2)
  have hpert := real_stage_vertical_perturbation hT_w_ord hd hK hBt1 hH hrow hwt
    hreg_V hjet_V small_st hq2_norm s₂ s₁ hτ_mem
  have hpert_out := hpert.2.2
  rw [← hp1_eq, ← hp2_eq, hτ_abs] at hpert_out
  let Δv : ℝ := v₁ - v₂
  have hdv_bd : |Δv| ≤ 2 := by
    have heq : Δv = (v₁ - Sf (x, L)) - (v₂ - Sf (x, L)) := by ring
    rw [heq]
    exact (abs_sub ..).trans (by linarith)
  have hq12 : q₁ - q₂ = (r^2 * Δv) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [q₁, q₂, Δv]; ring
  have hq12_norm : ‖q₁ - q₂‖ = r^2 * |Δv| := by
    rw [hq12, norm_smul, Real.norm_eq_abs, show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one,
      abs_mul, abs_of_nonneg (sq_nonneg r)]
  have hq12_smul : fderiv ℝ V q₂ (q₁ - q₂) = (r^2 * Δv) • fderiv ℝ V q₂ (0, 1) := by
    rw [hq12]; exact (fderiv ℝ V q₂).map_smul (r^2 * Δv) ((0 : ℝ), (1 : ℝ))
  rw [hq12_norm, hq12_smul] at hpert_out
  have hDf_diff : ‖fderiv ℝ V q₂ (0, 1) - fderiv ℝ V q₀' (0, 1)‖ ≤ K * r^2 := by
    have h01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have hq20 : ‖q₂ - q₀'‖ ≤ r^2 := by
      have heq : q₂ - q₀' = (r^2 * (v₂ - Sf (x, L))) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp [q₂, q₀']; ring
      rw [heq, norm_smul, Real.norm_eq_abs, show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one,
        abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact mul_le_of_le_one_right (sq_nonneg r) hv₂
    calc ‖fderiv ℝ V q₂ (0, 1) - fderiv ℝ V q₀' (0, 1)‖
        = ‖(fderiv ℝ V q₂ - fderiv ℝ V q₀') (0, 1)‖ := by simp
      _ ≤ ‖fderiv ℝ V q₂ - fderiv ℝ V q₀'‖ * ‖((0 : ℝ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * ‖q₂ - q₀'‖) * 1 := mul_le_mul (hDf_lip q₀' q₂ (hq0_room.trans (by linarith))
            (hq2_norm.trans (by linarith))) h01 (norm_nonneg _) (by positivity)
      _ ≤ K * r^2 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hq20 hK0
  have hDf_bd_q2 : ‖fderiv ℝ V q₂ (0, 1)‖ ≤ K := by
    have h01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have hfd : ‖fderiv ℝ V q₂‖ ≤ K := by
      rw [← norm_iteratedFDeriv_one]; exact (hjet_V q₂ (hq2_norm.trans (by linarith))).2 1 (by decide)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hfd h01 (norm_nonneg _) hK0).trans_eq (mul_one _))
  have hDf_bd_q0 : ‖fderiv ℝ V q₀' (0, 1)‖ ≤ K := by
    have h01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have hfd : ‖fderiv ℝ V q₀'‖ ≤ K := by
      rw [← norm_iteratedFDeriv_one]; exact (hjet_V q₀' (hq0_room.trans (by linarith))).2 1 (by decide)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hfd h01 (norm_nonneg _) hK0).trans_eq (mul_one _))
  -- Bounds on `p₁.1 - p₂.1` and quadratic Taylor remainder for `φ`
  have hr2_le1 : r^2 ≤ 1 := pow_le_one₀ hr0.le hr1
  have hr2_pos : 0 < r^2 := sq_pos_of_pos hr0
  have h1_fst := (norm_fst_le _).trans hpert_out
  simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, hq12, mul_zero, sub_zero, Real.norm_eq_abs] at h1_fst
  have hp12_dx : |p₁.1 - p₂.1| ≤ (K + 6 * B_tab^2 * K^2 * H + 8 * B_tab * K) * h * r^2 * |Δv| := by
    have htri : |p₁.1 - p₂.1| ≤ |p₁.1 - p₂.1 - τ * (r^2 * Δv * (fderiv ℝ V q₂ (0, 1)).1)| +
        |τ * (r^2 * Δv * (fderiv ℝ V q₂ (0, 1)).1)| := by
      have heq : p₁.1 - p₂.1 = (p₁.1 - p₂.1 - τ * (r^2 * Δv * (fderiv ℝ V q₂ (0, 1)).1)) +
          τ * (r^2 * Δv * (fderiv ℝ V q₂ (0, 1)).1) := by ring
      conv_lhs => rw [heq]
      exact abs_add_le (p₁.1 - p₂.1 - τ * (r^2 * Δv * (fderiv ℝ V q₂ (0, 1)).1))
        (τ * (r^2 * Δv * (fderiv ℝ V q₂ (0, 1)).1))
    have hlin : |τ * (r^2 * Δv * (fderiv ℝ V q₂ (0, 1)).1)| ≤ K * h * r^2 * |Δv| := by
      rw [abs_mul, hτ_abs, abs_mul, abs_mul, abs_of_nonneg hr2_pos.le]
      have hfd1 : |(fderiv ℝ V q₂ (0, 1)).1| ≤ K := (norm_fst_le _).trans hDf_bd_q2
      calc h * (r^2 * |Δv| * |(fderiv ℝ V q₂ (0, 1)).1|)
          ≤ h * (r^2 * |Δv| * K) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hfd1 (by positivity)) hh.1.le
        _ = K * h * r^2 * |Δv| := by ring
    have hsq1 : (r^2 * |Δv|)^2 ≤ 2 * r^2 * |Δv| := by
      calc (r^2 * |Δv|)^2 = (r^2 * |Δv|) * (r^2 * |Δv|) := by ring
        _ ≤ (1 * 2) * (r^2 * |Δv|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hr2_le1 hdv_bd (abs_nonneg _) zero_le_one) (by positivity)
        _ = 2 * r^2 * |Δv| := by ring
    have hh2_le : h^2 ≤ H * h := by
      calc h^2 = h * h := by ring
        _ ≤ H * h := mul_le_mul_of_nonneg_right hh.2 hh.1.le
    calc |p₁.1 - p₂.1| ≤ (6 * B_tab^2 * K^2 * h^2 * (r^2 * |Δv|) + 4 * B_tab * K * h * (r^2 * |Δv|)^2) +
            K * h * r^2 * |Δv| := htri.trans (add_le_add h1_fst hlin)
      _ ≤ (6 * B_tab^2 * K^2 * (H * h) * (r^2 * |Δv|) + 4 * B_tab * K * h * (2 * r^2 * |Δv|)) +
            K * h * r^2 * |Δv| := by
          refine add_le_add (add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh2_le (by positivity [hBt0, hK0])) (by positivity))
            (mul_le_mul_of_nonneg_left hsq1 (by positivity [hBt0, hK0, hh.1.le]))) le_rfl
      _ = _ := by ring
  let D_p : ℝ := K + 6 * B_tab^2 * K^2 * H + 8 * B_tab * K
  have hDp0 : 0 ≤ D_p := by positivity [hK0, hBt0, hH.le]
  have hp12_dx' : |p₁.1 - p₂.1| ≤ D_p * h * r^2 * |Δv| := hp12_dx
  -- φ derivatives on Icc (-(3 * U.δ)) (3 * U.δ)
  have hI_conv : Convex ℝ (Icc (-(3 * U.δ)) (3 * U.δ)) := convex_Icc (-(3 * U.δ)) (3 * U.δ)
  have hx_I : x ∈ Icc (-(3 * U.δ)) (3 * U.δ) := by
    have hx' := abs_le.mp (collar_coordinate_bound valid w hx)
    exact ⟨by linarith [valid.1, hx'.1], by linarith [valid.1, hx'.2]⟩
  have hp1_I : p₁.1 ∈ Icc (-(3 * U.δ)) (3 * U.δ) := abs_le.mp hp_out_in.1
  have hp2_I : p₂.1 ∈ Icc (-(3 * U.δ)) (3 * U.δ) := abs_le.mp hp_out_in.2
  have hφ_d1_bd : ∀ t ∈ Icc (-(3 * U.δ)) (3 * U.δ), |deriv φ t| ≤ P_7 := fun t ht => by
    rw [← iteratedDeriv_one]
    exact (abs_iteratedDeriv_le_norm_iteratedFDeriv 1 t).trans ((hφ_reg t (abs_le.mpr ht)).2 1 (by decide))
  have hφ_d1_lip : ∀ a ∈ Icc (-(3 * U.δ)) (3 * U.δ), ∀ b ∈ Icc (-(3 * U.δ)) (3 * U.δ),
      ‖ContinuousLinearMap.toSpanSingleton ℝ (deriv φ b) -
        ContinuousLinearMap.toSpanSingleton ℝ (deriv φ a)‖ ≤ P_7 * ‖b - a‖ := fun a ha b hb => by
    have eq_clm : ContinuousLinearMap.toSpanSingleton ℝ (deriv φ b) -
        ContinuousLinearMap.toSpanSingleton ℝ (deriv φ a) =
        ContinuousLinearMap.toSpanSingleton ℝ (deriv φ b - deriv φ a) := by
      ext; simp [ContinuousLinearMap.toSpanSingleton_apply]
    rw [eq_clm, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, Real.norm_eq_abs]
    have h_f2 : ∀ t ∈ Icc (-(3 * U.δ)) (3 * U.δ),
        DifferentiableWithinAt ℝ (deriv φ) (Icc (-(3 * U.δ)) (3 * U.δ)) t ∧
        |derivWithin (deriv φ) (Icc (-(3 * U.δ)) (3 * U.δ)) t| ≤ P_7 := fun t ht => by
      have hjt := hφ_reg t (abs_le.mpr ht)
      have hc2 : ContDiffAt ℝ 2 φ t := hjt.regular.of_le (by decide)
      have hda : DifferentiableAt ℝ (deriv φ) t := by
        rw [show deriv φ = fun u => fderiv ℝ φ u 1 from funext fun u => by
          rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]]
        exact (ContinuousLinearMap.apply ℝ ℝ 1).differentiableAt.comp t
          ((hc2.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
      refine ⟨hda.differentiableWithinAt, ?_⟩
      rw [hda.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (by linarith [valid.1] : -(3 * U.δ) < 3 * U.δ) t ht)]
      have h2 : deriv (deriv φ) t = iteratedDeriv 2 φ t := by rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [h2]
      exact (abs_iteratedDeriv_le_norm_iteratedFDeriv 2 t).trans (hjt.2 2 (by decide))
    exact hI_conv.norm_image_sub_le_of_norm_derivWithin_le
      (fun t ht => (h_f2 t ht).1) (fun t ht => (h_f2 t ht).2) ha hb
  have hφ_quad : |φ p₁.1 - φ p₂.1 - deriv φ p₂.1 * (p₁.1 - p₂.1)| ≤ P_7 * |p₁.1 - p₂.1|^2 := by
    have hrem := NumericRoot.vector_quadratic_remainder hI_conv hP0
      (D := fun t => ContinuousLinearMap.toSpanSingleton ℝ (deriv φ t))
      (fun t ht => ((hφ_reg t (abs_le.mpr ht)).regular.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt)
      hφ_d1_lip hp2_I hp1_I
    rw [mul_comm (deriv φ p₂.1)]
    simpa only [Real.norm_eq_abs, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using hrem
  have hφ_slope_diff : |deriv φ p₂.1 - deriv φ x| ≤ P_7 * |p₂.1 - x| := by
    have h := hφ_d1_lip x hx_I p₂.1 hp2_I
    have eq_clm : ContinuousLinearMap.toSpanSingleton ℝ (deriv φ p₂.1) -
        ContinuousLinearMap.toSpanSingleton ℝ (deriv φ x) =
        ContinuousLinearMap.toSpanSingleton ℝ (deriv φ p₂.1 - deriv φ x) := by
      ext; simp [ContinuousLinearMap.toSpanSingleton_apply]
    rw [eq_clm, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h
  have h_quad_r2 : |φ p₁.1 - φ p₂.1 - deriv φ p₂.1 * (p₁.1 - p₂.1)| ≤
      (2 * P_7 * D_p^2 * h) * h * r^2 * |Δv| := by
    have hsq : |p₁.1 - p₂.1|^2 ≤ (D_p * h * r^2 * |Δv|) * (D_p * h * 1 * 2) := by
      have h2 : |p₁.1 - p₂.1| ≤ D_p * h * 1 * 2 :=
        hp12_dx'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hr2_le1 (by positivity [hDp0, hh.1.le])) hdv_bd
          (abs_nonneg _) (by positivity [hDp0, hh.1.le]))
      calc |p₁.1 - p₂.1|^2 = |p₁.1 - p₂.1| * |p₁.1 - p₂.1| := by ring
        _ ≤ (D_p * h * r^2 * |Δv|) * (D_p * h * 1 * 2) :=
            mul_le_mul hp12_dx' h2 (abs_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hDp0 hh.1.le) hr2_pos.le) (abs_nonneg _))
    exact hφ_quad.trans ((mul_le_mul_of_nonneg_left hsq hP0).trans_eq (by ring))
  -- Stage bounds for `p₁.2 - p₂.2`
  have h1_snd := (norm_snd_le _).trans hpert_out
  simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, Real.norm_eq_abs, show q₁.2 - q₂.2 = r^2 * Δv from by
    simp [q₁, q₂, Δv]; ring] at h1_snd
  have h_stage_rem : 6 * B_tab^2 * K^2 * h^2 * (r^2 * |Δv|) + 4 * B_tab * K * h * (r^2 * |Δv|)^2 ≤
      (6 * B_tab^2 * K^2 * h + 8 * B_tab * K * r^2) * h * r^2 * |Δv| := by
    have hsq1 : (r^2 * |Δv|)^2 ≤ 2 * r^2 * r^2 * |Δv| := by
      calc (r^2 * |Δv|)^2 = (r^2 * |Δv|) * (r^2 * |Δv|) := by ring
        _ ≤ (2 * r^2) * (r^2 * |Δv|) :=
            mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hdv_bd hr2_pos.le]) (by positivity)
        _ = 2 * r^2 * r^2 * |Δv| := by ring
    calc 6 * B_tab^2 * K^2 * h^2 * (r^2 * |Δv|) + 4 * B_tab * K * h * (r^2 * |Δv|)^2
        ≤ 6 * B_tab^2 * K^2 * h^2 * (r^2 * |Δv|) + 4 * B_tab * K * h * (2 * r^2 * r^2 * |Δv|) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq1 (by positivity [hBt0, hK0, hh.1.le]))
      _ = _ := by ring
  have hr2_Δv : ∀ a : ℝ, τ * (r^2 * Δv * a) = τ * r^2 * Δv * a := fun a => by ring
  -- Difference in `fderiv ℝ V q₂ (0, 1)` vs `fderiv ℝ V q₀' (0, 1)`
  have h_lin_snd : |p₁.2 - p₂.2 - r^2 * Δv - τ * (r^2 * Δv * (fderiv ℝ V q₀' (0, 1)).2)| ≤
      (6 * B_tab^2 * K^2 * h + 8 * B_tab * K * r^2 + K * r^2) * h * r^2 * |Δv| := by
    have heq : p₁.2 - p₂.2 - r^2 * Δv - τ * (r^2 * Δv * (fderiv ℝ V q₀' (0, 1)).2) =
        (p₁.2 - p₂.2 - r^2 * Δv - τ * (r^2 * Δv * (fderiv ℝ V q₂ (0, 1)).2)) +
          τ * r^2 * Δv * (fderiv ℝ V q₂ (0, 1) - fderiv ℝ V q₀' (0, 1)).2 := by
      simp only [Prod.snd_sub]; ring
    have h2 : |τ * r^2 * Δv * (fderiv ℝ V q₂ (0, 1) - fderiv ℝ V q₀' (0, 1)).2| ≤ K * r^2 * h * r^2 * |Δv| := by
      rw [abs_mul, abs_mul, abs_mul, hτ_abs, abs_of_nonneg hr2_pos.le]
      have hd2 := (norm_snd_le _).trans hDf_diff
      calc h * r^2 * |Δv| * |(fderiv ℝ V q₂ (0, 1) - fderiv ℝ V q₀' (0, 1)).2|
          ≤ h * r^2 * |Δv| * (K * r^2) :=
            mul_le_mul_of_nonneg_left hd2 (mul_nonneg (mul_nonneg hh.1.le hr2_pos.le) (abs_nonneg _))
        _ = K * r^2 * h * r^2 * |Δv| := by ring
    rw [heq]
    calc |p₁.2 - p₂.2 - r^2 * Δv - τ * (r^2 * Δv * (fderiv ℝ V q₂ (0, 1)).2) +
            τ * r^2 * Δv * (fderiv ℝ V q₂ (0, 1) - fderiv ℝ V q₀' (0, 1)).2|
        ≤ |p₁.2 - p₂.2 - r^2 * Δv - τ * (r^2 * Δv * (fderiv ℝ V q₂ (0, 1)).2)| +
            |τ * r^2 * Δv * (fderiv ℝ V q₂ (0, 1) - fderiv ℝ V q₀' (0, 1)).2| := abs_add_le _ _
      _ ≤ (6 * B_tab^2 * K^2 * h + 8 * B_tab * K * r^2) * h * r^2 * |Δv| + K * r^2 * h * r^2 * |Δv| :=
          add_le_add (h1_snd.trans h_stage_rem) h2
      _ = _ := by ring
  have h_lin_fst : |deriv φ x * (p₁.1 - p₂.1) - deriv φ x * (τ * (r^2 * Δv * (fderiv ℝ V q₀' (0, 1)).1))| ≤
      P_7 * (6 * B_tab^2 * K^2 * h + 8 * B_tab * K * r^2 + K * r^2) * h * r^2 * |Δv| := by
    have heq : deriv φ x * (p₁.1 - p₂.1) - deriv φ x * (τ * (r^2 * Δv * (fderiv ℝ V q₀' (0, 1)).1)) =
        deriv φ x * ((p₁.1 - p₂.1 - τ * (r^2 * Δv * (fderiv ℝ V q₂ (0, 1)).1)) +
          τ * r^2 * Δv * (fderiv ℝ V q₂ (0, 1) - fderiv ℝ V q₀' (0, 1)).1) := by
      simp only [Prod.fst_sub]; ring
    have h2 : |τ * r^2 * Δv * (fderiv ℝ V q₂ (0, 1) - fderiv ℝ V q₀' (0, 1)).1| ≤ K * r^2 * h * r^2 * |Δv| := by
      rw [abs_mul, abs_mul, abs_mul, hτ_abs, abs_of_nonneg hr2_pos.le]
      have hd1 := (norm_fst_le _).trans hDf_diff
      calc h * r^2 * |Δv| * |(fderiv ℝ V q₂ (0, 1) - fderiv ℝ V q₀' (0, 1)).1|
          ≤ h * r^2 * |Δv| * (K * r^2) :=
            mul_le_mul_of_nonneg_left hd1 (mul_nonneg (mul_nonneg hh.1.le hr2_pos.le) (abs_nonneg _))
        _ = K * r^2 * h * r^2 * |Δv| := by ring
    rw [heq, abs_mul]
    calc |deriv φ x| * |(p₁.1 - p₂.1 - τ * (r^2 * Δv * (fderiv ℝ V q₂ (0, 1)).1)) +
            τ * r^2 * Δv * (fderiv ℝ V q₂ (0, 1) - fderiv ℝ V q₀' (0, 1)).1|
        ≤ P_7 * ((6 * B_tab^2 * K^2 * h + 8 * B_tab * K * r^2) * h * r^2 * |Δv| + K * r^2 * h * r^2 * |Δv|) :=
          mul_le_mul (hφ_d1_bd x hx_I) ((abs_add_le _ _).trans (add_le_add (h1_fst.trans h_stage_rem) h2))
            (abs_nonneg _) hP0
      _ = _ := by ring
  have h_slope_rem : |(deriv φ p₂.1 - deriv φ x) * (p₁.1 - p₂.1)| ≤
      (P_7 * C_inc * D_p * H * r^2) * h * r^2 * |Δv| := by
    rw [abs_mul]
    have hs1 : |deriv φ p₂.1 - deriv φ x| ≤ P_7 * C_inc * H * r^2 := by
      calc |deriv φ p₂.1 - deriv φ x| ≤ P_7 * |p₂.1 - x| := hφ_slope_diff
        _ ≤ P_7 * (C_inc * h * r^2) := mul_le_mul_of_nonneg_left hp₂_dx hP0
        _ ≤ P_7 * (C_inc * H * r^2) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh.2 (by positivity [hCinc])) hr2_pos.le) hP0
        _ = _ := by ring
    calc |deriv φ p₂.1 - deriv φ x| * |p₁.1 - p₂.1|
        ≤ (P_7 * C_inc * H * r^2) * (D_p * h * r^2 * |Δv|) :=
          mul_le_mul hs1 hp12_dx' (abs_nonneg _) (by positivity [hP0, hCinc, hH.le])
      _ = _ := by ring
  -- Combine into `(P₁ - P₂) - (1 - h * damp_φ) * Δv`
  let damp_φ : ℝ := w.sign * (deriv φ x * (fderiv ℝ V q₀' (0, 1)).1 - (fderiv ℝ V q₀' (0, 1)).2)
  have h_decomp : (dividedHeight φ (r^2) p₁ - dividedHeight φ (r^2) p₂) - (1 - h * damp_φ) * Δv =
      ((p₁.2 - p₂.2 - r^2 * Δv - τ * (r^2 * Δv * (fderiv ℝ V q₀' (0, 1)).2)) -
        (φ p₁.1 - φ p₂.1 - deriv φ p₂.1 * (p₁.1 - p₂.1)) -
        (deriv φ p₂.1 - deriv φ x) * (p₁.1 - p₂.1) -
        (deriv φ x * (p₁.1 - p₂.1) - deriv φ x * (τ * (r^2 * Δv * (fderiv ℝ V q₀' (0, 1)).1)))) / r^2 := by
    dsimp [dividedHeight, damp_φ, τ]
    field_simp [hr2_pos.ne']
    ring
  have h_err_tot : |(dividedHeight φ (r^2) p₁ - dividedHeight φ (r^2) p₂) - (1 - h * damp_φ) * Δv| ≤
      ((6 * B_tab^2 * K^2 * (1 + P_7) + 2 * P_7 * D_p^2) * h +
        (8 * B_tab * K * (1 + P_7) + K * (1 + P_7) + P_7 * C_inc * D_p * H) * r^2) * h * |Δv| := by
    rw [h_decomp, abs_div, abs_of_pos hr2_pos, div_le_iff₀ hr2_pos]
    have htri := (abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h_lin_snd h_quad_r2)) h_slope_rem))
      h_lin_fst)
    linarith [htri]
  -- Bound `damp_φ` below using `collarDampingCoeff` and above using `P_7, K`
  have hvd_eq : collarVerticalDeriv J φ Sf r (x, L) = fderiv ℝ V q₀' (0, 1) := by
    have df := (hVamb_reg.differentiableAt (by decide)).hasFDerivAt
    have harg_line : HasFDerivAt (fun v : Plane => (v, r^2 * L))
        (ContinuousLinearMap.inl ℝ Plane ℝ) q₀' :=
      (hasFDerivAt_id q₀').prodMk (hasFDerivAt_const (r^2 * L) q₀')
    have hV_eq : V = (Vamb J r) ∘ (fun v => (v, r^2 * L)) := funext fun _ => rfl
    change fderiv ℝ (Vamb J r) (q₀', r^2 * L) ((0, 1), 0) = fderiv ℝ V q₀' (0, 1)
    rw [hV_eq, (df.comp q₀' harg_line).fderiv]
    rfl
  have hdamp_eq : collarDampingCoeff J φ Sf w r (x, L) =
      damp_φ + w.sign * r^2 * fderiv ℝ Sf (x, L) (1, 0) * (fderiv ℝ V q₀' (0, 1)).1 := by
    dsimp [collarDampingCoeff, collarGraphSlope, damp_φ]
    rw [hvd_eq]
    ring
  have hsign1' : |w.sign| = 1 := by cases w <;> simp [Wing.sign]
  have h_sf_rem : |w.sign * r^2 * fderiv ℝ Sf (x, L) (1, 0) * (fderiv ℝ V q₀' (0, 1)).1| ≤ r^2 * B_sf * K := by
    have h10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have hSf1 : |fderiv ℝ Sf (x, L) (1, 0)| ≤ B_sf := by
      have hfd : ‖fderiv ℝ Sf (x, L)‖ ≤ B_sf := by
        rw [← norm_iteratedFDeriv_one]; exact hSf_bd.2 (x, L) 1 (by decide)
      exact (Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul hfd h10 (norm_nonneg _) hBsf).trans_eq (mul_one _))
    have hV1 : |(fderiv ℝ V q₀' (0, 1)).1| ≤ K := (norm_fst_le _).trans hDf_bd_q0
    rw [abs_mul, abs_mul, abs_mul, hsign1', one_mul, abs_of_nonneg hr2_pos.le]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hSf1 hr2_pos.le) hV1 (abs_nonneg _) (by positivity [hBsf])
  have hdamp_lo : U.δ / 2 - r^2 * B_sf * K ≤ damp_φ := by
    have h1 := (abs_le.mp h_sf_rem).2
    linarith [hdamp, hdamp_eq]
  have hdamp_hi : damp_φ ≤ (1 + P_7) * K := by
    dsimp [damp_φ]
    have h1 : |w.sign * (deriv φ x * (fderiv ℝ V q₀' (0, 1)).1 - (fderiv ℝ V q₀' (0, 1)).2)| ≤ (1 + P_7) * K := by
      rw [abs_mul, hsign1', one_mul]
      calc |deriv φ x * (fderiv ℝ V q₀' (0, 1)).1 - (fderiv ℝ V q₀' (0, 1)).2|
          ≤ |deriv φ x| * |(fderiv ℝ V q₀' (0, 1)).1| + |(fderiv ℝ V q₀' (0, 1)).2| := by
            simpa [abs_mul] using abs_sub (deriv φ x * (fderiv ℝ V q₀' (0, 1)).1) (fderiv ℝ V q₀' (0, 1)).2
        _ ≤ P_7 * K + K := add_le_add (mul_le_mul (hφ_d1_bd x hx_I) ((norm_fst_le _).trans hDf_bd_q0)
            (abs_nonneg _) hP0) ((norm_snd_le _).trans hDf_bd_q0)
        _ = (1 + P_7) * K := by ring
    exact (le_abs_self _).trans h1
  have hfac_nn : 0 ≤ 1 - h * damp_φ := by
    have h1 : h * damp_φ ≤ h * ((1 + P_7) * K) := mul_le_mul_of_nonneg_left hdamp_hi hh.1.le
    linarith [h_small_dv.2]
  have htri_out : |dividedHeight φ (r^2) p₁ - dividedHeight φ (r^2) p₂| ≤
      |1 - h * damp_φ| * |Δv| +
      |(dividedHeight φ (r^2) p₁ - dividedHeight φ (r^2) p₂) - (1 - h * damp_φ) * Δv| := by
    have heq : dividedHeight φ (r^2) p₁ - dividedHeight φ (r^2) p₂ =
        (1 - h * damp_φ) * Δv +
          ((dividedHeight φ (r^2) p₁ - dividedHeight φ (r^2) p₂) - (1 - h * damp_φ) * Δv) := by ring
    calc |dividedHeight φ (r^2) p₁ - dividedHeight φ (r^2) p₂|
        = |(1 - h * damp_φ) * Δv +
            ((dividedHeight φ (r^2) p₁ - dividedHeight φ (r^2) p₂) - (1 - h * damp_φ) * Δv)| := by
          conv_lhs => rw [heq]
      _ ≤ |(1 - h * damp_φ) * Δv| +
            |(dividedHeight φ (r^2) p₁ - dividedHeight φ (r^2) p₂) - (1 - h * damp_φ) * Δv| := abs_add_le _ _
      _ = |1 - h * damp_φ| * |Δv| +
            |(dividedHeight φ (r^2) p₁ - dividedHeight φ (r^2) p₂) - (1 - h * damp_φ) * Δv| := by rw [abs_mul]
  have h_coef_bd : (1 - h * damp_φ) +
      ((6 * B_tab^2 * K^2 * (1 + P_7) + 2 * P_7 * D_p^2) * h +
        (8 * B_tab * K * (1 + P_7) + K * (1 + P_7) + P_7 * C_inc * D_p * H) * r^2) * h ≤
      1 - (U.δ / 4) * h := by
    have hsub1 := h_small_dv.1
    have hmul : ((6 * B_tab^2 * K^2 * (1 + P_7) + 2 * P_7 * D_p^2) * h +
        (r^2 * (8 * B_tab * K * (1 + P_7) + K * (1 + P_7) + P_7 * C_inc * D_p * H))) * h ≤
        (U.δ / 4 - r^2 * (B_sf * K)) * h :=
      mul_le_mul_of_nonneg_right (by linarith [hsub1]) hh.1.le
    have hmul2 : h * (U.δ / 2 - r^2 * B_sf * K) ≤ h * damp_φ :=
      mul_le_mul_of_nonneg_left hdamp_lo hh.1.le
    linarith
  have hcomb : (1 - h * damp_φ) * |Δv| +
      ((6 * B_tab^2 * K^2 * (1 + P_7) + 2 * P_7 * D_p^2) * h +
        (8 * B_tab * K * (1 + P_7) + K * (1 + P_7) + P_7 * C_inc * D_p * H) * r^2) * h * |Δv| ≤
      (1 - (U.δ / 4) * h) * |Δv| := by
    calc (1 - h * damp_φ) * |Δv| +
          ((6 * B_tab^2 * K^2 * (1 + P_7) + 2 * P_7 * D_p^2) * h +
            (8 * B_tab * K * (1 + P_7) + K * (1 + P_7) + P_7 * C_inc * D_p * H) * r^2) * h * |Δv|
        = ((1 - h * damp_φ) +
            ((6 * B_tab^2 * K^2 * (1 + P_7) + 2 * P_7 * D_p^2) * h +
              (8 * B_tab * K * (1 + P_7) + K * (1 + P_7) + P_7 * C_inc * D_p * H) * r^2) * h) * |Δv| := by ring
      _ ≤ (1 - (U.δ / 4) * h) * |Δv| := mul_le_mul_of_nonneg_right h_coef_bd (abs_nonneg _)
  rw [abs_of_nonneg hfac_nn] at htri_out
  exact htri_out.trans ((add_le_add le_rfl h_err_tot).trans hcomb)

/-- Packaging the divided-height map `(E, P)` and its uniform contraction, Lipschitz, drift,
and corrected-defect bounds on a wing collar `uIcc a b` at fixed `(J, T₀, r, h, w, L)`. -/
structure DividedStepData (w : Wing) (a b r h ρ_v γ C_inc B_sf B_res C_corr U_lo U_hi : ℝ)
    (Sf_x U_x : ℝ → ℝ) (E P : ℝ → ℝ → ℝ) : Prop where
  hr0 : 0 < r
  hr1 : r ≤ 1
  hh0 : 0 < h
  hρ0 : 0 < ρ_v
  hρ1 : ρ_v ≤ 1 / 2
  hγ0 : 0 < γ
  hγh : γ * h ≤ 1 / 2
  hCinc : 1 ≤ C_inc
  hBsf : 0 ≤ B_sf
  hBres : 0 ≤ B_res
  hCcorr : 0 ≤ C_corr
  hlo : 0 < U_lo
  hhi : U_lo ≤ U_hi
  ab_ord : 0 < w.sign * (b - a)
  hSf_bd : ∀ x ∈ uIcc a b, |Sf_x x| ≤ B_sf
  hSf_lip : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, |Sf_x x - Sf_x y| ≤ B_sf * |x - y|
  hUx_bd : ∀ x ∈ uIcc a b, |U_x x| ≤ B_res
  hUx_lip : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, |U_x x - U_x y| ≤ B_res * |x - y|
  E_lip : ∀ x₁ ∈ uIcc a b, ∀ x₂ ∈ uIcc a b, ∀ v₁ v₂,
    |v₁| ≤ B_sf + 1 → |v₂| ≤ B_sf + 1 →
    |(E x₁ v₁ - x₁) - (E x₂ v₂ - x₂)| ≤ C_inc * h * r^2 * (|x₁ - x₂| + |v₁ - v₂|)
  P_x_lip : ∀ x₁ ∈ uIcc a b, ∀ x₂ ∈ uIcc a b, ∀ v,
    |v| ≤ B_sf + 1 →
    |P x₁ v - P x₂ v| ≤ C_inc * h * |x₁ - x₂|
  P_v_lower : ∀ x ∈ uIcc a b, ∀ v₁ v₂,
    |v₁| ≤ B_sf + 1 → |v₂| ≤ B_sf + 1 →
    (1 / 2) * |v₁ - v₂| ≤ |P x v₁ - P x v₂|
  P_v_contract : ∀ x ∈ uIcc a b, ∀ v₁ v₂,
    |v₁ - Sf_x x| ≤ 1 → |v₂ - Sf_x x| ≤ 1 →
    |P x v₁ - P x v₂| ≤ (1 - γ * h) * |v₁ - v₂|
  drift : ∀ x ∈ uIcc a b, ∀ v, |v - Sf_x x| ≤ ρ_v →
    (U_lo / 2) * h * r^2 ≤ w.sign * (E x v - x) ∧ w.sign * (E x v - x) ≤ 2 * U_hi * h * r^2
  x1_in : E a (Sf_x a + h^2 * r^2 * U_x a) ∈ uIcc a b
  point_contract : ∀ x ∈ uIcc a b, ∀ v,
    |v - Sf_x x| ≤ ρ_v → E x v ∈ uIcc a b →
    let w_corr := fun u => Sf_x u + h^2 * r^2 * U_x u
    |r^2 * (P x v - w_corr (E x v))| ≤ (1 - γ * h) * |r^2 * (v - w_corr x)| + C_corr * h^4 * r^4

end DividedStepBounds

section PushforwardEngine

/-- Inner endpoint of `collar δ w` (`±δ/2`). -/
def innerCollarEnd (δ : ℝ) (w : Wing) : ℝ :=
  match w with
  | .attracting => -δ / 2
  | .repelling => δ / 2

private theorem uIcc_eq_of_wing {U : Uniform} (valid : U.valid) (w : Wing) :
    uIcc (outerCollarEnd U.δ w) (innerCollarEnd U.δ w) = collar U.δ w := by
  cases w with
  | attracting =>
    simp only [outerCollarEnd, innerCollarEnd, collar]
    exact uIcc_of_le (by linarith [valid.1])
  | repelling =>
    simp only [outerCollarEnd, innerCollarEnd, collar]
    exact uIcc_of_ge (by linarith [valid.1])

private theorem uIcc_sub_of_wing_ord {w : Wing} {a b x y : ℝ}
    (hab : 0 ≤ w.sign * (b - a)) (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) (hxy : 0 ≤ w.sign * (y - x)) :
    uIcc x y ⊆ uIcc a b := by
  cases w with
  | attracting =>
    simp only [Wing.sign, one_mul] at hab hxy
    have hab' : a ≤ b := by linarith
    have hxy' : x ≤ y := by linarith
    rw [uIcc_of_le hab'] at hx hy ⊢
    rw [uIcc_of_le hxy']
    exact Icc_subset_Icc hx.1 hy.2
  | repelling =>
    simp only [Wing.sign, neg_one_mul] at hab hxy
    have hab' : b ≤ a := by linarith
    have hxy' : y ≤ x := by linarith
    rw [uIcc_of_ge hab'] at hx hy ⊢
    rw [uIcc_of_ge hxy']
    exact Icc_subset_Icc hy.1 hx.2

private theorem strict_mono_bijection_uIcc {w : Wing} {a b : ℝ}
    (hab : 0 ≤ w.sign * (b - a)) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (uIcc a b))
    (hmono : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, 0 ≤ w.sign * (y - x) →
      (1 / 2) * (w.sign * (y - x)) ≤ w.sign * (f y - f x)) :
    0 ≤ w.sign * (f b - f a) ∧
    ∀ z ∈ uIcc (f a) (f b), ∃! u ∈ uIcc a b, f u = z := by
  have hfb := hmono a left_mem_uIcc b right_mem_uIcc hab
  have hord : 0 ≤ w.sign * (f b - f a) := (mul_nonneg (by norm_num) hab).trans hfb
  refine ⟨hord, fun z hz => ?_⟩
  have hex : ∃ u ∈ uIcc a b, f u = z := intermediate_value_uIcc hcont hz
  obtain ⟨u, hu, rfl⟩ := hex
  refine ⟨u, ⟨hu, rfl⟩, fun u' ⟨hu', heq⟩ => ?_⟩
  cases w with
  | attracting =>
    simp only [Wing.sign, one_mul] at hab hmono
    rcases le_total u u' with h1 | h1
    · have hm := hmono u hu u' hu' (sub_nonneg.mpr h1)
      linarith
    · have hm := hmono u' hu' u hu (sub_nonneg.mpr h1)
      linarith
  | repelling =>
    simp only [Wing.sign, neg_one_mul] at hab hmono
    rcases le_total u u' with h1 | h1
    · have hm := hmono u' hu' u hu (by linarith)
      linarith
    · have hm := hmono u hu u' hu' (by linarith)
      linarith

/-- Inductive partial invariant graph on `uIcc a c ⊆ uIcc a b` anchored at outer boundary `a`. -/
structure CollarPartial (w : Wing) (a b x₁ ρ_v ℓ B_err r h : ℝ)
    (Sf_x w_corr : ℝ → ℝ) (E P : ℝ → ℝ → ℝ) where
  c_prev : ℝ
  c : ℝ
  g : ℝ → ℝ
  hc_prev_in : c_prev ∈ uIcc a b
  hc_in : c ∈ uIcc a b
  hc_step : 0 < w.sign * (c - c_prev)
  hc_a_prev : 0 ≤ w.sign * (c_prev - a)
  hc_cover : E c_prev (g c_prev) = c ∨ c = b
  hsub : uIcc a c ⊆ uIcc a b
  hg_lip : ∀ x ∈ uIcc a c, ∀ y ∈ uIcc a c, |g x - g y| ≤ ℓ * |x - y|
  hg_err : ∀ x ∈ uIcc a c, |r^2 * (g x - w_corr x)| ≤ B_err
  hg_tube : ∀ x ∈ uIcc a c, |g x - Sf_x x| ≤ ρ_v
  hg_fwd : ∀ u ∈ uIcc a c, E u (g u) ∈ uIcc a c → g (E u (g u)) = P u (g u)
  hg_pre : x₁ ∈ uIcc a c ∧
    ∀ x ∈ uIcc x₁ c, ∃ u ∈ uIcc a c, E u (g u) = x ∧ P u (g u) = g x

/-- First-strip inverse exclusion: no preimage `(pre_x, pre_v)` inside `collar × ρ_v`-tube can map
under `(E, P)` to `(x, g₀ x)` for `x ∈ uIcc a x₁ \ {x₁}`. -/
private theorem first_strip_inverse_exclusion
    {w : Wing} {a b r h ρ_v γ C_inc B_sf B_res C_corr U_lo U_hi ℓ : ℝ}
    {Sf_x U_x : ℝ → ℝ} {E P : ℝ → ℝ → ℝ}
    (hsd : DividedStepData w a b r h ρ_v γ C_inc B_sf B_res C_corr U_lo U_hi Sf_x U_x E P)
    (hℓ0 : 0 ≤ ℓ)
    (h_small_inv : C_inc * h * r^2 * (1 + 2 * C_inc * h + 2 * ℓ) ≤ 1 / 2)
    (h_tube_w0 : |h^2 * r^2 * U_x a| ≤ ρ_v)
    {g₀ : ℝ → ℝ}
    (hg0_lip : ∀ x ∈ uIcc a (E a (Sf_x a + h^2 * r^2 * U_x a)),
      ∀ y ∈ uIcc a (E a (Sf_x a + h^2 * r^2 * U_x a)), |g₀ x - g₀ y| ≤ ℓ * |x - y|)
    (hg0_x1 : g₀ (E a (Sf_x a + h^2 * r^2 * U_x a)) = P a (Sf_x a + h^2 * r^2 * U_x a))
    {x pre_x pre_v : ℝ}
    (hx : x ∈ uIcc a (E a (Sf_x a + h^2 * r^2 * U_x a)))
    (hne : x ≠ E a (Sf_x a + h^2 * r^2 * U_x a))
    (hpre_x : pre_x ∈ uIcc a b) (hpre_v : |pre_v - Sf_x pre_x| ≤ ρ_v)
    (hE_eq : E pre_x pre_v = x) (hP_eq : P pre_x pre_v = g₀ x) : False := by
  let w0 := Sf_x a + h^2 * r^2 * U_x a
  let x₁ := E a w0
  have hw0_tube : |w0 - Sf_x a| ≤ ρ_v := by simpa [w0] using h_tube_w0
  have hw0_abs : |w0| ≤ B_sf + 1 := by
    have ha_bd := abs_le.mp (hsd.hSf_bd a left_mem_uIcc)
    have ht_bd := abs_le.mp (hw0_tube.trans hsd.hρ1)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hprev_abs : |pre_v| ≤ B_sf + 1 := by
    have hpb := abs_le.mp (hsd.hSf_bd pre_x hpre_x)
    have htp := abs_le.mp (hpre_v.trans hsd.hρ1)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hx1_drift : 0 < w.sign * (x₁ - a) := by
    have hdr := (hsd.drift a left_mem_uIcc w0 hw0_tube).1
    have hpos : 0 < (U_lo / 2) * h * r^2 := mul_pos (mul_pos (half_pos hsd.hlo) hsd.hh0) (sq_pos_of_pos hsd.hr0)
    linarith
  have hv_bd : (1 / 2) * |w0 - pre_v| ≤ |P a w0 - P a pre_v| :=
    hsd.P_v_lower a left_mem_uIcc w0 pre_v hw0_abs hprev_abs
  have hP_lip : |P pre_x pre_v - P a pre_v| ≤ C_inc * h * |pre_x - a| :=
    hsd.P_x_lip pre_x hpre_x a left_mem_uIcc pre_v hprev_abs
  have hg_diff : |g₀ x₁ - g₀ x| ≤ ℓ * |x₁ - x| := hg0_lip x₁ right_mem_uIcc x hx
  have hv_est : |w0 - pre_v| ≤ 2 * ℓ * |x₁ - x| + 2 * C_inc * h * |pre_x - a| := by
    have htri : |P a w0 - P a pre_v| ≤ |P a w0 - P pre_x pre_v| + |P pre_x pre_v - P a pre_v| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (P a w0 - P pre_x pre_v) (P pre_x pre_v - P a pre_v)
    have hx1_eq : P a w0 = g₀ x₁ := hg0_x1.symm
    have hx0_eq : P pre_x pre_v = g₀ x := hP_eq
    rw [hx1_eq, hx0_eq] at htri
    rw [hx1_eq] at hv_bd
    rw [hx0_eq] at hP_lip
    linarith [hv_bd, htri, hP_lip, hg_diff]
  have hE_diff : |(x₁ - x) - (a - pre_x)| ≤
      C_inc * h * r^2 * (|a - pre_x| + |w0 - pre_v|) := by
    have h := hsd.E_lip a left_mem_uIcc pre_x hpre_x w0 pre_v hw0_abs hprev_abs
    have heq : (x₁ - x) - (a - pre_x) = (E a w0 - a) - (E pre_x pre_v - pre_x) := by
      simp only [x₁, hE_eq]; ring
    rw [heq]
    exact h
  have hsign_eq : |(x₁ - x) - (a - pre_x)| = |x₁ - x| + |pre_x - a| ∧ 0 < |x₁ - x| + |pre_x - a| := by
    have hx_sub_pos : 0 < w.sign * (x₁ - x) := by
      cases w with
      | attracting =>
        simp only [Wing.sign, one_mul] at hx1_drift ⊢
        rw [uIcc_of_le (by linarith)] at hx
        exact sub_pos.mpr (lt_of_le_of_ne hx.2 hne)
      | repelling =>
        simp only [Wing.sign, neg_one_mul] at hx1_drift ⊢
        rw [uIcc_of_ge (by linarith)] at hx
        have hlt : x₁ < x := lt_of_le_of_ne hx.1 hne.symm
        linarith
    have hpre_sub_nn : 0 ≤ w.sign * (pre_x - a) := by
      have hab_ord := hsd.ab_ord
      cases w with
      | attracting =>
        simp only [Wing.sign, one_mul] at hab_ord ⊢
        rw [uIcc_of_le (by linarith)] at hpre_x
        linarith [hpre_x.1]
      | repelling =>
        simp only [Wing.sign, neg_one_mul] at hab_ord ⊢
        rw [uIcc_of_ge (by linarith)] at hpre_x
        linarith [hpre_x.2]
    have hs1 : |w.sign * (x₁ - x)| = |x₁ - x| := by
      rw [abs_mul, show |w.sign| = 1 by cases w <;> simp [Wing.sign], one_mul]
    have hs2 : |w.sign * (pre_x - a)| = |pre_x - a| := by
      rw [abs_mul, show |w.sign| = 1 by cases w <;> simp [Wing.sign], one_mul]
    have hs_sum : |w.sign * ((x₁ - x) - (a - pre_x))| = |(x₁ - x) - (a - pre_x)| := by
      rw [abs_mul, show |w.sign| = 1 by cases w <;> simp [Wing.sign], one_mul]
    have heq_alg : w.sign * ((x₁ - x) - (a - pre_x)) = w.sign * (x₁ - x) + w.sign * (pre_x - a) := by ring
    rw [← hs_sum, heq_alg, abs_of_pos (by linarith), ← hs1, ← hs2, abs_of_pos hx_sub_pos, abs_of_nonneg hpre_sub_nn]
    exact ⟨rfl, add_pos_of_pos_of_nonneg hx_sub_pos hpre_sub_nn⟩
  have hap : |a - pre_x| = |pre_x - a| := abs_sub_comm a pre_x
  rw [hsign_eq.1, hap] at hE_diff
  have h_sum_bd : |pre_x - a| + |w0 - pre_v| ≤ (1 + 2 * C_inc * h + 2 * ℓ) * (|x₁ - x| + |pre_x - a|) := by
    have hp_le : |pre_x - a| ≤ |x₁ - x| + |pre_x - a| := le_add_of_nonneg_left (abs_nonneg _)
    have hx_le : |x₁ - x| ≤ |x₁ - x| + |pre_x - a| := le_add_of_nonneg_right (abs_nonneg _)
    have hC0 : 0 ≤ C_inc := by linarith [hsd.hCinc]
    have hh0 := hsd.hh0.le
    calc |pre_x - a| + |w0 - pre_v|
        ≤ |pre_x - a| + (2 * ℓ * |x₁ - x| + 2 * C_inc * h * |pre_x - a|) := add_le_add le_rfl hv_est
      _ = (1 + 2 * C_inc * h) * |pre_x - a| + (2 * ℓ) * |x₁ - x| := by ring
      _ ≤ (1 + 2 * C_inc * h) * (|x₁ - x| + |pre_x - a|) + (2 * ℓ) * (|x₁ - x| + |pre_x - a|) :=
          add_le_add (mul_le_mul_of_nonneg_left hp_le (by positivity))
            (mul_le_mul_of_nonneg_left hx_le (by positivity))
      _ = (1 + 2 * C_inc * h + 2 * ℓ) * (|x₁ - x| + |pre_x - a|) := by ring
  have hcontr : |x₁ - x| + |pre_x - a| ≤ (1 / 2) * (|x₁ - x| + |pre_x - a|) := by
    have hC0 : 0 ≤ C_inc := by linarith [hsd.hCinc]
    have hh0 := hsd.hh0.le
    have hr0 := hsd.hr0.le
    calc |x₁ - x| + |pre_x - a|
        ≤ C_inc * h * r^2 * (|pre_x - a| + |w0 - pre_v|) := hE_diff
      _ ≤ C_inc * h * r^2 * ((1 + 2 * C_inc * h + 2 * ℓ) * (|x₁ - x| + |pre_x - a|)) :=
          mul_le_mul_of_nonneg_left h_sum_bd (by positivity)
      _ = (C_inc * h * r^2 * (1 + 2 * C_inc * h + 2 * ℓ)) * (|x₁ - x| + |pre_x - a|) := by ring
      _ ≤ (1 / 2) * (|x₁ - x| + |pre_x - a|) :=
          mul_le_mul_of_nonneg_right h_small_inv hsign_eq.2.le
  linarith [hsign_eq.2]

/-- Initial boundary-anchored `CollarPartial` on the first strip `uIcc a x₁`. -/
private theorem collarPartial_seed
    {w : Wing} {a b r h ρ_v γ C_inc B_sf B_res C_corr U_lo U_hi ℓ : ℝ}
    {Sf_x U_x : ℝ → ℝ} {E P : ℝ → ℝ → ℝ}
    (hsd : DividedStepData w a b r h ρ_v γ C_inc B_sf B_res C_corr U_lo U_hi Sf_x U_x E P)
    (hγh_1 : γ * h ≤ 1)
    (hℓ_init : B_sf + h^2 * r^2 * B_res + (2 * C_corr * h^3) / U_lo ≤ ℓ)
    (h_cone_small : C_inc * h * (1 + ℓ) ≤ 1 / 4)
    (h_small_inv : C_inc * h * r^2 * (1 + 2 * C_inc * h + 2 * ℓ) ≤ 1 / 2)
    (h_tube_w0 : |h^2 * r^2 * U_x a| ≤ ρ_v)
    (h_err_tube : (C_corr / γ) * h^3 * r^2 + h^2 * r^2 * B_res ≤ ρ_v) :
    let w_corr := fun u => Sf_x u + h^2 * r^2 * U_x u
    let x₁ := E a (w_corr a)
    let B_err := (C_corr / γ) * h^3 * r^4
    ∃ cp : CollarPartial w a b x₁ ρ_v ℓ B_err r h Sf_x w_corr E P,
      cp.c_prev = a ∧ cp.c = x₁ ∧
      ∀ x ∈ uIcc a x₁, x ≠ x₁ → ∀ pre_x ∈ uIcc a b, ∀ pre_v, |pre_v - Sf_x pre_x| ≤ ρ_v →
        ¬ (E pre_x pre_v = x ∧ P pre_x pre_v = cp.g x) := by
  let w_corr := fun u => Sf_x u + h^2 * r^2 * U_x u
  let x₁ := E a (w_corr a)
  let B_err := (C_corr / γ) * h^3 * r^4
  let w₁ := P a (w_corr a)
  let δ₁ := w₁ - w_corr x₁
  let g₀ : ℝ → ℝ := fun x => w_corr x + ((x - a) / (x₁ - a)) * δ₁
  have hw0_tube : |w_corr a - Sf_x a| ≤ ρ_v := by simpa [w_corr] using h_tube_w0
  have hx1_dr := hsd.drift a left_mem_uIcc (w_corr a) hw0_tube
  have hdstep_pos : 0 < (U_lo / 2) * h * r^2 :=
    mul_pos (mul_pos (half_pos hsd.hlo) hsd.hh0) (sq_pos_of_pos hsd.hr0)
  have hx1_pos : 0 < w.sign * (x₁ - a) := hdstep_pos.trans_le hx1_dr.1
  have hx1_ne : x₁ - a ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hx1_pos
    exact lt_irrefl 0 hx1_pos
  have hx1_abs_lo : (U_lo / 2) * h * r^2 ≤ |x₁ - a| := by
    have h1 : |w.sign * (x₁ - a)| = |x₁ - a| := by
      rw [abs_mul, show |w.sign| = 1 by cases w <;> simp [Wing.sign], one_mul]
    rw [← h1, abs_of_pos hx1_pos]
    exact hx1_dr.1
  have hsub1 : uIcc a x₁ ⊆ uIcc a b :=
    uIcc_sub_of_wing_ord hsd.ab_ord.le left_mem_uIcc hsd.x1_in hx1_pos.le
  have hg0_a : g₀ a = w_corr a := by simp [g₀]
  have hg0_x1 : g₀ x₁ = w₁ := by
    dsimp [g₀, δ₁]
    rw [div_self hx1_ne, one_mul]
    ring
  have hδ1_bd : |r^2 * δ₁| ≤ C_corr * h^4 * r^4 := by
    have hpt := hsd.point_contract a left_mem_uIcc (w_corr a) hw0_tube hsd.x1_in
    dsimp at hpt
    have h0 : |r^2 * (w_corr a - (Sf_x a + h^2 * r^2 * U_x a))| = 0 := by
      dsimp [w_corr]; simp [sub_self]
    rw [h0, mul_zero, zero_add] at hpt
    exact hpt
  have hδ1_div : |δ₁| ≤ C_corr * h^4 * r^2 := by
    have hr2_pos : 0 < r^2 := sq_pos_of_pos hsd.hr0
    have h1 : r^2 * |δ₁| = |r^2 * δ₁| := by rw [abs_mul, abs_of_pos hr2_pos]
    nlinarith [hδ1_bd, show C_corr * h^4 * r^4 = r^2 * (C_corr * h^4 * r^2) by ring]
  have h_quot_bd : ∀ x ∈ uIcc a x₁, |(x - a) / (x₁ - a)| ≤ 1 := fun x hx => by
    rw [abs_div, div_le_one (abs_pos.mpr hx1_ne)]
    cases w with
    | attracting =>
      simp only [Wing.sign, one_mul] at hx1_pos
      rw [uIcc_of_le (by linarith)] at hx
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_pos hx1_pos]
      linarith [hx.2]
    | repelling =>
      simp only [Wing.sign, neg_one_mul] at hx1_pos
      rw [uIcc_of_ge (by linarith)] at hx
      rw [abs_sub_comm x a, abs_of_nonneg (sub_nonneg.mpr hx.2), abs_sub_comm x₁ a, abs_of_pos (by linarith)]
      linarith [hx.1]
  have hg0_err : ∀ x ∈ uIcc a x₁, |r^2 * (g₀ x - w_corr x)| ≤ B_err := fun x hx => by
    have heq : r^2 * (g₀ x - w_corr x) = ((x - a) / (x₁ - a)) * (r^2 * δ₁) := by dsimp [g₀]; ring
    rw [heq, abs_mul]
    have hB_le : C_corr * h^4 * r^4 ≤ B_err := by
      dsimp [B_err]
      have h1 : h^4 * r^4 = (h) * (h^3 * r^4) := by ring
      have h2 : C_corr * h^4 * r^4 = ((C_corr / γ) * h^3 * r^4) * (γ * h) := by
        field_simp [hsd.hγ0.ne']
      rw [h2]
      exact mul_le_of_le_one_right (by positivity [hsd.hCcorr, hsd.hγ0.le, hsd.hh0.le, hsd.hr0.le]) hγh_1
    calc |(x - a) / (x₁ - a)| * |r^2 * δ₁| ≤ 1 * (C_corr * h^4 * r^4) :=
          mul_le_mul (h_quot_bd x hx) hδ1_bd (abs_nonneg _) zero_le_one
      _ ≤ B_err := by linarith
  have hg0_tube : ∀ x ∈ uIcc a x₁, |g₀ x - Sf_x x| ≤ ρ_v := fun x hx => by
    have hr2_pos : 0 < r^2 := sq_pos_of_pos hsd.hr0
    have herr_x : |g₀ x - w_corr x| ≤ (C_corr / γ) * h^3 * r^2 := by
      have h1 : r^2 * |g₀ x - w_corr x| = |r^2 * (g₀ x - w_corr x)| := by rw [abs_mul, abs_of_pos hr2_pos]
      have h2 : B_err = r^2 * ((C_corr / γ) * h^3 * r^2) := by dsimp [B_err]; ring
      nlinarith [hg0_err x hx]
    have hw_diff : |w_corr x - Sf_x x| ≤ h^2 * r^2 * B_res := by
      have heq : w_corr x - Sf_x x = h^2 * r^2 * U_x x := by dsimp [w_corr]; ring
      rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^2 * r^2)]
      exact mul_le_mul_of_nonneg_left (hsd.hUx_bd x (hsub1 hx)) (by positivity)
    have htri : |g₀ x - Sf_x x| ≤ |g₀ x - w_corr x| + |w_corr x - Sf_x x| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (g₀ x - w_corr x) (w_corr x - Sf_x x)
    linarith [htri, herr_x, hw_diff, h_err_tube]
  have hg0_lip : ∀ x ∈ uIcc a x₁, ∀ y ∈ uIcc a x₁, |g₀ x - g₀ y| ≤ ℓ * |x - y| := fun x hx y hy => by
    have heq : g₀ x - g₀ y = (Sf_x x - Sf_x y) + h^2 * r^2 * (U_x x - U_x y) + ((x - y) / (x₁ - a)) * δ₁ := by
      dsimp [g₀, w_corr]; ring
    have hs_lip := hsd.hSf_lip x (hsub1 hx) y (hsub1 hy)
    have hu_lip := hsd.hUx_lip x (hsub1 hx) y (hsub1 hy)
    have h3 : |((x - y) / (x₁ - a)) * δ₁| ≤ ((2 * C_corr * h^3) / U_lo) * |x - y| := by
      rw [abs_mul, abs_div, show |x - y| / |x₁ - a| * |δ₁| = (|δ₁| / |x₁ - a|) * |x - y| by ring]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |δ₁| / |x₁ - a| ≤ (C_corr * h^4 * r^2) / ((U_lo / 2) * h * r^2) :=
            div_le_div₀ (by positivity [hsd.hCcorr, hsd.hh0.le, hsd.hr0.le]) hδ1_div hdstep_pos hx1_abs_lo
        _ = (2 * C_corr * h^3) / U_lo := by field_simp [hsd.hh0.ne', hsd.hr0.ne', hsd.hlo.ne']
    have h2 : |h^2 * r^2 * (U_x x - U_x y)| ≤ (h^2 * r^2 * B_res) * |x - y| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^2 * r^2)]
      calc h^2 * r^2 * |U_x x - U_x y| ≤ h^2 * r^2 * (B_res * |x - y|) :=
            mul_le_mul_of_nonneg_left hu_lip (by positivity)
        _ = (h^2 * r^2 * B_res) * |x - y| := by ring
    have htri : |(Sf_x x - Sf_x y) + h^2 * r^2 * (U_x x - U_x y) + ((x - y) / (x₁ - a)) * δ₁| ≤
        |Sf_x x - Sf_x y| + |h^2 * r^2 * (U_x x - U_x y)| + |((x - y) / (x₁ - a)) * δ₁| :=
      (abs_add_le (Sf_x x - Sf_x y + h^2 * r^2 * (U_x x - U_x y)) (((x - y) / (x₁ - a)) * δ₁)).trans
        (add_le_add (abs_add_le (Sf_x x - Sf_x y) (h^2 * r^2 * (U_x x - U_x y))) le_rfl)
    rw [heq]
    calc |(Sf_x x - Sf_x y) + h^2 * r^2 * (U_x x - U_x y) + ((x - y) / (x₁ - a)) * δ₁|
        ≤ (B_sf + h^2 * r^2 * B_res + (2 * C_corr * h^3) / U_lo) * |x - y| := by
          linarith [htri, hs_lip, h2, h3]
      _ ≤ ℓ * |x - y| := mul_le_mul_of_nonneg_right hℓ_init (abs_nonneg _)
  have hℓ0 : 0 ≤ ℓ := by
    have h1 : 0 ≤ B_sf + h^2 * r^2 * B_res + (2 * C_corr * h^3) / U_lo := by
      have := hsd.hBsf; have := hsd.hh0.le; have := hsd.hr0.le; have := hsd.hBres
      have := hsd.hCcorr; have := hsd.hlo.le
      positivity
    linarith [hℓ_init]
  have hg0_fwd : ∀ u ∈ uIcc a x₁, E u (g₀ u) ∈ uIcc a x₁ → g₀ (E u (g₀ u)) = P u (g₀ u) := by
    intro u hu hEu
    have hu_dr := (hsd.drift u (hsub1 hu) (g₀ u) (hg0_tube u hu)).1
    have hEu_gt : 0 < w.sign * (E u (g₀ u) - u) := hdstep_pos.trans_le hu_dr
    have hu_eq_a : u = a := by
      have hC0 : 0 ≤ C_inc := by linarith [hsd.hCinc]
      have hh0 := hsd.hh0.le
      cases w with
      | attracting =>
        simp only [Wing.sign, one_mul] at hx1_pos hu_dr hEu_gt
        have hu_I := hu
        rw [uIcc_of_le (by linarith)] at hu_I hEu
        -- For u > a, since E a (g₀ a) = x₁ and u ↦ E u (g₀ u) is monotone, E u (g₀ u) > x₁
        by_contra hne
        have hua : a < u := lt_of_le_of_ne hu_I.1 (Ne.symm hne)
        have hga : |g₀ u| ≤ B_sf + 1 := by
          have hub := abs_le.mp (hsd.hSf_bd u (hsub1 hu))
          have htu := abs_le.mp ((hg0_tube u hu).trans hsd.hρ1)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hga0 : |g₀ a| ≤ B_sf + 1 := by
          have hab := abs_le.mp (hsd.hSf_bd a left_mem_uIcc)
          have hta := abs_le.mp ((hg0_tube a left_mem_uIcc).trans hsd.hρ1)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hEd := hsd.E_lip u (hsub1 hu) a left_mem_uIcc (g₀ u) (g₀ a) hga hga0
        have hgl := hg0_lip u hu a left_mem_uIcc
        have h1 : |(E u (g₀ u) - u) - (x₁ - a)| ≤ C_inc * h * r^2 * (1 + ℓ) * (u - a) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hua.le)] at hEd hgl
          have hr21 : 0 ≤ C_inc * h * r^2 := by positivity
          calc |(E u (g₀ u) - u) - (x₁ - a)|
              ≤ C_inc * h * r^2 * ((u - a) + |g₀ u - g₀ a|) := by simpa [x₁, hg0_a] using hEd
            _ ≤ C_inc * h * r^2 * ((u - a) + ℓ * (u - a)) :=
                mul_le_mul_of_nonneg_left (add_le_add le_rfl hgl) hr21
            _ = _ := by ring
        have hc1 : C_inc * h * r^2 * (1 + ℓ) ≤ 1 / 4 := by
          calc C_inc * h * r^2 * (1 + ℓ) ≤ C_inc * h * 1 * (1 + ℓ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_one₀ hsd.hr0.le hsd.hr1)
                  (by positivity)) (by positivity)
            _ = C_inc * h * (1 + ℓ) := by ring
            _ ≤ 1 / 4 := h_cone_small
        have h_lt : x₁ < E u (g₀ u) := by
          have hb := (abs_le.mp h1).1
          have hm := mul_le_mul_of_nonneg_right hc1 (sub_nonneg.mpr hua.le)
          linarith
        linarith [hEu.2]
      | repelling =>
        simp only [Wing.sign, neg_one_mul] at hx1_pos hu_dr hEu_gt
        have hu_I := hu
        rw [uIcc_of_ge (by linarith)] at hu_I hEu
        by_contra hne
        have hua : u < a := lt_of_le_of_ne hu_I.2 hne
        have hga : |g₀ u| ≤ B_sf + 1 := by
          have hub := abs_le.mp (hsd.hSf_bd u (hsub1 hu))
          have htu := abs_le.mp ((hg0_tube u hu).trans hsd.hρ1)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hga0 : |g₀ a| ≤ B_sf + 1 := by
          have hab := abs_le.mp (hsd.hSf_bd a left_mem_uIcc)
          have hta := abs_le.mp ((hg0_tube a left_mem_uIcc).trans hsd.hρ1)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hEd := hsd.E_lip u (hsub1 hu) a left_mem_uIcc (g₀ u) (g₀ a) hga hga0
        have hgl := hg0_lip u hu a left_mem_uIcc
        have h1 : |(E u (g₀ u) - u) - (x₁ - a)| ≤ C_inc * h * r^2 * (1 + ℓ) * (a - u) := by
          rw [abs_sub_comm u a, abs_of_nonneg (sub_nonneg.mpr hua.le)] at hEd hgl
          have hr21 : 0 ≤ C_inc * h * r^2 := by positivity
          calc |(E u (g₀ u) - u) - (x₁ - a)|
              ≤ C_inc * h * r^2 * ((a - u) + |g₀ u - g₀ a|) := by simpa [x₁, hg0_a] using hEd
            _ ≤ C_inc * h * r^2 * ((a - u) + ℓ * (a - u)) :=
                mul_le_mul_of_nonneg_left (add_le_add le_rfl hgl) hr21
            _ = _ := by ring
        have hc1 : C_inc * h * r^2 * (1 + ℓ) ≤ 1 / 4 := by
          calc C_inc * h * r^2 * (1 + ℓ) ≤ C_inc * h * 1 * (1 + ℓ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_one₀ hsd.hr0.le hsd.hr1)
                  (by positivity)) (by positivity)
            _ = C_inc * h * (1 + ℓ) := by ring
            _ ≤ 1 / 4 := h_cone_small
        have h_lt : E u (g₀ u) < x₁ := by
          have hb := (abs_le.mp h1).2
          have hm := mul_le_mul_of_nonneg_right hc1 (sub_nonneg.mpr hua.le)
          linarith
        linarith [hEu.1]
    subst hu_eq_a
    rw [hg0_a]
    exact hg0_x1
  have hg0_pre : x₁ ∈ uIcc a x₁ ∧ ∀ x ∈ uIcc x₁ x₁, ∃ u ∈ uIcc a x₁, E u (g₀ u) = x ∧ P u (g₀ u) = g₀ x := by
    refine ⟨right_mem_uIcc, fun x hx => ?_⟩
    rw [uIcc_self, mem_singleton_iff] at hx
    subst hx
    exact ⟨a, left_mem_uIcc, by simp [hg0_a, x₁], by rw [hg0_a, hg0_x1]⟩
  refine ⟨⟨a, x₁, g₀, left_mem_uIcc, hsd.x1_in, hx1_pos, by simp, Or.inl (by simp [hg0_a, x₁]),
    hsub1, hg0_lip, hg0_err, hg0_tube, hg0_fwd, hg0_pre⟩, rfl, rfl, fun x hx hne pre_x hpx prev hpv h => ?_⟩
  exact first_strip_inverse_exclusion hsd hℓ0 h_small_inv
    h_tube_w0 hg0_lip hg0_x1 hx hne hpx hpv h.1 h.2

/-- Monotonicity of `u ↦ E u (g u)` on any subinterval `uIcc c_lo c_hi ⊆ uIcc a b`
on which `g` is `ℓ`-Lipschitz and inside the `ρ_v`-tube. -/
private theorem base_step_mono_on_uIcc
    {w : Wing} {a b r h ρ_v γ C_inc B_sf B_res C_corr U_lo U_hi ℓ c_lo c_hi : ℝ}
    {Sf_x U_x : ℝ → ℝ} {E P : ℝ → ℝ → ℝ}
    (hsd : DividedStepData w a b r h ρ_v γ C_inc B_sf B_res C_corr U_lo U_hi Sf_x U_x E P)
    (hℓ0 : 0 ≤ ℓ) (h_cone_small : C_inc * h * (1 + ℓ) ≤ 1 / 4)
    (hsub : uIcc c_lo c_hi ⊆ uIcc a b) {g : ℝ → ℝ}
    (hg_lip : ∀ x ∈ uIcc c_lo c_hi, ∀ y ∈ uIcc c_lo c_hi, |g x - g y| ≤ ℓ * |x - y|)
    (hg_tube : ∀ x ∈ uIcc c_lo c_hi, |g x - Sf_x x| ≤ ρ_v) :
    ContinuousOn (fun u => E u (g u)) (uIcc c_lo c_hi) ∧
    (∀ x ∈ uIcc c_lo c_hi, ∀ y ∈ uIcc c_lo c_hi, 0 ≤ w.sign * (y - x) →
      (1 / 2) * (w.sign * (y - x)) ≤ w.sign * (E y (g y) - E x (g x))) ∧
    (∀ x ∈ uIcc c_lo c_hi, ∀ y ∈ uIcc c_lo c_hi,
      |(E y (g y) - E x (g x)) - (y - x)| ≤ C_inc * h * r^2 * (1 + ℓ) * |y - x|) := by
  have hg_bd : ∀ u ∈ uIcc c_lo c_hi, |g u| ≤ B_sf + 1 := fun u hu => by
    have hsb := abs_le.mp (hsd.hSf_bd u (hsub hu))
    have htu := abs_le.mp ((hg_tube u hu).trans hsd.hρ1)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdev : ∀ x ∈ uIcc c_lo c_hi, ∀ y ∈ uIcc c_lo c_hi,
      |(E y (g y) - E x (g x)) - (y - x)| ≤ C_inc * h * r^2 * (1 + ℓ) * |y - x| := by
    intro x hx y hy
    have hE := hsd.E_lip y (hsub hy) x (hsub hx) (g y) (g x) (hg_bd y hy) (hg_bd x hx)
    have hgl := hg_lip y hy x hx
    have heq : (E y (g y) - E x (g x)) - (y - x) = (E y (g y) - y) - (E x (g x) - x) := by ring
    rw [heq]
    have hc0 : 0 ≤ C_inc * h * r^2 := by positivity [hsd.hCinc, hsd.hh0.le]
    calc |(E y (g y) - y) - (E x (g x) - x)|
        ≤ C_inc * h * r^2 * (|y - x| + |g y - g x|) := hE
      _ ≤ C_inc * h * r^2 * (|y - x| + ℓ * |y - x|) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hgl) hc0
      _ = C_inc * h * r^2 * (1 + ℓ) * |y - x| := by ring
  have hlip_tot : ∀ x ∈ uIcc c_lo c_hi, ∀ y ∈ uIcc c_lo c_hi,
      |E y (g y) - E x (g x)| ≤ (1 + C_inc * h * r^2 * (1 + ℓ)) * |y - x| := by
    intro x hx y hy
    have htri : |E y (g y) - E x (g x)| ≤ |y - x| + |(E y (g y) - E x (g x)) - (y - x)| := by
      have heq : E y (g y) - E x (g x) = (y - x) + ((E y (g y) - E x (g x)) - (y - x)) := by ring
      conv_lhs => rw [heq]
      exact abs_add_le (y - x) ((E y (g y) - E x (g x)) - (y - x))
    linarith [htri, hdev x hx y hy]
  have hcont : ContinuousOn (fun u => E u (g u)) (uIcc c_lo c_hi) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    let Lf := 1 + C_inc * h * r^2 * (1 + ℓ)
    have hLf_pos : 0 < Lf := by positivity [hsd.hCinc, hsd.hh0.le, hℓ0]
    refine ⟨ε / Lf, div_pos hε hLf_pos, fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    exact (hlip_tot x hx y hy).trans_lt (by
      calc Lf * |y - x| < Lf * (ε / Lf) := mul_lt_mul_of_pos_left hxy hLf_pos
        _ = ε := mul_div_cancel₀ ε hLf_pos.ne')
  refine ⟨hcont, fun x hx y hy hxy => ?_, hdev⟩
  have hr21 : C_inc * h * r^2 * (1 + ℓ) ≤ 1 / 4 := by
    calc C_inc * h * r^2 * (1 + ℓ) ≤ C_inc * h * 1 * (1 + ℓ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_one₀ hsd.hr0.le hsd.hr1)
            (by positivity [hsd.hCinc, hsd.hh0.le])) (by positivity [hℓ0])
      _ = C_inc * h * (1 + ℓ) := by ring
      _ ≤ 1 / 4 := h_cone_small
  have h_abs_yx : |y - x| = w.sign * (y - x) := by
    have h1 : |w.sign * (y - x)| = |y - x| := by
      rw [abs_mul, show |w.sign| = 1 by cases w <;> simp [Wing.sign], one_mul]
    rw [← h1, abs_of_nonneg hxy]
  have h2 := hdev x hx y hy
  have h3 : |w.sign * ((E y (g y) - E x (g x)) - (y - x))| = |(E y (g y) - E x (g x)) - (y - x)| := by
    rw [abs_mul, show |w.sign| = 1 by cases w <;> simp [Wing.sign], one_mul]
  rw [← h3, h_abs_yx] at h2
  have hb := (abs_le.mp h2).1
  have hsub := mul_le_mul_of_nonneg_right hr21 hxy
  linarith

set_option maxHeartbeats 800000 in
/-- One inductive pushforward extension step from `cp.c` to `c' := min_w b (E cp.c (cp.g cp.c))`. -/
private theorem collarPartial_step
    {w : Wing} {a b r h ρ_v γ C_inc B_sf B_res C_corr U_lo U_hi ℓ x₁ : ℝ}
    {Sf_x U_x : ℝ → ℝ} {E P : ℝ → ℝ → ℝ}
    (hsd : DividedStepData w a b r h ρ_v γ C_inc B_sf B_res C_corr U_lo U_hi Sf_x U_x E P)
    (hℓ0 : 0 ≤ ℓ)
    (h_cone_small : C_inc * h * (1 + ℓ) ≤ 1 / 4)
    (h_cone_lip : C_inc + ℓ * C_inc * r^2 * (1 + ℓ) ≤ γ * ℓ)
    (h_tube_drift : ℓ * (2 * U_hi * h * r^2) ≤ 1 / 2)
    (h_err_tube : (C_corr / γ) * h^3 * r^2 + h^2 * r^2 * B_res ≤ ρ_v)
    (cp : CollarPartial w a b x₁ ρ_v ℓ ((C_corr / γ) * h^3 * r^4) r h Sf_x
      (fun u => Sf_x u + h^2 * r^2 * U_x u) E P)
    (hnot : 0 < w.sign * (b - cp.c)) :
    ∃ cp' : CollarPartial w a b x₁ ρ_v ℓ ((C_corr / γ) * h^3 * r^4) r h Sf_x
        (fun u => Sf_x u + h^2 * r^2 * U_x u) E P,
      Set.EqOn cp'.g cp.g (uIcc a cp.c) ∧
      (cp'.c = b ∨
        w.sign * (b - cp'.c) ≤ w.sign * (b - cp.c) - (U_lo / 2) * h * r^2) := by
  classical
  let w_corr := fun u => Sf_x u + h^2 * r^2 * U_x u
  let B_err := (C_corr / γ) * h^3 * r^4
  let c₁ := cp.c_prev
  let c₂ := cp.c
  have hc_ne_b : c₂ ≠ b := by
    intro heq
    have hnot' : 0 < w.sign * (b - c₂) := hnot
    rw [heq, sub_self, mul_zero] at hnot'
    exact lt_irrefl 0 hnot'
  have h_cov : E c₁ (cp.g c₁) = c₂ := cp.hc_cover.resolve_right hc_ne_b
  have hc₁_in : c₁ ∈ uIcc a c₂ := by
    cases w with
    | attracting =>
      have h1 := cp.hc_a_prev; have h2 := cp.hc_step
      simp only [Wing.sign, one_mul] at h1 h2
      rw [uIcc_of_le (by linarith)]
      exact ⟨by linarith, by linarith⟩
    | repelling =>
      have h1 := cp.hc_a_prev; have h2 := cp.hc_step
      simp only [Wing.sign, neg_one_mul] at h1 h2
      rw [uIcc_of_ge (by linarith)]
      exact ⟨by linarith, by linarith⟩
  have hsub_12 : uIcc c₁ c₂ ⊆ uIcc a c₂ := by
    have ha2 : 0 ≤ w.sign * (c₂ - a) := by
      have := cp.hc_a_prev; have := cp.hc_step; linarith
    exact uIcc_sub_of_wing_ord ha2 hc₁_in right_mem_uIcc cp.hc_step.le
  have hmono_all := base_step_mono_on_uIcc hsd hℓ0 h_cone_small cp.hsub cp.hg_lip cp.hg_tube
  have hmono_12 := base_step_mono_on_uIcc hsd hℓ0 h_cone_small (hsub_12.trans cp.hsub)
    (fun x hx y hy => cp.hg_lip x (hsub_12 hx) y (hsub_12 hy))
    (fun x hx => cp.hg_tube x (hsub_12 hx))
  have hbij := strict_mono_bijection_uIcc cp.hc_step.le hmono_12.1 hmono_12.2.1
  let e_top := E c₂ (cp.g c₂)
  have hdr_c2 := hsd.drift c₂ cp.hc_in (cp.g c₂) (cp.hg_tube c₂ right_mem_uIcc)
  have hdstep_pos : 0 < (U_lo / 2) * h * r^2 :=
    mul_pos (mul_pos (half_pos hsd.hlo) hsd.hh0) (sq_pos_of_pos hsd.hr0)
  have hetop_gt : 0 < w.sign * (e_top - c₂) := hdstep_pos.trans_le hdr_c2.1
  let c' := if w.sign * (b - e_top) ≤ 0 then b else e_top
  have hc'_gt : 0 < w.sign * (c' - c₂) := by
    dsimp [c']; split_ifs; exact hnot; exact hetop_gt
  have hc'_le_b : 0 ≤ w.sign * (b - c') := by
    dsimp [c']; split_ifs with hle
    · simp
    · push Not at hle; exact hle.le
  have hc'_le_etop : 0 ≤ w.sign * (e_top - c') := by
    dsimp [c']; split_ifs with hle
    · linarith
    · simp
  have hc'_in_ab : c' ∈ uIcc a b := by
    have ha_c2 : 0 ≤ w.sign * (c₂ - a) := by linarith [cp.hc_a_prev, cp.hc_step]
    have hab_ord := hsd.ab_ord
    cases w with
    | attracting =>
      simp only [Wing.sign, one_mul] at ha_c2 hc'_gt hc'_le_b hab_ord
      rw [uIcc_of_le (by linarith)]
      exact ⟨by linarith, by linarith⟩
    | repelling =>
      simp only [Wing.sign, neg_one_mul] at ha_c2 hc'_gt hc'_le_b hab_ord
      rw [uIcc_of_ge (by linarith)]
      exact ⟨by linarith, by linarith⟩
  have hsub_ac' : uIcc a c' ⊆ uIcc a b := by
    have ha_c' : 0 ≤ w.sign * (c' - a) := by linarith [cp.hc_a_prev, cp.hc_step, hc'_gt]
    exact uIcc_sub_of_wing_ord hsd.ab_ord.le left_mem_uIcc hc'_in_ab ha_c'
  have hc'_mem_etop : c' ∈ uIcc c₂ e_top := by
    cases w with
    | attracting =>
      simp only [Wing.sign, one_mul] at hc'_gt hc'_le_etop hetop_gt
      rw [uIcc_of_le (by linarith)]
      exact ⟨by linarith, by linarith⟩
    | repelling =>
      simp only [Wing.sign, neg_one_mul] at hc'_gt hc'_le_etop hetop_gt
      rw [uIcc_of_ge (by linarith)]
      exact ⟨by linarith, by linarith⟩
  have hsub_2c' : uIcc c₂ c' ⊆ uIcc (E c₁ (cp.g c₁)) (E c₂ (cp.g c₂)) := by
    rw [h_cov]
    exact uIcc_sub_of_wing_ord hetop_gt.le left_mem_uIcc hc'_mem_etop hc'_gt.le
  let u_of : ℝ → ℝ := fun x =>
    if hx : x ∈ uIcc (E c₁ (cp.g c₁)) (E c₂ (cp.g c₂)) then (hbij.2 x hx).choose else c₁
  have huof_eq : ∀ {x : ℝ}, ∀ hx : x ∈ uIcc (E c₁ (cp.g c₁)) (E c₂ (cp.g c₂)),
      u_of x = (hbij.2 x hx).choose := fun hx => by
    dsimp [u_of]; split_ifs; rfl
  have hu_spec : ∀ x ∈ uIcc c₂ c', u_of x ∈ uIcc c₁ c₂ ∧ E (u_of x) (cp.g (u_of x)) = x := by
    intro x hx
    have hx' := hsub_2c' hx
    rw [huof_eq hx']
    exact (hbij.2 x hx').choose_spec.1
  have hu_uniq : ∀ x ∈ uIcc c₂ c', ∀ u ∈ uIcc c₁ c₂, E u (cp.g u) = x → u_of x = u := by
    intro x hx u hu heq
    have hx' := hsub_2c' hx
    rw [huof_eq hx']
    exact ((hbij.2 x hx').choose_spec.2 u ⟨hu, heq⟩).symm
  have hu_c2 : u_of c₂ = c₁ := hu_uniq c₂ (left_mem_uIcc) c₁ left_mem_uIcc h_cov
  let g_new : ℝ → ℝ := fun x => if x ∈ uIcc a c₂ then cp.g x else P (u_of x) (cp.g (u_of x))
  have hgnew_lo : ∀ {x : ℝ}, x ∈ uIcc a c₂ → g_new x = cp.g x := fun hx => by
    dsimp [g_new]; split_ifs; rfl
  have hgnew_hi : ∀ {x : ℝ}, x ∉ uIcc a c₂ → g_new x = P (u_of x) (cp.g (u_of x)) := fun hx => by
    dsimp [g_new]; split_ifs; rfl
  have hgnew_c2_eq : g_new c₂ = P (u_of c₂) (cp.g (u_of c₂)) := by
    have h1 : g_new c₂ = cp.g c₂ := hgnew_lo (right_mem_uIcc : c₂ ∈ uIcc a c₂)
    rw [h1, hu_c2, ← h_cov]
    exact cp.hg_fwd c₁ hc₁_in (h_cov ▸ right_mem_uIcc)
  have hgnew_on_2c' : ∀ x ∈ uIcc c₂ c', g_new x = P (u_of x) (cp.g (u_of x)) := by
    intro x hx
    by_cases hmem : x ∈ uIcc a c₂
    · have hxeq : x = c₂ := by
        cases w with
        | attracting =>
          have h1 : a ≤ c₂ := by have := cp.hc_a_prev; have := cp.hc_step; simp only [Wing.sign, one_mul] at *; linarith
          have h2 : c₂ ≤ c' := by simpa [Wing.sign] using hc'_gt.le
          rw [uIcc_of_le h1] at hmem; rw [uIcc_of_le h2] at hx
          linarith [hmem.2, hx.1]
        | repelling =>
          have h1 : c₂ ≤ a := by have := cp.hc_a_prev; have := cp.hc_step; simp only [Wing.sign, neg_one_mul] at *; linarith
          have h2 : c' ≤ c₂ := by simpa [Wing.sign] using hc'_gt.le
          rw [uIcc_of_ge h1] at hmem; rw [uIcc_of_ge h2] at hx
          linarith [hmem.1, hx.2]
      subst hxeq
      exact hgnew_c2_eq
    · exact hgnew_hi hmem
  have hlip_2c' : ∀ x ∈ uIcc c₂ c', ∀ y ∈ uIcc c₂ c', |g_new x - g_new y| ≤ ℓ * |x - y| := by
    intro x hx y hy
    rw [hgnew_on_2c' x hx, hgnew_on_2c' y hy]
    obtain ⟨hux_12, hEux⟩ := hu_spec x hx
    obtain ⟨huy_12, hEuy⟩ := hu_spec y hy
    have hux_ac2 := hsub_12 hux_12
    have huy_ac2 := hsub_12 huy_12
    have hux_ab := cp.hsub hux_ac2
    have huy_ab := cp.hsub huy_ac2
    have hu12_dist : |u_of x - u_of y| ≤ 2 * U_hi * h * r^2 := by
      have hc12_len : |c₂ - c₁| ≤ 2 * U_hi * h * r^2 := by
        have h_abs : |c₂ - c₁| = w.sign * (c₂ - c₁) := by
          have h1 : |w.sign * (c₂ - c₁)| = |c₂ - c₁| := by
            rw [abs_mul, show |w.sign| = 1 by cases w <;> simp [Wing.sign], one_mul]
          rw [← h1, abs_of_pos cp.hc_step]
        have hdr1 := (hsd.drift c₁ (cp.hsub hc₁_in) (cp.g c₁) (cp.hg_tube c₁ hc₁_in)).2
        rw [h_cov] at hdr1
        linarith
      cases w with
      | attracting =>
        have h1 : c₁ ≤ c₂ := by simpa [Wing.sign] using cp.hc_step.le
        rw [uIcc_of_le h1] at hux_12 huy_12
        rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hc12_len
        exact (abs_le.mpr ⟨by linarith [hux_12.1, huy_12.2], by linarith [hux_12.2, huy_12.1]⟩).trans hc12_len
      | repelling =>
        have h1 : c₂ ≤ c₁ := by simpa [Wing.sign] using cp.hc_step.le
        rw [uIcc_of_ge h1] at hux_12 huy_12
        rw [abs_sub_comm c₂ c₁, abs_of_nonneg (sub_nonneg.mpr h1)] at hc12_len
        exact (abs_le.mpr ⟨by linarith [hux_12.1, huy_12.2], by linarith [hux_12.2, huy_12.1]⟩).trans hc12_len
    have hgu_x_tube : |cp.g (u_of x) - Sf_x (u_of x)| ≤ 1 :=
      (cp.hg_tube _ hux_ac2).trans (hsd.hρ1.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
    have hgu_y_tube : |cp.g (u_of y) - Sf_x (u_of x)| ≤ 1 := by
      have h1 : |cp.g (u_of y) - cp.g (u_of x)| ≤ 1 / 2 := by
        have hlip := cp.hg_lip _ huy_ac2 _ hux_ac2
        rw [abs_sub_comm (u_of y) (u_of x)] at hlip
        exact hlip.trans ((mul_le_mul_of_nonneg_left hu12_dist hℓ0).trans h_tube_drift)
      have h2 := (cp.hg_tube _ hux_ac2).trans hsd.hρ1
      have htri : |cp.g (u_of y) - Sf_x (u_of x)| ≤ |cp.g (u_of y) - cp.g (u_of x)| + |cp.g (u_of x) - Sf_x (u_of x)| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (cp.g (u_of y) - cp.g (u_of x)) (cp.g (u_of x) - Sf_x (u_of x))
      linarith
    have hgu_y_abs : |cp.g (u_of y)| ≤ B_sf + 1 := by
      have hsb := abs_le.mp (hsd.hSf_bd (u_of y) huy_ab)
      have hty := abs_le.mp ((cp.hg_tube _ huy_ac2).trans hsd.hρ1)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hPv := hsd.P_v_contract (u_of x) hux_ab (cp.g (u_of x)) (cp.g (u_of y)) hgu_x_tube hgu_y_tube
    have hPx := hsd.P_x_lip (u_of x) hux_ab (u_of y) huy_ab (cp.g (u_of y)) hgu_y_abs
    have hgl := cp.hg_lip _ hux_ac2 _ huy_ac2
    have hP_tot : |P (u_of x) (cp.g (u_of x)) - P (u_of y) (cp.g (u_of y))| ≤
        ((1 - γ * h) * ℓ + C_inc * h) * |u_of x - u_of y| := by
      have htri : |P (u_of x) (cp.g (u_of x)) - P (u_of y) (cp.g (u_of y))| ≤
          |P (u_of x) (cp.g (u_of x)) - P (u_of x) (cp.g (u_of y))| +
          |P (u_of x) (cp.g (u_of y)) - P (u_of y) (cp.g (u_of y))| := by
        simpa only [sub_add_sub_cancel] using abs_add_le
          (P (u_of x) (cp.g (u_of x)) - P (u_of x) (cp.g (u_of y)))
          (P (u_of x) (cp.g (u_of y)) - P (u_of y) (cp.g (u_of y)))
      have h1g0 : 0 ≤ 1 - γ * h := by linarith [hsd.hγh]
      linarith [htri, hPv, hPx, mul_le_mul_of_nonneg_left hgl h1g0]
    have hEx_dev : |(x - y) - (u_of x - u_of y)| ≤ C_inc * h * r^2 * (1 + ℓ) * |u_of x - u_of y| := by
      have h := hmono_all.2.2 (u_of y) huy_ac2 (u_of x) hux_ac2
      simpa [hEux, hEuy] using h
    have hx_lo : (1 - C_inc * h * r^2 * (1 + ℓ)) * |u_of x - u_of y| ≤ |x - y| := by
      have htri : |u_of x - u_of y| - |x - y| ≤ |(x - y) - (u_of x - u_of y)| := by
        have h1 := abs_sub_abs_le_abs_sub (u_of x - u_of y) (x - y)
        rw [abs_sub_comm (u_of x - u_of y) (x - y)] at h1
        exact h1
      linarith [htri, hEx_dev]
    have hcoef_le : (1 - γ * h) * ℓ + C_inc * h ≤ ℓ * (1 - C_inc * h * r^2 * (1 + ℓ)) := by
      have hmul := mul_le_mul_of_nonneg_right h_cone_lip hsd.hh0.le
      linarith
    calc |P (u_of x) (cp.g (u_of x)) - P (u_of y) (cp.g (u_of y))|
        ≤ ((1 - γ * h) * ℓ + C_inc * h) * |u_of x - u_of y| := hP_tot
      _ ≤ (ℓ * (1 - C_inc * h * r^2 * (1 + ℓ))) * |u_of x - u_of y| :=
          mul_le_mul_of_nonneg_right hcoef_le (abs_nonneg _)
      _ = ℓ * ((1 - C_inc * h * r^2 * (1 + ℓ)) * |u_of x - u_of y|) := by ring
      _ ≤ ℓ * |x - y| := mul_le_mul_of_nonneg_left hx_lo hℓ0
  have h_split : ∀ x ∈ uIcc a c', x ∈ uIcc a c₂ ∨ x ∈ uIcc c₂ c' := by
    intro x hx
    have ha_c2 : 0 ≤ w.sign * (c₂ - a) := by linarith [cp.hc_a_prev, cp.hc_step]
    cases w with
    | attracting =>
      simp only [Wing.sign, one_mul] at ha_c2 hc'_gt
      have h1 : a ≤ c₂ := by linarith
      have h2 : c₂ ≤ c' := by linarith
      rw [uIcc_of_le (h1.trans h2)] at hx
      rw [uIcc_of_le h1, uIcc_of_le h2]
      rcases le_total x c₂ with h | h
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨h, hx.2⟩
    | repelling =>
      simp only [Wing.sign, neg_one_mul] at ha_c2 hc'_gt
      have h1 : c₂ ≤ a := by linarith
      have h2 : c' ≤ c₂ := by linarith
      rw [uIcc_of_ge (h2.trans h1)] at hx
      rw [uIcc_of_ge h1, uIcc_of_ge h2]
      rcases le_total c₂ x with h | h
      · exact Or.inl ⟨h, hx.2⟩
      · exact Or.inr ⟨hx.1, h⟩
  have hgnew_lip : ∀ x ∈ uIcc a c', ∀ y ∈ uIcc a c', |g_new x - g_new y| ≤ ℓ * |x - y| := by
    intro x hx y hy
    have hsplit_seam {u v : ℝ} (hu : u ∈ uIcc a c₂) (hv : v ∈ uIcc c₂ c') :
        |u - c₂| + |c₂ - v| = |u - v| := by
      cases w with
      | attracting =>
        have h1 : a ≤ c₂ := by have := cp.hc_a_prev; have := cp.hc_step; simp only [Wing.sign, one_mul] at *; linarith
        have h2 : c₂ ≤ c' := by simpa [Wing.sign] using hc'_gt.le
        rw [uIcc_of_le h1] at hu; rw [uIcc_of_le h2] at hv
        rw [abs_of_nonpos (sub_nonpos.mpr hu.2), abs_of_nonpos (sub_nonpos.mpr hv.1),
          abs_of_nonpos (sub_nonpos.mpr (hu.2.trans hv.1))]
        ring
      | repelling =>
        have h1 : c₂ ≤ a := by have := cp.hc_a_prev; have := cp.hc_step; simp only [Wing.sign, neg_one_mul] at *; linarith
        have h2 : c' ≤ c₂ := by simpa [Wing.sign] using hc'_gt.le
        rw [uIcc_of_ge h1] at hu; rw [uIcc_of_ge h2] at hv
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1), abs_of_nonneg (sub_nonneg.mpr hv.2),
          abs_of_nonneg (sub_nonneg.mpr (hv.2.trans hu.1))]
        ring
    rcases h_split x hx with hx1 | hx2 <;> rcases h_split y hy with hy1 | hy2
    · rw [hgnew_lo hx1, hgnew_lo hy1]
      exact cp.hg_lip x hx1 y hy1
    · have hc2_mem : c₂ ∈ uIcc a c₂ := right_mem_uIcc
      have htri : |g_new x - g_new y| ≤ |g_new x - g_new c₂| + |g_new c₂ - g_new y| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (g_new x - g_new c₂) (g_new c₂ - g_new y)
      have h1 : |g_new x - g_new c₂| ≤ ℓ * |x - c₂| := by
        rw [hgnew_lo hx1, hgnew_lo hc2_mem]
        exact cp.hg_lip x hx1 c₂ hc2_mem
      have h2 : |g_new c₂ - g_new y| ≤ ℓ * |c₂ - y| := hlip_2c' c₂ left_mem_uIcc y hy2
      calc |g_new x - g_new y| ≤ ℓ * |x - c₂| + ℓ * |c₂ - y| := htri.trans (add_le_add h1 h2)
        _ = ℓ * (|x - c₂| + |c₂ - y|) := by ring
        _ = ℓ * |x - y| := by rw [hsplit_seam hx1 hy2]
    · have hc2_mem : c₂ ∈ uIcc a c₂ := right_mem_uIcc
      have htri : |g_new x - g_new y| ≤ |g_new x - g_new c₂| + |g_new c₂ - g_new y| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (g_new x - g_new c₂) (g_new c₂ - g_new y)
      have h1 : |g_new x - g_new c₂| ≤ ℓ * |x - c₂| := hlip_2c' x hx2 c₂ left_mem_uIcc
      have h2 : |g_new c₂ - g_new y| ≤ ℓ * |c₂ - y| := by
        rw [hgnew_lo hc2_mem, hgnew_lo hy1]
        exact cp.hg_lip c₂ hc2_mem y hy1
      calc |g_new x - g_new y| ≤ ℓ * |x - c₂| + ℓ * |c₂ - y| := htri.trans (add_le_add h1 h2)
        _ = ℓ * (|y - c₂| + |c₂ - x|) := by rw [abs_sub_comm x c₂, abs_sub_comm c₂ y]; ring
        _ = ℓ * |y - x| := by rw [hsplit_seam hy1 hx2]
        _ = ℓ * |x - y| := by rw [abs_sub_comm]
    · exact hlip_2c' x hx2 y hy2
  have hgnew_err : ∀ x ∈ uIcc a c', |r^2 * (g_new x - w_corr x)| ≤ B_err := by
    intro x hx
    rcases h_split x hx with hx1 | hx2
    · rw [hgnew_lo hx1]; exact cp.hg_err x hx1
    · rw [hgnew_on_2c' x hx2]
      obtain ⟨hux_12, hEux⟩ := hu_spec x hx2
      have hux_ac2 := hsub_12 hux_12
      have hux_ab := cp.hsub hux_ac2
      have hx_ab := hsub_ac' hx
      have hpt := hsd.point_contract (u_of x) hux_ab (cp.g (u_of x)) (cp.hg_tube _ hux_ac2)
        (by rw [hEux]; exact hx_ab)
      rw [hEux] at hpt
      have hprev_err := cp.hg_err (u_of x) hux_ac2
      have h_id_trap : (1 - γ * h) * B_err + C_corr * h^4 * r^4 = B_err := by
        dsimp [B_err]; field_simp [hsd.hγ0.ne']; ring
      have h1g0 : 0 ≤ 1 - γ * h := by linarith [hsd.hγh]
      exact hpt.trans (by linarith [mul_le_mul_of_nonneg_left hprev_err h1g0])
  have hgnew_tube : ∀ x ∈ uIcc a c', |g_new x - Sf_x x| ≤ ρ_v := by
    intro x hx
    have hr2_pos : 0 < r^2 := sq_pos_of_pos hsd.hr0
    have herr_x : |g_new x - w_corr x| ≤ (C_corr / γ) * h^3 * r^2 := by
      have h1 : r^2 * |g_new x - w_corr x| = |r^2 * (g_new x - w_corr x)| := by rw [abs_mul, abs_of_pos hr2_pos]
      have h2 : B_err = r^2 * ((C_corr / γ) * h^3 * r^2) := by dsimp [B_err]; ring
      nlinarith [hgnew_err x hx]
    have hw_diff : |w_corr x - Sf_x x| ≤ h^2 * r^2 * B_res := by
      have heq : w_corr x - Sf_x x = h^2 * r^2 * U_x x := by dsimp [w_corr]; ring
      rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^2 * r^2)]
      exact mul_le_mul_of_nonneg_left (hsd.hUx_bd x (hsub_ac' hx)) (by positivity)
    have htri : |g_new x - Sf_x x| ≤ |g_new x - w_corr x| + |w_corr x - Sf_x x| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (g_new x - w_corr x) (w_corr x - Sf_x x)
    linarith [htri, herr_x, hw_diff, h_err_tube]
  have hgnew_fwd : ∀ u ∈ uIcc a c', E u (g_new u) ∈ uIcc a c' → g_new (E u (g_new u)) = P u (g_new u) := by
    intro u hu hEu
    have hmono_ac' := base_step_mono_on_uIcc hsd hℓ0 h_cone_small hsub_ac' hgnew_lip hgnew_tube
    rcases h_split u hu with hu1 | hu2
    · have hgu : g_new u = cp.g u := hgnew_lo hu1
      rw [hgu] at hEu ⊢
      rcases h_split (E u (cp.g u)) hEu with hEu1 | hEu2
      · rw [hgnew_lo hEu1]
        exact cp.hg_fwd u hu1 hEu1
      · have hEu_gt : 0 ≤ w.sign * (E u (cp.g u) - c₂) := by
          cases w with
          | attracting =>
            have h2 : c₂ ≤ c' := by simpa [Wing.sign] using hc'_gt.le
            rw [uIcc_of_le h2] at hEu2; simpa [Wing.sign] using hEu2.1
          | repelling =>
            have h2 : c' ≤ c₂ := by simpa [Wing.sign] using hc'_gt.le
            rw [uIcc_of_ge h2] at hEu2; simpa [Wing.sign] using hEu2.2
        have hu_gt_c1 : 0 ≤ w.sign * (u - c₁) := by
          by_contra hlt
          push Not at hlt
          have h1 : 0 ≤ w.sign * (c₁ - u) := by linarith
          have hm := hmono_all.2.1 u hu1 c₁ hc₁_in h1
          rw [h_cov] at hm
          have hc1u_pos : 0 < w.sign * (c₁ - u) := by linarith
          linarith
        have hu_12 : u ∈ uIcc c₁ c₂ := by
          have hc_step := cp.hc_step
          cases w with
          | attracting =>
            have h1 : a ≤ c₂ := by have := cp.hc_a_prev; simp only [Wing.sign, one_mul] at *; linarith
            rw [uIcc_of_le h1] at hu1
            simp only [Wing.sign, one_mul] at hu_gt_c1 hc_step
            rw [uIcc_of_le (by linarith)]
            exact ⟨by linarith, hu1.2⟩
          | repelling =>
            have h1 : c₂ ≤ a := by have := cp.hc_a_prev; simp only [Wing.sign, neg_one_mul] at *; linarith
            rw [uIcc_of_ge h1] at hu1
            simp only [Wing.sign, neg_one_mul] at hu_gt_c1 hc_step
            rw [uIcc_of_ge (by linarith)]
            exact ⟨hu1.1, by linarith⟩
        have hu_eq : u_of (E u (cp.g u)) = u := hu_uniq (E u (cp.g u)) hEu2 u hu_12 rfl
        rw [hgnew_on_2c' (E u (cp.g u)) hEu2, hu_eq]
    · have hu_gt : 0 ≤ w.sign * (u - c₂) := by
        cases w with
        | attracting =>
          have h2 : c₂ ≤ c' := by simpa [Wing.sign] using hc'_gt.le
          rw [uIcc_of_le h2] at hu2; simpa [Wing.sign] using hu2.1
        | repelling =>
          have h2 : c' ≤ c₂ := by simpa [Wing.sign] using hc'_gt.le
          rw [uIcc_of_ge h2] at hu2; simpa [Wing.sign] using hu2.2
      by_cases huc2 : u = c₂
      · subst huc2
        have hgc2 : g_new c₂ = cp.g c₂ := hgnew_lo (right_mem_uIcc : c₂ ∈ uIcc a c₂)
        rw [hgc2] at hEu ⊢
        have hEu_etop : E c₂ (cp.g c₂) = e_top := rfl
        have h_eq_c' : e_top = c' := by
          have hle_c' : w.sign * (e_top - c') ≤ 0 := by
            have h0 := cp.hc_a_prev; have h1' := cp.hc_step; have h2' := hc'_gt
            cases w with
            | attracting =>
              simp only [Wing.sign, one_mul] at h0 h1' h2'
              rw [uIcc_of_le (by linarith)] at hEu; simp only [Wing.sign, one_mul]; linarith [hEu.2]
            | repelling =>
              simp only [Wing.sign, neg_one_mul] at h0 h1' h2'
              rw [uIcc_of_ge (by linarith)] at hEu; simp only [Wing.sign, neg_one_mul]; linarith [hEu.1]
          cases w <;> simp only [Wing.sign] at hle_c' hc'_le_etop <;> linarith
        have hmem_2c' : c' ∈ uIcc c₂ c' := right_mem_uIcc
        rw [hEu_etop, h_eq_c', hgnew_on_2c' c' hmem_2c']
        have hu_c' : u_of c' = c₂ := hu_uniq c' hmem_2c' c₂ right_mem_uIcc h_eq_c'
        rw [hu_c']
      · have hu_strict : 0 < w.sign * (u - c₂) := by
          refine lt_of_le_of_ne hu_gt ?_
          intro heq
          apply huc2
          cases w <;> simp only [Wing.sign] at heq <;> linarith
        have hc2_ac' : c₂ ∈ uIcc a c' := by
          cases w with
          | attracting =>
            have h1 : a ≤ c₂ := by have := cp.hc_a_prev; have := cp.hc_step; simp only [Wing.sign, one_mul] at *; linarith
            have h2 : c₂ ≤ c' := by simpa [Wing.sign] using hc'_gt.le
            rw [uIcc_of_le (h1.trans h2)]; exact ⟨h1, h2⟩
          | repelling =>
            have h1 : c₂ ≤ a := by have := cp.hc_a_prev; have := cp.hc_step; simp only [Wing.sign, neg_one_mul] at *; linarith
            have h2 : c' ≤ c₂ := by simpa [Wing.sign] using hc'_gt.le
            rw [uIcc_of_ge (h2.trans h1)]; exact ⟨h2, h1⟩
        have hm := hmono_ac'.2.1 c₂ hc2_ac' u hu hu_strict.le
        have hgc2 : g_new c₂ = cp.g c₂ := hgnew_lo (right_mem_uIcc : c₂ ∈ uIcc a c₂)
        rw [hgc2] at hm
        change _ ≤ w.sign * (E u (g_new u) - e_top) at hm
        exfalso
        have h_bad : 0 < w.sign * (E u (g_new u) - c') := by
          have hetop_c' := hc'_le_etop
          have hc'u : 0 < (1 / 2) * (w.sign * (u - c₂)) := mul_pos (by norm_num) hu_strict
          linarith
        have h0 := cp.hc_a_prev; have h1' := cp.hc_step; have h2' := hc'_gt
        cases w with
        | attracting =>
          simp only [Wing.sign, one_mul] at h0 h1' h2' h_bad
          rw [uIcc_of_le (by linarith)] at hEu; linarith [hEu.2]
        | repelling =>
          simp only [Wing.sign, neg_one_mul] at h0 h1' h2' h_bad
          rw [uIcc_of_ge (by linarith)] at hEu; linarith [hEu.1]
  have hx1_in' : x₁ ∈ uIcc a c' := by
    have ha_c2 : 0 ≤ w.sign * (c₂ - a) := by linarith [cp.hc_a_prev, cp.hc_step]
    have hx1_1 := cp.hg_pre.1
    cases w with
    | attracting =>
      simp only [Wing.sign, one_mul] at ha_c2 hc'_gt
      have h1 : a ≤ c₂ := by linarith
      have h2 : c₂ ≤ c' := by linarith
      rw [uIcc_of_le h1] at hx1_1
      rw [uIcc_of_le (h1.trans h2)]
      exact ⟨hx1_1.1, hx1_1.2.trans h2⟩
    | repelling =>
      simp only [Wing.sign, neg_one_mul] at ha_c2 hc'_gt
      have h1 : c₂ ≤ a := by linarith
      have h2 : c' ≤ c₂ := by linarith
      rw [uIcc_of_ge h1] at hx1_1
      rw [uIcc_of_ge (h2.trans h1)]
      exact ⟨h2.trans hx1_1.1, hx1_1.2⟩
  have hgnew_pre : x₁ ∈ uIcc a c' ∧ ∀ x ∈ uIcc x₁ c', ∃ u ∈ uIcc a c', E u (g_new u) = x ∧ P u (g_new u) = g_new x := by
    refine ⟨hx1_in', fun x hx => ?_⟩
    have hx1_c2 : 0 ≤ w.sign * (c₂ - x₁) := by
      have ha_c2 : 0 ≤ w.sign * (c₂ - a) := by linarith [cp.hc_a_prev, cp.hc_step]
      have hx1_1 := cp.hg_pre.1
      cases w with
      | attracting =>
        simp only [Wing.sign, one_mul] at ha_c2 ⊢
        rw [uIcc_of_le (by linarith)] at hx1_1
        linarith [hx1_1.2]
      | repelling =>
        simp only [Wing.sign, neg_one_mul] at ha_c2 ⊢
        rw [uIcc_of_ge (by linarith)] at hx1_1
        linarith [hx1_1.1]
    have hsplit_x : x ∈ uIcc x₁ c₂ ∨ x ∈ uIcc c₂ c' := by
      cases w with
      | attracting =>
        simp only [Wing.sign, one_mul] at hx1_c2 hc'_gt
        have h1 : x₁ ≤ c₂ := by linarith
        have h2 : c₂ ≤ c' := by linarith
        rw [uIcc_of_le (h1.trans h2)] at hx
        rw [uIcc_of_le h1, uIcc_of_le h2]
        rcases le_total x c₂ with h | h
        · exact Or.inl ⟨hx.1, h⟩
        · exact Or.inr ⟨h, hx.2⟩
      | repelling =>
        simp only [Wing.sign, neg_one_mul] at hx1_c2 hc'_gt
        have h1 : c₂ ≤ x₁ := by linarith
        have h2 : c' ≤ c₂ := by linarith
        rw [uIcc_of_ge (h2.trans h1)] at hx
        rw [uIcc_of_ge h1, uIcc_of_ge h2]
        rcases le_total c₂ x with h | h
        · exact Or.inl ⟨h, hx.2⟩
        · exact Or.inr ⟨hx.1, h⟩
    rcases hsplit_x with hx1 | hx2
    · obtain ⟨u, hu_in, hEu, hPu⟩ := cp.hg_pre.2 x hx1
      have ha_c2 : 0 ≤ w.sign * (c₂ - a) := by linarith [cp.hc_a_prev, cp.hc_step]
      have hu_ac' : u ∈ uIcc a c' := by
        cases w with
        | attracting =>
          simp only [Wing.sign, one_mul] at ha_c2 hc'_gt
          have h1 : a ≤ c₂ := by linarith
          have h2 : c₂ ≤ c' := by linarith
          rw [uIcc_of_le h1] at hu_in; rw [uIcc_of_le (h1.trans h2)]
          exact ⟨hu_in.1, hu_in.2.trans h2⟩
        | repelling =>
          simp only [Wing.sign, neg_one_mul] at ha_c2 hc'_gt
          have h1 : c₂ ≤ a := by linarith
          have h2 : c' ≤ c₂ := by linarith
          rw [uIcc_of_ge h1] at hu_in; rw [uIcc_of_ge (h2.trans h1)]
          exact ⟨h2.trans hu_in.1, hu_in.2⟩
      have hgu : g_new u = cp.g u := hgnew_lo hu_in
      have hgx : g_new x = cp.g x := by
        have hx_ac2 : x ∈ uIcc a c₂ := by
          have hx1_1 := cp.hg_pre.1
          cases w with
          | attracting =>
            simp only [Wing.sign, one_mul] at ha_c2 hx1_c2
            rw [uIcc_of_le (by linarith)] at hx1_1
            rw [uIcc_of_le (by linarith)] at hx1
            rw [uIcc_of_le (by linarith)]
            exact ⟨hx1_1.1.trans hx1.1, hx1.2⟩
          | repelling =>
            simp only [Wing.sign, neg_one_mul] at ha_c2 hx1_c2
            rw [uIcc_of_ge (by linarith)] at hx1_1
            rw [uIcc_of_ge (by linarith)] at hx1
            rw [uIcc_of_ge (by linarith)]
            exact ⟨hx1.1, hx1.2.trans hx1_1.2⟩
        exact hgnew_lo hx_ac2
      refine ⟨u, hu_ac', ?_, ?_⟩
      · rw [hgu]; exact hEu
      · rw [hgu, hgx]; exact hPu
    · obtain ⟨hux_12, hEux⟩ := hu_spec x hx2
      have hux_ac2 := hsub_12 hux_12
      have ha_c2 : 0 ≤ w.sign * (c₂ - a) := by linarith [cp.hc_a_prev, cp.hc_step]
      have hux_ac' : u_of x ∈ uIcc a c' := by
        cases w with
        | attracting =>
          simp only [Wing.sign, one_mul] at ha_c2 hc'_gt
          have h1 : a ≤ c₂ := by linarith
          have h2 : c₂ ≤ c' := by linarith
          rw [uIcc_of_le h1] at hux_ac2; rw [uIcc_of_le (h1.trans h2)]
          exact ⟨hux_ac2.1, hux_ac2.2.trans h2⟩
        | repelling =>
          simp only [Wing.sign, neg_one_mul] at ha_c2 hc'_gt
          have h1 : c₂ ≤ a := by linarith
          have h2 : c' ≤ c₂ := by linarith
          rw [uIcc_of_ge h1] at hux_ac2; rw [uIcc_of_ge (h2.trans h1)]
          exact ⟨h2.trans hux_ac2.1, hux_ac2.2⟩
      have hgu : g_new (u_of x) = cp.g (u_of x) := hgnew_lo hux_ac2
      refine ⟨u_of x, hux_ac', ?_, ?_⟩
      · rw [hgu]; exact hEux
      · rw [hgu]; exact (hgnew_on_2c' x hx2).symm
  have hc'_cover : E c₂ (g_new c₂) = c' ∨ c' = b := by
    have hgc2 : g_new c₂ = cp.g c₂ := hgnew_lo (right_mem_uIcc : c₂ ∈ uIcc a c₂)
    rw [hgc2]
    dsimp [c']
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hc_a_2 : 0 ≤ w.sign * (c₂ - a) := by linarith [cp.hc_a_prev, cp.hc_step]
  refine ⟨⟨c₂, c', g_new, cp.hc_in, hc'_in_ab, hc'_gt, hc_a_2, hc'_cover, hsub_ac',
    hgnew_lip, hgnew_err, hgnew_tube, hgnew_fwd, hgnew_pre⟩, fun x hx => ?_, ?_⟩
  · exact hgnew_lo hx
  · dsimp [c']
    split_ifs with hle
    · exact Or.inl rfl
    · right
      change w.sign * (b - e_top) ≤ w.sign * (b - c₂) - (U_lo / 2) * h * r^2
      linarith [hdr_c2.1]

/-- Complete 1D boundary-anchored pushforward theorem across all of `uIcc a b`. -/
theorem pushforward_collar_graph
    {w : Wing} {a b r h ρ_v γ C_inc B_sf B_res C_corr U_lo U_hi ℓ : ℝ}
    {Sf_x U_x : ℝ → ℝ} {E P : ℝ → ℝ → ℝ}
    (hsd : DividedStepData w a b r h ρ_v γ C_inc B_sf B_res C_corr U_lo U_hi Sf_x U_x E P)
    (hγh_1 : γ * h ≤ 1)
    (hℓ_init : B_sf + h^2 * r^2 * B_res + (2 * C_corr * h^3) / U_lo ≤ ℓ)
    (h_cone_small : C_inc * h * (1 + ℓ) ≤ 1 / 4)
    (h_cone_lip : C_inc + ℓ * C_inc * r^2 * (1 + ℓ) ≤ γ * ℓ)
    (h_small_inv : C_inc * h * r^2 * (1 + 2 * C_inc * h + 2 * ℓ) ≤ 1 / 2)
    (h_tube_drift : ℓ * (2 * U_hi * h * r^2) ≤ 1 / 2)
    (h_tube_w0 : |h^2 * r^2 * U_x a| ≤ ρ_v)
    (h_err_tube : (C_corr / γ) * h^3 * r^2 + h^2 * r^2 * B_res ≤ ρ_v) :
    let w_corr := fun u => Sf_x u + h^2 * r^2 * U_x u
    let x₁ := E a (w_corr a)
    let B_err := (C_corr / γ) * h^3 * r^4
    ∃ g : ℝ → ℝ,
      (∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, |g x - g y| ≤ ℓ * |x - y|) ∧
      (∀ x ∈ uIcc a b, |r^2 * (g x - w_corr x)| ≤ B_err) ∧
      (∀ x ∈ uIcc a b, |g x - Sf_x x| ≤ ρ_v) ∧
      (∀ u ∈ uIcc a b, E u (g u) ∈ uIcc a b → g (E u (g u)) = P u (g u)) ∧
      x₁ ∈ uIcc a b ∧
      (∀ x ∈ uIcc x₁ b, ∃ u ∈ uIcc a b, E u (g u) = x ∧ P u (g u) = g x) ∧
      (∀ x ∈ uIcc a x₁, x ≠ x₁ → ∀ pre_x ∈ uIcc a b, ∀ pre_v, |pre_v - Sf_x pre_x| ≤ ρ_v →
        ¬ (E pre_x pre_v = x ∧ P pre_x pre_v = g x)) := by
  let w_corr := fun u => Sf_x u + h^2 * r^2 * U_x u
  let x₁ := E a (w_corr a)
  let B_err := (C_corr / γ) * h^3 * r^4
  have hℓ0 : 0 ≤ ℓ := by
    have : 0 ≤ B_sf + h^2 * r^2 * B_res + (2 * C_corr * h^3) / U_lo := by
      positivity [hsd.hBsf, hsd.hh0.le, hsd.hr0.le, hsd.hBres, hsd.hCcorr, hsd.hlo.le]
    linarith [hℓ_init]
  obtain ⟨cp₀, _, _, h_excl⟩ :=
    collarPartial_seed hsd hγh_1 hℓ_init h_cone_small h_small_inv h_tube_w0 h_err_tube
  let d_step := (U_lo / 2) * h * r^2
  have hd_pos : 0 < d_step := mul_pos (mul_pos (half_pos hsd.hlo) hsd.hh0) (sq_pos_of_pos hsd.hr0)
  have hmain : ∀ N : ℕ, ∀ cp : CollarPartial w a b x₁ ρ_v ℓ B_err r h Sf_x w_corr E P,
      Set.EqOn cp.g cp₀.g (uIcc a x₁) →
      w.sign * (b - cp.c) < (N : ℝ) * d_step →
      ∃ cp_top : CollarPartial w a b x₁ ρ_v ℓ B_err r h Sf_x w_corr E P,
        cp_top.c = b ∧ Set.EqOn cp_top.g cp₀.g (uIcc a x₁) := by
    intro N
    induction N with
    | zero =>
      intro cp _ hlt
      exfalso
      have h0 : 0 ≤ w.sign * (b - cp.c) := by
        have hab_ord := hsd.ab_ord
        cases w with
        | attracting =>
          simp only [Wing.sign, one_mul] at hab_ord ⊢
          have h1 := cp.hc_in; rw [uIcc_of_le (by linarith)] at h1; linarith [h1.2]
        | repelling =>
          simp only [Wing.sign, neg_one_mul] at hab_ord ⊢
          have h1 := cp.hc_in; rw [uIcc_of_ge (by linarith)] at h1; linarith [h1.1]
      simp at hlt
      linarith
    | succ N ih =>
      intro cp h_ag hlt
      have h0 : 0 ≤ w.sign * (b - cp.c) := by
        have hab_ord := hsd.ab_ord
        cases w with
        | attracting =>
          simp only [Wing.sign, one_mul] at hab_ord ⊢
          have h1 := cp.hc_in; rw [uIcc_of_le (by linarith)] at h1; linarith [h1.2]
        | repelling =>
          simp only [Wing.sign, neg_one_mul] at hab_ord ⊢
          have h1 := cp.hc_in; rw [uIcc_of_ge (by linarith)] at h1; linarith [h1.1]
      rcases eq_or_lt_of_le h0 with heq | hpos
      · have hcb : cp.c = b := by
          cases w <;> simp only [Wing.sign] at heq <;> linarith
        exact ⟨cp, hcb, h_ag⟩
      · obtain ⟨cp', h_ag', hstep_dec⟩ :=
          collarPartial_step hsd hℓ0 h_cone_small h_cone_lip h_tube_drift h_err_tube cp hpos
        have hx1_sub : uIcc a x₁ ⊆ uIcc a cp.c := by
          have ha_c : 0 ≤ w.sign * (cp.c - a) := by linarith [cp.hc_a_prev, cp.hc_step]
          have hx1_1 := cp.hg_pre.1
          exact uIcc_sub_of_wing_ord ha_c left_mem_uIcc hx1_1 (by
            cases w with
            | attracting =>
              simp only [Wing.sign, one_mul] at ha_c ⊢
              rw [uIcc_of_le (by linarith)] at hx1_1
              exact sub_nonneg.mpr hx1_1.1
            | repelling =>
              simp only [Wing.sign, neg_one_mul] at ha_c ⊢
              rw [uIcc_of_ge (by linarith)] at hx1_1
              linarith [hx1_1.2])
        have h_ag'_0 : Set.EqOn cp'.g cp₀.g (uIcc a x₁) := fun u hu =>
          (h_ag' (hx1_sub hu)).trans (h_ag hu)
        rcases hstep_dec with hcb' | hdec
        · exact ⟨cp', hcb', h_ag'_0⟩
        · have hlt' : w.sign * (b - cp'.c) < (N : ℝ) * d_step := by
            have hcast : ((N.succ : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
            rw [hcast] at hlt
            linarith [hlt, hdec, show d_step = (U_lo / 2) * h * r^2 from rfl]
          exact ih cp' h_ag'_0 hlt'
  obtain ⟨N, hN⟩ := exists_nat_gt ((w.sign * (b - cp₀.c)) / d_step)
  have hN' : w.sign * (b - cp₀.c) < (N : ℝ) * d_step := (div_lt_iff₀ hd_pos).mp hN
  obtain ⟨cp_top, hcb_top, h_ag_top⟩ := hmain N cp₀ (fun _ _ => rfl) hN'
  refine ⟨cp_top.g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hcb_top] using cp_top.hg_lip
  · simpa [hcb_top] using cp_top.hg_err
  · simpa [hcb_top] using cp_top.hg_tube
  · simpa [hcb_top] using cp_top.hg_fwd
  · simpa [hcb_top] using cp_top.hg_pre.1
  · simpa [hcb_top] using cp_top.hg_pre.2
  · intro x hx hne pre_x hpx prev hpv ⟨hE, hP⟩
    rw [h_ag_top hx] at hP
    exact h_excl x hx hne pre_x hpx prev hpv ⟨hE, hP⟩

end PushforwardEngine

section AnchoredCollarGraph

private def wingFlip : Wing → Wing
  | .attracting => .repelling
  | .repelling => .attracting

private theorem wingFlip_sign (w : Wing) : (wingFlip w).sign = -w.sign := by
  cases w <;> simp [wingFlip, Wing.sign]

private theorem twice_inverse_eq {n : ℕ} (T : Table n) :
    inverseTable (inverseTable T) = T := by
  ext <;> simp [inverseTable]

private theorem oriented_wingFlip {n : ℕ} (T : Table n) (w : Wing) :
    oriented T (wingFlip w) = inverseTable (oriented T w) := by
  cases w
  · rfl
  · simp [wingFlip, oriented, twice_inverse_eq]

private theorem chartInput_dividedHeight {φ : ℝ → ℝ} {ν : ℝ} (hν : ν ≠ 0) (p : Plane) (L : ℝ) :
    chartInput φ ν (dividedHeight φ ν p) (p.1, L) = p := by
  ext <;> simp [chartInput, liftHeight, dividedHeight]
  field_simp [hν]
  ring

private theorem dividedHeight_chartInput {φ : ℝ → ℝ} {ν : ℝ} (hν : ν ≠ 0) (v x L : ℝ) :
    dividedHeight φ ν (chartInput φ ν v (x, L)) = v := by
  simp [dividedHeight, chartInput, liftHeight]
  field_simp [hν]

/-- Quadratic critical-slope estimate `|deriv (φ_s J) x - 2 * x| ≤ U.δ / 8` and
`|φ_s J x| ≤ d / 4` on `|x| ≤ 3 * U.δ`, valid even at shrunken `U.δ ≤ δ_s / 2`. -/
theorem critical_slope_and_height_on_box {P_7 δ_s d : ℝ} {U : Uniform}
    {φ : ℝ → ℝ} {Ω ρ : Radii} {G : Set (Data ρ)} (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) {J : Data ρ} (hJ : J ∈ G)
    (valid : U.valid) (hP7 : 1 ≤ P_7) (hδs : 0 < δ_s) (_hd : 0 < d)
    (h3δs : 3 * U.δ < 3 * δ_s) (hδP7 : U.δ ≤ 1 / (320 * P_7))
    (hδ320 : U.δ ≤ 1 / 320) (hδd4 : U.δ < d / 4)
    (h0 : φ 0 = 0) (hd0 : deriv φ 0 = 0)
    (hφ_jet : ∀ x, |x| < 3 * δ_s → JetBound (𝕜 := ℝ) 7 P_7 φ x)
    (hφ_zero : ∀ x, |x| ≤ 3 * U.δ → (parts J 0 0 (x, φ x)).1 = 0 ∧ ContDiffAt ℝ ω φ x) :
    ∀ x, |x| ≤ 3 * U.δ → |φ x| ≤ d / 4 ∧ |deriv φ x - 2 * x| ≤ U.δ / 8 := by
  have h0_disc : (0 : C4) ∈ disc ρ := fun i => by
    simp only [Pi.zero_apply, norm_zero]
    exact (hΩ i).1.trans (hΩ i).2
  have hzero_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), (parts J 0 0 (t, φ t)).1 = 0 := by
    filter_upwards [Ioo_mem_nhds (by linarith [valid.1] : -(3 * U.δ) < 0)
      (by linarith [valid.1] : (0 : ℝ) < 3 * U.δ)] with t ht
    exact (hφ_zero t (abs_lt.mpr ht).le).1
  have h2 : iteratedDeriv 2 φ 0 = 2 :=
    critical_second_deriv_at_zero hn hJ h0 hd0 (hφ_zero 0 (by simp [valid.1.le])).2 hzero_nhds h0_disc
  have hslope : ∀ x, |x| ≤ 3 * U.δ → |deriv φ x - 2 * x| ≤ U.δ / 8 := fun x hx => by
    have hx_s : |x| < 3 * δ_s := hx.trans_lt h3δs
    have hq := critical_slope_quadratic_bound hP7 hδs hd0 h2 hφ_jet hx_s
    have hx2 : |x|^2 ≤ 9 * U.δ^2 := by
      have hab : |x| ≤ 3 * U.δ := hx
      calc |x|^2 = |x| * |x| := by ring
        _ ≤ (3 * U.δ) * (3 * U.δ) := mul_le_mul hab hab (abs_nonneg _) (by positivity [valid.1.le])
        _ = 9 * U.δ^2 := by ring
    have hP7U : P_7 * U.δ ≤ 1 / 320 := by
      have hden : 0 < 320 * P_7 := by positivity
      have h1 := (le_div_iff₀ hden).mp hδP7
      linarith
    calc |deriv φ x - 2 * x| ≤ P_7 * |x|^2 := hq
      _ ≤ P_7 * (9 * U.δ^2) := mul_le_mul_of_nonneg_left hx2 (by linarith)
      _ = 9 * (P_7 * U.δ) * U.δ := by ring
      _ ≤ 9 * (1 / 320) * U.δ := by gcongr; exact valid.1.le
      _ ≤ U.δ / 8 := by linarith [valid.1]
  have hφ_bd : ∀ x, |x| ≤ 3 * U.δ → |φ x| ≤ d / 4 := fun x hx => by
    have hI : Convex ℝ (Icc (-(3 * U.δ)) (3 * U.δ)) := convex_Icc (-(3 * U.δ)) (3 * U.δ)
    have hdrv : ∀ t ∈ Icc (-(3 * U.δ)) (3 * U.δ), |deriv φ t| ≤ (49 / 8) * U.δ := fun t ht => by
      have hts := abs_le.mpr ht
      have hs := hslope t hts
      have htri : |deriv φ t| ≤ |deriv φ t - 2 * t| + |2 * t| := by
        simpa only [sub_add_cancel] using abs_add_le (deriv φ t - 2 * t) (2 * t)
      have h2t : |2 * t| ≤ 6 * U.δ := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      linarith
    have hdiff : ∀ t ∈ Icc (-(3 * U.δ)) (3 * U.δ),
        DifferentiableWithinAt ℝ φ (Icc (-(3 * U.δ)) (3 * U.δ)) t ∧
        |derivWithin φ (Icc (-(3 * U.δ)) (3 * U.δ)) t| ≤ (49 / 8) * U.δ := fun t ht => by
      have hts := abs_le.mpr ht
      have hda := ((hφ_zero t hts).2.differentiableAt (by decide))
      refine ⟨hda.differentiableWithinAt, ?_⟩
      rw [hda.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (by linarith [valid.1] : -(3 * U.δ) < 3 * U.δ) t ht)]
      exact hdrv t ht
    have h0_mem : (0 : ℝ) ∈ Icc (-(3 * U.δ)) (3 * U.δ) := ⟨by linarith [valid.1], by linarith [valid.1]⟩
    have hmv := hI.norm_image_sub_le_of_norm_derivWithin_le
      (fun t ht => (hdiff t ht).1) (fun t ht => (hdiff t ht).2)
      h0_mem (abs_le.mp hx)
    rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hU2 : (49 / 8) * U.δ * |x| ≤ U.δ := by
      have h1 : |x| ≤ 3 * U.δ := hx
      have h2 : (147 / 8) * U.δ ≤ 1 := by linarith
      calc (49 / 8) * U.δ * |x| ≤ (49 / 8) * U.δ * (3 * U.δ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity [valid.1.le])
        _ = ((147 / 8) * U.δ) * U.δ := by ring
        _ ≤ 1 * U.δ := mul_le_mul_of_nonneg_right h2 valid.1.le
        _ = U.δ := one_mul _
    linarith
  exact fun x hx => ⟨hφ_bd x hx, hslope x hx⟩

/-- Build `CollarChartBounds` on `(U_box, φ_s, d_box = 2 * d)` from the shrunken
critical box and `FieldBox`. -/
theorem collarChartBounds_of_critical {Ω ρ : Radii} {G : Set (Data ρ)} {F : Family}
    {U : Uniform} {φ_s : Data ρ → ℝ → ℝ}
    {b d Kb P_7 δ_s R_box H_box A Bt W : ℝ}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (box : FieldBox Ω ρ G b Kb (1 / 128))
    (valid : U.valid) (hd : 0 < d) (hdb : 2 * d ≤ b)
    (hδ_d4 : U.δ < d / 4) (hδ_320 : U.δ ≤ 1 / 320)
    (hP7 : 1 ≤ P_7) (hδs : 0 < δ_s) (h3δs : 3 * U.δ < 3 * δ_s)
    (hδP7 : U.δ ≤ 1 / (320 * P_7))
    (hφ0 : ∀ J ∈ G, φ_s J 0 = 0 ∧ deriv (φ_s J) 0 = 0)
    (hφ_jet : ∀ J ∈ G, ∀ x, |x| < 3 * δ_s → JetBound (𝕜 := ℝ) 7 P_7 (φ_s J) x)
    (hφ_zero : ∀ J ∈ G, ∀ x, |x| ≤ 3 * U.δ → (parts J 0 0 (x, φ_s J x)).1 = 0 ∧ ContDiffAt ℝ ω (φ_s J) x)
    (hBt1 : 1 ≤ Bt) (hW1 : 1 ≤ W)
    (htabs : ∀ θ : F.Param, ∀ w : Wing,
      A06.RowBound (oriented (F.atParam θ) w).1 Bt ∧ ∑ i, |(oriented (F.atParam θ) w).2.1 i| ≤ Bt)
    (hdet : ∀ L ∈ Icc (U.Llo - 1) (U.Lhi + 1), |L| ≤ W)
    (hradii : ∀ r ∈ Ioc 0 R_box, r^2 ≤ 1 ∧ r^2 * (A + 2) ≤ 2 * d / 8 ∧ r^2 * W ≤ 2 * d / 8)
    (hsteps : H_box * Bt * Kb ≤ U.δ / 16) :
    let d_box := 2 * d
    let U_box : Uniform := ⟨U.δ, U.Llo, U.Lhi, U.graphBound, 1 / 16, 1, ball 0 (d_box / 2), ball 0 d_box⟩
    U_box.valid ∧
    CollarChartBounds Ω G F U_box φ_s R_box H_box A d_box Kb (1 / 128) Bt W := by
  let d_box := 2 * d
  let U_box : Uniform := ⟨U.δ, U.Llo, U.Lhi, U.graphBound, 1 / 16, 1, ball 0 (d_box / 2), ball 0 d_box⟩
  have hd_box : 0 < d_box := by dsimp [d_box]; positivity
  have hvalid_box : U_box.valid :=
    ⟨valid.1, valid.2.1, valid.2.2.1, by norm_num, by norm_num,
      isOpen_ball, isOpen_ball, ball_subset_ball (by linarith [hd_box])⟩
  refine ⟨hvalid_box, ?_⟩
  refine ⟨fieldBox_shrink box hd_box hdb, ⟨by norm_num, le_rfl⟩, hBt1, hW1, rfl, ?_, ?_, htabs, hdet, hradii, hsteps, ⟨rfl, rfl, rfl⟩⟩
  · dsimp [U_box, d_box]; linarith
  · intro J hJ x hx
    have hc := critical_slope_and_height_on_box hΩ hn hJ valid hP7 hδs hd h3δs hδP7 hδ_320 hδ_d4
      (hφ0 J hJ).1 (hφ0 J hJ).2 (hφ_jet J hJ) (hφ_zero J hJ) x hx
    exact ⟨hc.1.trans (by linarith), (hφ_zero J hJ x hx).1, (hφ_zero J hJ x hx).2, hc.2⟩

/-- Exact equivalence between `branch (oriented T w) V (ball 0 d) w.sign h (x, φ x + r^2 * v)`
and `chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v (x, L)` when the chart lies inside
`ball 0 d_box` and `AdmissionStageBox` holds on `ball 0 d`. -/
theorem branch_iff_chartOutput_ball {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ}
    {φ : ℝ → ℝ} {w : Wing} {d d_box Bt K_vec r h x L v C_base : ℝ}
    (hd_le : d ≤ d_box) (_hr0 : 0 < r) (_hh0 : 0 ≤ h)
    (hbox : AdmissionStageBox (oriented T w) (vector J (r^2) (r^2 * L)) d h Bt K_vec)
    (hq : ‖(x, φ x + r^2 * v)‖ ≤ d / 2)
    (hcell : baseCell T J φ d_box (r^2) h v C_base w (x, L)) :
    ∀ p, branch (oriented T w) (vector J (r^2) (r^2 * L)) (ball 0 d) w.sign h (x, φ x + r^2 * v) p ↔
      p = chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v (x, L) := by
  have hsign1 : |w.sign| = 1 := by cases w <;> simp [Wing.sign]
  have hq_in : chartInput φ (r^2) v (x, L) = (x, φ x + r^2 * v) := by
    simp [chartInput, liftHeight]
  have hnorm_z : (vector J (r^2) (r^2 * L)) = vector J (r^2) (r^2 * (x, L).2) := rfl
  have h_imp : ∀ p, branch (oriented T w) (vector J (r^2) (r^2 * L)) (ball 0 d) w.sign h (x, φ x + r^2 * v) p →
      p = chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v (x, L) := by
    intro p hbr
    have hbr_box := branch_mono_domain (ball_subset_ball hd_le) hbr
    rw [← hq_in] at hbr_box
    exact (hcell.physical p).mp hbr_box
  obtain ⟨p₀, hp₀_br, _⟩ := hbox.endpoint hq hsign1
  have hp₀_eq := h_imp p₀ hp₀_br
  intro p
  refine ⟨h_imp p, fun hp => ?_⟩
  subst hp
  exact hp₀_eq ▸ hp₀_br

/-- Reusable oriented endpoint drift estimate for any table `T_any` and sign `|σ| = 1`. -/
private theorem oriented_branch_drift {ρ : Radii} {n : ℕ} {J : Data ρ} {T_any : Table n}
    {U : Uniform} {φ : ℝ → ℝ} {Sf : Wing → Plane → ℝ} {flow : Selection} {w : Wing}
    {d Bt K_vec M_v r h ρ_v L x v σ : ℝ} {out : Plane}
    (hK : 1 ≤ K_vec) (hr0 : 0 < r) (hh0 : 0 < h)
    (hrow : A06.RowBound T_any.1 Bt) (hwt : ∑ i, |T_any.2.1 i| ≤ Bt) (hord : orderTwo T_any)
    (hflow : flowOK U φ J r flow) (hSm_eq : flow.m w x L = φ x + r^2 * Sf w (x, L))
    (hV_fl : ‖vector J (r^2) (r^2 * L) (x, flow.m w x L)‖ ≤ M_v * r^2)
    (hV_lip : ∀ u v : Plane, ‖u‖ ≤ d → ‖v‖ ≤ d →
      ‖vector J (r^2) (r^2 * L) u - vector J (r^2) (r^2 * L) v‖ ≤ K_vec * ‖u - v‖)
    (hsmall : h * Bt * K_vec ≤ 1 / 2)
    (hKρ : K_vec * ρ_v ≤ U.driftLo / 4)
    (herr_h : 2 * Bt^2 * K_vec * h * (M_v + K_vec) ≤ U.driftLo / 4)
    (hρ_1 : ρ_v ≤ 1)
    (hq0_room : ‖(x, flow.m w x L)‖ ≤ 3 * d / 8)
    (hrd : r^2 ≤ d / 8)
    (hσ : |σ| = 1)
    (hx : x ∈ collar U.δ w) (hL : L ∈ Icc U.Llo U.Lhi)
    (hv : |v - Sf w (x, L)| ≤ ρ_v)
    (hbr : branch T_any (vector J (r^2) (r^2 * L)) (ball 0 d) σ h (x, φ x + r^2 * v) out) :
    (U.driftLo / 2) * h * r^2 ≤ σ * (out.1 - x) ∧ σ * (out.1 - x) ≤ 2 * U.driftHi * h * r^2 := by
  let V := vector J (r^2) (r^2 * L)
  let q₀ : Plane := (x, flow.m w x L)
  let q : Plane := (x, φ x + r^2 * v)
  have hK0 : 0 ≤ K_vec := by linarith
  have hq0_d : ‖q₀‖ ≤ d := hq0_room.trans (by linarith [norm_nonneg q₀, hq0_room])
  have hqq0 : q - q₀ = (r^2 * (v - Sf w (x, L))) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [q, q₀, hSm_eq]; ring
  have hqq0_norm : ‖q - q₀‖ = r^2 * |v - Sf w (x, L)| := by
    rw [hqq0, norm_smul, Real.norm_eq_abs, show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one,
      abs_mul, abs_of_nonneg (sq_nonneg r)]
  have hq_d : ‖q‖ ≤ d := by
    have h1 : ‖q - q₀‖ ≤ r^2 := by
      rw [hqq0_norm]
      exact mul_le_of_le_one_right (sq_nonneg r) (hv.trans hρ_1)
    have h2 : q = q₀ + (q - q₀) := by ring
    rw [h2]
    exact (norm_add_le q₀ (q - q₀)).trans (by linarith)
  have hV_diff : ‖V q - V q₀‖ ≤ (U.driftLo / 4) * r^2 := by
    calc ‖V q - V q₀‖ ≤ K_vec * ‖q - q₀‖ := hV_lip q q₀ hq_d hq0_d
      _ = K_vec * (r^2 * |v - Sf w (x, L)|) := by rw [hqq0_norm]
      _ ≤ K_vec * (r^2 * ρ_v) := by gcongr
      _ = (K_vec * ρ_v) * r^2 := by ring
      _ ≤ (U.driftLo / 4) * r^2 := by gcongr
  have hVq_norm : ‖V q‖ ≤ (M_v + K_vec) * r^2 := by
    have htri : ‖V q‖ ≤ ‖V q₀‖ + ‖V q - V q₀‖ := by
      simpa only [add_sub_cancel] using norm_add_le (V q₀) (V q - V q₀)
    have h2 : ‖V q - V q₀‖ ≤ K_vec * r^2 := by
      calc ‖V q - V q₀‖ ≤ K_vec * (r^2 * |v - Sf w (x, L)|) := by rw [← hqq0_norm]; exact hV_lip q q₀ hq_d hq0_d
        _ ≤ K_vec * (r^2 * 1) := by gcongr; exact hv.trans hρ_1
        _ = K_vec * r^2 := by ring
    exact (htri.trans (add_le_add hV_fl h2)).trans_eq (by ring)
  have hcerr := continued_endpoint_error hbr hh0.le hrow hwt hord.2.1 hK0
    (by rw [abs_mul, hσ, one_mul, abs_of_pos hh0]; exact hsmall) hV_lip
  have hrem_fst : |out.1 - x - (σ * h) * (V q).1| ≤ (U.driftLo / 4) * h * r^2 := by
    have h1 := (norm_fst_le _).trans hcerr
    simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at h1
    have h2 : 2 * Bt^2 * K_vec * (σ * h)^2 * ‖V q‖ ≤ (U.driftLo / 4) * h * r^2 := by
      have hsq : (σ * h)^2 = h^2 := by
        rw [mul_pow, show σ^2 = 1 by rw [← sq_abs, hσ]; norm_num, one_mul]
      rw [hsq]
      calc 2 * Bt^2 * K_vec * h^2 * ‖V q‖
          ≤ 2 * Bt^2 * K_vec * h^2 * ((M_v + K_vec) * r^2) := by gcongr
        _ = (2 * Bt^2 * K_vec * h * (M_v + K_vec)) * h * r^2 := by ring
        _ ≤ (U.driftLo / 4) * h * r^2 := by gcongr
    exact h1.trans h2
  have hfl_paste : flow.paste U.δ w x L = flow.m w x L := by dsimp [Selection.paste]; split_ifs; rfl
  have hfl_dr := (hflow.2 w x (Or.inl hx) L hL).2
  rw [hfl_paste] at hfl_dr
  change U.driftLo * r^2 ≤ (V q₀).1 ∧ (V q₀).1 ≤ U.driftHi * r^2 at hfl_dr
  have hV1_diff : |(V q).1 - (V q₀).1| ≤ (U.driftLo / 4) * r^2 :=
    (norm_fst_le _).trans hV_diff
  have hVq1_lo : (3 * U.driftLo / 4) * r^2 ≤ (V q).1 := by
    have h1 := (abs_le.mp hV1_diff).1
    linarith [hfl_dr.1]
  have hVq1_hi : (V q).1 ≤ (U.driftHi + U.driftLo / 4) * r^2 := by
    have h1 := (abs_le.mp hV1_diff).2
    linarith [hfl_dr.2]
  have hlo_hi : U.driftLo ≤ U.driftHi := (mul_le_mul_iff_left₀ (sq_pos_of_pos hr0)).mp (hfl_dr.1.trans hfl_dr.2)
  have hs_err : |σ * (out.1 - x) - h * (V q).1| ≤ (U.driftLo / 4) * h * r^2 := by
    have heq : σ * (out.1 - x) - h * (V q).1 = σ * (out.1 - x - (σ * h) * (V q).1) := by
      have hs2 : σ * σ = 1 := by
        rcases abs_eq zero_le_one |>.mp hσ with h1 | h1 <;> rw [h1] <;> norm_num
      calc σ * (out.1 - x) - h * (V q).1 = σ * (out.1 - x) - (σ * σ) * h * (V q).1 := by rw [hs2, one_mul]
        _ = σ * (out.1 - x - (σ * h) * (V q).1) := by ring
    rw [heq, abs_mul, hσ, one_mul]
    exact hrem_fst
  have hbs := abs_le.mp hs_err
  have hprod_lo : (3 * U.driftLo / 4) * h * r^2 ≤ h * (V q).1 := by
    calc (3 * U.driftLo / 4) * h * r^2 = h * ((3 * U.driftLo / 4) * r^2) := by ring
      _ ≤ h * (V q).1 := mul_le_mul_of_nonneg_left hVq1_lo hh0.le
  have hprod_hi : h * (V q).1 ≤ (U.driftHi + U.driftLo / 4) * h * r^2 := by
    calc h * (V q).1 ≤ h * ((U.driftHi + U.driftLo / 4) * r^2) := mul_le_mul_of_nonneg_left hVq1_hi hh0.le
      _ = (U.driftHi + U.driftLo / 4) * h * r^2 := by ring
  exact ⟨by linarith, by linarith⟩

set_option maxHeartbeats 1000000 in
/-- Construct the `DividedStepData` bundle on `(outerCollarEnd U.δ w, innerCollarEnd U.δ w)`
from `uniform_divided_increment_jets`, `divided_step_vertical_contraction`,
`oriented_branch_drift`, and `collar_point_one_step_contraction`. -/
theorem divided_step_data_of_collar {ρ : Radii} {n₀ n : ℕ} {J : Data ρ}
    {T₀ : Table n₀} {T : Table n} {U U_box : Uniform} {φ : ℝ → ℝ}
    {Sf : Wing → Plane → ℝ} {flow : Selection} {U_corr : Wing → Plane → ℝ}
    {w : Wing} {d d_box K_vec Bt H A M_v M_vv P_7 B_sf B_res A_cub C_inc C_base r h L : ℝ}
    (valid : U.valid) (hstage : U.stageRegion = ball 0 d) (hgraph : U.graphRegion = ball 0 (d / 2))
    (hd : 0 < d) (hd_le : d ≤ d_box) (hK : 1 ≤ K_vec) (hBt1 : 1 ≤ Bt) (hH : 0 < H) (hH1 : H ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hh : h ∈ Ioc 0 H) (hP7 : 1 ≤ P_7) (hBsf : 0 ≤ B_sf)
    (hBsf_A : B_sf ≤ A) (hAc0 : 0 ≤ A_cub) (hBr0 : 0 ≤ B_res) (hMv0 : 0 ≤ M_v) (hMvv0 : 0 ≤ M_vv)
    (hCinc : 1 ≤ C_inc) (_hCbase : 0 < C_base)
    (_hT₀_ord : orderTwo T₀) (hT_ord : orderTwo T)
    (hrow : A06.RowBound T.1 Bt) (hinv : A06.RowBound (inverseTable T).1 Bt) (hwt : ∑ i, |T.2.1 i| ≤ Bt)
    (hrow_w : A06.RowBound (oriented T w).1 Bt) (hwt_w : ∑ i, |(oriented T w).2.1 i| ≤ Bt)
    (halpha : Cubic.alpha (oriented T w) = Cubic.alpha T₀)
    (hbeta : Cubic.beta (oriented T w) = Cubic.beta T₀)
    (hU_rect_eq : U_box.δ = U.δ ∧ U_box.Llo = U.Llo ∧ U_box.Lhi = U.Lhi)
    (hflow : flowOK U φ J r flow)
    (hSf_jet : boundedJointJet 6 B_sf (Sf w))
    (hSm_eq : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi, flow.m w u μ = φ u + r^2 * Sf w (u, μ))
    (hφ_reg : ∀ t, |t| ≤ 3 * U.δ → JetBound (𝕜 := ℝ) 7 P_7 φ t)
    (hcrit : ∀ u ∈ collar U.δ w, ∀ᶠ t in 𝓝 u, (parts J 0 0 (t, φ t)).1 = 0)
    (hphys_reg : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi, ∀ᶠ t in 𝓝 u, ∀ s ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (physicalRates J) (collarPathArg φ (Sf w) r (t, μ) s))
    (hVamb_reg : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi,
      ContDiffAt ℝ 2 (Vamb J r) ((u, φ u + r^2 * Sf w (u, μ)), r^2 * μ))
    (hVhat_reg : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi,
      ContDiffAt ℝ 1 (dividedFlowRate J φ (Sf w) r) (u, μ))
    (hreg_V : ∀ μ ∈ Icc U.Llo U.Lhi, ∀ u : Plane, ‖u‖ ≤ d → ContDiffAt ℝ ω (vector J (r^2) (r^2 * μ)) u)
    (hjet_V : ∀ μ ∈ Icc U.Llo U.Lhi, ∀ u : Plane, ‖u‖ ≤ d → JetBound (𝕜 := ℝ) 4 K_vec (vector J (r^2) (r^2 * μ)) u)
    (hq0_room : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi, ‖(u, flow.m w u μ)‖ ≤ 3 * d / 8)
    (hV_fl_bd : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi,
      ‖vector J (r^2) (r^2 * μ) (u, flow.m w u μ)‖ ≤ M_v * r^2 ∧
      ‖fderiv ℝ (vector J (r^2) (r^2 * μ)) (u, flow.m w u μ)
        (vector J (r^2) (r^2 * μ) (u, flow.m w u μ))‖ ≤ M_vv * r^4)
    (hD_bd : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi,
      ‖Cubic.defect (Cubic.alpha (oriented T w)) (Cubic.beta (oriented T w))
        (vector J (r^2) (r^2 * μ)) (u, flow.m w u μ)‖ ≤ A_cub * r^4)
    (hU_jet : boundedJointJet 4 B_res (U_corr w))
    (hU_pde : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi,
      w.sign * (vector J (r^2) (r^2 * μ) (u, flow.m w u μ)).1 * fderiv ℝ (U_corr w) (u, μ) (1, 0) +
        w.sign * (collarGraphSlope φ (Sf w) r (u, μ) *
          (fderiv ℝ (vector J (r^2) (r^2 * μ)) (u, flow.m w u μ) (0, 1)).1 -
          (fderiv ℝ (vector J (r^2) (r^2 * μ)) (u, flow.m w u μ) (0, 1)).2) * U_corr w (u, μ) =
        collarDefectCoeff J T₀ φ (Sf w) w r u μ)
    (hdamp : ∀ u ∈ collar U.δ w, U.δ / 2 ≤ collarDampingCoeff J φ (Sf w) w r (u, L))
    (hL : L ∈ Icc U.Llo U.Lhi)
    (hdiv_jets : ∀ z ∈ chartRectangle U_box, ∀ v, |v| ≤ A + 1 →
      let p := fun s : BaseInput => chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) s.2 s.1
      JetBound (𝕜 := ℝ) 1 (C_inc * h * r^2) (fun s => (p s).1 - s.1.1) (z, v) ∧
      JetBound (𝕜 := ℝ) 1 (C_inc * h) (fun s => dividedHeight φ (r^2) (p s) - s.2) (z, v))
    (hbase : ∀ u ∈ Icc (-(5 * U.δ / 2)) (5 * U.δ / 2), ∀ v, |v| ≤ A + 1 →
      baseCell T J φ d_box (r^2) h v C_base w (u, L))
    (hr_vroom : r^2 ≤ d / 8) (hCh_half : C_inc * h ≤ 1 / 2)
    (hCh_out : C_inc * H * r^2 ≤ U.δ / 2) (hUδ8 : U.δ ≤ 1 / 8)
    (small_st : 2 * H * Bt * K_vec ≤ 1 / 2) (stay : 2 * H * Bt * K_vec ≤ d / 4) (small_fl : H * K_vec ≤ 1 / 2)
    (hstay_ode : 3 * H * K_vec ≤ d / 4) (hstay_drift : 2 * H * U.driftHi ≤ U.δ / 4)
    (hcub_stay : (A_cub + cubicDefectBound K_vec Bt H M_v M_vv * H) * H^2 ≤ U.driftLo / 2)
    (hcorr_room : H^2 * B_res ≤ d / 8)
    (h_tube_res : H^2 * B_res ≤ min (min (1 / 2) (2 * U.graphBound)) (U.driftLo / (4 * K_vec)))
    (hcorr_stay : collarStepStepLipBound K_vec H M_v M_vv Bt A_cub * H +
      (K_vec * B_res + 6 * Bt^2 * K_vec^2 * H * B_res + 4 * Bt * K_vec * H^2 * B_res^2) * H^2 ≤ U.driftLo / 2)
    (h_drift_small : 2 * Bt^2 * K_vec * H * (M_v + K_vec) ≤ U.driftLo / 4)
    (hcontract_small : collarContractCheck U.δ K_vec Bt H P_7 U.graphBound B_res U.driftHi r)
    (h_small_dv :
      let D_p := K_vec + 6 * Bt^2 * K_vec^2 * H + 8 * Bt * K_vec
      r^2 * (B_sf * K_vec + 8 * Bt * K_vec * (1 + P_7) + K_vec * (1 + P_7) + P_7 * C_inc * D_p * H) +
        (6 * Bt^2 * K_vec^2 * (1 + P_7) + 2 * P_7 * D_p^2) * h ≤ U.δ / 4 ∧
      h * ((1 + P_7) * K_vec) ≤ 1 / 2) :
    let ρ_v := min (min (1 / 2) (2 * U.graphBound)) (U.driftLo / (4 * K_vec))
    let C_corr := collarCorrDefectBound K_vec Bt H M_v M_vv P_7 U.graphBound U.driftHi A_cub B_res
    let E := fun x v => (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v (x, L)).1
    let P := fun x v => dividedHeight φ (r^2) (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v (x, L))
    DividedStepData w (outerCollarEnd U.δ w) (innerCollarEnd U.δ w) r h ρ_v (U.δ / 4)
      C_inc B_sf B_res C_corr U.driftLo U.driftHi (fun x => Sf w (x, L)) (fun x => U_corr w (x, L)) E P := by
  let ρ_v := min (min (1 / 2) (2 * U.graphBound)) (U.driftLo / (4 * K_vec))
  let C_corr := collarCorrDefectBound K_vec Bt H M_v M_vv P_7 U.graphBound U.driftHi A_cub B_res
  let E := fun x v => (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v (x, L)).1
  let P := fun x v => dividedHeight φ (r^2) (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v (x, L))
  let V := vector J (r^2) (r^2 * L)
  let T_w := oriented T w
  have hK0 : 0 ≤ K_vec := by linarith
  have hρ_pos : 0 < ρ_v :=
    lt_min (lt_min (by norm_num) (mul_pos (by norm_num) valid.2.2.1))
      (div_pos valid.2.2.2.1 (by positivity))
  have hρ_half : ρ_v ≤ 1 / 2 := (min_le_left ..).trans (min_le_left ..)
  have hρ_gr : ρ_v ≤ 2 * U.graphBound := (min_le_left ..).trans (min_le_right ..)
  have hKρ : K_vec * ρ_v ≤ U.driftLo / 4 := by
    have h1 : ρ_v ≤ U.driftLo / (4 * K_vec) := min_le_right ..
    have h4K : 0 < 4 * K_vec := by positivity
    have h2 := (le_div_iff₀ h4K).mp h1
    linarith
  have hγ_pos : 0 < U.δ / 4 := by linarith [valid.1]
  have hγh : (U.δ / 4) * h ≤ 1 / 2 := by
    have h1 : h * ((1 + P_7) * K_vec) ≤ 1 / 2 := h_small_dv.2
    have hlo : U.δ / 4 ≤ 1 := by linarith [hUδ8]
    have hhi : 1 ≤ (1 + P_7) * K_vec := by nlinarith
    have hd_lt : U.δ / 4 ≤ (1 + P_7) * K_vec := hlo.trans hhi
    nlinarith [hh.1, hd_lt, h1]
  have hlo_hi : U.driftLo ≤ U.driftHi := by
    have hfl := (hflow.2 w (outerCollarEnd U.δ w)
      (Or.inl (by cases w <;> simp [outerCollarEnd, collar] <;> linarith [valid.1])) L hL).2
    exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hr0)).mp (hfl.1.trans hfl.2)
  have hiu_sub : uIcc (outerCollarEnd U.δ w) (innerCollarEnd U.δ w) = collar U.δ w := uIcc_eq_of_wing valid w
  have hab_ord : 0 < w.sign * (innerCollarEnd U.δ w - outerCollarEnd U.δ w) := by
    cases w <;> simp [outerCollarEnd, innerCollarEnd, Wing.sign] <;> linarith [valid.1]
  have hV_bd : ∀ u, ‖u‖ ≤ d → ‖V u‖ ≤ K_vec := fun u hu => by
    simpa only [norm_iteratedFDeriv_zero] using (hjet_V L hL u hu).2 0 (by decide)
  have hV_lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u - V v‖ ≤ K_vec * ‖u - v‖ := fun u v hu hv => by
    have hconv : Convex ℝ (closedBall (0 : Plane) d) := convex_closedBall 0 d
    exact hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hreg_V L hL z (mem_closedBall_zero_iff.mp hz)).differentiableAt (by decide))
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact (hjet_V L hL z (mem_closedBall_zero_iff.mp hz)).2 1 (by decide))
      (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
  have hsmall1 : h * Bt * K_vec ≤ 1 / 2 := by
    have hHBK : 0 ≤ H * Bt * K_vec := mul_nonneg (mul_nonneg hH.le (zero_le_one.trans hBt1)) hK0
    calc h * Bt * K_vec ≤ H * Bt * K_vec := by gcongr; exact hh.2
      _ ≤ 2 * H * Bt * K_vec := by linarith
      _ ≤ 1 / 2 := small_st
  have hstay1 : h * Bt * K_vec ≤ d / 4 := by
    have hHBK : 0 ≤ H * Bt * K_vec := mul_nonneg (mul_nonneg hH.le (zero_le_one.trans hBt1)) hK0
    calc h * Bt * K_vec ≤ H * Bt * K_vec := by gcongr; exact hh.2
      _ ≤ 2 * H * Bt * K_vec := by linarith
      _ ≤ d / 4 := stay
  have hbox_w : AdmissionStageBox T_w V d h Bt K_vec :=
    (⟨hd, hh.1.le, hBt1, hK, hrow, hinv, hwt, hsmall1, hstay1, hV_bd, hV_lip⟩ :
      AdmissionStageBox T V d h Bt K_vec).orient w
  have hT_w_ord : orderTwo T_w := by
    cases w
    · exact hT_ord
    · exact (Cubic.inverse_coordinates hT_ord).1
  have hrect_x : ∀ x ∈ uIcc (outerCollarEnd U.δ w) (innerCollarEnd U.δ w), (x, L) ∈ chartRectangle U_box := by
    intro x hx
    rw [hiu_sub] at hx
    have hxp := abs_le.mp ((collar_coordinate_bound valid w hx).trans (by linarith [valid.1] : 2 * U.δ ≤ 5 * U.δ / 2))
    refine ⟨⟨by linarith [hU_rect_eq.1], by linarith [hU_rect_eq.1]⟩, ⟨by linarith [hU_rect_eq.2.1, hL.1], by linarith [hU_rect_eq.2.2, hL.2]⟩⟩
  have hconv_box : Convex ℝ (chartRectangle U_box ×ˢ Icc (-(A + 1)) (A + 1)) :=
    ((convex_Icc ..).prod (convex_Icc ..)).prod (convex_Icc ..)
  let p_fn : BaseInput → Plane := fun s => chartOutput T_w J φ d_box (r^2) (w.sign * h) s.2 s.1
  let g₁ : BaseInput → ℝ := fun s => (p_fn s).1 - s.1.1
  let g₂ : BaseInput → ℝ := fun s => dividedHeight φ (r^2) (p_fn s) - s.2
  have hg1_lip : ∀ s₁ ∈ chartRectangle U_box ×ˢ Icc (-(A + 1)) (A + 1),
      ∀ s₂ ∈ chartRectangle U_box ×ˢ Icc (-(A + 1)) (A + 1),
      |g₁ s₁ - g₁ s₂| ≤ C_inc * h * r^2 * ‖s₁ - s₂‖ := by
    intro s₁ hs₁ s₂ hs₂
    rw [← Real.norm_eq_abs]
    exact hconv_box.norm_image_sub_le_of_norm_fderiv_le
      (fun s (hs : s ∈ chartRectangle U_box ×ˢ Icc (-(A + 1)) (A + 1)) =>
        (hdiv_jets s.1 hs.1 s.2 (abs_le.mpr hs.2)).1.regular.differentiableAt (by decide))
      (fun s (hs : s ∈ chartRectangle U_box ×ˢ Icc (-(A + 1)) (A + 1)) => by
        rw [← norm_iteratedFDeriv_one]; exact (hdiv_jets s.1 hs.1 s.2 (abs_le.mpr hs.2)).1.2 1 (by decide))
      hs₂ hs₁
  have hg2_lip : ∀ s₁ ∈ chartRectangle U_box ×ˢ Icc (-(A + 1)) (A + 1),
      ∀ s₂ ∈ chartRectangle U_box ×ˢ Icc (-(A + 1)) (A + 1),
      |g₂ s₁ - g₂ s₂| ≤ C_inc * h * ‖s₁ - s₂‖ := by
    intro s₁ hs₁ s₂ hs₂
    rw [← Real.norm_eq_abs]
    exact hconv_box.norm_image_sub_le_of_norm_fderiv_le
      (fun s (hs : s ∈ chartRectangle U_box ×ˢ Icc (-(A + 1)) (A + 1)) =>
        (hdiv_jets s.1 hs.1 s.2 (abs_le.mpr hs.2)).2.regular.differentiableAt (by decide))
      (fun s (hs : s ∈ chartRectangle U_box ×ˢ Icc (-(A + 1)) (A + 1)) => by
        rw [← norm_iteratedFDeriv_one]; exact (hdiv_jets s.1 hs.1 s.2 (abs_le.mpr hs.2)).2.2 1 (by decide))
      hs₂ hs₁
  have hCc0 : 0 ≤ C_corr := collarCorrDefectBound_nonneg hK0 (zero_le_one.trans hBt1) hH.le
    hMv0 hMvv0 (by linarith) valid.2.2.1.le valid.2.2.2.2.1.le hAc0 hBr0
  refine ⟨hr0, hr1, hh.1, hρ_pos, hρ_half, hγ_pos, hγh, hCinc, hBsf, hBr0, hCc0, valid.2.2.2.1, hlo_hi,
    hab_ord, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _; simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hSf_jet.2 (x, L) 0 (by decide)
  · intro x _ y _
    have hfd := (convex_univ : Convex ℝ univ).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hSf_jet.1.differentiable (by decide) z)
      (fun z _ => by rw [← norm_iteratedFDeriv_one]; exact hSf_jet.2 z 1 (by decide))
      (mem_univ (y, L)) (mem_univ (x, L))
    simpa [Prod.norm_def, Real.norm_eq_abs] using hfd
  · intro x _; simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hU_jet.2 (x, L) 0 (by decide)
  · intro x _ y _
    have hfd := (convex_univ : Convex ℝ univ).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hU_jet.1.differentiable (by decide) z)
      (fun z _ => by rw [← norm_iteratedFDeriv_one]; exact hU_jet.2 z 1 (by decide))
      (mem_univ (y, L)) (mem_univ (x, L))
    simpa [Prod.norm_def, Real.norm_eq_abs] using hfd
  · intro x₁ hx₁ x₂ hx₂ v₁ v₂ hv₁ hv₂
    have hs1 : ((x₁, L), v₁) ∈ chartRectangle U_box ×ˢ Icc (-(A + 1)) (A + 1) :=
      ⟨hrect_x x₁ hx₁, abs_le.mp (hv₁.trans (by linarith))⟩
    have hs2 : ((x₂, L), v₂) ∈ chartRectangle U_box ×ˢ Icc (-(A + 1)) (A + 1) :=
      ⟨hrect_x x₂ hx₂, abs_le.mp (hv₂.trans (by linarith))⟩
    have hn : ‖((x₁, L), v₁) - ((x₂, L), v₂)‖ ≤ |x₁ - x₂| + |v₁ - v₂| := by
      simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, Real.norm_eq_abs]
      rw [max_eq_left (abs_nonneg (x₁ - x₂))]
      exact max_le (le_add_of_nonneg_right (abs_nonneg (v₁ - v₂))) (le_add_of_nonneg_left (abs_nonneg (x₁ - x₂)))
    exact (hg1_lip _ hs1 _ hs2).trans (mul_le_mul_of_nonneg_left hn (by positivity [hCinc, hh.1.le]))
  · intro x₁ hx₁ x₂ hx₂ v hv
    have hs1 : ((x₁, L), v) ∈ chartRectangle U_box ×ˢ Icc (-(A + 1)) (A + 1) :=
      ⟨hrect_x x₁ hx₁, abs_le.mp (hv.trans (by linarith))⟩
    have hs2 : ((x₂, L), v) ∈ chartRectangle U_box ×ˢ Icc (-(A + 1)) (A + 1) :=
      ⟨hrect_x x₂ hx₂, abs_le.mp (hv.trans (by linarith))⟩
    have hdiff := hg2_lip _ hs1 _ hs2
    have heq : g₂ ((x₁, L), v) - g₂ ((x₂, L), v) = P x₁ v - P x₂ v := by dsimp [g₂, P, p_fn]; ring
    have hn : ‖((x₁, L), v) - ((x₂, L), v)‖ = |x₁ - x₂| := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    rw [heq, hn] at hdiff
    exact hdiff
  · intro x hx v₁ v₂ hv₁ hv₂
    have hs1 : ((x, L), v₁) ∈ chartRectangle U_box ×ˢ Icc (-(A + 1)) (A + 1) :=
      ⟨hrect_x x hx, abs_le.mp (hv₁.trans (by linarith))⟩
    have hs2 : ((x, L), v₂) ∈ chartRectangle U_box ×ˢ Icc (-(A + 1)) (A + 1) :=
      ⟨hrect_x x hx, abs_le.mp (hv₂.trans (by linarith))⟩
    have hdiff := hg2_lip _ hs1 _ hs2
    have heq : |g₂ ((x, L), v₁) - g₂ ((x, L), v₂)| = |(v₁ - v₂) - (P x v₁ - P x v₂)| := by
      have h1 : g₂ ((x, L), v₁) - g₂ ((x, L), v₂) = -((v₁ - v₂) - (P x v₁ - P x v₂)) := by
        dsimp [g₂, P, p_fn]; ring
      rw [h1, abs_neg]
    have hn : ‖((x, L), v₁) - ((x, L), v₂)‖ = |v₁ - v₂| := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    rw [heq, hn] at hdiff
    have hch : C_inc * h * |v₁ - v₂| ≤ (1 / 2) * |v₁ - v₂| :=
      mul_le_mul_of_nonneg_right hCh_half (abs_nonneg _)
    have hrev := abs_sub_abs_le_abs_sub (v₁ - v₂) (P x v₁ - P x v₂)
    linarith [hrev, hdiff, hch]
  · intro x hx v₁ v₂ hv₁ hv₂
    rw [hiu_sub] at hx
    have hq_norm {v : ℝ} (hv : |v - Sf w (x, L)| ≤ 1) : ‖(x, φ x + r^2 * v)‖ ≤ d / 2 := by
      have heq : (x, φ x + r^2 * v) = (x, flow.m w x L) + (r^2 * (v - Sf w (x, L))) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp [hSm_eq x hx L hL]; ring
      rw [heq]
      have hnd : ‖(r^2 * (v - Sf w (x, L))) • ((0 : ℝ), (1 : ℝ))‖ ≤ r^2 := by
        rw [norm_smul, Real.norm_eq_abs, show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one,
          abs_mul, abs_of_nonneg (sq_nonneg r)]
        exact mul_le_of_le_one_right (sq_nonneg r) hv
      exact (norm_add_le ..).trans (by linarith [hq0_room x hx L hL, hr_vroom])
    have hv_abs {v : ℝ} (hv : |v - Sf w (x, L)| ≤ 1) : |v| ≤ A + 1 := by
      have hsb : |Sf w (x, L)| ≤ B_sf := by
        simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hSf_jet.2 (x, L) 0 (by decide)
      have h1 := abs_le.mp hsb; have h2 := abs_le.mp hv
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hxp5 := (collar_coordinate_bound valid w hx).trans (by linarith [valid.1] : 2 * U.δ ≤ 5 * U.δ / 2)
    have hcell₁ := hbase x (abs_le.mp hxp5) v₁ (hv_abs hv₁)
    have hcell₂ := hbase x (abs_le.mp hxp5) v₂ (hv_abs hv₂)
    have hbr₁ := (branch_iff_chartOutput_ball hd_le hr0 hh.1.le hbox_w (hq_norm hv₁) hcell₁ (chartOutput T_w J φ d_box (r^2) (w.sign * h) v₁ (x, L))).mpr rfl
    have hbr₂ := (branch_iff_chartOutput_ball hd_le hr0 hh.1.le hbox_w (hq_norm hv₂) hcell₂ (chartOutput T_w J φ d_box (r^2) (w.sign * h) v₂ (x, L))).mpr rfl
    have hp1_x : |E x v₁| ≤ 3 * U.δ := by
      have h1 : |E x v₁ - x| ≤ U.δ / 2 := by
        have hs1 : ((x, L), v₁) ∈ chartRectangle U_box ×ˢ Icc (-(A + 1)) (A + 1) :=
          ⟨hrect_x x (hiu_sub ▸ hx), abs_le.mp (hv_abs hv₁)⟩
        have h0 : |g₁ ((x, L), v₁)| ≤ C_inc * h * r^2 := by
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
            (hdiv_jets (x, L) hs1.1 v₁ (hv_abs hv₁)).1.2 0 (by decide)
        have hr2 : C_inc * h * r^2 ≤ C_inc * H * r^2 := by gcongr; exact hh.2
        exact h0.trans (hr2.trans hCh_out)
      have htr0 : |x| ≤ 2 * U.δ := collar_coordinate_bound valid w hx
      have htri : |E x v₁| ≤ |x| + |E x v₁ - x| := by
        simpa only [add_sub_cancel] using abs_add_le x (E x v₁ - x)
      linarith
    have hp2_x : |E x v₂| ≤ 3 * U.δ := by
      have hs2 : ((x, L), v₂) ∈ chartRectangle U_box ×ˢ Icc (-(A + 1)) (A + 1) :=
        ⟨hrect_x x (hiu_sub ▸ hx), abs_le.mp (hv_abs hv₂)⟩
      have h0 : |E x v₂ - x| ≤ U.δ / 2 := by
        have h1 : |g₁ ((x, L), v₂)| ≤ C_inc * h * r^2 := by
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
            (hdiv_jets (x, L) hs2.1 v₂ (hv_abs hv₂)).1.2 0 (by decide)
        have hr2 : C_inc * h * r^2 ≤ C_inc * H * r^2 := by gcongr; exact hh.2
        exact h1.trans (hr2.trans hCh_out)
      have htr0 : |x| ≤ 2 * U.δ := collar_coordinate_bound valid w hx
      have htri : |E x v₂| ≤ |x| + |E x v₂ - x| := by
        simpa only [add_sub_cancel] using abs_add_le x (E x v₂ - x)
      linarith
    have hp2_dx : |E x v₂ - x| ≤ C_inc * h * r^2 := by
      simpa only [g₁, E, p_fn] using
        (by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
          (hdiv_jets (x, L) (hrect_x x (hiu_sub ▸ hx)) v₂ (hv_abs hv₂)).1.2 0 (by decide) :
          |(p_fn ((x, L), v₂)).1 - x| ≤ C_inc * h * r^2)
    have hv_contr := divided_step_vertical_contraction (d_box := d_box) valid hd hK hBt1 hH hr0 hr1 hh
      hP7 hBsf hCinc hT_ord hrow_w hwt_w (hreg_V L hL) (hjet_V L hL) small_st stay hφ_reg
      hSf_jet (hdamp x hx) hx (by simpa [hSm_eq x hx L hL] using hq0_room x hx L hL)
      hv₁ hv₂ hr_vroom hbr₁ hbr₂ hp2_dx (hVamb_reg x hx L hL) ⟨hp1_x, hp2_x⟩ h_small_dv
    exact hv_contr.trans (by
      have heq1 : (1 - (U.δ / 4) * h) * |v₁ - v₂| = (1 - U.δ / 4 * h) * |v₁ - v₂| := by ring
      rfl)
  · intro x hx v hv
    rw [hiu_sub] at hx
    have hv1 : |v - Sf w (x, L)| ≤ 1 := hv.trans (hρ_half.trans (by norm_num))
    have hq_norm : ‖(x, φ x + r^2 * v)‖ ≤ d / 2 := by
      have heq : (x, φ x + r^2 * v) = (x, flow.m w x L) + (r^2 * (v - Sf w (x, L))) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp [hSm_eq x hx L hL]; ring
      rw [heq]
      have hnd : ‖(r^2 * (v - Sf w (x, L))) • ((0 : ℝ), (1 : ℝ))‖ ≤ r^2 := by
        rw [norm_smul, Real.norm_eq_abs, show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one,
          abs_mul, abs_of_nonneg (sq_nonneg r)]
        exact mul_le_of_le_one_right (sq_nonneg r) hv1
      exact (norm_add_le ..).trans (by linarith [hq0_room x hx L hL, hr_vroom])
    have hv_abs : |v| ≤ A + 1 := by
      have hsb : |Sf w (x, L)| ≤ B_sf := by
        simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hSf_jet.2 (x, L) 0 (by decide)
      have h1 := abs_le.mp hsb; have h2 := abs_le.mp hv1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hxp5 := (collar_coordinate_bound valid w hx).trans (by linarith [valid.1] : 2 * U.δ ≤ 5 * U.δ / 2)
    have hcell := hbase x (abs_le.mp hxp5) v hv_abs
    have hbr := (branch_iff_chartOutput_ball hd_le hr0 hh.1.le hbox_w hq_norm hcell
      (chartOutput T_w J φ d_box (r^2) (w.sign * h) v (x, L))).mpr rfl
    have hsign1 : |w.sign| = 1 := by cases w <;> simp [Wing.sign]
    have herr_h' : 2 * Bt^2 * K_vec * h * (M_v + K_vec) ≤ U.driftLo / 4 := by
      calc 2 * Bt^2 * K_vec * h * (M_v + K_vec) ≤ 2 * Bt^2 * K_vec * H * (M_v + K_vec) := by
            gcongr; exact hh.2
        _ ≤ U.driftLo / 4 := h_drift_small
    exact oriented_branch_drift hK hr0 hh.1 hrow_w hwt_w hT_w_ord hflow
      (hSm_eq x hx L hL) (hV_fl_bd x hx L hL).1 hV_lip hsmall1 hKρ herr_h'
      (hρ_half.trans (by norm_num)) (hq0_room x hx L hL) hr_vroom hsign1 hx hL hv hbr
  · have ha_mem : outerCollarEnd U.δ w ∈ uIcc (outerCollarEnd U.δ w) (innerCollarEnd U.δ w) := left_mem_uIcc
    have ha_col : outerCollarEnd U.δ w ∈ collar U.δ w := by
      cases w <;> simp [outerCollarEnd, collar] <;> linarith [valid.1]
    let w0 := Sf w (outerCollarEnd U.δ w, L) + h^2 * r^2 * U_corr w (outerCollarEnd U.δ w, L)
    have hw0_abs : |h^2 * r^2 * U_corr w (outerCollarEnd U.δ w, L)| ≤ ρ_v := by
      have hUb : |U_corr w (outerCollarEnd U.δ w, L)| ≤ B_res := by
        simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hU_jet.2 (outerCollarEnd U.δ w, L) 0 (by decide)
      have hB : h^2 * r^2 * |U_corr w (outerCollarEnd U.δ w, L)| ≤ H^2 * B_res := by
        calc h^2 * r^2 * |U_corr w (outerCollarEnd U.δ w, L)| ≤ H^2 * 1 * B_res :=
              mul_le_mul
                (mul_le_mul (pow_le_pow_left₀ hh.1.le hh.2 2) (pow_le_one₀ hr0.le hr1)
                  (sq_nonneg r) (by positivity [hH.le]))
                hUb (abs_nonneg _) (by positivity [hH.le])
          _ = H^2 * B_res := by ring
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^2 * r^2)]
      exact hB.trans h_tube_res
    have hw0_tube : |w0 - Sf w (outerCollarEnd U.δ w, L)| ≤ ρ_v := by
      simpa [w0] using hw0_abs
    have hw0_1 : |w0 - Sf w (outerCollarEnd U.δ w, L)| ≤ 1 := hw0_tube.trans (hρ_half.trans (by norm_num))
    have hq_norm : ‖(outerCollarEnd U.δ w, φ (outerCollarEnd U.δ w) + r^2 * w0)‖ ≤ d / 2 := by
      have heq : (outerCollarEnd U.δ w, φ (outerCollarEnd U.δ w) + r^2 * w0) =
          (outerCollarEnd U.δ w, flow.m w (outerCollarEnd U.δ w) L) +
            (r^2 * (w0 - Sf w (outerCollarEnd U.δ w, L))) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp [hSm_eq _ ha_col L hL]; ring
      rw [heq]
      have hnd : ‖(r^2 * (w0 - Sf w (outerCollarEnd U.δ w, L))) • ((0 : ℝ), (1 : ℝ))‖ ≤ r^2 := by
        rw [norm_smul, Real.norm_eq_abs, show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one,
          abs_mul, abs_of_nonneg (sq_nonneg r)]
        exact mul_le_of_le_one_right (sq_nonneg r) hw0_1
      exact (norm_add_le ..).trans (by linarith [hq0_room _ ha_col L hL, hr_vroom])
    have hv_abs : |w0| ≤ A + 1 := by
      have hsb : |Sf w (outerCollarEnd U.δ w, L)| ≤ B_sf := by
        simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hSf_jet.2 (outerCollarEnd U.δ w, L) 0 (by decide)
      have h1 := abs_le.mp hsb; have h2 := abs_le.mp hw0_1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hxp5 := (collar_coordinate_bound valid w ha_col).trans (by linarith [valid.1] : 2 * U.δ ≤ 5 * U.δ / 2)
    have hcell := hbase _ (abs_le.mp hxp5) w0 hv_abs
    have hbr := (branch_iff_chartOutput_ball hd_le hr0 hh.1.le hbox_w hq_norm hcell
      (chartOutput T_w J φ d_box (r^2) (w.sign * h) w0 (outerCollarEnd U.δ w, L))).mpr rfl
    have hsign1 : |w.sign| = 1 := by cases w <;> simp [Wing.sign]
    have herr_h' : 2 * Bt^2 * K_vec * h * (M_v + K_vec) ≤ U.driftLo / 4 := by
      calc 2 * Bt^2 * K_vec * h * (M_v + K_vec) ≤ 2 * Bt^2 * K_vec * H * (M_v + K_vec) := by
            gcongr; exact hh.2
        _ ≤ U.driftLo / 4 := h_drift_small
    have hdr := oriented_branch_drift hK hr0 hh.1 hrow_w hwt_w hT_w_ord hflow
      (hSm_eq _ ha_col L hL) (hV_fl_bd _ ha_col L hL).1 hV_lip hsmall1 hKρ herr_h'
      (hρ_half.trans (by norm_num)) (hq0_room _ ha_col L hL) hr_vroom hsign1 ha_col hL hw0_tube hbr
    have hdr_top : w.sign * (E (outerCollarEnd U.δ w) w0 - outerCollarEnd U.δ w) ≤ U.δ / 4 := by
      calc w.sign * (E (outerCollarEnd U.δ w) w0 - outerCollarEnd U.δ w) ≤ 2 * U.driftHi * h * r^2 := hdr.2
        _ = 2 * U.driftHi * (h * r^2) := by ring
        _ ≤ 2 * U.driftHi * (H * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hh.2 (pow_le_one₀ hr0.le hr1) (sq_nonneg r) hH.le)
              (by positivity [valid.2.2.2.2.1.le])
        _ = 2 * U.driftHi * H := by ring
        _ ≤ U.δ / 4 := by linarith [hstay_drift, valid.2.2.2.1]
    have hdr_pos : 0 ≤ w.sign * (E (outerCollarEnd U.δ w) w0 - outerCollarEnd U.δ w) := by
      have hp : 0 ≤ (U.driftLo / 2) * h * r^2 := by positivity [valid.2.2.2.1.le, hh.1.le]
      exact hp.trans hdr.1
    change E (outerCollarEnd U.δ w) w0 ∈ uIcc (outerCollarEnd U.δ w) (innerCollarEnd U.δ w)
    cases w with
    | attracting =>
      simp only [outerCollarEnd, innerCollarEnd, Wing.sign, one_mul] at hdr_pos hdr_top ⊢
      rw [uIcc_of_le (by linarith [valid.1])]
      exact ⟨by linarith, by linarith [valid.1]⟩
    | repelling =>
      simp only [outerCollarEnd, innerCollarEnd, Wing.sign, neg_one_mul] at hdr_pos hdr_top ⊢
      rw [uIcc_of_ge (by linarith [valid.1])]
      exact ⟨by linarith [valid.1], by linarith⟩
  · intro x hx v hv hEx
    rw [hiu_sub] at hx hEx
    have hv1 : |v - Sf w (x, L)| ≤ 1 := hv.trans (hρ_half.trans (by norm_num))
    let y_in := φ x + r^2 * v
    have hy_norm : ‖(x, y_in)‖ ≤ d / 2 := by
      have heq : (x, y_in) = (x, flow.m w x L) + (r^2 * (v - Sf w (x, L))) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp [y_in, hSm_eq x hx L hL]; ring
      rw [heq]
      have hnd : ‖(r^2 * (v - Sf w (x, L))) • ((0 : ℝ), (1 : ℝ))‖ ≤ r^2 := by
        rw [norm_smul, Real.norm_eq_abs, show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one,
          abs_mul, abs_of_nonneg (sq_nonneg r)]
        exact mul_le_of_le_one_right (sq_nonneg r) hv1
      exact (norm_add_le ..).trans (by linarith [hq0_room x hx L hL, hr_vroom])
    have hy_init : |y_in - (flow.m w x L + h^2 * r^4 * U_corr w (x, L))| ≤ (2 * U.graphBound + H^2 * B_res) * r^2 := by
      have hUb : |U_corr w (x, L)| ≤ B_res := by
        simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hU_jet.2 (x, L) 0 (by decide)
      have heq : y_in - (flow.m w x L + h^2 * r^4 * U_corr w (x, L)) =
          r^2 * (v - Sf w (x, L)) - h^2 * r^4 * U_corr w (x, L) := by
        dsimp [y_in]; rw [hSm_eq x hx L hL]; ring
      rw [heq]
      have h1 : |r^2 * (v - Sf w (x, L))| ≤ 2 * U.graphBound * r^2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
        calc r^2 * |v - Sf w (x, L)| ≤ r^2 * ρ_v := by gcongr
          _ ≤ r^2 * (2 * U.graphBound) := by gcongr
          _ = 2 * U.graphBound * r^2 := by ring
      have h2 : |h^2 * r^4 * U_corr w (x, L)| ≤ H^2 * B_res * r^2 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^2 * r^4)]
        have hr4_le : r^4 ≤ r^2 * 1 := by
          calc r^4 = r^2 * r^2 := by ring
            _ ≤ r^2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0.le hr1) (sq_nonneg r)
        calc h^2 * r^4 * |U_corr w (x, L)| ≤ H^2 * (r^2 * 1) * B_res :=
              mul_le_mul
                (mul_le_mul (pow_le_pow_left₀ hh.1.le hh.2 2) hr4_le (by positivity) (by positivity [hH.le]))
                hUb (abs_nonneg _) (by positivity [hH.le])
          _ = H^2 * B_res * r^2 := by ring
      exact (abs_sub _ _).trans (by linarith)
    have hv_abs : |v| ≤ A + 1 := by
      have hsb : |Sf w (x, L)| ≤ B_sf := by
        simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hSf_jet.2 (x, L) 0 (by decide)
      have h1 := abs_le.mp hsb; have h2 := abs_le.mp hv1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hxp5 := (collar_coordinate_bound valid w hx).trans (by linarith [valid.1] : 2 * U.δ ≤ 5 * U.δ / 2)
    have hcell := hbase x (abs_le.mp hxp5) v hv_abs
    have hbr := (branch_iff_chartOutput_ball hd_le hr0 hh.1.le hbox_w hy_norm hcell
      (chartOutput T_w J φ d_box (r^2) (w.sign * h) v (x, L))).mpr rfl
    have hcp := collar_point_one_step_contraction (T₀ := T₀) (T := T) (U := U) (φ := φ)
      (Sf := Sf) (flow := flow) (w := w) (d := d) (K := K_vec) (B_tab := Bt) (H := H)
      (M_v := M_v) (M_vv := M_vv) (P_φ := P_7) (A_cub := A_cub) (B_res := B_res)
      (U_corr := U_corr w) valid hstage hgraph hd hK hBt1 hH hH1 hr0 hr1 hh
      hMv0 hMvv0 (by linarith) hAc0 hBr0 hT_ord hrow hinv hwt halpha hbeta hflow hSm_eq
      (fun u hu => by
        have hjb := hφ_reg u ((collar_coordinate_bound valid w hu).trans (by linarith [valid.1]))
        refine ⟨hjb.1.of_le (by decide), ?_, ?_⟩
        · rw [← iteratedDeriv_one]; exact (abs_iteratedDeriv_le_norm_iteratedFDeriv 1 u).trans (hjb.2 1 (by decide))
        · exact (abs_iteratedDeriv_le_norm_iteratedFDeriv 2 u).trans (hjb.2 2 (by decide)))
      (fun u _ μ _ => hSf_jet.1.contDiffAt.of_le (by decide)) hcrit hphys_reg hVamb_reg hVhat_reg
      hreg_V hjet_V hq0_room hV_fl_bd hD_bd hU_jet hU_pde hdamp small_st stay small_fl hstay_ode
      (by linarith [valid.2.2.2.1]) hcub_stay hcorr_room hcorr_stay hcontract_small hx hL hy_norm hy_init
      (hstage ▸ hbr) hEx
    have hp_eq : (chartOutput T_w J φ d_box (r^2) (w.sign * h) v (x, L)).2 =
        φ (E x v) + r^2 * P x v := by
      have heq := chartInput_dividedHeight (φ := φ) (sq_pos_of_pos hr0).ne'
        (chartOutput T_w J φ d_box (r^2) (w.sign * h) v (x, L)) L
      have hsnd := congrArg Prod.snd heq
      simpa [chartInput, liftHeight, E, P] using hsnd.symm
    have hL_eq : r^2 * (P x v - (Sf w (E x v, L) + h^2 * r^2 * U_corr w (E x v, L))) =
        (chartOutput T_w J φ d_box (r^2) (w.sign * h) v (x, L)).2 -
          (flow.m w (E x v) L + h^2 * r^4 * U_corr w (E x v, L)) := by
      rw [hp_eq, hSm_eq (E x v) hEx L hL]; ring
    have hR_eq : r^2 * (v - (Sf w (x, L) + h^2 * r^2 * U_corr w (x, L))) =
        y_in - (flow.m w x L + h^2 * r^4 * U_corr w (x, L)) := by
      dsimp [y_in]; rw [hSm_eq x hx L hL]; ring
    dsimp only
    rw [hL_eq, hR_eq]
    exact hcp

set_option maxHeartbeats 1200000 in
/-- Unconditional boundary-anchored two-wing physical RK collar graph `m_collar` on
`collar U.δ w ×ˢ Icc U.Llo U.Lhi` with `O(h^3 r^4)` value error relative to
`(flow.m + h^2 r^4 U_corr)`, `U.graphRegion` containment, uniform `x`-Lipschitz regularity,
and literal forward & backward `branch` invariance on `U.stageRegion = ball 0 d`. -/
theorem anchored_matched_collar_graph {ρ : Radii} {n : ℕ} {J : Data ρ}
    {T : Table n} {U U_box : Uniform} {φ : ℝ → ℝ}
    {Sf : Wing → Plane → ℝ} {flow : Selection} {U_corr : Wing → Plane → ℝ}
    {d d_box K_vec Bt H A M_v P_7 B_sf B_res A_cub C_inc C_base r h : ℝ}
    (valid : U.valid) (hstage : U.stageRegion = ball 0 d) (hgraph : U.graphRegion = ball 0 (d / 2))
    (hd : 0 < d) (hd_le : d ≤ d_box) (hK : 1 ≤ K_vec) (hBt1 : 1 ≤ Bt) (hH : 0 < H) (hH1 : H ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hh : h ∈ Ioc 0 H) (hP7 : 1 ≤ P_7) (hBsf : 0 ≤ B_sf)
    (hBsf_A : B_sf ≤ A) (hAc0 : 0 ≤ A_cub) (hBr0 : 0 ≤ B_res) (hMv0 : 0 ≤ M_v)
    (hCinc : 1 ≤ C_inc) (_hCbase : 0 < C_base)
    (hT_ord : orderTwo T) (hrow : A06.RowBound T.1 Bt) (hinv : A06.RowBound (inverseTable T).1 Bt)
    (hwt : ∑ i, |T.2.1 i| ≤ Bt)
    (hflow : flowOK U φ J r flow)
    (hSf_jet : ∀ w, boundedJointJet 6 B_sf (Sf w))
    (hSm_eq : ∀ w, ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi, flow.m w u μ = φ u + r^2 * Sf w (u, μ))
    (hφ_reg : ∀ t, |t| ≤ 3 * U.δ → JetBound (𝕜 := ℝ) 7 P_7 φ t)
    (hreg_V : ∀ μ ∈ Icc U.Llo U.Lhi, ∀ u : Plane, ‖u‖ ≤ d → ContDiffAt ℝ ω (vector J (r^2) (r^2 * μ)) u)
    (hjet_V : ∀ μ ∈ Icc U.Llo U.Lhi, ∀ u : Plane, ‖u‖ ≤ d → JetBound (𝕜 := ℝ) 4 K_vec (vector J (r^2) (r^2 * μ)) u)
    (hq0_room : ∀ w, ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi, ‖(u, flow.m w u μ)‖ ≤ 3 * d / 8)
    (hV_fl_bd : ∀ w, ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi,
      ‖vector J (r^2) (r^2 * μ) (u, flow.m w u μ)‖ ≤ M_v * r^2)
    (hU_jet : ∀ w, boundedJointJet 4 B_res (U_corr w))
    (hbase : ∀ w' u, u ∈ Icc (-(5 * U.δ / 2)) (5 * U.δ / 2) → ∀ L ∈ Icc U.Llo U.Lhi, ∀ v, |v| ≤ A + 1 →
      baseCell T J φ d_box (r^2) h v C_base w' (u, L))
    (M_vv : ℝ) (hMvv0 : 0 ≤ M_vv)
    (hsd_all : ∀ w L, L ∈ Icc U.Llo U.Lhi →
      let ρ_v := min (min (1 / 2) (2 * U.graphBound)) (U.driftLo / (4 * K_vec))
      let C_corr := collarCorrDefectBound K_vec Bt H M_v M_vv P_7 U.graphBound U.driftHi A_cub B_res
      DividedStepData w (outerCollarEnd U.δ w) (innerCollarEnd U.δ w) r h ρ_v (U.δ / 4)
        C_inc B_sf B_res C_corr U.driftLo U.driftHi (fun x => Sf w (x, L)) (fun x => U_corr w (x, L))
        (fun x v => (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v (x, L)).1)
        (fun x v => dividedHeight φ (r^2) (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v (x, L))))
    (_hU_rect_eq : U_box.δ = U.δ ∧ U_box.Llo = U.Llo ∧ U_box.Lhi = U.Lhi)
    (h_small_st : h * Bt * K_vec ≤ min (1 / 2) (d / 16))
    (hr_vroom : r^2 ≤ d / 16)
    (h_drift_small : 2 * Bt^2 * K_vec * H * (M_v + K_vec) ≤ U.driftLo / 4)
    (h_tube_res : H^2 * B_res ≤ min (min (1 / 2) (2 * U.graphBound)) (U.driftLo / (4 * K_vec)))
    (hr_ell :
      let γ := U.δ / 4
      let C_corr := collarCorrDefectBound K_vec Bt H M_v M_vv P_7 U.graphBound U.driftHi A_cub B_res
      let ℓ := max (2 * C_inc / γ + 1) (B_sf + B_res + (2 * C_corr) / U.driftLo + 1)
      r^2 * ℓ * (1 + ℓ) ≤ 1)
    (hh_cone :
      let γ := U.δ / 4
      let C_corr := collarCorrDefectBound K_vec Bt H M_v M_vv P_7 U.graphBound U.driftHi A_cub B_res
      let ℓ := max (2 * C_inc / γ + 1) (B_sf + B_res + (2 * C_corr) / U.driftLo + 1)
      C_inc * h * (1 + ℓ) ≤ 1 / 4)
    (hh_inv :
      let γ := U.δ / 4
      let C_corr := collarCorrDefectBound K_vec Bt H M_v M_vv P_7 U.graphBound U.driftHi A_cub B_res
      let ℓ := max (2 * C_inc / γ + 1) (B_sf + B_res + (2 * C_corr) / U.driftLo + 1)
      C_inc * h * r^2 * (1 + 2 * C_inc * h + 2 * ℓ) ≤ 1 / 2)
    (hh_drift :
      let γ := U.δ / 4
      let C_corr := collarCorrDefectBound K_vec Bt H M_v M_vv P_7 U.graphBound U.driftHi A_cub B_res
      let ℓ := max (2 * C_inc / γ + 1) (B_sf + B_res + (2 * C_corr) / U.driftLo + 1)
      ℓ * (2 * U.driftHi * h * r^2) ≤ 1 / 2)
    (h_err_tube :
      let ρ_v := min (min (1 / 2) (2 * U.graphBound)) (U.driftLo / (4 * K_vec))
      let γ := U.δ / 4
      let C_corr := collarCorrDefectBound K_vec Bt H M_v M_vv P_7 U.graphBound U.driftHi A_cub B_res
      (C_corr / γ) * h^3 * r^2 + h^2 * r^2 * B_res ≤ ρ_v / 2)
    (h_opp_tube :
      let ρ_v := min (min (1 / 2) (2 * U.graphBound)) (U.driftLo / (4 * K_vec))
      C_base * h + B_sf * (C_base * h * r^2) ≤ ρ_v / 2) :
    let γ := U.δ / 4
    let C_corr := collarCorrDefectBound K_vec Bt H M_v M_vv P_7 U.graphBound U.driftHi A_cub B_res
    let ℓ := max (2 * C_inc / γ + 1) (B_sf + B_res + (2 * C_corr) / U.driftLo + 1)
    let C_val := C_corr / γ
    ∃ m_collar : Wing → Graph,
      (∀ w, ∀ x ∈ collar U.δ w, ∀ L ∈ Icc U.Llo U.Lhi,
        |m_collar w x L - flow.m w x L - h^2 * r^4 * U_corr w (x, L)| ≤ C_val * h^3 * r^4 ∧
        (x, m_collar w x L) ∈ U.graphRegion ∧
        ‖(x, m_collar w x L)‖ ≤ 13 * d / 32 ∧
        |m_collar w x L - φ x| ≤ (B_sf + 1 / 2) * r^2 ∧
        (∀ y ∈ collar U.δ w, |m_collar w x L - m_collar w y L| ≤ (P_7 + ℓ * r^2) * |x - y|) ∧
        let V := vector J (r^2) (r^2 * L)
        (∃! out, branch (oriented T w) V U.stageRegion w.sign h (x, m_collar w x L) out) ∧
        (∃! pre, branch (inverseTable (oriented T w)) V U.stageRegion (-w.sign) h (x, m_collar w x L) pre) ∧
        (∀ out, branch (oriented T w) V U.stageRegion w.sign h (x, m_collar w x L) out →
          (U.driftLo / 2) * h * r^2 ≤ w.sign * (out.1 - x) ∧
          w.sign * (out.1 - x) ≤ 2 * U.driftHi * h * r^2 ∧
          (out.1 ∈ collar U.δ w → out = (out.1, m_collar w out.1 L))) ∧
        (∀ pre, branch (inverseTable (oriented T w)) V U.stageRegion (-w.sign) h (x, m_collar w x L) pre →
          (U.driftLo / 2) * h * r^2 ≤ w.sign * (x - pre.1) ∧
          w.sign * (x - pre.1) ≤ 2 * U.driftHi * h * r^2 ∧
          (pre.1 ∈ collar U.δ w → pre = (pre.1, m_collar w pre.1 L))) ∧
        (∃! out, branch T V U.stageRegion 1 h (x, m_collar w x L) out) ∧
        (∃! pre, branch (inverseTable T) V U.stageRegion (-1) h (x, m_collar w x L) pre) ∧
        (∀ out, branch T V U.stageRegion 1 h (x, m_collar w x L) out →
          (U.driftLo / 2) * h * r^2 ≤ out.1 - x ∧
          out.1 - x ≤ 2 * U.driftHi * h * r^2 ∧
          (out.1 ∈ collar U.δ w → out = (out.1, m_collar w out.1 L))) ∧
        (∀ pre, branch (inverseTable T) V U.stageRegion (-1) h (x, m_collar w x L) pre →
          (U.driftLo / 2) * h * r^2 ≤ x - pre.1 ∧
          x - pre.1 ≤ 2 * U.driftHi * h * r^2 ∧
          (pre.1 ∈ collar U.δ w → pre = (pre.1, m_collar w pre.1 L)))) := by
  classical
  let ρ_v := min (min (1 / 2) (2 * U.graphBound)) (U.driftLo / (4 * K_vec))
  let γ := U.δ / 4
  let C_corr := collarCorrDefectBound K_vec Bt H M_v M_vv P_7 U.graphBound U.driftHi A_cub B_res
  let ℓ := max (2 * C_inc / γ + 1) (B_sf + B_res + (2 * C_corr) / U.driftLo + 1)
  have hK0 : 0 ≤ K_vec := by linarith
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith [valid.1]
  have hρ_pos : 0 < ρ_v :=
    lt_min (lt_min (by norm_num) (mul_pos (by norm_num) valid.2.2.1))
      (div_pos valid.2.2.2.1 (by positivity))
  have hρ_half : ρ_v ≤ 1 / 2 := (min_le_left ..).trans (min_le_left ..)
  have hKρ : K_vec * ρ_v ≤ U.driftLo / 4 := by
    have h1 : ρ_v ≤ U.driftLo / (4 * K_vec) := min_le_right ..
    have h4K : 0 < 4 * K_vec := by positivity
    linarith [(le_div_iff₀ h4K).mp h1]
  have hCc0 : 0 ≤ C_corr := collarCorrDefectBound_nonneg hK0 (zero_le_one.trans hBt1) hH.le
    hMv0 hMvv0 (by linarith) valid.2.2.1.le valid.2.2.2.2.1.le hAc0 hBr0
  have hℓ0 : 0 ≤ ℓ := by
    have h1 : 0 ≤ 2 * C_inc / γ + 1 := by positivity [hCinc, hγ_pos]
    exact h1.trans (le_max_left ..)
  have hstep_ex : ∀ w : Wing, ∀ L : ℝ, ∃ g : ℝ → ℝ,
      L ∈ Icc U.Llo U.Lhi →
      let w_corr := fun u => Sf w (u, L) + h^2 * r^2 * U_corr w (u, L)
      let E := fun x v => (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v (x, L)).1
      let P := fun x v => dividedHeight φ (r^2) (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v (x, L))
      let a := outerCollarEnd U.δ w
      let b := innerCollarEnd U.δ w
      let x₁ := E a (w_corr a)
      let B_err := (C_corr / γ) * h^3 * r^4
      (∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, |g x - g y| ≤ ℓ * |x - y|) ∧
      (∀ x ∈ uIcc a b, |r^2 * (g x - w_corr x)| ≤ B_err) ∧
      (∀ x ∈ uIcc a b, |g x - Sf w (x, L)| ≤ ρ_v) ∧
      (∀ u ∈ uIcc a b, E u (g u) ∈ uIcc a b → g (E u (g u)) = P u (g u)) ∧
      x₁ ∈ uIcc a b ∧
      (∀ x ∈ uIcc x₁ b, ∃ u ∈ uIcc a b, E u (g u) = x ∧ P u (g u) = g x) ∧
      (∀ x ∈ uIcc a x₁, x ≠ x₁ → ∀ pre_x ∈ uIcc a b, ∀ pre_v, |pre_v - Sf w (pre_x, L)| ≤ ρ_v →
        ¬ (E pre_x pre_v = x ∧ P pre_x pre_v = g x)) := by
    intro w L
    by_cases hL : L ∈ Icc U.Llo U.Lhi
    · have hsd := hsd_all w L hL
      have hγh_1 : γ * h ≤ 1 := hsd.hγh.trans (by norm_num)
      have hℓ_init : B_sf + h^2 * r^2 * B_res + (2 * C_corr * h^3) / U.driftLo ≤ ℓ := by
        have h1 : B_sf + h^2 * r^2 * B_res + (2 * C_corr * h^3) / U.driftLo ≤
            B_sf + B_res + (2 * C_corr) / U.driftLo + 1 := by
          have hh1 : h ≤ 1 := hh.2.trans hH1
          have hh2 : h^2 * r^2 ≤ 1 := by
            calc h^2 * r^2 ≤ 1 * 1 :=
                  mul_le_mul (pow_le_one₀ hh.1.le hh1) (pow_le_one₀ hr0.le hr1) (sq_nonneg r) zero_le_one
              _ = 1 := by ring
          have hh3 : h^3 ≤ 1 := pow_le_one₀ hh.1.le hh1
          have t1 : h^2 * r^2 * B_res ≤ B_res := by
            calc h^2 * r^2 * B_res ≤ 1 * B_res := mul_le_mul_of_nonneg_right hh2 hBr0
              _ = B_res := one_mul _
          have t2 : (2 * C_corr * h^3) / U.driftLo ≤ (2 * C_corr) / U.driftLo := by
            apply div_le_div_of_nonneg_right _ valid.2.2.2.1.le
            calc 2 * C_corr * h^3 ≤ 2 * C_corr * 1 := by gcongr
              _ = 2 * C_corr := mul_one _
          linarith
        exact h1.trans (le_max_right ..)
      have h_cone_lip : C_inc + ℓ * C_inc * r^2 * (1 + ℓ) ≤ γ * ℓ := by
        have h2C : 2 * C_inc ≤ γ * ℓ := by
          have h1 : 2 * C_inc / γ ≤ ℓ := (by linarith : 2 * C_inc / γ ≤ 2 * C_inc / γ + 1).trans (le_max_left ..)
          have h2 := (div_le_iff₀ hγ_pos).mp h1
          linarith
        have hprod : ℓ * C_inc * r^2 * (1 + ℓ) ≤ C_inc := by
          calc ℓ * C_inc * r^2 * (1 + ℓ) = C_inc * (r^2 * ℓ * (1 + ℓ)) := by ring
            _ ≤ C_inc * 1 := mul_le_mul_of_nonneg_left hr_ell (by linarith)
            _ = C_inc := mul_one _
        linarith
      have h_tube_w0 : |h^2 * r^2 * U_corr w (outerCollarEnd U.δ w, L)| ≤ ρ_v := by
        have hUb : |U_corr w (outerCollarEnd U.δ w, L)| ≤ B_res := by
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
            (hU_jet w).2 (outerCollarEnd U.δ w, L) 0 (by decide)
        have hB : h^2 * r^2 * |U_corr w (outerCollarEnd U.δ w, L)| ≤ H^2 * B_res := by
          calc h^2 * r^2 * |U_corr w (outerCollarEnd U.δ w, L)| ≤ H^2 * 1 * B_res :=
                mul_le_mul
                  (mul_le_mul (pow_le_pow_left₀ hh.1.le hh.2 2) (pow_le_one₀ hr0.le hr1)
                    (sq_nonneg r) (by positivity [hH.le]))
                  hUb (abs_nonneg _) (by positivity [hH.le])
            _ = H^2 * B_res := by ring
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^2 * r^2)]
        exact hB.trans h_tube_res
      have h_err_tube' : (C_corr / γ) * h^3 * r^2 + h^2 * r^2 * B_res ≤ ρ_v :=
        h_err_tube.trans (by linarith [hρ_pos])
      obtain ⟨g, hg⟩ := pushforward_collar_graph hsd hγh_1 hℓ_init hh_cone h_cone_lip hh_inv hh_drift
        h_tube_w0 h_err_tube'
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => 0, fun hbad => absurd hbad hL⟩
  choose g hg_all using hstep_ex
  let m_collar : Wing → Graph := fun w x L => φ x + r^2 * g w L x
  refine ⟨m_collar, fun w x hx L hL => ?_⟩
  obtain ⟨hg_lip, hg_err, hg_tube, hg_fwd, hx1_in, hg_pre, hg_excl⟩ := hg_all w L hL
  have hiu_sub : uIcc (outerCollarEnd U.δ w) (innerCollarEnd U.δ w) = collar U.δ w := uIcc_eq_of_wing valid w
  have hx_u : x ∈ uIcc (outerCollarEnd U.δ w) (innerCollarEnd U.δ w) := hiu_sub ▸ hx
  have hV_bd : ∀ u, ‖u‖ ≤ d → ‖vector J (r^2) (r^2 * L) u‖ ≤ K_vec := fun u hu => by
    simpa only [norm_iteratedFDeriv_zero] using (hjet_V L hL u hu).2 0 (by decide)
  have hV_lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d →
      ‖vector J (r^2) (r^2 * L) u - vector J (r^2) (r^2 * L) v‖ ≤ K_vec * ‖u - v‖ := fun u v hu hv => by
    have hconv : Convex ℝ (closedBall (0 : Plane) d) := convex_closedBall 0 d
    exact hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hreg_V L hL z (mem_closedBall_zero_iff.mp hz)).differentiableAt (by decide))
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact (hjet_V L hL z (mem_closedBall_zero_iff.mp hz)).2 1 (by decide))
      (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
  have hbox_base : AdmissionStageBox T (vector J (r^2) (r^2 * L)) d h Bt K_vec :=
    ⟨hd, hh.1.le, hBt1, hK, hrow, hinv, hwt, h_small_st.trans (min_le_left ..),
      (h_small_st.trans (min_le_right ..)).trans (by linarith), hV_bd, hV_lip⟩
  have hbox_w := hbox_base.orient w
  have hbox_opp := hbox_base.orient (wingFlip w)
  have herr_val : |m_collar w x L - flow.m w x L - h^2 * r^4 * U_corr w (x, L)| ≤ (C_corr / γ) * h^3 * r^4 := by
    have h1 := hg_err x hx_u
    have heq : r^2 * (g w L x - (Sf w (x, L) + h^2 * r^2 * U_corr w (x, L))) =
        m_collar w x L - flow.m w x L - h^2 * r^4 * U_corr w (x, L) := by
      dsimp [m_collar]; rw [hSm_eq w x hx L hL]; ring
    rw [heq] at h1
    exact h1
  have hroom_any : ∀ u ∈ collar U.δ w, ‖(u, m_collar w u L)‖ ≤ 13 * d / 32 := fun u hu => by
    have hu_u : u ∈ uIcc (outerCollarEnd U.δ w) (innerCollarEnd U.δ w) := hiu_sub ▸ hu
    have hdiff : (u, m_collar w u L) = (u, flow.m w u L) + (r^2 * (g w L u - Sf w (u, L))) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [m_collar, hSm_eq w u hu L hL]; ring
    rw [hdiff]
    have hnd : ‖(r^2 * (g w L u - Sf w (u, L))) • ((0 : ℝ), (1 : ℝ))‖ ≤ r^2 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one,
        abs_mul, abs_of_nonneg (sq_nonneg r)]
      calc r^2 * |g w L u - Sf w (u, L)| ≤ r^2 * ρ_v := by gcongr; exact hg_tube u hu_u
        _ ≤ r^2 * (1 / 2) := by gcongr
        _ = r^2 / 2 := by ring
    exact (norm_add_le ..).trans (by linarith [hq0_room w u hu L hL, hr_vroom])
  have hnorm_x : ‖(x, m_collar w x L)‖ ≤ 13 * d / 32 := hroom_any x hx
  have hgraph_x : (x, m_collar w x L) ∈ U.graphRegion := by
    rw [hgraph, mem_ball_zero_iff]; linarith
  have hheight_x : |m_collar w x L - φ x| ≤ (B_sf + 1 / 2) * r^2 := by
    have heq : m_collar w x L - φ x = r^2 * g w L x := by dsimp [m_collar]; ring
    have hgb : |g w L x| ≤ B_sf + 1 / 2 := by
      have hsb : |Sf w (x, L)| ≤ B_sf := by
        simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hSf_jet w).2 (x, L) 0 (by decide)
      have h1 := abs_le.mp hsb
      have h2 := abs_le.mp ((hg_tube x hx_u).trans hρ_half)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [heq, abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left hgb (sq_nonneg r)).trans_eq (by ring)
  have hxlip : ∀ y ∈ collar U.δ w, |m_collar w x L - m_collar w y L| ≤ (P_7 + ℓ * r^2) * |x - y| := by
    intro y hy
    have hy_u : y ∈ uIcc (outerCollarEnd U.δ w) (innerCollarEnd U.δ w) := hiu_sub ▸ hy
    have hI_conv : Convex ℝ (collar U.δ w) := by cases w <;> exact convex_Icc ..
    have hφ_mv : |φ x - φ y| ≤ P_7 * |x - y| := by
      have hfd : ∀ t ∈ collar U.δ w,
          DifferentiableWithinAt ℝ φ (collar U.δ w) t ∧ |derivWithin φ (collar U.δ w) t| ≤ P_7 := fun t ht => by
        have hts := (collar_coordinate_bound valid w ht).trans (by linarith [valid.1] : 2 * U.δ ≤ 3 * U.δ)
        have hjb := hφ_reg t hts
        refine ⟨(hjb.1.differentiableAt (by decide)).differentiableWithinAt, ?_⟩
        rw [(hjb.1.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt.derivWithin
          (collar_uniqueDiff valid w t ht), ← iteratedDeriv_one]
        exact (abs_iteratedDeriv_le_norm_iteratedFDeriv 1 t).trans (hjb.2 1 (by decide))
      exact Real.norm_eq_abs _ ▸ Real.norm_eq_abs _ ▸ hI_conv.norm_image_sub_le_of_norm_derivWithin_le
        (fun t ht => (hfd t ht).1) (fun t ht => (hfd t ht).2) hy hx
    have heq : m_collar w x L - m_collar w y L = (φ x - φ y) + r^2 * (g w L x - g w L y) := by
      dsimp [m_collar]; ring
    have hg_term : |r^2 * (g w L x - g w L y)| ≤ ℓ * r^2 * |x - y| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_mul_of_nonneg_left (hg_lip x hx_u y hy_u) (sq_nonneg r)).trans_eq (by ring)
    exact (heq ▸ abs_add_le (φ x - φ y) (r^2 * (g w L x - g w L y))).trans (by linarith)
  have hsign_w : |w.sign| = 1 := by cases w <;> simp [Wing.sign]
  have hsign_opp : |-w.sign| = 1 := by cases w <;> simp [Wing.sign]
  have hq_norm_d2 : ‖(x, m_collar w x L)‖ ≤ d / 2 := by linarith
  have hcell_w_br : ∀ u ∈ collar U.δ w, ∀ v, |v| ≤ A + 1 → ‖(u, φ u + r^2 * v)‖ ≤ d / 2 →
      ∀ p, branch (oriented T w) (vector J (r^2) (r^2 * L)) U.stageRegion w.sign h (u, φ u + r^2 * v) p ↔
        p = chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v (u, L) := by
    intro u hu v hv hqn p
    have hxp5 := (collar_coordinate_bound valid w hu).trans (by linarith [valid.1] : 2 * U.δ ≤ 5 * U.δ / 2)
    rw [hstage]
    exact branch_iff_chartOutput_ball hd_le hr0 hh.1.le hbox_w hqn (hbase w u (abs_le.mp hxp5) L hL v hv) p
  have hcell_opp_br : ∀ u ∈ collar U.δ w, ∀ v, |v| ≤ A + 1 → ‖(u, φ u + r^2 * v)‖ ≤ d / 2 →
      ∀ p, branch (inverseTable (oriented T w)) (vector J (r^2) (r^2 * L)) U.stageRegion (-w.sign) h (u, φ u + r^2 * v) p ↔
        p = chartOutput (inverseTable (oriented T w)) J φ d_box (r^2) (-w.sign * h) v (u, L) := by
    intro u hu v hv hqn p
    have hxp5 := (collar_coordinate_bound valid w hu).trans (by linarith [valid.1] : 2 * U.δ ≤ 5 * U.δ / 2)
    rw [hstage, ← oriented_wingFlip T w, ← wingFlip_sign w]
    exact branch_iff_chartOutput_ball hd_le hr0 hh.1.le hbox_opp hqn (hbase (wingFlip w) u (abs_le.mp hxp5) L hL v hv) p
  have hg_abs_any : ∀ u ∈ collar U.δ w, |g w L u| ≤ A + 1 := fun u hu => by
    have hsb : |Sf w (u, L)| ≤ B_sf := by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hSf_jet w).2 (u, L) 0 (by decide)
    have h1 := abs_le.mp hsb
    have h2 := abs_le.mp ((hg_tube u (hiu_sub ▸ hu)).trans (hρ_half.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hT_w_ord : orderTwo (oriented T w) := by
    cases w
    · exact hT_ord
    · exact (Cubic.inverse_coordinates hT_ord).1
  have hT_opp_ord : orderTwo (oriented T (wingFlip w)) := by
    cases w
    · exact (Cubic.inverse_coordinates hT_ord).1
    · exact hT_ord
  have hsign_opp_flip : |(wingFlip w).sign| = 1 := by cases w <;> simp [wingFlip, Wing.sign]
  have hfwd_u : ∃! out, branch (oriented T w) (vector J (r^2) (r^2 * L)) U.stageRegion w.sign h (x, m_collar w x L) out := by
    rw [hstage]; exact hbox_w.endpoint hq_norm_d2 hsign_w
  have hbwd_u : ∃! pre, branch (inverseTable (oriented T w)) (vector J (r^2) (r^2 * L)) U.stageRegion (-w.sign) h (x, m_collar w x L) pre := by
    rw [hstage, ← oriented_wingFlip T w, ← wingFlip_sign w]
    exact hbox_opp.endpoint hq_norm_d2 hsign_opp_flip
  have herr_h' : 2 * Bt^2 * K_vec * h * (M_v + K_vec) ≤ U.driftLo / 4 := by
    calc 2 * Bt^2 * K_vec * h * (M_v + K_vec) ≤ 2 * Bt^2 * K_vec * H * (M_v + K_vec) := by
          gcongr; exact hh.2
      _ ≤ U.driftLo / 4 := h_drift_small
  have hfwd_law : ∀ out, branch (oriented T w) (vector J (r^2) (r^2 * L)) U.stageRegion w.sign h (x, m_collar w x L) out →
      (U.driftLo / 2) * h * r^2 ≤ w.sign * (out.1 - x) ∧
      w.sign * (out.1 - x) ≤ 2 * U.driftHi * h * r^2 ∧
      (out.1 ∈ collar U.δ w → out = (out.1, m_collar w out.1 L)) := by
    intro out hout
    have hout_eq := (hcell_w_br x hx (g w L x) (hg_abs_any x hx) hq_norm_d2 out).mp hout
    have hdr := oriented_branch_drift hK hr0 hh.1 hbox_w.rows hbox_w.weights hT_w_ord hflow
      (hSm_eq w x hx L hL) (hV_fl_bd w x hx L hL) hV_lip (h_small_st.trans (min_le_left ..)) hKρ
      herr_h' (hρ_half.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) (hq0_room w x hx L hL) (hr_vroom.trans (by linarith))
      hsign_w hx hL (hg_tube x hx_u) (hstage ▸ hout)
    refine ⟨hdr.1, hdr.2, fun hout_col => ?_⟩
    have hE_mem : (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) (g w L x) (x, L)).1 ∈
        uIcc (outerCollarEnd U.δ w) (innerCollarEnd U.δ w) := by
      have heq1 : (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) (g w L x) (x, L)).1 = out.1 :=
        congrArg Prod.fst hout_eq.symm
      rw [heq1]; exact hiu_sub ▸ hout_col
    have hg_eq := hg_fwd x hx_u hE_mem
    have hp_id : out.2 = m_collar w out.1 L := by
      have heq := chartInput_dividedHeight (φ := φ) (sq_pos_of_pos hr0).ne' out L
      have hsnd := congrArg Prod.snd heq
      have hdiv_lhs : dividedHeight φ (r^2) (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) (g w L x) (x, L)) =
          g w L (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) (g w L x) (x, L)).1 := by
        simpa using hg_eq.symm
      have hout_div : dividedHeight φ (r^2) out = g w L out.1 := by
        rw [hout_eq, hdiv_lhs]
      simpa [chartInput, liftHeight, m_collar, hout_div] using hsnd.symm
    ext <;> simp [hp_id]
  have hbwd_law : ∀ pre, branch (inverseTable (oriented T w)) (vector J (r^2) (r^2 * L)) U.stageRegion (-w.sign) h (x, m_collar w x L) pre →
      (U.driftLo / 2) * h * r^2 ≤ w.sign * (x - pre.1) ∧
      w.sign * (x - pre.1) ≤ 2 * U.driftHi * h * r^2 ∧
      (pre.1 ∈ collar U.δ w → pre = (pre.1, m_collar w pre.1 L)) := by
    intro pre hpre
    have hpre_eq := (hcell_opp_br x hx (g w L x) (hg_abs_any x hx) hq_norm_d2 pre).mp hpre
    have hpre_opp : branch (oriented T (wingFlip w)) (vector J (r^2) (r^2 * L)) (ball 0 d)
        ((wingFlip w).sign) h (x, φ x + r^2 * g w L x) pre := by
      rw [oriented_wingFlip, wingFlip_sign]
      exact hstage ▸ hpre
    have hdr_opp := oriented_branch_drift hK hr0 hh.1 hbox_opp.rows hbox_opp.weights hT_opp_ord hflow
      (hSm_eq w x hx L hL) (hV_fl_bd w x hx L hL) hV_lip (h_small_st.trans (min_le_left ..)) hKρ
      herr_h' (hρ_half.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) (hq0_room w x hx L hL) (hr_vroom.trans (by linarith))
      hsign_opp_flip hx hL (hg_tube x hx_u) hpre_opp
    rw [wingFlip_sign] at hdr_opp
    have hdr_lo' : (U.driftLo / 2) * h * r^2 ≤ w.sign * (x - pre.1) := by
      simpa [show -w.sign * (pre.1 - x) = w.sign * (x - pre.1) by ring] using hdr_opp.1
    have hdr_hi' : w.sign * (x - pre.1) ≤ 2 * U.driftHi * h * r^2 := by
      simpa [show -w.sign * (pre.1 - x) = w.sign * (x - pre.1) by ring] using hdr_opp.2
    refine ⟨hdr_lo', hdr_hi', fun hpre_col => ?_⟩
    let w_corr := fun u => Sf w (u, L) + h^2 * r^2 * U_corr w (u, L)
    let x₁ := (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) (w_corr (outerCollarEnd U.δ w))
      (outerCollarEnd U.δ w, L)).1
    have hx_split : (x ∈ uIcc (outerCollarEnd U.δ w) x₁ ∧ x ≠ x₁) ∨ x ∈ uIcc x₁ (innerCollarEnd U.δ w) := by
      have ha_c : 0 ≤ w.sign * (innerCollarEnd U.δ w - outerCollarEnd U.δ w) := (hsd_all w L hL).ab_ord.le
      have hx1_1 := hx1_in
      by_cases hxeq : x = x₁
      · subst hxeq; exact Or.inr left_mem_uIcc
      · cases w with
        | attracting =>
          simp only [Wing.sign, one_mul] at ha_c
          have ha_b : outerCollarEnd U.δ .attracting ≤ innerCollarEnd U.δ .attracting := by linarith
          rw [uIcc_of_le ha_b] at hx_u hx1_1
          rw [uIcc_of_le hx1_1.1, uIcc_of_le hx1_1.2]
          rcases le_total x x₁ with hle | hle
          · exact Or.inl ⟨⟨hx_u.1, hle⟩, hxeq⟩
          · exact Or.inr ⟨hle, hx_u.2⟩
        | repelling =>
          simp only [Wing.sign, neg_one_mul] at ha_c
          have ha_b : innerCollarEnd U.δ .repelling ≤ outerCollarEnd U.δ .repelling := by linarith
          rw [uIcc_of_ge ha_b] at hx_u hx1_1
          rw [uIcc_of_ge hx1_1.2, uIcc_of_ge hx1_1.1]
          rcases le_total x₁ x with hle | hle
          · exact Or.inl ⟨⟨hle, hx_u.2⟩, hxeq⟩
          · exact Or.inr ⟨hx_u.1, hle⟩
    rcases hx_split with ⟨hx_strip, hx_ne⟩ | hx_top
    · exfalso
      let v_pre := dividedHeight φ (r^2) pre
      have hxp5 := (collar_coordinate_bound valid w hx).trans (by linarith [valid.1] : 2 * U.δ ≤ 5 * U.δ / 2)
      have hcell_opp := hbase (wingFlip w) x (abs_le.mp hxp5) L hL (g w L x) (hg_abs_any x hx)
      have htrav : |pre.1 - x| ≤ C_base * h * r^2 := by
        have ht := hcell_opp.travel
        rw [wingFlip_sign, oriented_wingFlip] at ht
        simpa [hpre_eq] using ht
      have hhtrav : |v_pre - g w L x| ≤ C_base * h := by
        have ht := hcell_opp.height_travel
        rw [wingFlip_sign, oriented_wingFlip] at ht
        simpa [v_pre, hpre_eq] using ht
      have hv_err : |g w L x - Sf w (x, L)| ≤ ρ_v / 2 := by
        have herr_x : |g w L x - w_corr x| ≤ (C_corr / γ) * h^3 * r^2 := by
          have hr2_pos : 0 < r^2 := sq_pos_of_pos hr0
          have h1 : r^2 * |g w L x - w_corr x| = |r^2 * (g w L x - w_corr x)| := by
            rw [abs_mul, abs_of_pos hr2_pos]
          have h2 := hg_err x hx_u
          nlinarith [show (C_corr / γ) * h^3 * r^4 = r^2 * ((C_corr / γ) * h^3 * r^2) by ring]
        have hw_diff : |w_corr x - Sf w (x, L)| ≤ h^2 * r^2 * B_res := by
          have heq : w_corr x - Sf w (x, L) = h^2 * r^2 * U_corr w (x, L) := by dsimp [w_corr]; ring
          have hUb : |U_corr w (x, L)| ≤ B_res := by
            simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hU_jet w).2 (x, L) 0 (by decide)
          rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^2 * r^2)]
          exact mul_le_mul_of_nonneg_left hUb (by positivity)
        have htri : |g w L x - Sf w (x, L)| ≤ |g w L x - w_corr x| + |w_corr x - Sf w (x, L)| := by
          simpa only [sub_add_sub_cancel] using abs_add_le (g w L x - w_corr x) (w_corr x - Sf w (x, L))
        have h_etube : (C_corr / γ) * h^3 * r^2 + h^2 * r^2 * B_res ≤ ρ_v / 2 := h_err_tube
        linarith [htri, herr_x, hw_diff, h_etube]
      have hsf_mv : |Sf w (x, L) - Sf w (pre.1, L)| ≤ B_sf * (C_base * h * r^2) := by
        have hfd : |Sf w (x, L) - Sf w (pre.1, L)| ≤ B_sf * |x - pre.1| := by
          have := (convex_univ : Convex ℝ univ).norm_image_sub_le_of_norm_fderiv_le
            (fun z _ => (hSf_jet w).1.differentiable (by decide) z)
            (fun z _ => by rw [← norm_iteratedFDeriv_one]; exact (hSf_jet w).2 z 1 (by decide))
            (mem_univ (pre.1, L)) (mem_univ (x, L))
          simpa [Prod.norm_def, Real.norm_eq_abs] using this
        rw [abs_sub_comm x pre.1] at hfd
        exact hfd.trans (mul_le_mul_of_nonneg_left htrav hBsf)
      have hv_tube : |v_pre - Sf w (pre.1, L)| ≤ ρ_v := by
        have heq : v_pre - Sf w (pre.1, L) =
            (v_pre - g w L x) + (g w L x - Sf w (x, L)) + (Sf w (x, L) - Sf w (pre.1, L)) := by ring
        have htri := (abs_add_le ((v_pre - g w L x) + (g w L x - Sf w (x, L))) (Sf w (x, L) - Sf w (pre.1, L))).trans
          (add_le_add (abs_add_le (v_pre - g w L x) (g w L x - Sf w (x, L))) le_rfl)
        rw [← heq] at htri
        linarith [htri, hhtrav, hv_err, hsf_mv, h_opp_tube]
      have hv_abs : |v_pre| ≤ A + 1 := by
        have hsb : |Sf w (pre.1, L)| ≤ B_sf := by
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hSf_jet w).2 (pre.1, L) 0 (by decide)
        have h1 := abs_le.mp hsb
        have h2 := abs_le.mp (hv_tube.trans (hρ_half.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)))
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hpre_tr : ‖pre - (x, m_collar w x L)‖ ≤ h * Bt * K_vec :=
        hbox_opp.travel hq_norm_d2 hsign_opp_flip hpre_opp
      have hpre_norm : ‖pre‖ ≤ d / 2 := by
        have h1 : pre = (x, m_collar w x L) + (pre - (x, m_collar w x L)) := by ring
        rw [h1]
        have h_16 := h_small_st.trans (min_le_right ..)
        exact (norm_add_le ..).trans (by linarith [hnorm_x, h_16])
      have hpre_rev : branch (oriented T w) (vector J (r^2) (r^2 * L)) U.stageRegion w.sign h pre (x, m_collar w x L) := by
        have hrev := hbox_opp.reverse hq_norm_d2 hpre_norm hsign_opp_flip hpre_opp
        rw [oriented_wingFlip, wingFlip_sign, twice_inverse_eq, neg_neg, ← hstage] at hrev
        exact hrev
      have hpre_id : pre = (pre.1, φ pre.1 + r^2 * v_pre) :=
        (chartInput_dividedHeight (φ := φ) (sq_pos_of_pos hr0).ne' pre L).symm
      have hpre_norm' : ‖(pre.1, φ pre.1 + r^2 * v_pre)‖ ≤ d / 2 := hpre_id ▸ hpre_norm
      have hpre_rev' : branch (oriented T w) (vector J (r^2) (r^2 * L)) U.stageRegion w.sign h
          (pre.1, φ pre.1 + r^2 * v_pre) (x, m_collar w x L) := hpre_id ▸ hpre_rev
      have hrev_chart := (hcell_w_br pre.1 hpre_col v_pre hv_abs hpre_norm' (x, m_collar w x L)).mp hpre_rev'
      have hE_eq : (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v_pre (pre.1, L)).1 = x :=
        congrArg Prod.fst hrev_chart.symm
      have hP_eq : dividedHeight φ (r^2) (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) v_pre (pre.1, L)) = g w L x := by
        rw [← hrev_chart]
        exact dividedHeight_chartInput (sq_pos_of_pos hr0).ne' (g w L x) x L
      exact hg_excl x hx_strip hx_ne pre.1 (hiu_sub ▸ hpre_col) v_pre hv_tube ⟨hE_eq, hP_eq⟩
    · obtain ⟨u, hu_u, hEu, hPu⟩ := hg_pre x hx_top
      have hu_col : u ∈ collar U.δ w := hiu_sub ▸ hu_u
      have hu_norm : ‖(u, m_collar w u L)‖ ≤ d / 2 := (hroom_any u hu_col).trans (by linarith)
      have hu_br : branch (oriented T w) (vector J (r^2) (r^2 * L)) U.stageRegion w.sign h
          (u, m_collar w u L) (x, m_collar w x L) := by
        refine (hcell_w_br u hu_col (g w L u) (hg_abs_any u hu_col) hu_norm (x, m_collar w x L)).mpr ?_
        have hch := chartInput_dividedHeight (φ := φ) (sq_pos_of_pos hr0).ne'
          (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) (g w L u) (u, L)) L
        have heq_p : (x, m_collar w x L) =
            chartInput φ (r^2) (dividedHeight φ (r^2) (chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) (g w L u) (u, L)))
              ((chartOutput (oriented T w) J φ d_box (r^2) (w.sign * h) (g w L u) (u, L)).1, L) := by
          dsimp only at hEu hPu
          rw [hEu, hPu]; rfl
        exact heq_p.trans hch
      have hrev := hbox_w.reverse hu_norm hq_norm_d2 hsign_w (hstage ▸ hu_br)
      have hrev_opp : branch (oriented T (wingFlip w)) (vector J (r^2) (r^2 * L)) (ball 0 d)
          ((wingFlip w).sign) h (x, m_collar w x L) (u, m_collar w u L) := by
        rw [oriented_wingFlip, wingFlip_sign]
        exact hrev
      have hpre_uniq := (hbox_opp.endpoint hq_norm_d2 hsign_opp_flip).unique hpre_opp hrev_opp
      subst hpre_uniq
      rfl
  refine ⟨herr_val, hgraph_x, hnorm_x, hheight_x, hxlip, hfwd_u, hbwd_u, hfwd_law, hbwd_law, ?_⟩
  cases w with
  | attracting =>
    refine ⟨hfwd_u, hbwd_u, fun out hout => ?_, fun pre hpre => ?_⟩
    · have hlaw := hfwd_law out hout
      exact ⟨by simpa [Wing.sign] using hlaw.1, by simpa [Wing.sign] using hlaw.2.1, hlaw.2.2⟩
    · have hlaw := hbwd_law pre hpre
      exact ⟨by simpa [Wing.sign] using hlaw.1, by simpa [Wing.sign] using hlaw.2.1, hlaw.2.2⟩
  | repelling =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [oriented, twice_inverse_eq, Wing.sign] using hbwd_u
    · simpa [oriented, twice_inverse_eq, Wing.sign] using hfwd_u
    · intro out hout
      have hlaw := hbwd_law out (by simpa [oriented, twice_inverse_eq, Wing.sign] using hout)
      refine ⟨?_, ?_, hlaw.2.2⟩
      · simpa [Wing.sign] using hlaw.1
      · simpa [Wing.sign] using hlaw.2.1
    · intro pre hpre
      have hlaw := hfwd_law pre (by simpa [oriented, twice_inverse_eq, Wing.sign] using hpre)
      refine ⟨?_, ?_, hlaw.2.2⟩
      · simpa [Wing.sign] using hlaw.1
      · simpa [Wing.sign] using hlaw.2.1

end AnchoredCollarGraph

end
end RKPilot.SmallStep.CompactFold.MatchedCollar
