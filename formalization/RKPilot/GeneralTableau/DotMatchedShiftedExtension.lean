module
public import RKPilot.GeneralTableau.DotMatchedShiftedLimit
import all RKPilot.GeneralTableau.EnhancedFlowCentralExtension
import all RKPilot.GeneralTableau.Collar

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings AdmissionJets
open CommonCompletion ActualDetuningReadback ActualGluedWingReadback
open FlowLimit EnhancedFlow NumericRoot NumericRoot.Sharp
open scoped ContDiff Topology NNReal
noncomputable section


/-! Central extension as in EnhancedFlowCentralExtension. Initial
jets on the closed section are read from ShiftedPaste. -/

set_option maxHeartbeats 5000000 in
theorem shifted_bridge_extension {ρ : Radii} {n : ℕ}
    {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
    {d r σ E Kₑ K C B D P P_max M_F M_Ψ M_Φ : ℝ}
    {h : ℕ → ℝ} {S : ℕ → Plane → ℝ} {e : ℕ → Plane ≃ₜ Plane}
    {a : ℕ → ℝ → ℝ} {N : ℕ → ℝ → ℕ} {y : ℕ → ℝ → ℝ}
    {g : Plane → ℝ}
    (u : Ultrafilter ℕ) (ul : (u : Filter ℕ) ≤ atTop)
    (valid : U.valid) (rp : 0 < r) (r1 : r ≤ 1)
    (B0 : 0 ≤ B) (_D1 : 1 ≤ D) (P0 : 0 ≤ P)
    (hD1 : max B D ≥ 1) (hMΨ1 : 1 ≤ M_Ψ) (hMΦ1 : 1 ≤ M_Φ) (_hMF1 : 1 ≤ M_F)
    (hP_max : max 1 (max (max B D + 1) (max |U.Llo| |U.Lhi|)) ≤ P_max)
    (rjets : ∀ p : RealArg, ‖p‖ ≤ P_max + 1 →
      JetBound (𝕜 := ℝ) 8 M_F (fun q : RealArg => NumericRoot.scaledRates J w r q.2 q.1) p ∧
      FiniteJetBound 8 M_Ψ (flooredSlope J w r) p ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, FiniteJetBound 7 M_Φ (stepOuter J w r τ) p)
    (hcrit0 : φ 0 = 0)
    (sp : 0<σ)
    (curve : ∀ x, |x| < 3 * U.δ → JetBound (𝕜 := ℝ) 7 P φ x)
    (seed : ∀ i, ShiftedPaste T J φ U w d r (h i) B σ E Kₑ K C D (S i) (e i) (a i) (N i) (y i))
    (hgLim : ∀ p ∈ (collar U.δ w ∪ bridge U.δ w) ×ˢ Icc U.Llo U.Lhi,
      Tendsto (fun i => gluedHeight T J φ U w d r (h i) (S i) (a i) (N i) (outward w * p.1, p.2))
        (u : Filter ℕ) (𝓝 (g p)))
    (hbridge5 : jetBounds (Function.curry g) (bridge U.δ w) (Icc U.Llo U.Lhi) 5 2
      (fun i => (P + max B D) / r ^ (i - 2)))
    (hlawAll : ∀ x ∈ collar U.δ w ∪ bridge U.δ w, ∀ L ∈ Icc U.Llo U.Lhi,
      ‖(x, g (x, L))‖ ≤ 3 * d / 8 ∧
        let v := parts J (r^2) (r^2 * L) (x, g (x, L))
        r^2 * v.2 = derivWithin (fun t => g (t, L)) (collar U.δ w ∪ bridge U.δ w) x * v.1 ∧
          v.1 ∈ Icc (r^2 / 16) (3 * r^2))
    (ℓ_enh : ℝ) (hℓp : 0 < ℓ_enh)
    (hℓ_step : ℓ_enh * M_Ψ ≤ 1 / 256)
    (hℓ_den : M_F * (1 + M_Ψ) * ℓ_enh ≤ 1 / 32)
    (hℓ_rad : ℓ_enh * r ≤ U.δ / 2) :
    let Λ := Icc U.Llo U.Lhi
    let B_ext := eulerJetBudget (max B D) M_Φ 7
    let I_enh := match w with
      | .attracting => Icc (-U.δ) (ℓ_enh * r)
      | .repelling => Icc (-ℓ_enh * r) U.δ
    ∃ v : Graph, (∀ x ∈ bridge U.δ w, ∀ L ∈ Λ, v x L = g (x, L)) ∧
      jetBounds v I_enh Λ 5 2 (fun i => max (P + max B D) B_ext / r ^ (i - 2)) ∧
      ∀ x ∈ I_enh, ∀ L ∈ Λ,
        let f := parts J (r^2) (r^2 * L) (x, v x L)
        r^2 * f.2 = derivWithin (v · L) I_enh x * f.1 := by
  let Λ := Icc U.Llo U.Lhi
  let D₁ := max B D
  let B_ext := eulerJetBudget D₁ M_Φ 7
  have hB_ext1 : 1 ≤ B_ext := eulerJetBudget_one hD1 7
  have hB_ext0 : 0 ≤ B_ext := zero_le_one.trans hB_ext1
  have hD₁_pos : 0 ≤ D₁ := zero_le_one.trans hD1
  have hℓ_M_half : ℓ_enh * M_Ψ ≤ 1 / 2 := hℓ_step.trans (by norm_num)
  have hℓ_half : ℓ_enh ≤ 1 / 2 := by nlinarith only [hℓ_M_half, hMΨ1, hℓp]
  let I_z := Icc (-ℓ_enh) ℓ_enh
  let s_ext := I_z ×ˢ Λ
  have uniZ : UniqueDiffOn ℝ I_z := uniqueDiffOn_Icc (by linarith)
  have uniL : UniqueDiffOn ℝ Λ := uniqueDiffOn_Icc valid.2.1
  have uniExt : UniqueDiffOn ℝ s_ext := uniZ.prod uniL
  have convExt : Convex ℝ s_ext := (convex_Icc (-ℓ_enh) ℓ_enh).prod (convex_Icc ..)
  have zero_bridge : (0 : ℝ) ∈ bridge U.δ w := by
    cases w <;> simp [bridge, valid.1.le]
  let f_approx : ℕ → Plane → ℝ := fun i p =>
    gluedHeight T J φ U w d r (h i) (S i) (a i) (N i) (outward w * p.1, p.2)
  let η_i : ℕ → ℝ → ℝ := fun i L => f_approx i (0, L) / r^2
  let η₀ : ℝ → ℝ := fun L => g (0, L) / r^2
  have hL_bd (L : ℝ) (hL : L ∈ Λ) : |L| ≤ max |U.Llo| |U.Lhi| :=
    abs_le.mpr ⟨by linarith [hL.1, neg_abs_le U.Llo, le_max_left |U.Llo| |U.Lhi|],
      by linarith [hL.2, le_abs_self U.Lhi, le_max_right |U.Llo| |U.Lhi|]⟩
  have h_loc_η (i : ℕ) {q₀ : Plane} (hq₀ : q₀ ∈ s_ext) :
      ∃ F₀ : Plane → ℝ,
        ContDiffAt ℝ 7 F₀ q₀ ∧
        (∀ k ≤ 7, ‖iteratedFDeriv ℝ k F₀ q₀‖ ≤ D₁) ∧
        (fun q : Plane => η_i i q.2) =ᶠ[𝓝[s_ext] q₀] F₀ := by
    obtain ⟨floc, hfloc_reg, hfloc_bd, hfloc_eq⟩ :=
      (seed i).glued_local valid rp r1 B0 sp (0, q₀.2) ⟨zero_bridge, hq₀.2⟩
    let P_proj : Plane →L[ℝ] Plane := (0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have P_proj_norm : ‖P_proj‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro q
      rw [one_mul]
      change ‖((0 : ℝ), q.2)‖ ≤ ‖q‖
      rw [norm_prod_le_iff]
      exact ⟨by simp, norm_snd_le q⟩
    have hP0 : P_proj q₀ = (0, q₀.2) := rfl
    have hfloc_reg0 : ContDiffAt ℝ 7 floc (P_proj q₀) := by
      simpa only [hP0, outward, mul_zero, zero_div] using hfloc_reg
    have hfloc_bd0 : ∀ k ≤ 7, ‖iteratedFDeriv ℝ k floc (P_proj q₀)‖ ≤ D₁ := by
      intro k hk
      simpa only [hP0, outward, mul_zero, zero_div] using hfloc_bd k hk
    let F₀ : Plane → ℝ := floc ∘ P_proj
    have hF₀_reg : ContDiffAt ℝ 7 F₀ q₀ := hfloc_reg0.comp q₀ P_proj.contDiff.contDiffAt
    have hF₀_bd (k : ℕ) (hk : k ≤ 7) : ‖iteratedFDeriv ℝ k F₀ q₀‖ ≤ D₁ := by
      rcases hfloc_reg0.contDiffOn' le_rfl (by simp) with ⟨t, ht_open, hxt, hct⟩
      have hct' : ContDiffOn ℝ 7 floc t := hct.mono (fun _ hy => ⟨Or.inr (mem_univ _), hy⟩)
      have ht_pre : IsOpen (P_proj ⁻¹' t) := ht_open.preimage P_proj.continuous
      have hcomp_eq : iteratedFDeriv ℝ k F₀ q₀ =
          (iteratedFDeriv ℝ k floc (P_proj q₀)).compContinuousLinearMap fun _ => P_proj := by
        change iteratedFDeriv ℝ k (floc ∘ P_proj) q₀ = _
        rw [← iteratedFDerivWithin_eq_iteratedFDeriv ht_pre.uniqueDiffOn
          (hF₀_reg.of_le (by exact_mod_cast hk)) hxt]
        rw [P_proj.iteratedFDerivWithin_comp_right hct' ht_open.uniqueDiffOn ht_pre.uniqueDiffOn
          hxt (by exact_mod_cast hk)]
        rw [iteratedFDerivWithin_eq_iteratedFDeriv ht_open.uniqueDiffOn
          (hfloc_reg0.of_le (by exact_mod_cast hk)) hxt]
      have hlin : ‖iteratedFDeriv ℝ k F₀ q₀‖ ≤
          ‖iteratedFDeriv ℝ k floc (P_proj q₀)‖ * ‖P_proj‖ ^ k := by
        rw [hcomp_eq]
        simpa only [Finset.prod_const, Finset.card_fin] using
          (iteratedFDeriv ℝ k floc (P_proj q₀)).norm_compContinuousLinearMap_le fun _ => P_proj
      have hk_pow : ‖P_proj‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) P_proj_norm
      calc ‖iteratedFDeriv ℝ k F₀ q₀‖
          ≤ ‖iteratedFDeriv ℝ k floc (P_proj q₀)‖ * ‖P_proj‖ ^ k := hlin
        _ ≤ D₁ * 1 := mul_le_mul (hfloc_bd0 k hk) hk_pow (by positivity) hD₁_pos
        _ = D₁ := mul_one D₁
    have h_ev : (fun q : Plane => η_i i q.2) =ᶠ[𝓝[s_ext] q₀] F₀ := by
      have hmap : Tendsto P_proj (𝓝[s_ext] q₀) (𝓝[bridge U.δ w ×ˢ Λ] (0, q₀.2)) :=
        tendsto_nhdsWithin_iff.mpr ⟨P_proj.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun q hq => ⟨zero_bridge, hq.2⟩⟩
      have hev_p := hmap.eventually hfloc_eq
      filter_upwards [hev_p] with q hq
      change f_approx i (0, q.2) / r^2 = floc (0, q.2)
      have hPq : P_proj q = (0, q.2) := rfl
      rw [hPq] at hq
      have hq' : f_approx i (0, q.2) = φ 0 + r^2 * floc (0, q.2) := by
        simpa only [f_approx, outward, mul_zero, zero_div] using hq
      rw [hq', hcrit0, zero_add, mul_div_cancel_left₀ _ (sq_pos_of_pos rp).ne']
    exact ⟨F₀, hF₀_reg, hF₀_bd, h_ev⟩
  have hη_bd (i : ℕ) {L : ℝ} (hL : L ∈ Λ) : |η_i i L| ≤ D₁ := by
    obtain ⟨F₀, _, hbF₀, hev⟩ := h_loc_η i (show (0, L) ∈ s_ext from ⟨⟨by linarith, hℓp.le⟩, hL⟩)
    have h0 : η_i i L = F₀ (0, L) := hev.eq_of_nhdsWithin ⟨⟨by linarith, hℓp.le⟩, hL⟩
    rw [h0]
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hbF₀ 0 (by decide)
  have hη₀_bd {L : ℝ} (hL : L ∈ Λ) : |η₀ L| ≤ D₁ := by
    have hlim : Tendsto (fun i => η_i i L) (u : Filter ℕ) (𝓝 (η₀ L)) :=
      (hgLim (0, L) ⟨Or.inr zero_bridge, hL⟩).div_const (r^2)
    exact le_of_tendsto hlim.abs (Eventually.of_forall fun i => hη_bd i hL)
  let W_seq (i : ℕ) : ℕ → Plane → ℝ := eulerSeq J w r (i + 1) (fun q => η_i i q.2)
  let W_i (i : ℕ) : Plane → ℝ := W_seq i (i + 1)
  have hW_loc (i : ℕ) (q₀ : Plane) (hq₀ : q₀ ∈ s_ext) :
      ∃ G : Plane → ℝ, W_i i =ᶠ[𝓝[s_ext] q₀] G ∧
        ContDiffAt ℝ 7 G q₀ ∧ ∀ k ≤ 7, ‖iteratedFDeriv ℝ k G q₀‖ ≤ B_ext := by
    obtain ⟨F₀, hF₀_reg, hF₀_bd, hF₀_ev⟩ := h_loc_η i hq₀
    let G_seq := eulerSeq J w r (i + 1) F₀
    have heq_m (m : ℕ) : W_seq i m =ᶠ[𝓝[s_ext] q₀] G_seq m := by
      induction m with
      | zero => exact hF₀_ev
      | succ m ih =>
        filter_upwards [ih] with q hq
        dsimp only [W_seq, G_seq] at hq ⊢
        simp only [eulerSeq]
        rw [hq]
    have hqz : |q₀.1| ≤ ℓ_enh := abs_le.mpr hq₀.1
    have hqP : max ℓ_enh (max (D₁ + 1) |q₀.2|) ≤ P_max :=
      max_le (hℓ_half.trans (by linarith [le_max_left 1 (max (D₁ + 1) (max |U.Llo| |U.Lhi|))]))
        ((max_le_max le_rfl (hL_bd q₀.2 hq₀.2)).trans (le_max_right 1 _ |>.trans hP_max))
    have hstepBd : ∀ p : RealArg, ‖p‖ ≤ P_max + 1 → ∀ τ ∈ Icc (0 : ℝ) 1,
        FiniteJetBound 7 M_Φ (stepOuter J w r τ) p := fun p hp τ hτ => (rjets p hp).2.2 τ hτ
    have hslopeBd : ∀ p : RealArg, ‖p‖ ≤ P_max + 1 →
        FiniteJetBound 8 M_Ψ (flooredSlope J w r) p := fun p hp => (rjets p hp).2.1
    obtain ⟨hGreg, hGbd⟩ := euler_step_jet_induction (Nat.succ_pos i) hD1 hMΨ1 hMΦ1 hℓp
      hℓ_M_half hstepBd hslopeBd hqz hqP hF₀_reg hF₀_bd
    exact ⟨G_seq (i + 1), heq_m (i + 1), hGreg, fun k hk => (hGbd k hk).trans (eulerJetBudget_mono hk)⟩
  have hW_reg_bd (i : ℕ) : ContDiffOn ℝ 7 (W_i i) s_ext ∧
      ∀ q ∈ s_ext, ∀ k ≤ 7, ‖iteratedFDerivWithin ℝ k (W_i i) s_ext q‖ ≤ B_ext := by
    refine ⟨fun q hq => ?_, fun q hq k hk => ?_⟩
    · obtain ⟨G, heq, hreg, _⟩ := hW_loc i q hq
      exact hreg.contDiffWithinAt.congr_of_eventuallyEq_of_mem heq hq
    · obtain ⟨G, heq, hreg, hbd⟩ := hW_loc i q hq
      rw [heq.iteratedFDerivWithin_eq (heq.eq_of_nhdsWithin hq) k,
        iteratedFDerivWithin_eq_iteratedFDeriv uniExt (hreg.of_le (by exact_mod_cast hk)) hq]
      exact hbd k hk
  have hW_mixed (i : ℕ) : jetBounds (Function.curry (W_i i)) I_z Λ 5 2 (fun _ => B_ext) := by
    have idnorm (b : Bool) : ‖(ContinuousLinearMap.id ℝ Plane) (partialDir b)‖ = 1 := by
      cases b <;> norm_num [partialDir, Prod.norm_def]
    intro a ha b hb
    let ds := List.replicate a true ++ List.replicate b false
    have hlen : ds.length ≤ 7 := by simp [ds]; omega
    have germ (q : Plane) (hq : q ∈ s_ext) :
        ∃ F : Plane → ℝ, Function.uncurry (mixed I_z Λ a b (Function.curry (W_i i))) =ᶠ[𝓝[s_ext] q] F ∧
          ContDiffAt ℝ (↑(7 - a - b)) F q ∧ |F q| ≤ B_ext := by
      obtain ⟨G, heq, hGreg, hGbd⟩ := hW_loc i q hq
      obtain ⟨read, regular⟩ := local_word_germ (g := Function.curry (W_i i)) uniZ uniL heq hGreg ds hlen
      rw [word_mixed] at read
      have eqn : 7 - ds.length = 7 - a - b := by simp [ds]; omega
      rw [eqn] at regular
      refine ⟨axisWord ds G, read, regular, ?_⟩
      obtain ⟨k, kl, dirs, value, prod⟩ := ambient_word_value ds (hGreg.of_le (by exact_mod_cast hlen))
      have k7 : k ≤ 7 := kl ▸ hlen
      have prod1 : (∏ m, ‖dirs m‖) = 1 := by
        have e := prod (ContinuousLinearMap.id ℝ Plane)
        rw [show (fun d => ‖(ContinuousLinearMap.id ℝ Plane) (partialDir d)‖) =
            (fun _ : Bool => (1 : ℝ)) from funext idnorm] at e
        simpa [ds, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate] using e
      rw [value]
      have hle := (iteratedFDeriv ℝ k G q).le_of_opNorm_le (hGbd k k7) dirs
      rw [prod1, mul_one] at hle
      exact hle
    refine ⟨fun q hq => ?_, fun x hx L hL => ?_⟩
    · obtain ⟨F, eq, reg, _⟩ := germ q hq
      exact reg.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem eq hq
    · obtain ⟨F, eq, reg, bd⟩ := germ (x, L) ⟨hx, hL⟩
      refine ⟨?_, fun ip => ?_, fun _ jq => ?_⟩
      · have heq_pt : mixed I_z Λ a b (Function.curry (W_i i)) x L = F (x, L) := eq.eq_of_nhdsWithin ⟨hx, hL⟩
        rw [heq_pt]
        exact bd
      · have df := (reg.differentiableAt (by exact_mod_cast (show 7 - a - b ≠ 0 by omega))).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id' x).prodMk (hasDerivAt_const x L))
        exact df.differentiableAt.differentiableWithinAt.congr_of_eventuallyEq_of_mem
          (slice_x_eq eq ⟨hx, hL⟩) hx
      · have df := (reg.differentiableAt (by exact_mod_cast (show 7 - a - b ≠ 0 by omega))).hasFDerivAt.comp_hasDerivAt L
          ((hasDerivAt_const L x).prodMk (hasDerivAt_id' L))
        exact df.differentiableAt.differentiableWithinAt.congr_of_eventuallyEq_of_mem
          (slice_L_eq eq ⟨hx, hL⟩) hL
  obtain ⟨W, hW_reg, _hW_bd, hW_lim, hW_jets⟩ :=
    convex_joint_limit (f := W_i) u 6 convExt uniExt hB_ext0 (fun i => (hW_reg_bd i).1)
      (fun i => (hW_reg_bd i).2)
  have hW_lip4 := lipschitz_fourth_of_joint_limit (g := Function.curry W)
    (f := fun i => Function.curry (W_i i)) u (by linarith : -ℓ_enh < ℓ_enh) rfl
    valid.2.1 rfl hW_reg (fun i => (hW_reg_bd i).1.of_le (by decide : (6 : ℕ∞ω) ≤ 7))
    hW_jets hW_mixed
  have hbox_norm (z y L : ℝ) (hz : z ∈ I_z) (hy : |y| ≤ D₁ + 1) (hL : L ∈ Λ) :
      ‖((z, y), L)‖ ≤ P_max + 1 := by
    rw [norm_prod_le_iff, norm_prod_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact ((abs_le.mpr hz).trans hℓ_half).trans
        (by linarith [le_max_left 1 (max (D₁ + 1) (max |U.Llo| |U.Lhi|)), hP_max])
    · exact ((hy.trans (le_max_left ..)).trans ((le_max_right 1 _).trans hP_max)).trans (by linarith)
    · exact (((hL_bd L hL).trans (le_max_right ..)).trans ((le_max_right 1 _).trans hP_max)).trans (by linarith)
  obtain ⟨hslope_lip, hslope_lip_zy, hrates_lip⟩ := slope_and_rates_lipschitz
    hD₁_pos (zero_le_one.trans _hMF1) (zero_le_one.trans hMΨ1) hℓp
    (fun p hp => ⟨(rjets p hp).1, (rjets p hp).2.1⟩) hbox_norm
  have hW_ode := euler_limit_solves_floored_ode u ul rp (zero_le_one.trans _hMF1) hMΨ1 hℓp hℓ_step hℓ_den
    (fun _ _ _ => rfl) (fun p hp => ⟨(rjets p hp).1, (rjets p hp).2.1⟩)
    hbox_norm hslope_lip hslope_lip_zy hrates_lip (fun i _ hL => hη_bd i hL)
    (fun _ hL => hη₀_bd hL)
    (fun L hL => (hgLim (0, L) ⟨Or.inr zero_bridge, hL⟩).div_const (r^2))
    hW_lim fun L hL => by
      have h0_law := (hlawAll 0 (Or.inr zero_bridge) L hL).2.2.1
      have hsc : (NumericRoot.scaledRates J w r L (0, η₀ L)).1 =
          (parts J (r^2) (r^2 * L) (0, g (0, L))).1 / r^2 := by
        simp only [NumericRoot.scaledRates, rateRead_apply, scaledState_apply, physicalChart_apply,
          physicalRates, η₀, mul_zero]
        rw [mul_div_cancel₀ _ (sq_pos_of_pos rp).ne']
      rw [hsc, le_div_iff₀ (sq_pos_of_pos rp)]
      linarith only [h0_law]
  let Ψ_ext : Plane → ℝ := fun q => flooredSlope J w r ((q.1, W q), q.2)
  have hΨ_ext_reg : ContDiffOn ℝ 6 Ψ_ext s_ext := by
    intro q hq
    have hWq_bd : |W q| ≤ D₁ + 1 := by
      have habs := ((hW_ode q.2 hq.2).2.1 q.1 hq.1).1
      have h0 : |η₀ q.2| ≤ D₁ := hη₀_bd hq.2
      have hz : |q.1| ≤ ℓ_enh := abs_le.mpr hq.1
      have hW_diff : |W q - η₀ q.2| ≤ 1 := habs.trans (by nlinarith [hℓ_M_half])
      have hadd : |W q| ≤ |W q - η₀ q.2| + |η₀ q.2| := by
        simpa [sub_add_cancel] using abs_add_le (W q - η₀ q.2) (η₀ q.2)
      linarith only [hadd, hW_diff, h0]
    have fj := (rjets ((q.1, W q), q.2) (hbox_norm q.1 (W q) q.2 hq.1 hWq_bd hq.2)).2.1
    have harg : ContDiffWithinAt ℝ 6 (fun p : Plane => ((p.1, W p), p.2)) s_ext q :=
      (contDiffWithinAt_fst.prodMk (hW_reg q hq)).prodMk contDiffWithinAt_snd
    exact (fj.regular.of_le (by decide : (6 : ℕ∞ω) ≤ 8)).comp_contDiffWithinAt q harg
  have hW_mixed5 : jetBounds (Function.curry W) I_z Λ 5 2 (fun _ => B_ext) :=
    ode_fifth_jet_upgrade (G := Function.curry W) (Ψ := Ψ_ext)
      (by linarith [hℓp] : -ℓ_enh < ℓ_enh) rfl valid.2.1 rfl hB_ext0
      hW_reg hW_lip4.1 (fun q hq => ((hW_ode q.2 hq.2).1 q.1 hq.1).derivWithin (uniZ q.1 hq.1))
      hΨ_ext_reg hW_lip4.2
  let I_all := collar U.δ w ∪ bridge U.δ w
  let s_all := I_all ×ˢ Λ
  let J₀ := P + max B D * (1 / r) ^ 7
  have J0 : 0 ≤ J₀ := by dsimp [J₀]; positivity
  have uniAllX := paste_unique valid.1 w
  have convAll : Convex ℝ s_all := (paste_convex valid.1 w).prod (convex_Icc ..)
  have uniAll := uniAllX.prod uniL
  have smoothAll (i : ℕ) : ContDiffOn ℝ 7 (f_approx i) s_all ∧
      ∀ p ∈ s_all, ∀ k ≤ 7, ‖iteratedFDerivWithin ℝ k (f_approx i) s_all p‖ ≤ J₀ :=
    (seed i).paste_joint valid rp r1 B0 P0 sp curve
  obtain ⟨g', g'Reg, _, g'Lim, _⟩ :=
    convex_joint_limit (f := f_approx) u 6 convAll uniAll J0
      (fun i => (smoothAll i).1) (fun i => (smoothAll i).2)
  have hg_reg_all : ContDiffOn ℝ 6 g s_all :=
    g'Reg.congr fun p hp => tendsto_nhds_unique (hgLim p hp) (g'Lim p hp)
  have hg_diff_all (x : ℝ) (hx : x ∈ I_all) (L : ℝ) (hL : L ∈ Λ) :
      DifferentiableWithinAt ℝ (fun t => g (t, L)) I_all x :=
    ((hg_reg_all.differentiableOn (by decide) (x, L) ⟨hx, hL⟩).hasFDerivWithinAt.comp_hasDerivWithinAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x L)).hasDerivWithinAt
      (fun v hv => show (v, L) ∈ s_all from ⟨hv, hL⟩)).differentiableWithinAt
  have hoverlap := bridge_identifies_central_sheet valid rp hMΨ1 hℓp hℓ_step hℓ_rad
    (fun _ => rfl) (fun _ hL => hη₀_bd hL) hslope_lip hW_reg hW_ode hbridge5 hlawAll hg_diff_all
  let I_inner := Icc (-ℓ_enh * r) (ℓ_enh * r)
  let v_inner : Graph := fun x L => r^2 * W (outward w * x / r, L)
  have hinner5 : jetBounds v_inner I_inner Λ 5 2 (fun i => B_ext / r ^ (i - 2)) :=
    jetBounds_rescale_inner rp r1 hℓp valid.2.1 rfl hB_ext0 hW_mixed5
  let I_enh := match w with
    | .attracting => Icc (-U.δ) (ℓ_enh * r)
    | .repelling => Icc (-ℓ_enh * r) U.δ
  let v : Graph := fun x L => by classical exact if x ∈ bridge U.δ w then g (x, L) else v_inner x L
  let U₁ : Set ℝ := {y : ℝ | 0 < outward w * y}
  let U₂ : Set ℝ := {y : ℝ | outward w * y < ℓ_enh * r}
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hU₂ : IsOpen U₂ := isOpen_lt (continuous_const.mul continuous_id) continuous_const
  have hcov : I_enh ⊆ U₁ ∪ U₂ := by
    intro y _
    by_cases hy : 0 < outward w * y
    · exact Or.inl hy
    · exact Or.inr (lt_of_le_of_lt (not_lt.mp hy) (mul_pos hℓp rp))
  have hsub₁ : I_enh ∩ U₁ ⊆ bridge U.δ w := by
    intro y hy
    cases w <;> simp only [I_enh, U₁, bridge, outward, mem_inter_iff, mem_Icc, Set.mem_ofPred_eq] at hy ⊢
    · exact ⟨hy.1.1, by linarith [hy.2]⟩
    · exact ⟨by linarith [hy.2], hy.1.2⟩
  have hmatch₁ : bridge U.δ w ∩ U₁ ⊆ I_enh := by
    intro y hy
    cases w <;> simp only [I_enh, U₁, bridge, outward, mem_inter_iff, mem_Icc, Set.mem_ofPred_eq] at hy ⊢
    · exact ⟨hy.1.1, by linarith [hy.1.2, mul_pos hℓp rp]⟩
    · exact ⟨by linarith [hy.1.1, mul_pos hℓp rp], hy.1.2⟩
  have hsub₂ : I_enh ∩ U₂ ⊆ I_inner := by
    intro y hy
    cases w <;> simp only [I_enh, U₂, I_inner, outward, mem_inter_iff, mem_Icc, Set.mem_ofPred_eq] at hy ⊢
    · exact ⟨by linarith [hy.2], hy.1.2⟩
    · exact ⟨hy.1.1, by linarith [hy.2]⟩
  have hmatch₂ : I_inner ∩ U₂ ⊆ I_enh := by
    intro y hy
    cases w <;> simp only [I_enh, U₂, I_inner, outward, mem_inter_iff, mem_Icc, Set.mem_ofPred_eq] at hy ⊢
    · exact ⟨by linarith [hy.1.1, hℓ_rad, valid.1], hy.1.2⟩
    · exact ⟨hy.1.1, by linarith [hy.1.2, hℓ_rad, valid.1]⟩
  have heq₁ : ∀ x ∈ I_enh ∩ U₁, ∀ L ∈ Λ, v x L = g (x, L) := by
    intro x hx L _
    dsimp only [v]
    split_ifs with h
    · rfl
    · exact absurd (hsub₁ hx) h
  have heq₂ : ∀ x ∈ I_enh ∩ U₂, ∀ L ∈ Λ, v x L = v_inner x L := by
    intro x hx L hL
    dsimp only [v]
    split_ifs with hxb
    · let z := outward w * x / r
      have hz : z ∈ Icc 0 ℓ_enh := by
        have hpos : 0 ≤ outward w * x := by
          cases w <;> simp only [bridge, outward, mem_Icc] at hxb ⊢ <;> linarith [hxb.1, hxb.2]
        have hub : outward w * x ≤ ℓ_enh * r := (hx.2 : outward w * x < ℓ_enh * r).le
        exact ⟨div_nonneg hpos rp.le, (div_le_iff₀ rp).mpr hub⟩
      have hov := hoverlap L hL z hz
      have hzx : outward w * r * z = x := by
        dsimp [z]
        cases w <;> simp only [outward] <;> field_simp [rp.ne']
      rw [hzx] at hov
      exact hov
    · rfl
  have uniEnh : UniqueDiffOn ℝ I_enh := by
    cases w <;> simp only [I_enh] <;> apply uniqueDiffOn_Icc <;> linarith [valid.1, mul_pos hℓp rp]
  have uniIn : UniqueDiffOn ℝ I_inner := uniqueDiffOn_Icc (by nlinarith [mul_pos hℓp rp])
  have hglued5 : jetBounds v I_enh Λ 5 2 (fun i => max (P + D₁) B_ext / r ^ (i - 2)) := by
    have hres := jetBounds_of_relOpen_cover uniEnh (bridge_unique valid.1 w) uniIn hU₁ hU₂ hcov
      hsub₁ hsub₂ hmatch₁ hmatch₂ heq₁ heq₂ hbridge5 hinner5
    refine jetBounds_mono hres ?_
    intro i _
    rw [max_div_div_right (pow_nonneg rp.le _)]
  have htang : ∀ x ∈ I_enh, ∀ L ∈ Λ,
      let f := parts J (r^2) (r^2 * L) (x, v x L)
      r^2 * f.2 = derivWithin (v · L) I_enh x * f.1 := by
    intro x hx L hL
    rcases hcov hx with hx1 | hx2
    · have hxb := hsub₁ ⟨hx, hx1⟩
      have hevx : (v · L) =ᶠ[𝓝[I_enh] x] (fun t => g (t, L)) := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU₁.mem_nhds hx1)] with y hyI hyU
        exact heq₁ y ⟨hyI, hyU⟩ L hL
      have hnh := nhdsWithin_eq_of_open_inter hx1 hU₁ hsub₁ hmatch₁
      have hdrv_eq : derivWithin (v · L) I_enh x = derivWithin (fun t => g (t, L)) (bridge U.δ w) x :=
        derivWithin_transfer hnh (uniEnh x hx) hevx (heq₁ x ⟨hx, hx1⟩ L hL)
      have hdg_eq : derivWithin (fun t => g (t, L)) (bridge U.δ w) x =
          derivWithin (fun t => g (t, L)) (collar U.δ w ∪ bridge U.δ w) x :=
        ((hg_diff_all x (Or.inr hxb) L hL).hasDerivWithinAt.mono subset_union_right).derivWithin
          (bridge_unique valid.1 w x hxb)
      rw [heq₁ x ⟨hx, hx1⟩ L hL, hdrv_eq, hdg_eq]
      exact (hlawAll x (Or.inr hxb) L hL).2.1
    · have hxin := hsub₂ ⟨hx, hx2⟩
      have hevx : (v · L) =ᶠ[𝓝[I_enh] x] (v_inner · L) := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU₂.mem_nhds hx2)] with y hyI hyU
        exact heq₂ y ⟨hyI, hyU⟩ L hL
      have hnh := nhdsWithin_eq_of_open_inter hx2 hU₂ hsub₂ hmatch₂
      have hdrv_eq : derivWithin (v · L) I_enh x = derivWithin (v_inner · L) I_inner x :=
        derivWithin_transfer hnh (uniEnh x hx) hevx (heq₂ x ⟨hx, hx2⟩ L hL)
      let z := outward w * x / r
      have hzx : outward w * (r * z) = x := by
        dsimp [z]
        cases w <;> simp only [outward] <;> field_simp [rp.ne']
      have hv_val : v_inner x L = r^2 * W (z, L) := rfl
      have hzx' : |z| ≤ ℓ_enh := by
        have hax : |x| ≤ ℓ_enh * r := abs_le.mpr ⟨by linarith [hxin.1], hxin.2⟩
        rw [show z = outward w * x / r from rfl, abs_div, abs_mul, outward_abs, one_mul, abs_of_pos rp]
        exact (div_le_iff₀ rp).mpr hax
      have hz_mem : z ∈ I_z := abs_le.mp hzx'
      have hmap : MapsTo (fun t : ℝ => outward w * t / r) I_inner I_z := by
        intro t ht
        apply abs_le.mp
        rw [abs_div, abs_mul, outward_abs, one_mul, abs_of_pos rp]
        exact (div_le_iff₀ rp).mpr (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
      have hdiff_W := (hW_ode L hL).1 z hz_mem
      have hlin : HasDerivWithinAt (fun t : ℝ => outward w * t / r) (outward w / r) I_inner x := by
        have h1 : HasDerivAt (fun t : ℝ => (outward w / r) * t) (outward w / r) x := by
          simpa using (hasDerivAt_id' x).const_mul (outward w / r)
        exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by ring)).hasDerivWithinAt
      have hcomp := (hdiff_W.comp x hlin hmap).const_mul (r^2)
      have hdrv_in : derivWithin (v_inner · L) I_inner x =
          r^2 * (flooredSlope J w r ((z, W (z, L)), L) * (outward w / r)) :=
        hcomp.derivWithin (uniIn x hxin)
      have hf_ge := ((hW_ode L hL).2.1 z hz_mem).2
      have hv_eq : v x L = v_inner x L := heq₂ x ⟨hx, hx2⟩ L hL
      have hsc1 : (NumericRoot.scaledRates J w r L (z, W (z, L))).1 =
          (parts J (r^2) (r^2 * L) (x, v_inner x L)).1 / r^2 := by
        rw [hv_val]
        simp only [NumericRoot.scaledRates, rateRead_apply, scaledState_apply, physicalChart_apply,
          physicalRates, hzx]
      have hsc2 : (NumericRoot.scaledRates J w r L (z, W (z, L))).2 =
          outward w * (parts J (r^2) (r^2 * L) (x, v_inner x L)).2 / r := by
        rw [hv_val]
        simp only [NumericRoot.scaledRates, rateRead_apply, scaledState_apply, physicalChart_apply,
          physicalRates, hzx]
      have hf_nz : (parts J (r^2) (r^2 * L) (x, v_inner x L)).1 ≠ 0 := by
        have hge' : 1 / 32 ≤ (parts J (r^2) (r^2 * L) (x, v_inner x L)).1 / r^2 := hsc1 ▸ hf_ge
        have hp' := (le_div_iff₀ (sq_pos_of_pos rp)).mp hge'
        linarith [sq_pos_of_pos rp]
      rw [hv_eq, hdrv_eq, hdrv_in, flooredSlope_eq_of_ge J w r ((z, W (z, L)), L) hf_ge, hsc1, hsc2]
      cases w <;> simp only [outward] <;> field_simp [rp.ne', hf_nz]
  exact ⟨v, fun x hx L _ => by dsimp only [v]; split_ifs; rfl, hglued5, htang⟩


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
