module
public import RKPilot.GeneralTableau.EnhancedFlowSelection
public import RKPilot.GeneralTableau.MatchedCollarDefect
public import RKPilot.GeneralTableau.MatchedCollarResolvent
public import RKPilot.GeneralTableau.MatchedCollarStepCancellation
public import RKPilot.GeneralTableau.ReferenceRateJets
public import RKPilot.GeneralTableau.ReferenceCriticalJets
public import RKPilot.GeneralTableau.BaseCutoff
public import RKPilot.GeneralTableau.CriticalSlope

/-! Main common-geometry R03 Theorem A(ii) collar-coefficient & one-step defect
cancellation synthesis on ONE common physical geometry `(U', φ)` and ONE
independent rectangle `(0, r₀] × (0, h₀]`. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar
open Set Filter Metric Physical ReferenceJets AdmissionJets EnhancedFlow CommonGeometry ActualGluedWingReadback
open scoped ContDiff Topology BigOperators
noncomputable section

section TableauBounds

theorem family_cubic_bounds (F : Family) :
    ∃ Bt ≥ (1 : ℝ), ∀ θ : F.Param,
      let T := F.atParam θ
      orderTwo T ∧ A06.RowBound T.1 Bt ∧ ∑ i, |T.2.1 i| ≤ Bt ∧
      orderTwo (inverseTable T) ∧ A06.RowBound (inverseTable T).1 Bt ∧
      ∑ i, |(inverseTable T).2.1 i| ≤ Bt ∧
      Cubic.alpha (inverseTable T) = Cubic.alpha T ∧
      Cubic.beta (inverseTable T) = Cubic.beta T ∧
      |Cubic.alpha T| ≤ Bt ^ 3 + 1 ∧ |Cubic.beta T| ≤ Bt ^ 3 + 1 := by
  obtain ⟨Bt, hBt1, htabs⟩ := A06.family_bounds F
  refine ⟨Bt, hBt1, fun θ => ?_⟩
  let T := F.atParam θ
  have hT : orderTwo T := F.order θ.1 θ.2
  have hBt0 : 0 ≤ Bt := zero_le_one.trans hBt1
  obtain ⟨hrow, hinv_row, hwt⟩ := htabs θ
  obtain ⟨hT_inv, halpha_inv, hbeta_inv⟩ := Cubic.inverse_coordinates hT
  have hc_bd (i : Fin (F.stages θ.1)) : |T.2.2 i| ≤ Bt := by
    rw [← hT.1 i]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hrow i)
  have hrow_sum (i : Fin (F.stages θ.1)) : |∑ j, T.1 i j * T.2.2 j| ≤ Bt ^ 2 := by
    calc |∑ j, T.1 i j * T.2.2 j|
        ≤ ∑ j, |T.1 i j * T.2.2 j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |T.1 i j| * |T.2.2 j| := Finset.sum_congr rfl fun j _ => abs_mul ..
      _ ≤ ∑ j, |T.1 i j| * Bt :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc_bd j) (abs_nonneg _)
      _ = (∑ j, |T.1 i j|) * Bt := (Finset.sum_mul ..).symm
      _ ≤ Bt * Bt := mul_le_mul_of_nonneg_right (hrow i) hBt0
      _ = Bt ^ 2 := by ring
  have halpha_sum : |∑ i, T.2.1 i * T.2.2 i ^ 2| ≤ Bt ^ 3 := by
    calc |∑ i, T.2.1 i * T.2.2 i ^ 2|
        ≤ ∑ i, |T.2.1 i * T.2.2 i ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |T.2.1 i| * |T.2.2 i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_pow]
      _ ≤ ∑ i, |T.2.1 i| * Bt ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hc_bd i) 2) (abs_nonneg _)
      _ = (∑ i, |T.2.1 i|) * Bt ^ 2 := (Finset.sum_mul ..).symm
      _ ≤ Bt * Bt ^ 2 := mul_le_mul_of_nonneg_right hwt (sq_nonneg Bt)
      _ = Bt ^ 3 := by ring
  have hbeta_sum : |∑ i, T.2.1 i * ∑ j, T.1 i j * T.2.2 j| ≤ Bt ^ 3 := by
    calc |∑ i, T.2.1 i * ∑ j, T.1 i j * T.2.2 j|
        ≤ ∑ i, |T.2.1 i * ∑ j, T.1 i j * T.2.2 j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |T.2.1 i| * |∑ j, T.1 i j * T.2.2 j| :=
          Finset.sum_congr rfl fun i _ => abs_mul ..
      _ ≤ ∑ i, |T.2.1 i| * Bt ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow_sum i) (abs_nonneg _)
      _ = (∑ i, |T.2.1 i|) * Bt ^ 2 := (Finset.sum_mul ..).symm
      _ ≤ Bt * Bt ^ 2 := mul_le_mul_of_nonneg_right hwt (sq_nonneg Bt)
      _ = Bt ^ 3 := by ring
  have halpha : |Cubic.alpha T| ≤ Bt ^ 3 + 1 := by
    dsimp [Cubic.alpha]
    have h1 := abs_sub ((∑ i, T.2.1 i * T.2.2 i ^ 2) / 2) (1 / 6 : ℝ)
    have h2 : |(∑ i, T.2.1 i * T.2.2 i ^ 2) / 2| ≤ Bt ^ 3 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (div_le_self (abs_nonneg _) (by norm_num)).trans halpha_sum
    have h3 : |(1 : ℝ) / 6| ≤ 1 := by norm_num
    linarith
  have hbeta : |Cubic.beta T| ≤ Bt ^ 3 + 1 := by
    dsimp [Cubic.beta]
    have h1 := abs_sub (∑ i, T.2.1 i * ∑ j, T.1 i j * T.2.2 j) (1 / 6 : ℝ)
    have h3 : |(1 : ℝ) / 6| ≤ 1 := by norm_num
    linarith
  refine ⟨hT, hrow, hwt, hT_inv, hinv_row, hwt, halpha_inv, hbeta_inv, halpha, hbeta⟩

end TableauBounds

section CongruenceAndField

theorem mixed_congr {I Λ : Set ℝ} {g₁ g₂ : Graph}
    (heq : ∀ x ∈ I, ∀ L ∈ Λ, g₁ x L = g₂ x L) :
    ∀ i j, ∀ x ∈ I, ∀ L ∈ Λ, mixed I Λ i j g₁ x L = mixed I Λ i j g₂ x L := by
  have hdL : ∀ j, ∀ {f₁ f₂ : Graph}, (∀ x ∈ I, ∀ L ∈ Λ, f₁ x L = f₂ x L) →
      ∀ x ∈ I, ∀ L ∈ Λ, (dL Λ)^[j] f₁ x L = (dL Λ)^[j] f₂ x L := by
    intro j
    induction j with
    | zero => exact fun h x hx L hL => h x hx L hL
    | succ j ih =>
      intro f₁ f₂ h x hx L hL
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact derivWithin_congr (fun t ht => ih h x hx t ht) (ih h x hx L hL)
  have hdx : ∀ i, ∀ {f₁ f₂ : Graph}, (∀ x ∈ I, ∀ L ∈ Λ, f₁ x L = f₂ x L) →
      ∀ x ∈ I, ∀ L ∈ Λ, (dx I)^[i] f₁ x L = (dx I)^[i] f₂ x L := by
    intro i
    induction i with
    | zero => exact fun h x hx L hL => h x hx L hL
    | succ i ih =>
      intro f₁ f₂ h x hx L hL
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact derivWithin_congr (fun t ht => ih h t ht L hL) (ih h x hx L hL)
  exact fun i j x hx L hL => hdx i (hdL j heq) x hx L hL

theorem jetBounds_congr {g₁ g₂ : Graph} {I Λ : Set ℝ} {p q : ℕ} {bound : ℕ → ℝ}
    (heq : ∀ x ∈ I, ∀ L ∈ Λ, g₁ x L = g₂ x L) (h : jetBounds g₁ I Λ p q bound) :
    jetBounds g₂ I Λ p q bound := by
  intro i hi j hj
  obtain ⟨hcont, hpt⟩ := h i hi j hj
  have hmix : ∀ x ∈ I, ∀ L ∈ Λ, mixed I Λ i j g₁ x L = mixed I Λ i j g₂ x L :=
    mixed_congr heq i j
  refine ⟨hcont.congr (fun z hz => (hmix z.1 hz.1 z.2 hz.2).symm), fun x hx L hL => ?_⟩
  obtain ⟨hb, hdx, hdL⟩ := hpt x hx L hL
  refine ⟨?_, fun hip => ?_, fun hi0 hjq => ?_⟩
  · rw [← hmix x hx L hL]; exact hb
  · exact (hdx hip).congr (fun t ht => (hmix t ht L hL).symm) (hmix x hx L hL).symm
  · exact (hdL hi0 hjq).congr (fun l hl => (hmix x hx l hl).symm) (hmix x hx L hL).symm

theorem admittedGraphs_congr_phi {U : Uniform} {φ₁ φ₂ : ℝ → ℝ} {r : ℝ} {S : Selection}
    {p : ℕ} {B : ℝ} (valid : U.valid)
    (heq : EqOn φ₁ φ₂ (Icc (-2 * U.δ) (2 * U.δ)))
    (h : admittedGraphs U φ₁ r S p B) :
    admittedGraphs U φ₂ r S p B := by
  intro w
  obtain ⟨h1, h2, h3, h4⟩ := h w
  refine ⟨h1, h2, jetBounds_congr (fun x hx L _ => ?_) h3, h4⟩
  have hsub := collar_coordinate_bound valid w hx
  have hmem : x ∈ Icc (-2 * U.δ) (2 * U.δ) := ⟨by linarith [(abs_le.mp hsub).1], (abs_le.mp hsub).2⟩
  rw [heq hmem]

theorem flowOK_congr_phi {ρ : Radii} {U : Uniform} {φ₁ φ₂ : ℝ → ℝ} {J : Data ρ}
    {r : ℝ} {S : Selection} (valid : U.valid)
    (heq : EqOn φ₁ φ₂ (Icc (-2 * U.δ) (2 * U.δ)))
    (h : flowOK U φ₁ J r S) :
    flowOK U φ₂ J r S :=
  ⟨admittedGraphs_congr_phi valid heq h.1, h.2⟩

theorem enhanced_congr_phi {ρ : Radii} {U : Uniform} {φ₁ φ₂ : ℝ → ℝ} {J : Data ρ}
    {r B ℓ : ℝ} (valid : U.valid)
    (heq : EqOn φ₁ φ₂ (Icc (-2 * U.δ) (2 * U.δ)))
    {S : Selection} (h : enhanced U φ₁ J r B ℓ S) :
    enhanced U φ₂ J r B ℓ S :=
  ⟨admittedGraphs_congr_phi valid heq h.1, h.2⟩

theorem mapOK_congr_phi {ρ : Radii} {n : ℕ} {U : Uniform} {φ₁ φ₂ : ℝ → ℝ} {J : Data ρ}
    {T : Table n} {r h : ℝ} {S : Selection} (valid : U.valid)
    (heq : EqOn φ₁ φ₂ (Icc (-2 * U.δ) (2 * U.δ)))
    (hm : mapOK U φ₁ J T r h S) :
    mapOK U φ₂ J T r h S :=
  ⟨admittedGraphs_congr_phi valid heq hm.1, hm.2⟩

theorem critical_congr_phi {ρ : Radii} {J : Data ρ} {U : Uniform} {φ₁ φ₂ : ℝ → ℝ}
    (valid : U.valid) (heq : EqOn φ₁ φ₂ (Icc (-2 * U.δ) (2 * U.δ)))
    (hc : critical J U φ₁) :
    critical J U φ₂ := by
  have h0 : (0 : ℝ) ∈ Icc (-2 * U.δ) (2 * U.δ) := ⟨by linarith [valid.1], by linarith [valid.1]⟩
  refine ⟨(heq h0).symm.trans hc.1, hc.2.1.congr (fun x hx => (heq hx).symm), fun x hx => ?_⟩
  rw [← heq hx]
  exact hc.2.2 x hx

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

theorem vector_jet_of_physicalRates {ρ : Radii} {J : Data ρ} {D_phys r L : ℝ} {u : Plane}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hphys : JetBound (𝕜 := ℝ) 7 D_phys (physicalRates J) (u, (r^2, r^2 * L))) :
    ContDiffAt ℝ ω (vector J (r^2) (r^2 * L)) u ∧
      JetBound (𝕜 := ℝ) 4 ((4 : ℕ).factorial * D_phys) (vector J (r^2) (r^2 * L)) u := by
  let scaleVec : Plane →L[ℝ] Plane :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((r^2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hscale : ‖scaleVec‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    change ‖(w.1, r^2 * w.2)‖ ≤ 1 * ‖w‖
    rw [one_mul, norm_prod_le_iff]
    refine ⟨norm_fst_le w, ?_⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul (pow_le_one₀ hr0 hr1) (by simpa [Real.norm_eq_abs] using norm_snd_le w)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  let inlP : Plane →L[ℝ] (Plane × Plane) := ContinuousLinearMap.inl ℝ Plane Plane
  have hinl : ‖inlP‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    simp [inlP, Prod.norm_def]
  let arg : Plane → Plane × Plane := fun q => (q, (r^2, r^2 * L))
  have harg_reg : ContDiffAt ℝ ω arg u := contDiffAt_id.prodMk contDiffAt_const
  have hvec_eq : vector J (r^2) (r^2 * L) = fun q => scaleVec (physicalRates J (arg q)) := by
    funext q; simp [vector, physicalRates, scaleVec, arg, smul_eq_mul]
  have hca_arg : ContDiffAt ℝ ω (physicalRates J ∘ arg) u :=
    hphys.regular.comp u harg_reg
  have hcomp_reg : ContDiffAt ℝ ω (vector J (r^2) (r^2 * L)) u := by
    rw [hvec_eq]
    exact (scaleVec.contDiff.contDiffAt (x := (physicalRates J ∘ arg) u)).comp u hca_arg
  refine ⟨hcomp_reg, hcomp_reg, fun k hk => ?_⟩
  have hD0 : 0 ≤ D_phys := (norm_nonneg _).trans hphys.value
  have h_fac1 : (1 : ℝ) ≤ ((4 : ℕ).factorial : ℝ) := by norm_num
  have hca_eq : (fun q => scaleVec (physicalRates J (arg q))) = scaleVec ∘ (physicalRates J ∘ arg) := rfl
  rw [hvec_eq, hca_eq]
  have hcomp_bd := scaleVec.norm_iteratedFDeriv_comp_left hca_arg (n := k) (by simp)
  refine hcomp_bd.trans ((mul_le_mul_of_nonneg_right hscale (norm_nonneg _)).trans ?_)
  rw [one_mul]
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact hphys.value.trans (le_mul_of_one_le_left hD0 h_fac1)
  | succ k =>
    have hcomp_deriv : iteratedFDeriv ℝ (k + 1) (physicalRates J ∘ arg) u =
        (iteratedFDeriv ℝ (k + 1) (physicalRates J) (arg u)).compContinuousLinearMap (fun _ => inlP) :=
      AdmissionJets.slice_jet hphys.regular (k + 1)
    rw [hcomp_deriv]
    have hnorm := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ (k + 1) (physicalRates J) (arg u)) (fun _ => inlP)
    have hprod1 : (∏ _ : Fin (k + 1), ‖inlP‖) ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hinl
    exact hnorm.trans (by
      calc ‖iteratedFDeriv ℝ (k + 1) (physicalRates J) (arg u)‖ * ∏ _ : Fin (k + 1), ‖inlP‖
          ≤ D_phys * 1 := mul_le_mul (hphys.bound (k + 1) (by omega)) hprod1 (by positivity) hD0
        _ = D_phys := mul_one _
        _ ≤ ((4 : ℕ).factorial : ℝ) * D_phys := le_mul_of_one_le_left hD0 h_fac1)

end CongruenceAndField

section CriticalSlopeBounds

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

private theorem field_box_radius_lt {Ω ρ : Radii} {G : Set (Data ρ)} {b Kb η : ℝ}
    (box : FieldBox Ω ρ G b Kb η) (i : Fin 4) : b < Ω i := by
  let z : C4 := fun j => if j = i then (b : ℂ) else 0
  have hz : ‖z‖ ≤ b := by
    rw [pi_norm_le_iff_of_nonneg box.radius_pos.le]
    intro j
    by_cases hj : j = i
    · subst hj; simp [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos box.radius_pos]
    · simp [z, hj, box.radius_pos.le]
  have hzi := box.contained z hz i
  simpa [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos box.radius_pos] using hzi

theorem critical_slope_near_zero {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    {b Kb δ_s P_7 : ℝ} (box : FieldBox Ω ρ G b Kb (1 / 128))
    (hδ_pos : 0 < δ_s) (h3δ : 3 * δ_s < b / 2)
    {φ_s : Data ρ → ℝ → ℝ}
    (hφ : ∀ J ∈ G, φ_s J 0 = 0 ∧ ∀ x, |x| ≤ 3 * δ_s →
      |φ_s J x| ≤ b / 4 ∧ (parts J 0 0 (x, φ_s J x)).1 = 0 ∧
      ContDiffAt ℝ ω (φ_s J) x ∧ |deriv (φ_s J) x - 2 * x| ≤ δ_s / 8)
    (hφ_jet : ∀ J ∈ G, ∀ x, |x| < 3 * δ_s → JetBound (𝕜 := ℝ) 7 P_7 (φ_s J) x)
    (hP1 : 1 ≤ P_7) :
    ∀ J ∈ G, deriv (φ_s J) 0 = 0 ∧ |iteratedDeriv 2 (φ_s J) 0 - 2| ≤ 1 / 16 ∧
      ∀ x, |x| < 3 * δ_s → |deriv (φ_s J) x - 2 * x| ≤ (1 / 16) * |x| + P_7 * |x| ^ 2 := by
  intro J hJ
  have hstep_eps : ∀ ε, 0 < ε → ε ≤ b / 2 → |deriv (φ_s J) 0| < ε := by
    intro ε hεp hεb
    let Ω_ε : Radii := fun i => min (Ω i) ε
    have hΩ_ε : ∀ i, 0 < Ω_ε i ∧ Ω_ε i < ρ i := fun i =>
      ⟨lt_min (hΩ i).1 hεp, (min_le_left ..).trans_lt (hΩ i).2⟩
    obtain ⟨b_ε, Kb_ε, box_ε⟩ := field_box hΩ_ε hn (by norm_num : (0 : ℝ) < 1 / 128)
    obtain ⟨δ_ε, hδε_pos, h3δε, _, φ_ε, hφ_ε⟩ :=
      uniform_critical_slope hΩ_ε hn box_ε (by norm_num) le_rfl
    have hbε_lt : b_ε < ε := (field_box_radius_lt box_ε 0).trans_le (min_le_right ..)
    have hbε_b : b_ε ≤ b := hbε_lt.le.trans (hεb.trans (by linarith [box.radius_pos]))
    let η₀ := min (3 * δ_ε) (3 * δ_s)
    have hη₀ : 0 < η₀ := lt_min (by positivity) (by positivity)
    have hev : φ_ε J =ᶠ[𝓝 (0 : ℝ)] φ_s J := by
      filter_upwards [Ioo_mem_nhds (by linarith : -η₀ < 0) hη₀] with t ht
      have ht_abs : |t| < η₀ := abs_lt.mpr ht
      have ht_ε : |t| ≤ 3 * δ_ε := (ht_abs.trans_le (min_le_left ..)).le
      have ht_s : |t| ≤ 3 * δ_s := (ht_abs.trans_le (min_le_right ..)).le
      have htb : |t| ≤ b := ht_s.trans (by linarith [h3δ, box.radius_pos])
      have hy1 : |φ_ε J t| ≤ b := ((hφ_ε J hJ).2 t ht_ε).1.trans (by linarith [hbε_b, box_ε.radius_pos])
      have hy2 : |φ_s J t| ≤ b := ((hφ J hJ).2 t ht_s).1.trans (by linarith [box.radius_pos])
      exact box_transverse_eq box hJ htb hy1 hy2
        ((hφ_ε J hJ).2 t ht_ε).2.1 ((hφ J hJ).2 t ht_s).2.1
    have hd0 : deriv (φ_s J) 0 = deriv (φ_ε J) 0 := hev.deriv_eq.symm
    have hd_bd : |deriv (φ_ε J) 0| ≤ δ_ε / 8 := by
      simpa using ((hφ_ε J hJ).2 0 (by simp; positivity)).2.2.2
    rw [hd0]
    exact hd_bd.trans_lt (by linarith)
  have hd0_zero : deriv (φ_s J) 0 = 0 := by
    by_contra hne
    let ε := min (b / 2) |deriv (φ_s J) 0|
    have hεp : 0 < ε := lt_min (half_pos box.radius_pos) (abs_pos.mpr hne)
    have hlt := hstep_eps ε hεp (min_le_left ..)
    linarith [min_le_right (b / 2) |deriv (φ_s J) 0|]
  have hd2_bd : |iteratedDeriv 2 (φ_s J) 0 - 2| ≤ 1 / 16 := by
    let ε₁ := min (b / 2) (min (3 * δ_s) (1 / (80 * P_7)))
    have hP0 : 0 < P_7 := zero_lt_one.trans_le hP1
    have hε₁p : 0 < ε₁ := lt_min (half_pos box.radius_pos) (lt_min (by positivity) (by positivity))
    let Ω₁ : Radii := fun i => min (Ω i) ε₁
    have hΩ₁ : ∀ i, 0 < Ω₁ i ∧ Ω₁ i < ρ i := fun i =>
      ⟨lt_min (hΩ i).1 hε₁p, (min_le_left ..).trans_lt (hΩ i).2⟩
    obtain ⟨b₁, Kb₁, box₁⟩ := field_box hΩ₁ hn (by norm_num : (0 : ℝ) < 1 / 128)
    obtain ⟨δ₁, hδ₁p, h3δ₁, _, φ₁, hφ₁⟩ :=
      uniform_critical_slope hΩ₁ hn box₁ (by norm_num) le_rfl
    have hb₁_lt : b₁ < ε₁ := (field_box_radius_lt box₁ 0).trans_le (min_le_right ..)
    have hb₁_b : b₁ ≤ b := hb₁_lt.le.trans ((min_le_left ..).trans (by linarith [box.radius_pos]))
    have hε₁_3δs : ε₁ ≤ 3 * δ_s := (min_le_right ..).trans (min_le_left ..)
    have h3δ₁_s : 3 * δ₁ < 3 * δ_s := by linarith [h3δ₁, hb₁_lt, hε₁_3δs]
    let x₁ : ℝ := 5 * δ₁ / 2
    have hx₁p : 0 < x₁ := by dsimp [x₁]; positivity
    have hx₁_3 : x₁ < 3 * δ₁ := by dsimp [x₁]; linarith
    have hev₁ : φ₁ J =ᶠ[𝓝 x₁] φ_s J := by
      filter_upwards [Ioo_mem_nhds (by linarith : -(3 * δ₁) < x₁) hx₁_3] with t ht
      have ht_ε : |t| ≤ 3 * δ₁ := (abs_lt.mpr ht).le
      have ht_s : |t| ≤ 3 * δ_s := (abs_lt.mpr ht).le.trans h3δ₁_s.le
      have htb : |t| ≤ b := ht_s.trans (by linarith [h3δ, box.radius_pos])
      have hy1 : |φ₁ J t| ≤ b := ((hφ₁ J hJ).2 t ht_ε).1.trans (by linarith [hb₁_b, box₁.radius_pos])
      have hy2 : |φ_s J t| ≤ b := ((hφ J hJ).2 t ht_s).1.trans (by linarith [box.radius_pos])
      exact box_transverse_eq box hJ htb hy1 hy2
        ((hφ₁ J hJ).2 t ht_ε).2.1 ((hφ J hJ).2 t ht_s).2.1
    have hd_eq : deriv (φ_s J) x₁ = deriv (φ₁ J) x₁ := hev₁.deriv_eq.symm
    have hslope1 : |deriv (φ_s J) x₁ - 2 * x₁| ≤ δ₁ / 8 := by
      rw [hd_eq]
      exact ((hφ₁ J hJ).2 x₁ (by rw [abs_of_pos hx₁p]; exact hx₁_3.le)).2.2.2
    have hconv : Convex ℝ (Icc (0 : ℝ) x₁) := convex_Icc 0 x₁
    have hderiv_at : ∀ t ∈ Icc (0 : ℝ) x₁,
        HasFDerivWithinAt (deriv (φ_s J)) (ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv 2 (φ_s J) t))
          (Icc 0 x₁) t := by
      intro t ht
      have hts : |t| < 3 * δ_s := by
        rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt (hx₁_3.trans h3δ₁_s)
      have hreg := ((hφ_jet J hJ t hts).regular.of_le (by decide : (3 : ℕ∞ω) ≤ ω))
      have hd1_da : DifferentiableAt ℝ (deriv (φ_s J)) t := by
        have h1 : ContDiffAt ℝ 2 (deriv (φ_s J)) t := by
          rw [show deriv (φ_s J) = fun u => fderiv ℝ (φ_s J) u 1 from funext fun u => by
            rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]]
          exact (ContinuousLinearMap.apply ℝ ℝ 1).contDiff.contDiffAt.comp t
            (hreg.fderiv_right (m := 2) (by decide))
        exact h1.differentiableAt (by decide)
      have hdrv_eq : deriv (deriv (φ_s J)) t = iteratedDeriv 2 (φ_s J) t := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [← hdrv_eq]
      exact hd1_da.hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt
    have hderiv2_lip : ∀ a ∈ Icc (0 : ℝ) x₁, ∀ c ∈ Icc (0 : ℝ) x₁,
        ‖ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv 2 (φ_s J) c) -
          ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv 2 (φ_s J) a)‖ ≤ P_7 * ‖c - a‖ := by
      intro a ha c hc
      have eq_clm : ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv 2 (φ_s J) c) -
          ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv 2 (φ_s J) a) =
          ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv 2 (φ_s J) c - iteratedDeriv 2 (φ_s J) a) := by
        ext; simp [ContinuousLinearMap.toSpanSingleton_apply]
      rw [eq_clm, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, Real.norm_eq_abs]
      have hd2_diff : ∀ t ∈ Icc (0 : ℝ) x₁,
          DifferentiableWithinAt ℝ (iteratedDeriv 2 (φ_s J)) (Icc 0 x₁) t ∧
          |derivWithin (iteratedDeriv 2 (φ_s J)) (Icc 0 x₁) t| ≤ P_7 := by
        intro t ht
        have hts : |t| < 3 * δ_s := by
          rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt (hx₁_3.trans h3δ₁_s)
        have hjet := hφ_jet J hJ t hts
        have hreg := hjet.regular
        have hc3 : ContDiffAt ℝ 3 (φ_s J) t := hreg.of_le (by decide)
        have hda : DifferentiableAt ℝ (iteratedDeriv 2 (φ_s J)) t := by
          rw [show iteratedDeriv 2 (φ_s J) = fun u => iteratedFDeriv ℝ 2 (φ_s J) u (fun _ => 1) from
            funext fun u => iteratedDeriv_eq_iteratedFDeriv]
          exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ) ℝ (fun _ => 1)).differentiableAt.comp t
            ((hc3.iteratedFDeriv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
        refine ⟨hda.differentiableWithinAt, ?_⟩
        rw [hda.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hx₁p t ht)]
        have h3 : deriv (iteratedDeriv 2 (φ_s J)) t = iteratedDeriv 3 (φ_s J) t := by
          conv_rhs => rw [iteratedDeriv_succ]
        rw [h3]
        exact (abs_iteratedDeriv_le_norm_iteratedFDeriv 3 t).trans (hjet.bound 3 (by decide))
      exact hconv.norm_image_sub_le_of_norm_derivWithin_le
        (fun t ht => (hd2_diff t ht).1) (fun t ht => (hd2_diff t ht).2) ha hc
    have hrem := NumericRoot.vector_quadratic_remainder hconv hP0.le hderiv_at hderiv2_lip
      ⟨le_rfl, hx₁p.le⟩ ⟨hx₁p.le, le_rfl⟩
    rw [hd0_zero, sub_zero, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hx₁p, mul_comm x₁] at hrem
    have hx₁_Px : P_7 * x₁ ≤ 1 / 160 := by
      have hx₁_le : x₁ ≤ 5 * ε₁ / 12 := by dsimp [x₁]; linarith [h3δ₁, hb₁_lt]
      have hε₁_P : ε₁ ≤ 1 / (80 * P_7) :=
        (min_le_right ..).trans (min_le_right ..)
      have hε₁_P' : P_7 * ε₁ ≤ 1 / 80 := by
        have h1 : ε₁ * (80 * P_7) ≤ 1 := (le_div_iff₀ (by positivity)).mp hε₁_P
        linarith
      calc P_7 * x₁ ≤ P_7 * (5 * ε₁ / 12) := mul_le_mul_of_nonneg_left hx₁_le hP0.le
        _ = (5 / 12) * (P_7 * ε₁) := by ring
        _ ≤ (5 / 12) * (1 / 80) := mul_le_mul_of_nonneg_left hε₁_P' (by norm_num)
        _ ≤ 1 / 160 := by norm_num
    have htri : |iteratedDeriv 2 (φ_s J) 0 * x₁ - 2 * x₁| ≤ (δ₁ / 8) + P_7 * x₁ ^ 2 := by
      have heq : iteratedDeriv 2 (φ_s J) 0 * x₁ - 2 * x₁ =
          (deriv (φ_s J) x₁ - 2 * x₁) - (deriv (φ_s J) x₁ - iteratedDeriv 2 (φ_s J) 0 * x₁) := by ring
      rw [heq]
      exact (abs_sub _ _).trans (add_le_add hslope1 hrem)
    have hfac : |iteratedDeriv 2 (φ_s J) 0 - 2| * x₁ = |iteratedDeriv 2 (φ_s J) 0 * x₁ - 2 * x₁| := by
      conv_lhs => rw [← abs_of_pos hx₁p, ← abs_mul]
      congr 1; ring
    rw [← hfac] at htri
    have hdiv : |iteratedDeriv 2 (φ_s J) 0 - 2| ≤ (δ₁ / 8 + P_7 * x₁ ^ 2) / x₁ :=
      (le_div_iff₀ hx₁p).mpr htri
    have h_eq_rhs : (δ₁ / 8 + P_7 * x₁ ^ 2) / x₁ = 1 / 20 + P_7 * x₁ := by
      dsimp [x₁]; field_simp [hδ₁p.ne']; ring
    rw [h_eq_rhs] at hdiv
    linarith
  refine ⟨hd0_zero, hd2_bd, fun x hx => ?_⟩
  rcases eq_or_ne x 0 with rfl | hne
  · simp [hd0_zero]
  have hx_pos : 0 < |x| := abs_pos.mpr hne
  have hconv : Convex ℝ (Icc (-|x|) |x|) := convex_Icc (-|x|) |x|
  have hderiv_at : ∀ t ∈ Icc (-|x|) |x|,
      HasFDerivWithinAt (deriv (φ_s J)) (ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv 2 (φ_s J) t))
        (Icc (-|x|) |x|) t := by
    intro t ht
    have hts : |t| < 3 * δ_s := (abs_le.mpr ht).trans_lt hx
    have hreg := ((hφ_jet J hJ t hts).regular.of_le (by decide : (3 : ℕ∞ω) ≤ ω))
    have hd1_da : DifferentiableAt ℝ (deriv (φ_s J)) t := by
      have h1 : ContDiffAt ℝ 2 (deriv (φ_s J)) t := by
        rw [show deriv (φ_s J) = fun u => fderiv ℝ (φ_s J) u 1 from funext fun u => by
          rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]]
        exact (ContinuousLinearMap.apply ℝ ℝ 1).contDiff.contDiffAt.comp t
          (hreg.fderiv_right (m := 2) (by decide))
      exact h1.differentiableAt (by decide)
    have hdrv_eq : deriv (deriv (φ_s J)) t = iteratedDeriv 2 (φ_s J) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [← hdrv_eq]
    exact hd1_da.hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt
  have hderiv2_lip : ∀ a ∈ Icc (-|x|) |x|, ∀ c ∈ Icc (-|x|) |x|,
      ‖ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv 2 (φ_s J) c) -
        ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv 2 (φ_s J) a)‖ ≤ P_7 * ‖c - a‖ := by
    intro a ha c hc
    have eq_clm : ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv 2 (φ_s J) c) -
        ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv 2 (φ_s J) a) =
        ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv 2 (φ_s J) c - iteratedDeriv 2 (φ_s J) a) := by
      ext; simp [ContinuousLinearMap.toSpanSingleton_apply]
    rw [eq_clm, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, Real.norm_eq_abs]
    have hd2_diff : ∀ t ∈ Icc (-|x|) |x|,
        DifferentiableWithinAt ℝ (iteratedDeriv 2 (φ_s J)) (Icc (-|x|) |x|) t ∧
        |derivWithin (iteratedDeriv 2 (φ_s J)) (Icc (-|x|) |x|) t| ≤ P_7 := by
      intro t ht
      have hts : |t| < 3 * δ_s := (abs_le.mpr ht).trans_lt hx
      have hjet := hφ_jet J hJ t hts
      have hreg := hjet.regular
      have hc3 : ContDiffAt ℝ 3 (φ_s J) t := hreg.of_le (by decide)
      have hda : DifferentiableAt ℝ (iteratedDeriv 2 (φ_s J)) t := by
        rw [show iteratedDeriv 2 (φ_s J) = fun u => iteratedFDeriv ℝ 2 (φ_s J) u (fun _ => 1) from
          funext fun u => iteratedDeriv_eq_iteratedFDeriv]
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ) ℝ (fun _ => 1)).differentiableAt.comp t
          ((hc3.iteratedFDeriv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
      refine ⟨hda.differentiableWithinAt, ?_⟩
      rw [hda.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (by linarith [hx_pos] : -|x| < |x|) t ht)]
      have h3 : deriv (iteratedDeriv 2 (φ_s J)) t = iteratedDeriv 3 (φ_s J) t := by
        conv_rhs => rw [iteratedDeriv_succ]
      rw [h3]
      exact (abs_iteratedDeriv_le_norm_iteratedFDeriv 3 t).trans (hjet.bound 3 (by decide))
    exact hconv.norm_image_sub_le_of_norm_derivWithin_le
      (fun t ht => (hd2_diff t ht).1) (fun t ht => (hd2_diff t ht).2) ha hc
  have hrem := NumericRoot.vector_quadratic_remainder hconv (zero_le_one.trans hP1)
    hderiv_at hderiv2_lip ⟨by linarith, hx_pos.le⟩ (abs_le.mp le_rfl)
  rw [hd0_zero, sub_zero, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, mul_comm x] at hrem
  have heq : deriv (φ_s J) x - 2 * x =
      (deriv (φ_s J) x - iteratedDeriv 2 (φ_s J) 0 * x) + (iteratedDeriv 2 (φ_s J) 0 - 2) * x := by ring
  rw [heq]
  have h2x : |(iteratedDeriv 2 (φ_s J) 0 - 2) * x| ≤ (1 / 16) * |x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hd2_bd (abs_nonneg x)
  have htri := (abs_add_le (deriv (φ_s J) x - iteratedDeriv 2 (φ_s J) 0 * x)
    ((iteratedDeriv 2 (φ_s J) 0 - 2) * x)).trans (add_le_add hrem h2x)
  linarith [htri]

theorem collar_damping_coercive {ρ Ω : Radii} {G : Set (Data ρ)}
    {b Kb δ_s P_7 D_phys B r : ℝ}
    {U : Uniform} {φ_s : Data ρ → ℝ → ℝ} {Sf : Plane → ℝ}
    (box : FieldBox Ω ρ G b Kb (1 / 128))
    (valid : U.valid)
    (hδ_s : U.δ ≤ δ_s / 2) (hδ_P : U.δ ≤ 1 / (320 * P_7)) (h5δ_b : 5 * U.δ / 2 < b / 2)
    (hP1 : 1 ≤ P_7) (hD1 : 1 ≤ D_phys) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hrB : r^2 * (B + 1) ≤ b / 8)
    (hrL : r^2 * (max |U.Llo - 1| |U.Lhi + 1| + 1) ≤ b / 8)
    (hr_δ : r^2 * (2 * B + D_phys) ≤ U.δ / 8)
    {J : Data ρ} (hJ : J ∈ G)
    (hφ : ∀ x, |x| ≤ 3 * δ_s → |φ_s J x| ≤ b / 4 ∧ ContDiffAt ℝ ω (φ_s J) x)
    (hφ_slope : ∀ x, |x| < 3 * δ_s → |deriv (φ_s J) x - 2 * x| ≤ (1 / 16) * |x| + P_7 * |x| ^ 2)
    (hphys : ∀ q : Plane × Plane, ‖q‖ ≤ b / 2 → JetBound (𝕜 := ℝ) 7 D_phys (physicalRates J) q)
    (hSf : boundedJointJet 6 B Sf)
    (w : Wing) {z : Plane} (hz_rect : z ∈ chartRectangle U) (hz_near : nearCollar U.δ w z.1) :
    U.δ / 2 ≤ collarDampingCoeff J (φ_s J) Sf w r z := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (by
    simpa only [norm_iteratedFDeriv_zero] using hSf.2 z 0 (by decide))
  have hr2_le1 : r^2 ≤ 1 := pow_le_one₀ hr0.le hr1
  have hz_abs : |z.1| ≤ 5 * U.δ / 2 := abs_le.mpr hz_rect.1
  have hz_lt : |z.1| < 3 * δ_s := by linarith [hz_abs, valid.1, hδ_s]
  have hP_pos : 0 < P_7 := zero_lt_one.trans_le hP1
  have hPδ : P_7 * U.δ ≤ 1 / 320 := by
    have := mul_le_mul_of_nonneg_left hδ_P hP_pos.le
    rw [mul_one_div] at this
    exact this.trans_eq (by
      have hPne : P_7 ≠ 0 := hP_pos.ne'
      field_simp [hPne])
  have h_slope_dev : |deriv (φ_s J) z.1 - 2 * z.1| ≤ (3 / 16) * U.δ := by
    have h1 := hφ_slope z.1 hz_lt
    have h2 : (1 / 16 : ℝ) * |z.1| ≤ (5 / 32) * U.δ := by linarith [hz_abs]
    have h3 : P_7 * |z.1| ^ 2 ≤ (25 / 1280) * U.δ := by
      have hz2 : |z.1| ^ 2 ≤ (5 * U.δ / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hz_abs 2
      calc P_7 * |z.1| ^ 2 ≤ P_7 * ((25 / 4) * U.δ ^ 2) :=
            mul_le_mul_of_nonneg_left (hz2.trans_eq (by ring)) hP_pos.le
        _ = (25 / 4) * (P_7 * U.δ) * U.δ := by ring
        _ ≤ (25 / 4) * (1 / 320) * U.δ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPδ (by norm_num)) valid.1.le
        _ = (25 / 1280) * U.δ := by ring
    linarith [h1, h2, h3, valid.1]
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

end CriticalSlopeBounds

section MainSynthesis

private theorem cubicDefectBound_mono {K B_tab H₁ H₂ M_v M_vv : ℝ}
    (hK : 0 ≤ K) (hBt : 0 ≤ B_tab) (hH₁ : 0 ≤ H₁) (hH : H₁ ≤ H₂) (hMv : 0 ≤ M_v) (hMvv : 0 ≤ M_vv) :
    cubicDefectBound K B_tab H₁ M_v M_vv ≤ cubicDefectBound K B_tab H₂ M_v M_vv := by
  have hH₂ : 0 ≤ H₂ := hH₁.trans hH
  dsimp only [cubicDefectBound, stageThirdDerivBound, stageC_df1, stageC_Z1, stageC_E, flowFourthDerivBound]
  gcongr

private theorem collarStepStepLipBound_mono {K H₁ H₂ M_v M_vv B_tab A_cub : ℝ}
    (hK : 0 ≤ K) (hBt : 0 ≤ B_tab) (hH₁ : 0 ≤ H₁) (hH : H₁ ≤ H₂)
    (hMv : 0 ≤ M_v) (hMvv : 0 ≤ M_vv) (hAc : 0 ≤ A_cub) :
    collarStepStepLipBound K H₁ M_v M_vv B_tab A_cub ≤
      collarStepStepLipBound K H₂ M_v M_vv B_tab A_cub := by
  have hcb := cubicDefectBound_mono hK hBt hH₁ hH hMv hMvv
  have hcb0 : 0 ≤ cubicDefectBound K B_tab H₁ M_v M_vv := le_trans zero_le_one (le_max_left ..)
  have hH₂ : 0 ≤ H₂ := hH₁.trans hH
  dsimp only [collarStepStepLipBound]
  have t1 : 2 * (4 * K * M_v^2 * H₁ + M_vv) ≤ 2 * (4 * K * M_v^2 * H₂ + M_vv) := by
    have : 4 * K * M_v^2 * H₁ ≤ 4 * K * M_v^2 * H₂ := mul_le_mul_of_nonneg_left hH (by positivity)
    linarith
  have t2 : A_cub * H₁ ≤ A_cub * H₂ := mul_le_mul_of_nonneg_left hH hAc
  have t3 : cubicDefectBound K B_tab H₁ M_v M_vv * H₁^2 ≤ cubicDefectBound K B_tab H₂ M_v M_vv * H₂^2 :=
    mul_le_mul hcb (pow_le_pow_left₀ hH₁ hH 2) (sq_nonneg H₁) (hcb0.trans hcb)
  linarith

set_option maxHeartbeats 4000000 in
/-- Common-geometry Theorem A(ii) collar-coefficient & one-step defect
cancellation synthesis on ONE common physical geometry `(U', φ)` and ONE
independent rectangle `(0, r₀] × (0, h₀]`.

All physical constants (`B_enh, ℓ_enh, B_coeff, C_raw, C_corr, C_root, c_A, CW, M_tail`),
geometry `U'`, critical curve `φ`, independent thresholds `r₀ > 0, h₀ > 0`, flow selection
`flow`, and linear-PDE collar coefficient `collarJet` are produced constructively without
custom axioms or `sorry`. Preserves R01 (`mapOK` + sharp root/displacement comparison)
and R02 (`flowOK ∧ StatementA.enhanced` on both wings) while supplying literal uniform
`(3,1)` bounds on `collarJet`, its exact collar PDE, and `O(h^4 r^4)` one-step defect
cancellation on both wings' literal `StatementA.branch`. -/
theorem theorem_a_ii_collar_coefficient_and_defect {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) :
    ∃ r₀ > (0 : ℝ), ∃ h₀ > (0 : ℝ),
    ∃ C_root > (0 : ℝ), ∃ c_A > (0 : ℝ), ∃ CW > (0 : ℝ), ∃ M_tail : ℤ,
    ∃ B_enh > (0 : ℝ), ∃ ℓ_enh > (0 : ℝ),
    ∃ B_coeff > (0 : ℝ), ∃ C_raw > (0 : ℝ), ∃ C_corr > (0 : ℝ),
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
            |out₁.2 - m_corr out₁.1| ≤ C_corr * h^4 * r^4)) := by
  classical
  obtain ⟨b, Kb, box⟩ := field_box hΩ hn (by norm_num : (0 : ℝ) < 1 / 128)
  obtain ⟨D_phys, hD1, hD_phys⟩ := uniform_rate_jets hΩ hn box 7
  obtain ⟨δ_s, hδs_pos, h3δs, hδs8, φ_s, hφ_s⟩ :=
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
      by rw [Real.norm_eq_abs]; exact ((hφ_s J hJ).2 x hx.le).1.trans (by linarith [box.radius_pos])⟩, by change ‖(0 : Plane)‖ ≤ b / 2; rw [norm_zero]; exact (half_pos box.radius_pos).le⟩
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
    validU, valid', hstage_eq, hgraph_eq, hlo_eq, hhi_eq, hcrit_enh, hdisc, hwin, hbody⟩ :=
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
  have hU_eq_lo : U.Llo = U'.Llo := rfl
  have hU_eq_hi : U.Lhi = U'.Lhi := rfl
  have hU_eq_δ : U.δ = U'.δ := rfl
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
  have hLabs_pos : 0 < L_abs := by dsimp [L_abs]; positivity
  let L_bd := max |U'.Llo| |U'.Lhi| + 1
  have hLbd_pos : 0 < L_bd := by dsimp [L_bd]; positivity
  let r_sq_cap := min 1 (min (M_b / M_b_hat) (min ((b / 8) / (B_sf + 1))
    (min ((b / 8) / L_abs) (min ((U'.δ / 8) / (2 * B_sf + D_phys)) ((b / 4) / L_bd)))))
  have hr_sq_cap_pos : 0 < r_sq_cap := by
    dsimp [r_sq_cap]
    refine lt_min zero_lt_one (lt_min (div_pos (by dsimp [M_b]; positivity) (by linarith))
      (lt_min (div_pos (by linarith [box.radius_pos]) (by linarith))
      (lt_min (div_pos (by linarith [box.radius_pos]) hLabs_pos)
      (lt_min (div_pos (by linarith [valid'.1]) (by linarith [hBsf1, hD1]))
        (div_pos (by linarith [box.radius_pos]) hLbd_pos)))))
  let r₀ : ℝ := min R (min 1 (Real.sqrt r_sq_cap))
  have hr₀_pos : 0 < r₀ := lt_min hRp (lt_min zero_lt_one (Real.sqrt_pos.mpr hr_sq_cap_pos))
  have hr₀_R : r₀ ≤ R := min_le_left ..
  have hr₀_1 : r₀ ≤ 1 := (min_le_right ..).trans (min_le_left ..)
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
  let C_raw := collarRawDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat + 1
  have hCraw_pos : 0 < C_raw := by
    have h0 : 0 ≤ collarRawDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat := by
      have hcd0 : 0 ≤ cubicDefectBound K_vec Bt h₀ M_v M_vv := le_trans zero_le_one (le_max_left ..)
      dsimp only [collarRawDefectBound]
      have hpb0 : 0 ≤ P_7 + U'.graphBound := by linarith [hP1, valid'.2.2.1]
      have hdr0 : 0 ≤ U'.driftHi := valid'.2.2.2.2.1.le
      have t1 : 0 ≤ (1 + P_7 + U'.graphBound) * cubicDefectBound K_vec Bt h₀ M_v M_vv :=
        mul_nonneg (by linarith [hpb0]) hcd0
      have t2 : 0 ≤ (P_7 + U'.graphBound) * (M_hat + cubicDefectBound K_vec Bt h₀ M_v M_vv * h₀)^2 * h₀^2 :=
        mul_nonneg (mul_nonneg hpb0 (sq_nonneg _)) (sq_nonneg _)
      have t3 : 0 ≤ (P_7 + U'.graphBound) * U'.driftHi * (M_hat + cubicDefectBound K_vec Bt h₀ M_v M_vv * h₀) :=
        mul_nonneg (mul_nonneg hpb0 hdr0) (add_nonneg hMhat0 (mul_nonneg hcd0 hh₀_pos.le))
      linarith [t1, t2, t3]
    linarith
  let C_corr := collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff + 1
  have hCcorr_pos : 0 < C_corr := by
    have h0 := collarCorrDefectBound_nonneg (zero_le_one.trans hKvec1) (zero_le_one.trans hBt1) hh₀_pos.le
      hMv0 hMvv0 (zero_le_one.trans hP1) valid'.2.2.1.le valid'.2.2.2.2.1.le hMhat0 hBcoeff_pos.le
    linarith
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
        refine ⟨hjt', fun x hx L hL => ?_, fun x hx L => ?_⟩
        · have hrm := (hfc_w.room (x, L) ⟨hx, hL⟩).1
          have hmeq : Zf.m w x L = φ_enh J x + r^2 * Sf w (x, L) :=
            congrFun (congrFun hm_w x) L
          calc ‖(x, Zf.m w x L)‖ = ‖collarGraphPoint (φ_enh J) (r^2) (Sf w) (x, L)‖ := by
                rw [hmeq]; rfl
            _ ≤ 3 * d / 8 := hrm
        · have hmeq : Zf.m w x L = φ_enh J x + r^2 * Sf w (x, L) :=
            congrFun (congrFun hm_w x) L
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
    have hsq : r^2 ≤ r_sq_cap := by
      have hrt : r ≤ Real.sqrt r_sq_cap := hr.2.trans ((min_le_right ..).trans (min_le_right ..))
      calc r^2 ≤ (Real.sqrt r_sq_cap)^2 := pow_le_pow_left₀ hr.1.le hrt 2
        _ = r_sq_cap := Real.sq_sqrt hr_sq_cap_pos.le
    refine ⟨hr1, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := hsq.trans ((min_le_right ..).trans (min_le_left ..))
      exact (le_div_iff₀ (by linarith)).mp h1
    · have h1 := hsq.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
      exact (le_div_iff₀ (by linarith)).mp h1
    · have h1 := hsq.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
      exact (le_div_iff₀ hLabs_pos).mp h1
    · have h1 := hsq.trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))))
      exact (le_div_iff₀ (by linarith [hBsf1, hD1])).mp h1
    · have h1 := hsq.trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))))
      exact (le_div_iff₀ hLbd_pos).mp h1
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
        obtain ⟨hfl_J, _, hSf_all⟩ := hflow J r hJ hr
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
        have hVamb_eq : ∀ q : Plane × ℝ, vector J (r^2) q.2 q.1 = Vamb J r q := fun _ => rfl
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
  refine ⟨r₀, hr₀_pos, h₀, hh₀_pos, C_A, hCA_pos, c_A, hcA_pos, CW, hCWp, (1 : ℤ),
    B_enh, hB_enhp, ℓ_enh, hℓ_enhp, B_coeff, hBcoeff_pos, C_raw, hCraw_pos, C_corr, hCcorr_pos,
    U', φ_s, flow, collarJet, valid',
    (fun r hr L hL X hX i => (hdisc r ⟨hr.1, hr.2.trans hr₀_R⟩ L hL X hX i).trans_le (min_le_left ..)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Conclusion 1b: critical J U' (φ_s J)
    intro J hJ
    exact critical_congr_phi valid' (hφ_congr J hJ) (hcrit_enh J hJ)
  · -- Conclusion 1c: center window
    intro J hJ r hr L hL
    exact Ioo_subset_Icc_self (hwin J hJ r ⟨hr.1, hr.2.trans hr₀_R⟩ L hL)
  · -- Conclusion 2: R02 flowOK ∧ enhanced
    intro J hJ r hr
    have h := hflow J r hJ hr
    exact ⟨h.1, h.2.1⟩
  · -- Conclusion 3: R01 mapOK + sharp root comparison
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
      have hhp := hrect.2.1
      refine ⟨lamf, lamm, simple_mono_slope hf_simple hrp (min_le_left ..),
        simple_mono_slope hm_simple hrp (min_le_left ..), ?_⟩
      have hP : P_r * h^2 * r^5 ≤ C_A * (h^2 * r^5) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left P_r Q_r) (by positivity)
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
            ≤ (C_A * (1 / r)) * Real.exp (-κ_r / r^2) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ ≤ (C_A * (1 / r)) * Real.exp (-c_A / r^2) :=
              mul_le_mul_of_nonneg_left hExp (by positivity)
          _ = C_A * ((1 / r) * Real.exp (-c_A / r^2)) := by ring
      have hCubic : 0 ≤ C_A * (h^3 * r^5) := by positivity
      calc |lamm - lamf - coefficient J (F.atParam θ) * h^2 * r^4|
          ≤ P_r * h^2 * r^5 + (Q_r / r) * Real.exp (-κ_r / r^2) := h_disp
        _ ≤ C_A * (h^2 * r^5) + C_A * tail (1 : ℤ) c_A r := add_le_add hP hQ
        _ ≤ C_A * (h^2 * r^5) + C_A * (h^3 * r^5) + C_A * tail (1 : ℤ) c_A r := by linarith only [hCubic]
        _ = C_A * (h^2 * r^5 + h^3 * r^5 + tail (1 : ℤ) c_A r) := by ring
  · -- Conclusion 4: literal jetBounds 3 1 on collarJet + exact collar PDE
    intro J hJ θ r hr w
    obtain ⟨_, hjb, hpde⟩ := hres J θ r w hJ hr
    refine ⟨hjb, fun x hx L hL => ?_⟩
    obtain ⟨_, _, hSf_all⟩ := hflow J r hJ hr
    have hSf_jet := (hSf_all w).1
    have hSm_eq := (hSf_all w).2.2
    obtain ⟨hr1, _, hrB, hrL, _, hrLbd⟩ := hr_sq_bounds r hr
    have hxp := collar_coordinate_bound valid' w hx
    have hxs : |x| < 3 * δ_s := hxp.trans_lt h2δ_lt_3δs
    have hcrit_pt : ∀ᶠ t in 𝓝 x, (parts J 0 0 (t, φ_s J t)).1 = 0 := by
      filter_upwards [Ioo_mem_nhds (abs_lt.mp hxs).1 (abs_lt.mp hxs).2] with t ht
      exact ((hφ_s J hJ).2 t (abs_lt.mpr ht).le).2.1
    have hφ_1 : ContDiffAt ℝ 1 (φ_s J) x := ((hφ_s J hJ).2 x hxs.le).2.2.1.of_le (by decide)
    have hSf_1 : ContDiffAt ℝ 1 (Sf J r w) (x, L) := hSf_jet.1.contDiffAt.of_le (by decide)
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
    have hSf0 : |Sf J r w (x, L)| ≤ B_sf := by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hSf_jet.2 (x, L) 0 (by decide)
    have hr2Sf_b8 : |r^2 * Sf J r w (x, L)| ≤ b / 8 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_mul_of_nonneg_left (hSf0.trans (by linarith)) (sq_nonneg r)).trans hrB
    have harg_b2 : ‖((x, φ_s J x + r^2 * Sf J r w (x, L)), (r^2, r^2 * L))‖ ≤ b / 2 := by
      rw [norm_prod_le_iff]
      refine ⟨norm_prod_le_iff.mpr ⟨hxp.trans (by linarith [h3δ_lt_b2, valid'.1]),
          (abs_add_le _ _).trans (by linarith [((hφ_s J hJ).2 x hxs.le).1, hr2Sf_b8, box.radius_pos])⟩,
        norm_prod_le_iff.mpr ⟨by change |r^2| ≤ b / 2; rw [abs_of_nonneg (sq_nonneg r)]; linarith [box.radius_pos],
          hrL_b4.trans (by linarith [box.radius_pos])⟩⟩
    have hVamb_2 : ContDiffAt ℝ 2 (Vamb J r) ((x, φ_s J x + r^2 * Sf J r w (x, L)), r^2 * L) :=
      (Vamb_contDiffAt_of_phys (hD_phys J hJ _ harg_b2).regular).of_le (by decide)
    have hphys_path : ∀ᶠ t in 𝓝 x, ∀ u ∈ Icc (0 : ℝ) 1,
        ContDiffAt ℝ 2 (physicalRates J) (collarPathArg (φ_s J) (Sf J r w) r (t, L) u) := by
      let η_t := min (3 * δ_s) (b / 8)
      have hη_tp : 0 < η_t := lt_min (by positivity) (by linarith [box.radius_pos])
      have hx_ηt : |x| < η_t := lt_min hxs (hxp.trans_lt (by linarith [hd_le_b8, hδ_lt_d4]))
      filter_upwards [Ioo_mem_nhds (abs_lt.mp hx_ηt).1 (abs_lt.mp hx_ηt).2] with t ht u hu
      have ht_abs := abs_lt.mpr ht
      have ht_s : |t| ≤ 3 * δ_s := (ht_abs.le).trans (min_le_left ..)
      have ht_b8 : |t| ≤ b / 8 := (ht_abs.le).trans (min_le_right ..)
      have hSf_t : |Sf J r w (t, L)| ≤ B_sf := by
        simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hSf_jet.2 (t, L) 0 (by decide)
      have htrSf : |u * r^2 * Sf J r w (t, L)| ≤ b / 8 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg (sq_nonneg r)]
        calc u * r^2 * |Sf J r w (t, L)| ≤ 1 * r^2 * B_sf :=
              mul_le_mul (mul_le_mul_of_nonneg_right hu.2 (sq_nonneg r)) hSf_t (abs_nonneg _) (by positivity)
          _ ≤ r^2 * (B_sf + 1) := by linarith [sq_nonneg r]
          _ ≤ b / 8 := hrB
      have htr2 : |u * r^2| ≤ b / 8 := by
        rw [abs_mul, abs_of_nonneg hu.1, abs_of_nonneg (sq_nonneg r)]
        exact (mul_le_of_le_one_left (sq_nonneg r) hu.2).trans hr_b8
      have htr2L : |u * r^2 * L| ≤ b / 4 := by
        rw [show u * r^2 * L = u * (r^2 * L) by ring, abs_mul, abs_of_nonneg hu.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans hrL_b4
      refine ((hD_phys J hJ _ ?_).regular.of_le (by decide))
      rw [norm_prod_le_iff]
      refine ⟨norm_prod_le_iff.mpr ⟨ht_b8.trans (by linarith [box.radius_pos]),
          (abs_add_le _ _).trans (by linarith [((hφ_s J hJ).2 t ht_s).1, htrSf, box.radius_pos])⟩,
        norm_prod_le_iff.mpr ⟨htr2.trans (by linarith [box.radius_pos]), htr2L.trans (by linarith [box.radius_pos])⟩⟩
    have hVhat_1 : ContDiffAt ℝ 1 (dividedFlowRate J (φ_s J) (Sf J r w) r) (x, L) := by
      have hxp5 := abs_le.mp (hxp.trans (by linarith [valid'.1] : 2 * U'.δ ≤ 5 * U'.δ / 2))
      have hfl := hflow_uni hr.1 hr1 hrB hrL (hφ_box J hJ) hSf_jet (hD_phys J hJ) (x, L)
        ⟨⟨by linarith [hxp5.1], by linarith [hxp5.2]⟩, ⟨by linarith [hL.1], by linarith [hL.2]⟩⟩
      exact hfl.regular.of_le (by decide)
    have h_slope_eq : derivWithin (fun u => (flow J r).paste U'.δ w u L) (collar U'.δ w ∪ bridge U'.δ w) x =
        collarGraphSlope (φ_s J) (Sf J r w) r (x, L) := by
      have hφ_on : ContDiffOn ℝ (4 : ℕ∞ω) (φ_s J) (collar U'.δ w) := fun u hu =>
        ((hφ_box J hJ u ((collar_coordinate_bound valid' w hu).trans_lt (by linarith [valid'.1]))).1.regular.of_le (by decide)).contDiffWithinAt
      have hφ1 : ∀ u ∈ collar U'.δ w, |derivWithin (φ_s J) (collar U'.δ w) u| ≤ P_7 := fun u hu => by
        have hu_lt : |u| < 3 * δ_s := (collar_coordinate_bound valid' w hu).trans_lt h2δ_lt_3δs
        have hjb := hφ_jet J hJ u hu_lt
        rw [(hjb.regular.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt.derivWithin
          (collar_uniqueDiff valid' w u hu), ← iteratedDeriv_one]
        exact (abs_iteratedDeriv_le_norm_iteratedFDeriv 1 u).trans (hjb.bound 1 (by decide))
      have hφ2 : ∀ u ∈ collar U'.δ w,
          |derivWithin (derivWithin (φ_s J) (collar U'.δ w)) (collar U'.δ w) u| ≤ P_7 := fun u hu => by
        have huni := collar_uniqueDiff valid' w
        have hcongr : ∀ y ∈ collar U'.δ w, derivWithin (φ_s J) (collar U'.δ w) y = deriv (φ_s J) y := fun y hy =>
          ((hφ_jet J hJ y ((collar_coordinate_bound valid' w hy).trans_lt h2δ_lt_3δs)).regular.differentiableAt
            (by decide)).hasDerivAt.hasDerivWithinAt.derivWithin (huni y hy)
        rw [derivWithin_congr hcongr (hcongr u hu)]
        have hjb := hφ_jet J hJ u ((collar_coordinate_bound valid' w hu).trans_lt h2δ_lt_3δs)
        have hd1_diff : DifferentiableAt ℝ (deriv (φ_s J)) u := by
          have hfd := (hjb.regular.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
          rw [show deriv (φ_s J) = fun y => fderiv ℝ (φ_s J) y 1 from funext fun y => by
            rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]]
          exact (ContinuousLinearMap.apply ℝ ℝ 1).differentiableAt.comp u hfd
        rw [hd1_diff.hasDerivAt.hasDerivWithinAt.derivWithin (huni u hu),
          show deriv (deriv (φ_s J)) u = iteratedDeriv 2 (φ_s J) u by rw [iteratedDeriv_succ, iteratedDeriv_one]]
        exact (abs_iteratedDeriv_le_norm_iteratedFDeriv 2 u).trans (hjb.bound 2 (by decide))
      obtain ⟨hg_reg, _, _⟩ := paste_first_deriv_lip_of_admittedGraphs valid' (by decide : 2 ≤ 4)
        hr.1 hr1 valid'.2.2.1.le hP_pos.le (hflow J r hJ hr).1.1 hφ_on hφ1 hφ2 hL
      have hIc_uni := collar_uniqueDiff valid' w
      have hm_eq : ∀ u ∈ collar U'.δ w, (flow J r).paste U'.δ w u L = φ_s J u + r^2 * Sf J r w (u, L) :=
        fun u hu => by dsimp [Selection.paste]; split_ifs; exact hSm_eq u hu L
      have hd_sub := (((hg_reg.differentiableOn (by decide) x (Or.inl hx)).hasDerivWithinAt.mono
        subset_union_left).derivWithin (hIc_uni x hx)).symm
      rw [hd_sub, derivWithin_congr hm_eq (hm_eq x hx)]
      have hSf1 : HasDerivAt (fun u => Sf J r w (u, L)) (fderiv ℝ (Sf J r w) (x, L) (1, 0)) x :=
        ((hSf_jet.1.differentiable (by decide) (x, L)).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x L)))
      have hφ1' : HasDerivAt (φ_s J) (deriv (φ_s J) x) x :=
        ((hφ_jet J hJ x hxs).regular.differentiableAt (by decide)).hasDerivAt
      exact (hφ1'.add (hSf1.const_mul (r^2))).hasDerivWithinAt.derivWithin (hIc_uni x hx)
    have hhtang : (vector J (r^2) (r^2 * L) (x, φ_s J x + r^2 * Sf J r w (x, L))).2 =
        (vector J (r^2) (r^2 * L) (x, φ_s J x + r^2 * Sf J r w (x, L))).1 * collarGraphSlope (φ_s J) (Sf J r w) r (x, L) := by
      have hfl := ((hflow J r hJ hr).1.2 w x (Or.inl hx) L hL).1
      change r^2 * (parts J (r^2) (r^2 * L) (x, (flow J r).paste U'.δ w x L)).2 =
        derivWithin (fun u => (flow J r).paste U'.δ w u L) (collar U'.δ w ∪ bridge U'.δ w) x *
          (parts J (r^2) (r^2 * L) (x, (flow J r).paste U'.δ w x L)).1 at hfl
      have hpx : (flow J r).paste U'.δ w x L = φ_s J x + r^2 * Sf J r w (x, L) := by
        dsimp [Selection.paste]; split_ifs; exact hSm_eq x hx L
      rw [hpx, h_slope_eq] at hfl
      exact hfl.trans (mul_comm _ _)
    have hcoeff_id := collarDefectCoeff_eq_cubic_defect (T := F.atParam θ) (w := w)
      hcrit_pt hφ_1 hSf_1 hVamb_2 hphys_path hVhat_1 hhtang
    dsimp only at hcoeff_id
    have hpde_pt := hpde x hx L hL
    dsimp only at hpde_pt
    have h_m_eq : (flow J r).m w x L = φ_s J x + r^2 * Sf J r w (x, L) := hSm_eq x hx L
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
  · -- Conclusion 5: both-wing StatementA.branch one-step defect + O(h^4 r^4) cancellation
    intro J hJ θ r h hrect w
    dsimp only
    intro x hx L hL
    obtain ⟨hr1, _, hrB, hrL, _, hrLbd⟩ := hr_sq_bounds r hrect.1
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
    have hr_b8 : r^2 ≤ b / 8 := (le_mul_of_one_le_right (sq_nonneg r) (by linarith [hBsf1])).trans hrB
    have hphys_reg : ∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi, ∀ᶠ t in 𝓝 u, ∀ s ∈ Icc (0 : ℝ) 1,
        ContDiffAt ℝ 2 (physicalRates J) (collarPathArg (φ_s J) (Sf J r w) r (t, μ) s) := by
      intro u hu μ hμ
      have hu_s := (collar_coordinate_bound valid' w hu).trans_lt h2δ_lt_3δs
      have hup := collar_coordinate_bound valid' w hu
      have hμL_b4 : |r^2 * μ| ≤ b / 4 := by
        have hμ_ab : |μ| ≤ L_bd := by
          dsimp [L_bd]
          have : |μ| ≤ max |U'.Llo| |U'.Lhi| :=
            abs_le.mpr ⟨by linarith [hμ.1, neg_abs_le U'.Llo, le_max_left |U'.Llo| |U'.Lhi|],
              by linarith [hμ.2, le_abs_self U'.Lhi, le_max_right |U'.Llo| |U'.Lhi|]⟩
          linarith
        rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
        exact (mul_le_mul_of_nonneg_left hμ_ab (sq_nonneg r)).trans hrLbd
      let η_t := min (3 * δ_s) (b / 8)
      have hη_tp : 0 < η_t := lt_min (by positivity) (by linarith [box.radius_pos])
      have hu_ηt : |u| < η_t := lt_min hu_s (hup.trans_lt (by linarith [hd_le_b8, hδ_lt_d4]))
      filter_upwards [Ioo_mem_nhds (abs_lt.mp hu_ηt).1 (abs_lt.mp hu_ηt).2] with t ht s hs
      have ht_abs := abs_lt.mpr ht
      have ht_s : |t| ≤ 3 * δ_s := (ht_abs.le).trans (min_le_left ..)
      have ht_b8 : |t| ≤ b / 8 := (ht_abs.le).trans (min_le_right ..)
      have hSf_t : |Sf J r w (t, μ)| ≤ B_sf := by
        simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hSf_jet.2 (t, μ) 0 (by decide)
      have htrSf : |s * r^2 * Sf J r w (t, μ)| ≤ b / 8 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (sq_nonneg r)]
        calc s * r^2 * |Sf J r w (t, μ)| ≤ 1 * r^2 * B_sf :=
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
        ContDiffAt ℝ 2 (Vamb J r) ((u, φ_s J u + r^2 * Sf J r w (u, μ)), r^2 * μ) := by
      intro u hu μ hμ
      have hup := collar_coordinate_bound valid' w hu
      have hus := hup.trans_lt h2δ_lt_3δs
      have hSf_u : |Sf J r w (u, μ)| ≤ B_sf := by
        simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hSf_jet.2 (u, μ) 0 (by decide)
      have hr2Sf_b8 : |r^2 * Sf J r w (u, μ)| ≤ b / 8 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
        exact (mul_le_mul_of_nonneg_left (hSf_u.trans (by linarith)) (sq_nonneg r)).trans hrB
      have hμL_b4 : |r^2 * μ| ≤ b / 4 := by
        have hμ_ab : |μ| ≤ L_bd := by
          dsimp [L_bd]
          have : |μ| ≤ max |U'.Llo| |U'.Lhi| :=
            abs_le.mpr ⟨by linarith [hμ.1, neg_abs_le U'.Llo, le_max_left |U'.Llo| |U'.Lhi|],
              by linarith [hμ.2, le_abs_self U'.Lhi, le_max_right |U'.Llo| |U'.Lhi|]⟩
          linarith
        rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
        exact (mul_le_mul_of_nonneg_left hμ_ab (sq_nonneg r)).trans hrLbd
      have harg_b2 : ‖((u, φ_s J u + r^2 * Sf J r w (u, μ)), (r^2, r^2 * μ))‖ ≤ b / 2 := by
        rw [norm_prod_le_iff]
        refine ⟨norm_prod_le_iff.mpr ⟨hup.trans (by linarith [h3δ_lt_b2, valid'.1]),
            (abs_add_le _ _).trans (by linarith [((hφ_s J hJ).2 u hus.le).1, hr2Sf_b8, box.radius_pos])⟩,
          norm_prod_le_iff.mpr ⟨by change |r^2| ≤ b / 2; rw [abs_of_nonneg (sq_nonneg r)]; linarith [box.radius_pos],
            hμL_b4.trans (by linarith [box.radius_pos])⟩⟩
      exact (Vamb_contDiffAt_of_phys (hD_phys J hJ _ harg_b2).regular).of_le (by decide)
    have hVhat_reg : ∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
        ContDiffAt ℝ 1 (dividedFlowRate J (φ_s J) (Sf J r w) r) (u, μ) := by
      intro u hu μ hμ
      have hup := collar_coordinate_bound valid' w hu
      have hup5 := abs_le.mp (hup.trans (by linarith [valid'.1] : 2 * U'.δ ≤ 5 * U'.δ / 2))
      have hfl := hflow_uni hrect.1.1 hr1 hrB hrL (hφ_box J hJ) hSf_jet (hD_phys J hJ) (u, μ)
        ⟨⟨by linarith [hup5.1], by linarith [hup5.2]⟩, ⟨by linarith [hμ.1], by linarith [hμ.2]⟩⟩
      exact hfl.regular.of_le (by decide)
    have hV_reg_jet : ∀ μ ∈ Icc U'.Llo U'.Lhi, ∀ u : Plane, ‖u‖ ≤ d →
        ContDiffAt ℝ ω (vector J (r^2) (r^2 * μ)) u ∧ JetBound (𝕜 := ℝ) 4 K_vec (vector J (r^2) (r^2 * μ)) u := by
      intro μ hμ u hu
      have hμL_b4 : |r^2 * μ| ≤ b / 4 := by
        have hμ_ab : |μ| ≤ L_bd := by
          dsimp [L_bd]
          have : |μ| ≤ max |U'.Llo| |U'.Lhi| :=
            abs_le.mpr ⟨by linarith [hμ.1, neg_abs_le U'.Llo, le_max_left |U'.Llo| |U'.Lhi|],
              by linarith [hμ.2, le_abs_self U'.Lhi, le_max_right |U'.Llo| |U'.Lhi|]⟩
          linarith
        rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
        exact (mul_le_mul_of_nonneg_left hμ_ab (sq_nonneg r)).trans hrLbd
      have harg_b2 : ‖(u, (r^2, r^2 * μ))‖ ≤ b / 2 := by
        rw [norm_prod_le_iff]
        refine ⟨hu.trans (by linarith [hd_le_b8, box.radius_pos]),
          norm_prod_le_iff.mpr ⟨by change |r^2| ≤ b / 2; rw [abs_of_nonneg (sq_nonneg r)]; linarith [hr_b8, box.radius_pos],
            hμL_b4.trans (by linarith [box.radius_pos])⟩⟩
      exact vector_jet_of_physicalRates hrect.1.1.le hr1 (hD_phys J hJ _ harg_b2)
    have hgraph_bd : ∀ p ∈ U'.graphRegion, ‖p‖ ≤ d / 2 := fun p hp => by
      rw [hgraph_eq, mem_ball_zero_iff] at hp; exact hp.le
    have h_tang_all : ∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
        (vector J (r^2) (r^2 * μ) (u, φ_s J u + r^2 * Sf J r w (u, μ))).2 =
        (vector J (r^2) (r^2 * μ) (u, φ_s J u + r^2 * Sf J r w (u, μ))).1 *
          collarGraphSlope (φ_s J) (Sf J r w) r (u, μ) := by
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
        hrect.1.1 hr1 valid'.2.2.1.le hP_pos.le hfl_J.1 hφ_on hφ1 hφ2 hμ
      have hIc_uni := collar_uniqueDiff valid' w
      have hm_eq : ∀ y ∈ collar U'.δ w, (flow J r).paste U'.δ w y μ = φ_s J y + r^2 * Sf J r w (y, μ) :=
        fun y hy => by dsimp [Selection.paste]; split_ifs; exact hSm_eq y hy μ
      have hd_sub := (((hg_reg.differentiableOn (by decide) u (Or.inl hu)).hasDerivWithinAt.mono
        subset_union_left).derivWithin (hIc_uni u hu)).symm
      have h_sl : derivWithin (fun y => (flow J r).paste U'.δ w y μ) (collar U'.δ w ∪ bridge U'.δ w) u =
          collarGraphSlope (φ_s J) (Sf J r w) r (u, μ) := by
        rw [hd_sub, derivWithin_congr hm_eq (hm_eq u hu)]
        have hSf1 : HasDerivAt (fun y => Sf J r w (y, μ)) (fderiv ℝ (Sf J r w) (u, μ) (1, 0)) u :=
          ((hSf_jet.1.differentiable (by decide) (u, μ)).hasFDerivAt.comp_hasDerivAt u
            ((hasDerivAt_id u).prodMk (hasDerivAt_const u μ)))
        have hφ1' : HasDerivAt (φ_s J) (deriv (φ_s J) u) u :=
          ((hφ_jet J hJ u hus).regular.differentiableAt (by decide)).hasDerivAt
        exact (hφ1'.add (hSf1.const_mul (r^2))).hasDerivWithinAt.derivWithin (hIc_uni u hu)
      have hfl := (hfl_J.2 w u (Or.inl hu) μ hμ).1
      change r^2 * (parts J (r^2) (r^2 * μ) (u, (flow J r).paste U'.δ w u μ)).2 =
        derivWithin (fun y => (flow J r).paste U'.δ w y μ) (collar U'.δ w ∪ bridge U'.δ w) u *
          (parts J (r^2) (r^2 * μ) (u, (flow J r).paste U'.δ w u μ)).1 at hfl
      have hpu : (flow J r).paste U'.δ w u μ = φ_s J u + r^2 * Sf J r w (u, μ) := hm_eq u hu
      rw [hpu, h_sl] at hfl
      exact hfl.trans (mul_comm _ _)
    have hV_fl_bd : ∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
        ‖vector J (r^2) (r^2 * μ) (u, (flow J r).m w u μ)‖ ≤ M_v * r^2 ∧
        ‖fderiv ℝ (vector J (r^2) (r^2 * μ)) (u, (flow J r).m w u μ)
          (vector J (r^2) (r^2 * μ) (u, (flow J r).m w u μ))‖ ≤ M_vv * r^4 := by
      intro u hu μ hμ
      have hup := collar_coordinate_bound valid' w hu
      have hup5 := abs_le.mp (hup.trans (by linarith [valid'.1] : 2 * U'.δ ≤ 5 * U'.δ / 2))
      have hfl := hflow_uni hrect.1.1 hr1 hrB hrL (hφ_box J hJ) hSf_jet (hD_phys J hJ) (u, μ)
        ⟨⟨by linarith [hup5.1], by linarith [hup5.2]⟩, ⟨by linarith [hμ.1], by linarith [hμ.2]⟩⟩
      have h2 := collar_flow_second_deriv_bound (p := (u, μ)) (r := r) hMv0
        (hcrit_all u hu) ((hφ_reg u hu).1.of_le (by decide)) (hSf_jet.1.contDiffAt.of_le (by decide))
        (hVamb_reg u hu μ hμ) (hphys_reg u hu μ hμ) (hfl.mono (by decide) le_rfl) (h_tang_all u hu μ hμ)
      dsimp only at h2
      rwa [← hSm_eq u hu μ] at h2
    have hD_bd : ∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
        ‖Cubic.defect (Cubic.alpha T_w) (Cubic.beta T_w) (vector J (r^2) (r^2 * μ))
          (u, (flow J r).m w u μ)‖ ≤ M_hat * r^4 := by
      intro u hu μ hμ
      have hup := collar_coordinate_bound valid' w hu
      have hup5 := abs_le.mp (hup.trans (by linarith [valid'.1] : 2 * U'.δ ≤ 5 * U'.δ / 2))
      have hhat := (hhat_uni hrect.1.1 hr1 hrB hrL (T := T_w)
        ⟨by rw [hT_alpha]; exact hT₀.2.2.2.2.2.2.2.2.1, by rw [hT_beta]; exact hT₀.2.2.2.2.2.2.2.2.2⟩
        (hφ_box J hJ) hSf_jet (hD_phys J hJ) (u, μ)
        ⟨⟨by linarith [hup5.1], by linarith [hup5.2]⟩, ⟨by linarith [hμ.1], by linarith [hμ.2]⟩⟩).bound 0 (by decide)
      rw [norm_iteratedFDeriv_zero] at hhat
      have hid := collarCubicHat_eq_cubic_defect (T := T_w) (hcrit_all u hu)
        ((hφ_reg u hu).1.of_le (by decide)) (hSf_jet.1.contDiffAt.of_le (by decide))
        (hVamb_reg u hu μ hμ) (hphys_reg u hu μ hμ) (hVhat_reg u hu μ hμ) (h_tang_all u hu μ hμ)
      dsimp only at hid
      rw [hSm_eq u hu μ, ← hid, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ r^4), mul_comm]
      exact mul_le_mul_of_nonneg_right hhat (by positivity)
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
    have hstep := corrected_collar_one_step_defect (T₀ := F.atParam θ) (T_w := T_w) (S := flow J r)
      (U_corr := collarJet_raw J θ r w) valid' hdp hKvec1 hBt1 hh₀_pos hrect.1.1 hr1
      hMv0 hMvv0 hP_pos.le hMhat0 hBcoeff_pos.le hT_ord hT_row hT_wt hT_alpha hT_beta
      hfl_J (fun u hu μ _ => hSm_eq u hu μ) hφ_reg (fun u _ μ _ => hSf_jet.1.contDiffAt.of_le (by decide))
      hcrit_all hphys_reg hVamb_reg hVhat_reg
      (fun μ hμ u hu => (hV_reg_jet μ hμ u hu).1)
      (fun μ hμ u hu => (hV_reg_jet μ hμ u hu).2)
      hgraph_bd hq0_rm hV_fl_bd hD_bd hU_jet hU_pde
      small_st stay small_fl hstay_ode hstay_drift hcub_stay hcorr_room hcorr_stay
      hx hL hrect.2
    rcases hstep with ⟨hu0, hbr0, hu1, hbr1⟩
    rw [← hstage_eq] at hu0 hbr0 hu1 hbr1
    refine ⟨hu0, fun out₀ hout₀ => ?_, hu1, fun out₁ hout₁ => ?_⟩
    · obtain ⟨hIw0, hdef0⟩ := hbr0 out₀ hout₀
      refine ⟨hIw0, ?_⟩
      have h_m0_eq : (flow J r).paste U'.δ w x L = (flow J r).m w x L := by
        dsimp [Selection.paste]; split_ifs; rfl
      have hxp := collar_coordinate_bound valid' w hx
      have hxs : |x| < 3 * δ_s := hxp.trans_lt h2δ_lt_3δs
      have hhtang : (vector J (r^2) (r^2 * L) (x, φ_s J x + r^2 * Sf J r w (x, L))).2 =
          (vector J (r^2) (r^2 * L) (x, φ_s J x + r^2 * Sf J r w (x, L))).1 *
            collarGraphSlope (φ_s J) (Sf J r w) r (x, L) :=
        h_tang_all x hx L hL
      have h_sl_eq : derivWithin (fun u => (flow J r).paste U'.δ w u L) (collar U'.δ w ∪ bridge U'.δ w) x =
          collarGraphSlope (φ_s J) (Sf J r w) r (x, L) := by
        have hfl := (hfl_J.2 w x (Or.inl hx) L hL).1
        have hne_v : (vector J (r^2) (r^2 * L) (x, φ_s J x + r^2 * Sf J r w (x, L))).1 ≠ 0 := by
          have hlo := (hfl_J.2 w x (Or.inl hx) L hL).2.1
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
        (hcrit_all x hx) ((hφ_reg x hx).1.of_le (by decide)) (hSf_jet.1.contDiffAt.of_le (by decide))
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
      have hr4_0 : 0 ≤ h^4 * r^4 := by positivity
      have hCraw_le : collarRawDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat ≤ C_raw := by
        dsimp [C_raw]; linarith
      rw [mul_assoc C_raw]
      rw [mul_assoc (collarRawDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat)] at hdef0
      exact hdef0.trans (mul_le_mul_of_nonneg_right hCraw_le hr4_0)
    · obtain ⟨hIw1, hdef1⟩ := hbr1 out₁ hout₁
      refine ⟨hIw1, ?_⟩
      have hr4_0 : 0 ≤ h^4 * r^4 := by positivity
      have hCcorr_le : collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff ≤ C_corr := by
        dsimp [C_corr]; linarith
      rw [mul_assoc C_corr]
      rw [mul_assoc (collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff)] at hdef1
      exact hdef1.trans (mul_le_mul_of_nonneg_right hCcorr_le hr4_0)

end MainSynthesis

end
end RKPilot.SmallStep.CompactFold.MatchedCollar