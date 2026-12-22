module
public import RKPilot.GeneralTableau.EnhancedFlowFifthJet
public import RKPilot.GeneralTableau.EnhancedFlowScaledField
public import Mathlib.Analysis.ODE.ExistUnique

/-! Central inner extension across `x = 0` on both wings (Part 2b of
`enhanced` selection).

Starting from the rescaled initial curve `η₀(L) = g(0, L) / r^2` (obtained as
the ultrafilter limit of `η_i(L) = f_i(0, L) / r^2`), we construct the `C^6`
central integral sheet `W(z, L)` on `[-ℓ_enh, ℓ_enh] ×ˢ [Llo, Lhi]` as a uniform
`C^7` scaled-Euler limit, upgrade its derivatives to literal `jetBounds 5 2`,
identify `g(ς r z, L) = r^2 * W(z, L)` on the overlap `z ∈ [0, ℓ_enh]` via
`sSup` exit-time + `ODE_solution_unique_of_mem_Icc_right`, and glue `Zf.u w`
and `v_inner` on a relative open cover to witness `StatementA.enhanced`. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.EnhancedFlow
open Set Filter Metric Physical ReferenceJets FlowLimit CoupledTransport.SelectedWing
  OverlapOrbit ActualInnerTube InnerProjection BridgeDetuning AdmissionJets
  NumericRoot NumericRoot.Sharp
open scoped ContDiff Topology NNReal
noncomputable section

section DiscreteGronwall

/-- Discrete linear Gronwall inequality for uniform step size `h = 1 / N`. -/
theorem discrete_linear_gronwall {N : ℕ} (hN : 0 < N) {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C)
    {a : ℕ → ℝ} (ha : ∀ m ≤ N, 0 ≤ a m)
    (hstep : ∀ m < N, a (m + 1) ≤ (1 + (1 / (N : ℝ)) * A) * a m + (1 / (N : ℝ)) * C) :
    ∀ m ≤ N, a m ≤ Real.exp A * (a 0 + C / A) := by
  let h : ℝ := 1 / (N : ℝ)
  have step_shift : ∀ m < N, a (m + 1) + C / A ≤ (1 + h * A) * (a m + C / A) := by
    intro m hm
    have hs := hstep m hm
    have id_eq : (1 + h * A) * (a m + C / A) = (1 + h * A) * a m + h * C + C / A := by
      field_simp [hA.ne']
      ring
    linarith only [hs, id_eq]
  have ind : ∀ m ≤ N, a m + C / A ≤ Real.exp ((m : ℝ) * h * A) * (a 0 + C / A) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul, le_refl]
    | succ m ih =>
      have hmN : m ≤ N := Nat.le_of_lt hm
      have hnn : 0 ≤ a m + C / A := add_nonneg (ha m hmN) (by positivity)
      have hprev := ih hmN
      have hss := step_shift m hm
      have hexp : 1 + h * A ≤ Real.exp (h * A) := by
        simpa [add_comm] using Real.add_one_le_exp (h * A)
      calc
        a (m + 1) + C / A ≤ (1 + h * A) * (a m + C / A) := hss
        _ ≤ Real.exp (h * A) * (a m + C / A) := mul_le_mul_of_nonneg_right hexp hnn
        _ ≤ Real.exp (h * A) * (Real.exp ((m : ℝ) * h * A) * (a 0 + C / A)) :=
          mul_le_mul_of_nonneg_left hprev (Real.exp_nonneg _)
        _ = Real.exp (((m + 1 : ℕ) : ℝ) * h * A) * (a 0 + C / A) := by
          push_cast
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring
  intro m hm
  have hm' := ind m hm
  have hmN : (m : ℝ) * h * A ≤ A := by
    have hle : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have h1 : (m : ℝ) * h ≤ 1 := by
      dsimp [h]
      rw [mul_one_div, div_le_one hN0]
      exact hle
    calc (m : ℝ) * h * A ≤ 1 * A := mul_le_mul_of_nonneg_right h1 hA.le
      _ = A := one_mul A
  have hexp_le : Real.exp ((m : ℝ) * h * A) ≤ Real.exp A := Real.exp_le_exp.mpr hmN
  have hsum := hm'.trans (mul_le_mul_of_nonneg_right hexp_le (add_nonneg (ha 0 (Nat.zero_le _)) (by positivity)))
  linarith only [hsum, show 0 ≤ C / A by positivity]

end DiscreteGronwall

section EulerApproximants

/-- Recursive derivative budget (orders `0..7`) for scaled Euler iterates. -/
def eulerJetBudget (D₁ M_Φ : ℝ) : ℕ → ℝ
  | 0 => D₁ + 1
  | k + 1 =>
    let prev := eulerJetBudget D₁ M_Φ k
    max prev (Real.exp M_Φ * (D₁ + ((Fintype.card (OrderedFinpartition (k + 1)) : ℝ) *
      M_Φ * (1 + prev) ^ (k + 1) + M_Φ) / M_Φ))

theorem eulerJetBudget_one {D₁ M_Φ : ℝ} (hD : 1 ≤ D₁) (k : ℕ) :
    1 ≤ eulerJetBudget D₁ M_Φ k := by
  induction k with
  | zero => simp only [eulerJetBudget]; linarith
  | succ k ih => exact ih.trans (le_max_left ..)

theorem eulerJetBudget_mono {D₁ M_Φ : ℝ} :
    Monotone (eulerJetBudget D₁ M_Φ) :=
  monotone_nat_of_le_succ fun _ => le_max_left ..

/-- Scaled Euler sequence starting from `F₀ : Plane → ℝ`. -/
def eulerSeq {ρ : Radii} (J : Data ρ) (w : Wing) (r : ℝ) (N_step : ℕ) (F₀ : Plane → ℝ) :
    ℕ → Plane → ℝ
  | 0 => F₀
  | m + 1 => fun q => eulerSeq J w r N_step F₀ m q +
      (1 / (N_step : ℝ)) * stepOuter J w r ((m : ℝ) / (N_step : ℝ))
        ((q.1, eulerSeq J w r N_step F₀ m q), q.2)

private def baseArgMap : Plane →L[ℝ] RealArg :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

private def midArgMap : ℝ →L[ℝ] RealArg :=
  ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)).prod 0

private theorem baseArgMap_apply (q : Plane) : baseArgMap q = ((q.1, 0), q.2) := rfl
private theorem midArgMap_apply (y : ℝ) : midArgMap y = ((0, y), 0) := rfl

private theorem baseArgMap_norm : ‖baseArgMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  rw [one_mul, baseArgMap_apply, norm_prod_le_iff, norm_prod_le_iff]
  exact ⟨⟨norm_fst_le q, by simp⟩, norm_snd_le q⟩

private theorem midArgMap_norm : ‖midArgMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  rw [one_mul, midArgMap_apply, norm_prod_le_iff, norm_prod_le_iff]
  exact ⟨⟨by simp, le_rfl⟩, by simp⟩

/-- Uniform `C^7` jet bounds for every `N_step`-step Euler iterate, completely
independent of `N_step`, `q₀`, `J`, `w`, and `r`. -/
theorem euler_step_jet_induction {ρ : Radii} {J : Data ρ} {w : Wing} {r P M_Ψ M_Φ D₁ ℓ : ℝ}
    {N_step : ℕ} (hN : 0 < N_step) (hD1 : 1 ≤ D₁) (_hMΨ1 : 1 ≤ M_Ψ) (hMΦ1 : 1 ≤ M_Φ)
    (hℓp : 0 < ℓ) (hℓM : ℓ * M_Ψ ≤ 1 / 2)
    (hstepBd : ∀ p : RealArg, ‖p‖ ≤ P + 1 → ∀ τ ∈ Icc (0 : ℝ) 1,
      FiniteJetBound 7 M_Φ (stepOuter J w r τ) p)
    (hslopeBd : ∀ p : RealArg, ‖p‖ ≤ P + 1 → FiniteJetBound 8 M_Ψ (flooredSlope J w r) p)
    {q₀ : Plane} (hqz : |q₀.1| ≤ ℓ) (hqP : max ℓ (max (D₁ + 1) |q₀.2|) ≤ P)
    {F₀ : Plane → ℝ} (hF₀ : ContDiffAt ℝ 7 F₀ q₀)
    (hbF₀ : ∀ k ≤ 7, ‖iteratedFDeriv ℝ k F₀ q₀‖ ≤ D₁) :
    ContDiffAt ℝ 7 (eulerSeq J w r N_step F₀ N_step) q₀ ∧
      ∀ k ≤ 7, ‖iteratedFDeriv ℝ k (eulerSeq J w r N_step F₀ N_step) q₀‖ ≤
        eulerJetBudget D₁ M_Φ k := by
  let F := eulerSeq J w r N_step F₀
  let h : ℝ := 1 / (N_step : ℝ)
  have hp : 0 < h := by dsimp [h]; positivity
  have hN0 : (0 : ℝ) < (N_step : ℝ) := by exact_mod_cast hN
  -- Step 1: regularity and value bound `|F m q₀| ≤ D₁ + (m / N_step) * (1 / 2)` for `m ≤ N_step`.
  have val_reg : ∀ m ≤ N_step, ContDiffAt ℝ 7 (F m) q₀ ∧
      ‖F m q₀‖ ≤ D₁ + ((m : ℝ) / (N_step : ℝ)) * (1 / 2) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨hF₀, ?_⟩
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
      exact (hbF₀ 0 (by decide)).trans (by norm_num)
    | succ m ih =>
      obtain ⟨hFm, hbm⟩ := ih (Nat.le_of_lt hm)
      let τ : ℝ := (m : ℝ) / (N_step : ℝ)
      have hτ : τ ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN0).mpr (by exact_mod_cast (Nat.le_of_lt hm))⟩
      have hFm_bd : |F m q₀| ≤ D₁ + 1 := by
        have hm1 : (m : ℝ) / (N_step : ℝ) ≤ 1 := hτ.2
        have hb' : ‖F m q₀‖ ≤ D₁ + 1 := hbm.trans (by linarith only [hm1])
        simpa [Real.norm_eq_abs] using hb'
      let G : Plane → RealArg := fun q => ((q.1, F m q), q.2)
      have hG_reg : ContDiffAt ℝ 7 G q₀ :=
        (contDiffAt_fst.prodMk hFm).prodMk contDiffAt_snd
      have hG_bd : ‖G q₀‖ ≤ P + 1 := by
        dsimp [G]
        simp only [max_le_iff]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact (hqz.trans (le_max_left ..)).trans (hqP.trans (by linarith))
        · exact (hFm_bd.trans (le_max_left ..)).trans ((le_max_right ..).trans (hqP.trans (by linarith)))
        · exact ((le_max_right (D₁ + 1) |q₀.2|).trans (le_max_right ℓ _)).trans (hqP.trans (by linarith))
      have hOuter : FiniteJetBound 7 M_Φ (stepOuter J w r τ) (G q₀) :=
        hstepBd (G q₀) hG_bd τ hτ
      have hNextReg : ContDiffAt ℝ 7 (F (m + 1)) q₀ :=
        hFm.add (contDiffAt_const.mul (hOuter.regular.comp q₀ hG_reg))
      have hτp : |τ * q₀.1| ≤ P + 1 := by
        rw [abs_mul, abs_of_nonneg hτ.1]
        exact ((mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans hqz).trans
          ((le_max_left ..).trans (hqP.trans (by linarith)))
      have hpτ : ‖((τ * q₀.1, F m q₀), q₀.2)‖ ≤ P + 1 := by
        rw [norm_prod_le_iff, norm_prod_le_iff]
        exact ⟨⟨hτp, (hFm_bd.trans (le_max_left ..)).trans ((le_max_right ..).trans (hqP.trans (by linarith)))⟩,
          ((le_max_right (D₁ + 1) |q₀.2|).trans (le_max_right ℓ _)).trans (hqP.trans (by linarith))⟩
      have hΨv : |flooredSlope J w r ((τ * q₀.1, F m q₀), q₀.2)| ≤ M_Ψ :=
        (hslopeBd _ hpτ).value
      have hstep_v : |stepOuter J w r τ (G q₀)| ≤ 1 / 2 := by
        change |q₀.1 * flooredSlope J w r ((τ * q₀.1, F m q₀), q₀.2)| ≤ 1 / 2
        rw [abs_mul]
        exact (mul_le_mul hqz hΨv (abs_nonneg _) hℓp.le).trans hℓM
      have hval_bd : ‖F (m + 1) q₀‖ ≤ D₁ + ((↑(m + 1) : ℝ) / (N_step : ℝ)) * (1 / 2) := by
        change |F m q₀ + h * stepOuter J w r τ (G q₀)| ≤ _
        refine (abs_add_le ..).trans ?_
        rw [abs_mul, abs_of_pos hp]
        have h1 : |F m q₀| ≤ D₁ + ((m : ℝ) / (N_step : ℝ)) * (1 / 2) := by
          simpa only [Real.norm_eq_abs] using hbm
        have h2 : h * |stepOuter J w r τ (G q₀)| ≤ (1 / (N_step : ℝ)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hstep_v hp.le
        have hs' : ((↑(m + 1) : ℝ) / (N_step : ℝ)) = (m : ℝ) / (N_step : ℝ) + 1 / (N_step : ℝ) := by
          push_cast; ring
        rw [hs']
        linarith only [h1, h2]
      exact ⟨hNextReg, hval_bd⟩
  have hnorm_G (m : ℕ) (hm : m ≤ N_step) : ‖((q₀.1, F m q₀), q₀.2)‖ ≤ P + 1 := by
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    have hm1 : (m : ℝ) / (N_step : ℝ) ≤ 1 := (div_le_one hN0).mpr (by exact_mod_cast hm)
    have hFm_bd : |F m q₀| ≤ D₁ + 1 := by
      have hb' : ‖F m q₀‖ ≤ D₁ + 1 := (val_reg m hm).2.trans (by linarith only [hm1])
      simpa [Real.norm_eq_abs] using hb'
    exact ⟨⟨(hqz.trans (le_max_left ..)).trans (hqP.trans (by linarith)),
      (hFm_bd.trans (le_max_left ..)).trans ((le_max_right ..).trans (hqP.trans (by linarith)))⟩,
      ((le_max_right (D₁ + 1) |q₀.2|).trans (le_max_right ℓ _)).trans (hqP.trans (by linarith))⟩
  -- Step 2: derivative bound induction on k ≤ 7 via discrete Gronwall on m ≤ N_step.
  have deriv_bd : ∀ k ≤ 7, ∀ j ≤ k, ∀ m ≤ N_step, ‖iteratedFDeriv ℝ j (F m) q₀‖ ≤ eulerJetBudget D₁ M_Φ j := by
    intro k hk
    induction k with
    | zero =>
      intro j hj m hm
      have hj0 : j = 0 := by omega
      subst hj0
      rw [norm_iteratedFDeriv_zero]
      have hm1 : (m : ℝ) / (N_step : ℝ) ≤ 1 := (div_le_one hN0).mpr (by exact_mod_cast hm)
      exact (val_reg m hm).2.trans (by simp [eulerJetBudget]; nlinarith)
    | succ k ihk =>
      have hk7 : k ≤ 7 := by omega
      have hrec := ihk hk7
      intro j hj
      by_cases hjk : j ≤ k
      · exact hrec j hjk
      · have hj_eq : j = k + 1 := by omega
        subst hj_eq
        let Bprev := eulerJetBudget D₁ M_Φ k
        have hBp1 : 1 ≤ Bprev := eulerJetBudget_one hD1 k
        let C_k : ℝ := (Fintype.card (OrderedFinpartition (k + 1)) : ℝ) * M_Φ * (1 + Bprev) ^ (k + 1) + M_Φ
        have hCk0 : 0 ≤ C_k := by positivity
        have hstep : ∀ m < N_step,
            ‖iteratedFDeriv ℝ (k + 1) (F (m + 1)) q₀‖ ≤
              (1 + (1 / (N_step : ℝ)) * M_Φ) * ‖iteratedFDeriv ℝ (k + 1) (F m) q₀‖ +
                (1 / (N_step : ℝ)) * C_k := by
          intro m hm
          have hmN : m ≤ N_step := Nat.le_of_lt hm
          have hFm := (val_reg m hmN).1
          let G : Plane → RealArg := fun q => ((q.1, F m q), q.2)
          have hG_eq : G = (baseArgMap : Plane → RealArg) + midArgMap ∘ F m := by
            funext q; ext <;> simp [G, baseArgMap, midArgMap]
          have hG_reg : ContDiffAt ℝ 7 G q₀ := (contDiffAt_fst.prodMk hFm).prodMk contDiffAt_snd
          let τ : ℝ := (m : ℝ) / (N_step : ℝ)
          have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hN0).mpr (by exact_mod_cast hmN)⟩
          have hOut : FiniteJetBound 7 M_Φ (stepOuter J w r τ) (G q₀) :=
            hstepBd (G q₀) (hnorm_G m hmN) τ hτ
          have hcomp_reg : ContDiffAt ℝ (↑(k + 1)) (stepOuter J w r τ ∘ G) q₀ :=
            (hOut.regular.of_le (by exact_mod_cast hk)).comp q₀ (hG_reg.of_le (by exact_mod_cast hk))
          have hadd_eq : iteratedFDeriv ℝ (k + 1) (F (m + 1)) q₀ =
              iteratedFDeriv ℝ (k + 1) (F m) q₀ +
                h • iteratedFDeriv ℝ (k + 1) (stepOuter J w r τ ∘ G) q₀ := by
            have heqF : F (m + 1) = F m + fun q => h • (stepOuter J w r τ ∘ G) q := rfl
            rw [heqF, iteratedFDeriv_add_apply (hFm.of_le (by exact_mod_cast hk)) (hcomp_reg.const_smul h),
              iteratedFDeriv_const_smul_apply' hcomp_reg]
          have htri : ‖iteratedFDeriv ℝ (k + 1) (F (m + 1)) q₀‖ ≤
              ‖iteratedFDeriv ℝ (k + 1) (F m) q₀‖ + h * ‖iteratedFDeriv ℝ (k + 1) (stepOuter J w r τ ∘ G) q₀‖ := by
            rw [hadd_eq]
            refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
          have hG_der (l : ℕ) (hl1 : 1 ≤ l) (hl7 : l ≤ 7) :
              ‖iteratedFDeriv ℝ l G q₀‖ ≤ 1 + ‖iteratedFDeriv ℝ l (F m) q₀‖ := by
            have hcomp_m : ContDiffAt ℝ (↑l) (midArgMap ∘ F m) q₀ :=
              midArgMap.contDiff.contDiffAt.comp q₀ (hFm.of_le (by exact_mod_cast hl7))
            have hadd_l : iteratedFDeriv ℝ l G q₀ =
                iteratedFDeriv ℝ l (baseArgMap : Plane → RealArg) q₀ +
                  iteratedFDeriv ℝ l (midArgMap ∘ F m) q₀ := by
              rw [hG_eq, iteratedFDeriv_add_apply (baseArgMap.contDiff.contDiffAt) hcomp_m]
            have hmid_bd : ‖iteratedFDeriv ℝ l (midArgMap ∘ F m) q₀‖ ≤ ‖iteratedFDeriv ℝ l (F m) q₀‖ := by
              rw [midArgMap.iteratedFDeriv_comp_left (hFm.of_le (by exact_mod_cast hl7)) le_rfl]
              exact (midArgMap.norm_compContinuousMultilinearMap_le _).trans
                (mul_le_of_le_one_left (norm_nonneg _) midArgMap_norm)
            by_cases hl_one : l = 1
            · subst hl_one
              have hbase1 : ‖iteratedFDeriv ℝ 1 (baseArgMap : Plane → RealArg) q₀‖ ≤ 1 := by
                rw [norm_iteratedFDeriv_one, baseArgMap.fderiv]
                exact baseArgMap_norm
              exact (hadd_l ▸ norm_add_le ..).trans (add_le_add hbase1 hmid_bd)
            · have hbase0 : iteratedFDeriv ℝ l (baseArgMap : Plane → RealArg) q₀ = 0 :=
                linear_high_zero baseArgMap q₀ (by omega)
              rw [hadd_l, hbase0, zero_add]
              exact hmid_bd.trans (le_add_of_nonneg_left zero_le_one)
          have hcomp_bd : ‖iteratedFDeriv ℝ (k + 1) (stepOuter J w r τ ∘ G) q₀‖ ≤
              M_Φ * ‖iteratedFDeriv ℝ (k + 1) (F m) q₀‖ + C_k := by
            by_cases hk0 : k = 0
            · subst hk0
              have hd1 : fderiv ℝ (stepOuter J w r τ ∘ G) q₀ =
                  (fderiv ℝ (stepOuter J w r τ) (G q₀)).comp (fderiv ℝ G q₀) :=
                ((hOut.regular.differentiableAt (by decide)).hasFDerivAt.comp q₀
                  (hG_reg.differentiableAt (by decide)).hasFDerivAt).fderiv
              have hf_bd : ‖fderiv ℝ (stepOuter J w r τ) (G q₀)‖ ≤ M_Φ := by
                simpa only [norm_iteratedFDeriv_one] using hOut.bound 1 (by decide)
              have hg_bd : ‖fderiv ℝ G q₀‖ ≤ 1 + ‖iteratedFDeriv ℝ 1 (F m) q₀‖ := by
                simpa only [norm_iteratedFDeriv_one] using hG_der 1 le_rfl (by decide)
              have hc1 : ‖iteratedFDeriv ℝ 1 (stepOuter J w r τ ∘ G) q₀‖ ≤
                  M_Φ * (1 + ‖iteratedFDeriv ℝ 1 (F m) q₀‖) := by
                rw [norm_iteratedFDeriv_one, hd1]
                exact (ContinuousLinearMap.opNorm_comp_le ..).trans
                  (mul_le_mul hf_bd hg_bd (norm_nonneg _) (by positivity))
              have hle : M_Φ * (1 + ‖iteratedFDeriv ℝ 1 (F m) q₀‖) ≤
                  M_Φ * ‖iteratedFDeriv ℝ 1 (F m) q₀‖ + C_k := by
                dsimp [C_k]
                have hex : 0 ≤ (Fintype.card (OrderedFinpartition 1) : ℝ) * M_Φ * (1 + Bprev) ^ 1 := by
                  positivity
                nlinarith only [hex]
              exact hc1.trans hle
            · have hk1 : 1 < k + 1 := by omega
              have htail := composition_tail hk1
                (hG_reg.of_le (by exact_mod_cast hk)) (hOut.regular.of_le (by exact_mod_cast hk))
                (by positivity : 0 ≤ M_Φ) (by linarith : 1 ≤ 1 + Bprev)
                (fun i hi1 hi2 => hOut.bound i (hi2.trans hk))
                (fun i hi1 hi2 => by
                  have hgi := hG_der i hi1 (by omega)
                  have hbi : ‖iteratedFDeriv ℝ i (F m) q₀‖ ≤ Bprev := by
                    have hik : i ≤ k := by omega
                    exact (hrec i hik m hmN).trans (eulerJetBudget_mono hik)
                  linarith only [hgi, hbi])
              have hlead : ‖(fderiv ℝ (stepOuter J w r τ) (G q₀)).compContinuousMultilinearMap
                  (iteratedFDeriv ℝ (k + 1) G q₀)‖ ≤
                  M_Φ * (1 + ‖iteratedFDeriv ℝ (k + 1) (F m) q₀‖) := by
                have hf_bd : ‖fderiv ℝ (stepOuter J w r τ) (G q₀)‖ ≤ M_Φ := by
                  simpa only [norm_iteratedFDeriv_one] using hOut.bound 1 (by decide)
                exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
                  (mul_le_mul hf_bd (hG_der (k + 1) (by omega) hk) (norm_nonneg _) (by positivity))
              have htot := (norm_le_norm_sub_add (iteratedFDeriv ℝ (k + 1) (stepOuter J w r τ ∘ G) q₀)
                ((fderiv ℝ (stepOuter J w r τ) (G q₀)).compContinuousMultilinearMap
                  (iteratedFDeriv ℝ (k + 1) G q₀))).trans (add_le_add htail hlead)
              have heq_ck : (Fintype.card (OrderedFinpartition (k + 1)) : ℝ) * M_Φ * (1 + Bprev) ^ (k + 1) +
                  M_Φ * (1 + ‖iteratedFDeriv ℝ (k + 1) (F m) q₀‖) =
                  M_Φ * ‖iteratedFDeriv ℝ (k + 1) (F m) q₀‖ + C_k := by
                dsimp [C_k]; ring
              linarith only [htot, heq_ck]
          calc ‖iteratedFDeriv ℝ (k + 1) (F (m + 1)) q₀‖
              ≤ ‖iteratedFDeriv ℝ (k + 1) (F m) q₀‖ + h * (M_Φ * ‖iteratedFDeriv ℝ (k + 1) (F m) q₀‖ + C_k) :=
                htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcomp_bd hp.le))
            _ = (1 + (1 / (N_step : ℝ)) * M_Φ) * ‖iteratedFDeriv ℝ (k + 1) (F m) q₀‖ +
                  (1 / (N_step : ℝ)) * C_k := by dsimp [h]; ring
        have hgron := discrete_linear_gronwall (a := fun m => ‖iteratedFDeriv ℝ (k + 1) (F m) q₀‖)
          hN (by positivity : 0 < M_Φ) hCk0 (fun _ _ => norm_nonneg _) hstep
        intro m hm
        have hbm := hgron m hm
        have h0 : ‖iteratedFDeriv ℝ (k + 1) (F 0) q₀‖ ≤ D₁ := hbF₀ (k + 1) hk
        have heq_bd : Real.exp M_Φ * (D₁ + C_k / M_Φ) ≤ eulerJetBudget D₁ M_Φ (k + 1) := by
          simp [eulerJetBudget, Bprev, C_k]
        exact hbm.trans ((mul_le_mul_of_nonneg_left
          (add_le_add h0 le_rfl) (Real.exp_nonneg _)).trans heq_bd)
  exact ⟨(val_reg N_step le_rfl).1, fun k hk => deriv_bd k hk k le_rfl N_step le_rfl⟩

end EulerApproximants

section LocalGermGluing

private theorem nhdsWithin_eq_of_open_inter {A B U : Set ℝ} {x : ℝ}
    (hxU : x ∈ U) (hU : IsOpen U) (hAB : A ∩ U ⊆ B) (hBA : B ∩ U ⊆ A) :
    𝓝[A] x = 𝓝[B] x := by
  refine Filter.ext fun s => ?_
  simp only [mem_nhdsWithin]
  constructor
  · rintro ⟨u, hu, hxu, hus⟩
    exact ⟨u ∩ U, hu.inter hU, ⟨hxu, hxU⟩, fun y ⟨⟨hyu, hyU⟩, hyB⟩ => hus ⟨hyu, hBA ⟨hyB, hyU⟩⟩⟩
  · rintro ⟨u, hu, hxu, hus⟩
    exact ⟨u ∩ U, hu.inter hU, ⟨hxu, hxU⟩, fun y ⟨⟨hyu, hyU⟩, hyA⟩ => hus ⟨hyu, hAB ⟨hyA, hyU⟩⟩⟩

private theorem derivWithin_transfer {f g : ℝ → ℝ} {A B : Set ℝ} {x : ℝ}
    (hnh : 𝓝[A] x = 𝓝[B] x) (huA : UniqueDiffWithinAt ℝ A x)
    (hfg : f =ᶠ[𝓝[A] x] g) (hx : f x = g x) :
    derivWithin f A x = derivWithin g B x := by
  by_cases hd : DifferentiableWithinAt ℝ g B x
  · have hg : HasDerivWithinAt g (derivWithin g B x) A x :=
      hd.hasDerivWithinAt.mono_of_mem_nhdsWithin (hnh ▸ self_mem_nhdsWithin)
    exact (hg.congr_of_eventuallyEq hfg hx).derivWithin huA
  · have hnd : ¬ DifferentiableWithinAt ℝ f A x := by
      intro hf
      apply hd
      have hg : HasDerivWithinAt f (derivWithin f A x) B x :=
        hf.hasDerivWithinAt.mono_of_mem_nhdsWithin (hnh.symm ▸ self_mem_nhdsWithin)
      have hfg' : g =ᶠ[𝓝[B] x] f := hnh ▸ hfg.symm
      exact (hg.congr_of_eventuallyEq hfg' hx.symm).differentiableWithinAt
    rw [derivWithin_zero_of_not_differentiableWithinAt hnd,
      derivWithin_zero_of_not_differentiableWithinAt hd]

/-- Transfers `jetBounds` across a relative open cover `I = (I ∩ U₁) ∪ (I ∩ U₂)`
where `I ∩ U_k = I_k ∩ U_k` for each piece `k ∈ {1, 2}`. In particular this
glues `v_inner` on `[-ℓ r, ℓ r]` to `Zf.u w` on `bridge δ w` across `x = 0`
without loss at closed endpoints. -/
theorem jetBounds_of_relOpen_cover {I Λ I₁ I₂ U₁ U₂ : Set ℝ}
    {v v₁ v₂ : Graph} {p q : ℕ} {B₁ B₂ : ℕ → ℝ}
    (uni : UniqueDiffOn ℝ I) (_uni₁ : UniqueDiffOn ℝ I₁) (_uni₂ : UniqueDiffOn ℝ I₂)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hcov : I ⊆ U₁ ∪ U₂) (hsub₁ : I ∩ U₁ ⊆ I₁) (hsub₂ : I ∩ U₂ ⊆ I₂)
    (hmatch₁ : I₁ ∩ U₁ ⊆ I) (hmatch₂ : I₂ ∩ U₂ ⊆ I)
    (heq₁ : ∀ x ∈ I ∩ U₁, ∀ L ∈ Λ, v x L = v₁ x L)
    (heq₂ : ∀ x ∈ I ∩ U₂, ∀ L ∈ Λ, v x L = v₂ x L)
    (jb₁ : jetBounds v₁ I₁ Λ p q B₁) (jb₂ : jetBounds v₂ I₂ Λ p q B₂) :
    jetBounds v I Λ p q (fun i => max (B₁ i) (B₂ i)) := by
  have step_dL (j : ℕ) :
      (∀ x ∈ I ∩ U₁, ∀ L ∈ Λ, (dL Λ)^[j] v x L = (dL Λ)^[j] v₁ x L) ∧
      (∀ x ∈ I ∩ U₂, ∀ L ∈ Λ, (dL Λ)^[j] v x L = (dL Λ)^[j] v₂ x L) := by
    induction j with
    | zero => exact ⟨heq₁, heq₂⟩
    | succ j ih =>
      constructor
      · intro x hx L hL
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact derivWithin_congr (fun l hl => ih.1 x hx l hl) (ih.1 x hx L hL)
      · intro x hx L hL
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact derivWithin_congr (fun l hl => ih.2 x hx l hl) (ih.2 x hx L hL)
  have step_mixed (i j : ℕ) :
      (∀ x ∈ I ∩ U₁, ∀ L ∈ Λ, mixed I Λ i j v x L = mixed I₁ Λ i j v₁ x L) ∧
      (∀ x ∈ I ∩ U₂, ∀ L ∈ Λ, mixed I Λ i j v x L = mixed I₂ Λ i j v₂ x L) := by
    induction i with
    | zero => exact step_dL j
    | succ i ih =>
      constructor
      · intro x hx L hL
        have hnh : 𝓝[I] x = 𝓝[I₁] x := nhdsWithin_eq_of_open_inter hx.2 hU₁ hsub₁ hmatch₁
        have hevf : (mixed I Λ i j v · L) =ᶠ[𝓝[I] x] (mixed I₁ Λ i j v₁ · L) := by
          have hU1 : U₁ ∈ 𝓝[I] x := nhdsWithin_le_nhds (hU₁.mem_nhds hx.2)
          filter_upwards [self_mem_nhdsWithin, hU1] with y hyI hyU
          exact ih.1 y ⟨hyI, hyU⟩ L hL
        unfold mixed
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact derivWithin_transfer hnh (uni x hx.1) hevf (ih.1 x hx L hL)
      · intro x hx L hL
        have hnh : 𝓝[I] x = 𝓝[I₂] x := nhdsWithin_eq_of_open_inter hx.2 hU₂ hsub₂ hmatch₂
        have hevf : (mixed I Λ i j v · L) =ᶠ[𝓝[I] x] (mixed I₂ Λ i j v₂ · L) := by
          have hU2 : U₂ ∈ 𝓝[I] x := nhdsWithin_le_nhds (hU₂.mem_nhds hx.2)
          filter_upwards [self_mem_nhdsWithin, hU2] with y hyI hyU
          exact ih.2 y ⟨hyI, hyU⟩ L hL
        unfold mixed
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact derivWithin_transfer hnh (uni x hx.1) hevf (ih.2 x hx L hL)
  intro i hi j hj
  obtain ⟨hc₁, hpt₁⟩ := jb₁ i hi j hj
  obtain ⟨hc₂, hpt₂⟩ := jb₂ i hi j hj
  refine ⟨?_, ?_⟩
  · intro ⟨x, L⟩ ⟨hx, hL⟩
    rcases hcov hx with hx1 | hx2
    · have hnh : 𝓝[I ×ˢ Λ] (x, L) = 𝓝[I₁ ×ˢ Λ] (x, L) := by
        have h1 := nhdsWithin_eq_of_open_inter hx1 hU₁ hsub₁ hmatch₁
        simp only [nhdsWithin_prod_eq, h1]
      have hnb : (U₁ ×ˢ univ) ∈ 𝓝[I ×ˢ Λ] (x, L) :=
        nhdsWithin_le_nhds ((hU₁.prod isOpen_univ).mem_nhds ⟨hx1, mem_univ _⟩)
      have hev : Function.uncurry (mixed I Λ i j v) =ᶠ[𝓝[I ×ˢ Λ] (x, L)]
          Function.uncurry (mixed I₁ Λ i j v₁) := by
        filter_upwards [self_mem_nhdsWithin, hnb] with z hz1 hz2
        exact (step_mixed i j).1 z.1 ⟨hz1.1, hz2.1⟩ z.2 hz1.2
      have hc : Tendsto (Function.uncurry (mixed I Λ i j v)) (𝓝[I ×ˢ Λ] (x, L))
          (𝓝 (Function.uncurry (mixed I₁ Λ i j v₁) (x, L))) :=
        ((hc₁ (x, L) ⟨hsub₁ ⟨hx, hx1⟩, hL⟩).mono_left hnh.le).congr' hev.symm
      simpa only [ContinuousWithinAt, Function.uncurry_apply_pair,
        ← (step_mixed i j).1 x ⟨hx, hx1⟩ L hL] using hc
    · have hnh : 𝓝[I ×ˢ Λ] (x, L) = 𝓝[I₂ ×ˢ Λ] (x, L) := by
        have h2 := nhdsWithin_eq_of_open_inter hx2 hU₂ hsub₂ hmatch₂
        simp only [nhdsWithin_prod_eq, h2]
      have hnb : (U₂ ×ˢ univ) ∈ 𝓝[I ×ˢ Λ] (x, L) :=
        nhdsWithin_le_nhds ((hU₂.prod isOpen_univ).mem_nhds ⟨hx2, mem_univ _⟩)
      have hev : Function.uncurry (mixed I Λ i j v) =ᶠ[𝓝[I ×ˢ Λ] (x, L)]
          Function.uncurry (mixed I₂ Λ i j v₂) := by
        filter_upwards [self_mem_nhdsWithin, hnb] with z hz1 hz2
        exact (step_mixed i j).2 z.1 ⟨hz1.1, hz2.1⟩ z.2 hz1.2
      have hc : Tendsto (Function.uncurry (mixed I Λ i j v)) (𝓝[I ×ˢ Λ] (x, L))
          (𝓝 (Function.uncurry (mixed I₂ Λ i j v₂) (x, L))) :=
        ((hc₂ (x, L) ⟨hsub₂ ⟨hx, hx2⟩, hL⟩).mono_left hnh.le).congr' hev.symm
      simpa only [ContinuousWithinAt, Function.uncurry_apply_pair,
        ← (step_mixed i j).2 x ⟨hx, hx2⟩ L hL] using hc
  · intro x hx L hL
    rcases hcov hx with hx1 | hx2
    · have hxI1 : x ∈ I₁ := hsub₁ ⟨hx, hx1⟩
      have hnh : 𝓝[I] x = 𝓝[I₁] x := nhdsWithin_eq_of_open_inter hx1 hU₁ hsub₁ hmatch₁
      have hevx : (mixed I Λ i j v · L) =ᶠ[𝓝[I] x] (mixed I₁ Λ i j v₁ · L) := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU₁.mem_nhds hx1)] with y hyI hyU
        exact (step_mixed i j).1 y ⟨hyI, hyU⟩ L hL
      have hevL : (mixed I Λ i j v x) =ᶠ[𝓝[Λ] L] (mixed I₁ Λ i j v₁ x) := by
        filter_upwards [self_mem_nhdsWithin] with l hl
        exact (step_mixed i j).1 x ⟨hx, hx1⟩ l hl
      obtain ⟨hb, hip, h0j⟩ := hpt₁ x hxI1 L hL
      refine ⟨?_, fun ip => ?_, fun iz jq => ?_⟩
      · rw [(step_mixed i j).1 x ⟨hx, hx1⟩ L hL]
        exact hb.trans (le_max_left ..)
      · exact (((hip ip).hasDerivWithinAt.mono_of_mem_nhdsWithin (hnh ▸ self_mem_nhdsWithin)).congr_of_eventuallyEq
          hevx ((step_mixed i j).1 x ⟨hx, hx1⟩ L hL)).differentiableWithinAt
      · exact (h0j iz jq).congr_of_eventuallyEq hevL ((step_mixed i j).1 x ⟨hx, hx1⟩ L hL)
    · have hxI2 : x ∈ I₂ := hsub₂ ⟨hx, hx2⟩
      have hnh : 𝓝[I] x = 𝓝[I₂] x := nhdsWithin_eq_of_open_inter hx2 hU₂ hsub₂ hmatch₂
      have hevx : (mixed I Λ i j v · L) =ᶠ[𝓝[I] x] (mixed I₂ Λ i j v₂ · L) := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU₂.mem_nhds hx2)] with y hyI hyU
        exact (step_mixed i j).2 y ⟨hyI, hyU⟩ L hL
      have hevL : (mixed I Λ i j v x) =ᶠ[𝓝[Λ] L] (mixed I₂ Λ i j v₂ x) := by
        filter_upwards [self_mem_nhdsWithin] with l hl
        exact (step_mixed i j).2 x ⟨hx, hx2⟩ l hl
      obtain ⟨hb, hip, h0j⟩ := hpt₂ x hxI2 L hL
      refine ⟨?_, fun ip => ?_, fun iz jq => ?_⟩
      · rw [(step_mixed i j).2 x ⟨hx, hx2⟩ L hL]
        exact hb.trans (le_max_right ..)
      · exact (((hip ip).hasDerivWithinAt.mono_of_mem_nhdsWithin (hnh ▸ self_mem_nhdsWithin)).congr_of_eventuallyEq
          hevx ((step_mixed i j).2 x ⟨hx, hx2⟩ L hL)).differentiableWithinAt
      · exact (h0j iz jq).congr_of_eventuallyEq hevL ((step_mixed i j).2 x ⟨hx, hx2⟩ L hL)

end LocalGermGluing

section RescaleInner

private theorem iterate_dL_smul {Λ : Set ℝ} {c : ℝ} {f : Graph}
    (uniΛ : UniqueDiffOn ℝ Λ) (hc : c ≠ 0) (j : ℕ) (x : ℝ) {L : ℝ} (hL : L ∈ Λ) :
    (dL Λ)^[j] (fun x L => c * f x L) x L = c * ((dL Λ)^[j] f x L) := by
  induction j generalizing L with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change derivWithin (fun l => ((dL Λ)^[j] (fun x L => c * f x L)) x l) Λ L =
      c * derivWithin (fun l => ((dL Λ)^[j] f) x l) Λ L
    have hcon : derivWithin (fun l => ((dL Λ)^[j] (fun x L => c * f x L)) x l) Λ L =
        derivWithin (fun l => c * ((dL Λ)^[j] f x l)) Λ L :=
      derivWithin_congr (fun l hl => ih hl) (ih hL)
    rw [hcon]
    by_cases hd : DifferentiableWithinAt ℝ (fun l => (dL Λ)^[j] f x l) Λ L
    · exact (hd.hasDerivWithinAt.const_mul c).derivWithin (uniΛ L hL)
    · have hnd : ¬ DifferentiableWithinAt ℝ (fun l => c * ((dL Λ)^[j] f x l)) Λ L := by
        intro hcd
        apply hd
        have hinv := hcd.const_mul c⁻¹
        simpa only [inv_mul_cancel_left₀ hc] using hinv
      rw [derivWithin_zero_of_not_differentiableWithinAt hnd,
        derivWithin_zero_of_not_differentiableWithinAt hd, mul_zero]

private theorem iterate_dL_comp_x {Λ : Set ℝ} {f : Graph} {α : ℝ → ℝ} (j : ℕ) :
    (dL Λ)^[j] (fun x L => f (α x) L) = fun x L => (dL Λ)^[j] f (α x) L := by
  induction j with
  | zero => rfl
  | succ j ih =>
    ext x L
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rfl

private theorem rescaled_mixed_formula {I Λ I_z : Set ℝ} {W : Graph} {r ς B : ℝ}
    (r0 : 0 < r) (_hsig : |ς| = 1) (uni_in : UniqueDiffOn ℝ I) (uni_Λ : UniqueDiffOn ℝ Λ)
    (hmap : MapsTo (fun x => ς * x / r) I I_z)
    (jbW : jetBounds W I_z Λ 5 2 (fun _ => B)) :
    ∀ i ≤ 5, ∀ j ≤ 2, ∀ x ∈ I, ∀ L ∈ Λ,
      mixed I Λ i j (fun x L => r^2 * W (ς * x / r) L) x L =
        r^2 * (ς / r) ^ i * mixed I_z Λ i j W (ς * x / r) L := by
  intro i hi j hj x hx L hL
  induction i generalizing x with
  | zero =>
    unfold mixed
    simp only [Function.iterate_zero_apply]
    rw [iterate_dL_smul uni_Λ (sq_pos_of_pos r0).ne' j x hL, iterate_dL_comp_x j]
    simp
  | succ i ih =>
    have hi5 : i ≤ 5 := by omega
    let g : Graph := fun x L => r^2 * W (ς * x / r) L
    have hcon : ∀ t ∈ I, mixed I Λ i j g t L =
        r^2 * (ς / r) ^ i * mixed I_z Λ i j W (ς * t / r) L :=
      fun t ht => ih hi5 t ht
    have hdiff : DifferentiableWithinAt ℝ (mixed I_z Λ i j W · L) I_z (ς * x / r) :=
      (jbW i hi5 j hj).2 (ς * x / r) (hmap hx) L hL |>.2.1 (by omega)
    have hlin : HasDerivWithinAt (fun t : ℝ => ς * t / r) (ς / r) I x := by
      have h1 : HasDerivAt (fun t : ℝ => (ς / r) * t) (ς / r) x := by
        simpa using (hasDerivAt_id' x).const_mul (ς / r)
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by ring)).hasDerivWithinAt
    have hcomp := (hdiff.hasDerivWithinAt.comp x hlin hmap).const_mul (r^2 * (ς / r) ^ i)
    have heq_drv : HasDerivWithinAt (mixed I Λ i j g · L)
        (r^2 * (ς / r) ^ (i + 1) * mixed I_z Λ (i + 1) j W (ς * x / r) L) I x := by
      refine hcomp.congr (fun t ht => hcon t ht) (hcon x hx) |>.congr_deriv ?_
      have hsuc : mixed I_z Λ (i + 1) j W (ς * x / r) L =
          derivWithin (mixed I_z Λ i j W · L) I_z (ς * x / r) := by
        unfold mixed; rw [Function.iterate_succ_apply']; rfl
      rw [hsuc, pow_succ]
      ring
    change mixed I Λ (i + 1) j g x L = _
    unfold mixed; rw [Function.iterate_succ_apply']
    exact heq_drv.derivWithin (uni_in x hx)

/-- Rescale `jetBounds 5 2` from `[-ℓ, ℓ] ×ˢ Λ` (`z = ς x / r`) back to the
physical inner strip `[-ℓ r, ℓ r] ×ˢ Λ`, picking up the exact `1 / r^(i - 2)` weights. -/
theorem jetBounds_rescale_inner {Λ : Set ℝ} {W : Plane → ℝ} {w : Wing} {r ℓ B_ext Llo Lhi : ℝ}
    (rp : 0 < r) (r1 : r ≤ 1) (ℓp : 0 < ℓ) (hL : Llo < Lhi) (hΛ : Λ = Icc Llo Lhi)
    (_hB0 : 0 ≤ B_ext)
    (jbW : jetBounds (Function.curry W) (Icc (-ℓ) ℓ) Λ 5 2 (fun _ => B_ext)) :
    jetBounds (fun x L => r^2 * W (outward w * x / r, L)) (Icc (-ℓ * r) (ℓ * r)) Λ 5 2
      (fun i => B_ext / r ^ (i - 2)) := by
  let I := Icc (-ℓ * r) (ℓ * r)
  let I_z := Icc (-ℓ) ℓ
  let ς := outward w
  have hsig : |ς| = 1 := outward_abs w
  have uni_in : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by nlinarith)
  have uni_Λ : UniqueDiffOn ℝ Λ := hΛ ▸ uniqueDiffOn_Icc hL
  have hmap : MapsTo (fun x => ς * x / r) I I_z := by
    intro x hx
    rw [mem_Icc] at hx ⊢
    have habsx : |x| ≤ ℓ * r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hdiv : |ς * x / r| ≤ ℓ := by
      rw [abs_div, abs_mul, hsig, one_mul, abs_of_pos rp]
      exact (div_le_iff₀ rp).mpr habsx
    exact abs_le.mp hdiv
  have hform := rescaled_mixed_formula (W := Function.curry W) rp hsig uni_in uni_Λ hmap jbW
  intro i hi j hj
  have hcm := (jbW i hi j hj).1
  have hmap_prod : MapsTo (fun p : Plane => (ς * p.1 / r, p.2)) (I ×ˢ Λ) (I_z ×ˢ Λ) :=
    fun p hp => ⟨hmap hp.1, hp.2⟩
  have hcont_m : ContinuousOn (fun p : Plane =>
      r^2 * (ς / r) ^ i * mixed I_z Λ i j (Function.curry W) (ς * p.1 / r) p.2) (I ×ˢ Λ) :=
    continuousOn_const.mul (hcm.comp (by fun_prop) hmap_prod)
  refine ⟨hcont_m.congr (fun p hp => hform i hi j hj p.1 hp.1 p.2 hp.2), ?_⟩
  intro x hx L hLmem
  change |mixed I Λ i j (fun x L => r^2 * Function.curry W (ς * x / r) L) x L| ≤ B_ext / r ^ (i - 2) ∧
    (i < 5 → DifferentiableWithinAt ℝ (mixed I Λ i j (fun x L => r^2 * Function.curry W (ς * x / r) L) · L) I x) ∧
    (i = 0 → j < 2 → DifferentiableWithinAt ℝ (mixed I Λ i j (fun x L => r^2 * Function.curry W (ς * x / r) L) x) Λ L)
  rw [hform i hi j hj x hx L hLmem]
  have hpt := (jbW i hi j hj).2 (ς * x / r) (hmap hx) L hLmem
  refine ⟨?_, fun ip => ?_, fun iz jq => ?_⟩
  · have h_abs : |r^2 * (ς / r) ^ i| ≤ 1 / r ^ (i - 2) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r), abs_pow, abs_div, hsig, abs_of_pos rp]
      by_cases i2 : 2 ≤ i
      · have e : (1 / r) ^ i = (1 / r) ^ (i - 2) * (1 / r) ^ 2 := by
          rw [← pow_add, show i - 2 + 2 = i by omega]
        rw [e]
        simp only [div_pow, one_pow]
        have heq : r^2 * ((1 / r ^ (i - 2)) * (1 / r^2)) = 1 / r ^ (i - 2) := by
          field_simp [rp.ne']
        exact heq.le
      · have i2' : i ≤ 2 := by omega
        have e : i - 2 = 0 := by omega
        rw [e, pow_zero, div_one, one_div, inv_pow, ← div_eq_mul_inv, div_le_one (pow_pos rp _)]
        exact pow_le_pow_of_le_one rp.le r1 i2'
    rw [abs_mul]
    calc |r^2 * (ς / r) ^ i| * |mixed I_z Λ i j (Function.curry W) (ς * x / r) L|
        ≤ (1 / r ^ (i - 2)) * B_ext := mul_le_mul h_abs hpt.1 (abs_nonneg _) (by positivity)
      _ = B_ext / r ^ (i - 2) := by ring
  · have hdiff : DifferentiableWithinAt ℝ (mixed I_z Λ i j (Function.curry W) · L) I_z (ς * x / r) :=
      hpt.2.1 ip
    have hlin : DifferentiableWithinAt ℝ (fun t : ℝ => ς * t / r) I x :=
      ((differentiableAt_id.const_mul ς).div_const r).differentiableWithinAt
    have hd : DifferentiableWithinAt ℝ (fun t : ℝ =>
        r^2 * (ς / r) ^ i * mixed I_z Λ i j (Function.curry W) (ς * t / r) L) I x :=
      (hdiff.comp x hlin hmap).const_mul (r^2 * (ς / r) ^ i)
    exact hd.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun t ht =>
      hform i hi j hj t ht L hLmem) (hform i hi j hj x hx L hLmem)
  · subst iz
    have hdiffL : DifferentiableWithinAt ℝ (mixed I_z Λ 0 j (Function.curry W) (ς * x / r)) Λ L :=
      hpt.2.2 rfl jq
    have hd : DifferentiableWithinAt ℝ (fun l : ℝ =>
        r^2 * (ς / r) ^ 0 * mixed I_z Λ 0 j (Function.curry W) (ς * x / r) l) Λ L :=
      hdiffL.const_mul (r^2 * (ς / r) ^ 0)
    exact hd.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun l hl =>
      hform 0 hi j hj x hx l hl) (hform 0 hi j hj x hx L hLmem)

end RescaleInner

section CentralExtensionTheorem

private def planeEmbedCLM : Plane →L[ℝ] RealArg :=
  (ContinuousLinearMap.id ℝ Plane).prod 0

private theorem planeEmbedCLM_norm : ‖planeEmbedCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simp [planeEmbedCLM])

private theorem hasFDerivAt_pairWithConstL (p : Plane) (L : ℝ) :
    HasFDerivAt (fun q : Plane => (q, L)) planeEmbedCLM p := by
  simpa only [planeEmbedCLM, id_def] using
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const L p)

private theorem continuousAt_zSlice (z y L : ℝ) :
    ContinuousAt (fun t : ℝ => (((t, y), L) : RealArg)) z :=
  (continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const

private theorem slope_and_rates_lipschitz {ρ : Radii} {J : Data ρ} {w : Wing}
    {r P_max M_F M_Ψ D₁ ℓ_enh Llo Lhi : ℝ}
    (hD1_nonneg : 0 ≤ D₁) (hMF_nonneg : 0 ≤ M_F) (hMΨ_nonneg : 0 ≤ M_Ψ) (hℓp : 0 < ℓ_enh)
    (rjets : ∀ p : RealArg, ‖p‖ ≤ P_max + 1 →
      JetBound (𝕜 := ℝ) 8 M_F (fun q : RealArg => NumericRoot.scaledRates J w r q.2 q.1) p ∧
      FiniteJetBound 8 M_Ψ (flooredSlope J w r) p)
    (hbox : ∀ z y L : ℝ, z ∈ Icc (-ℓ_enh) ℓ_enh → |y| ≤ D₁ + 1 → L ∈ Icc Llo Lhi →
      ‖((z, y), L)‖ ≤ P_max + 1) :
    (∀ z ∈ Icc (-ℓ_enh) ℓ_enh, ∀ y₁ y₂ : ℝ, |y₁| ≤ D₁ + 1 → |y₂| ≤ D₁ + 1 →
      ∀ L ∈ Icc Llo Lhi,
        |flooredSlope J w r ((z, y₁), L) - flooredSlope J w r ((z, y₂), L)| ≤ M_Ψ * |y₁ - y₂|) ∧
    (∀ z₁ z₂ : ℝ, z₁ ∈ Icc (-ℓ_enh) ℓ_enh → z₂ ∈ Icc (-ℓ_enh) ℓ_enh →
      ∀ y₁ y₂ : ℝ, |y₁| ≤ D₁ + 1 → |y₂| ≤ D₁ + 1 → ∀ L ∈ Icc Llo Lhi,
        |flooredSlope J w r ((z₁, y₁), L) - flooredSlope J w r ((z₂, y₂), L)| ≤
          M_Ψ * max |z₁ - z₂| |y₁ - y₂|) ∧
    (∀ z₁ z₂ : ℝ, z₁ ∈ Icc (-ℓ_enh) ℓ_enh → z₂ ∈ Icc (-ℓ_enh) ℓ_enh →
      ∀ y₁ y₂ : ℝ, |y₁| ≤ D₁ + 1 → |y₂| ≤ D₁ + 1 → ∀ L ∈ Icc Llo Lhi,
        ‖NumericRoot.scaledRates J w r L (z₁, y₁) - NumericRoot.scaledRates J w r L (z₂, y₂)‖ ≤
          M_F * max |z₁ - z₂| |y₁ - y₂|) := by
  let I_z := Icc (-ℓ_enh) ℓ_enh
  let I_y := Icc (-(D₁ + 1)) (D₁ + 1)
  let Λ := Icc Llo Lhi
  let B_zy := I_z ×ˢ I_y
  have uniZ : UniqueDiffOn ℝ I_z := uniqueDiffOn_Icc (by linarith [hℓp])
  have uniIy : UniqueDiffOn ℝ I_y := uniqueDiffOn_Icc (by linarith [hD1_nonneg])
  have uniB : UniqueDiffOn ℝ B_zy := uniZ.prod uniIy
  have convB : Convex ℝ B_zy := (convex_Icc (-ℓ_enh) ℓ_enh).prod (convex_Icc (-(D₁ + 1)) (D₁ + 1))
  refine ⟨?_, ?_, ?_⟩
  · intro z hz y₁ y₂ hy₁ hy₂ L hL
    let ψ : ℝ → ℝ := fun y => flooredSlope J w r ((z, y), L)
    have hdiff : ∀ y ∈ I_y, DifferentiableWithinAt ℝ ψ I_y y := by
      intro y hy
      have hy' : |y| ≤ D₁ + 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
      have hf := (rjets ((z, y), L) (hbox z y L hz hy' hL)).2.regular.differentiableAt (by decide)
      exact (hf.hasFDerivAt.comp_hasDerivAt y
        (((hasDerivAt_const y z).prodMk (hasDerivAt_id' y)).prodMk
          (hasDerivAt_const y L))).differentiableAt.differentiableWithinAt
    have hbd : ∀ y ∈ I_y, ‖derivWithin ψ I_y y‖ ≤ M_Ψ := by
      intro y hy
      have hy' : |y| ≤ D₁ + 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
      have fj := (rjets ((z, y), L) (hbox z y L hz hy' hL)).2
      have hd : HasDerivAt ψ (fderiv ℝ (flooredSlope J w r) ((z, y), L) ((0, 1), 0)) y := by
        have hm := (fj.regular.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt y
          (((hasDerivAt_const y z).prodMk (hasDerivAt_id' y)).prodMk (hasDerivAt_const y L))
        simpa only [Function.comp_def, ψ] using hm
      rw [hd.hasDerivWithinAt.derivWithin (uniIy y hy), Real.norm_eq_abs]
      have hn : ‖(((0 : ℝ), (1 : ℝ)), (0 : ℝ))‖ = 1 := by norm_num [Prod.norm_def]
      have hfd : ‖fderiv ℝ (flooredSlope J w r) ((z, y), L)‖ ≤ M_Ψ := by
        simpa only [norm_iteratedFDeriv_one] using fj.bound 1 (by decide)
      exact ((fderiv ℝ (flooredSlope J w r) ((z, y), L)).le_of_opNorm_le hfd ((0, 1), 0)).trans_eq
        (by rw [hn, mul_one])
    simpa only [Real.norm_eq_abs] using (convex_Icc (-(D₁ + 1)) (D₁ + 1)).norm_image_sub_le_of_norm_derivWithin_le
      hdiff hbd (abs_le.mp hy₂ : y₂ ∈ I_y) (abs_le.mp hy₁ : y₁ ∈ I_y)
  · intro z₁ z₂ hz₁ hz₂ y₁ y₂ hy₁ hy₂ L hL
    let F_zy : Plane → ℝ := fun p => flooredSlope J w r (p, L)
    have hdiff : ∀ p ∈ B_zy, DifferentiableWithinAt ℝ F_zy B_zy p := by
      intro p hp
      have hp2 : |p.2| ≤ D₁ + 1 := abs_le.mpr ⟨by linarith [hp.2.1], hp.2.2⟩
      have fj := (rjets (p, L) (hbox p.1 p.2 L hp.1 hp2 hL)).2
      have hd := (fj.regular.differentiableAt (by decide)).hasFDerivAt.comp p
        (hasFDerivAt_pairWithConstL p L)
      exact hd.differentiableAt.differentiableWithinAt
    have hlip_bd : ∀ p ∈ B_zy, ‖fderivWithin ℝ F_zy B_zy p‖ ≤ M_Ψ := by
      intro p hp
      have hp2 : |p.2| ≤ D₁ + 1 := abs_le.mpr ⟨by linarith [hp.2.1], hp.2.2⟩
      have fj := (rjets (p, L) (hbox p.1 p.2 L hp.1 hp2 hL)).2
      have hd : HasFDerivAt F_zy ((fderiv ℝ (flooredSlope J w r) (p, L)).comp planeEmbedCLM) p := by
        simpa only [F_zy, Function.comp_def] using
          (fj.regular.differentiableAt (by decide)).hasFDerivAt.comp p
            (hasFDerivAt_pairWithConstL p L)
      rw [hd.hasFDerivWithinAt.fderivWithin (uniB p hp)]
      have hfd : ‖fderiv ℝ (flooredSlope J w r) (p, L)‖ ≤ M_Ψ := by
        simpa only [norm_iteratedFDeriv_one] using fj.bound 1 (by decide)
      exact (ContinuousLinearMap.opNorm_comp_le ..).trans
        ((mul_le_mul hfd planeEmbedCLM_norm (norm_nonneg _) hMΨ_nonneg).trans_eq (mul_one M_Ψ))
    have hm := convB.norm_image_sub_le_of_norm_fderivWithin_le hdiff hlip_bd
      (show (z₂, y₂) ∈ B_zy from ⟨hz₂, abs_le.mp hy₂⟩)
      (show (z₁, y₁) ∈ B_zy from ⟨hz₁, abs_le.mp hy₁⟩)
    simpa only [Real.norm_eq_abs, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, F_zy] using hm
  · intro z₁ z₂ hz₁ hz₂ y₁ y₂ hy₁ hy₂ L hL
    let F_zy : Plane → Plane := fun p => NumericRoot.scaledRates J w r L p
    have hdiff : ∀ p ∈ B_zy, DifferentiableWithinAt ℝ F_zy B_zy p := by
      intro p hp
      have hp2 : |p.2| ≤ D₁ + 1 := abs_le.mpr ⟨by linarith [hp.2.1], hp.2.2⟩
      have fj := (rjets (p, L) (hbox p.1 p.2 L hp.1 hp2 hL)).1
      have hd := (fj.regular.differentiableAt (by decide)).hasFDerivAt.comp p
        (hasFDerivAt_pairWithConstL p L)
      exact hd.differentiableAt.differentiableWithinAt
    have hlip_bd : ∀ p ∈ B_zy, ‖fderivWithin ℝ F_zy B_zy p‖ ≤ M_F := by
      intro p hp
      have hp2 : |p.2| ≤ D₁ + 1 := abs_le.mpr ⟨by linarith [hp.2.1], hp.2.2⟩
      have fj := (rjets (p, L) (hbox p.1 p.2 L hp.1 hp2 hL)).1
      have hd : HasFDerivAt F_zy
          ((fderiv ℝ (fun q : RealArg => NumericRoot.scaledRates J w r q.2 q.1) (p, L)).comp
            planeEmbedCLM) p := by
        simpa only [F_zy, Function.comp_def] using
          (fj.regular.differentiableAt (by decide)).hasFDerivAt.comp p
            (hasFDerivAt_pairWithConstL p L)
      rw [hd.hasFDerivWithinAt.fderivWithin (uniB p hp)]
      have hfd : ‖fderiv ℝ (fun q : RealArg => NumericRoot.scaledRates J w r q.2 q.1) (p, L)‖ ≤ M_F := by
        simpa only [norm_iteratedFDeriv_one] using fj.bound 1 (by decide)
      exact (ContinuousLinearMap.opNorm_comp_le ..).trans
        ((mul_le_mul hfd planeEmbedCLM_norm (norm_nonneg _) hMF_nonneg).trans_eq (mul_one M_F))
    have hm := convB.norm_image_sub_le_of_norm_fderivWithin_le hdiff hlip_bd
      (show (z₂, y₂) ∈ B_zy from ⟨hz₂, abs_le.mp hy₂⟩)
      (show (z₁, y₁) ∈ B_zy from ⟨hz₁, abs_le.mp hy₁⟩)
    simpa only [Real.norm_eq_abs, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, F_zy] using hm

private theorem exit_time_full_interval {ℓ R_small R_big c : ℝ} {f : ℝ → ℝ}
    (hℓp : 0 < ℓ) (hR0 : 0 ≤ R_big) (hRlt : R_small < R_big)
    (hcont : ContinuousOn f (Icc (0 : ℝ) ℓ)) (h0 : f 0 = c)
    (hboot : ∀ τ ∈ Icc (0 : ℝ) ℓ, (∀ s ∈ Icc (0 : ℝ) τ, |f s - c| ≤ R_big) → |f τ - c| ≤ R_small) :
    ∀ s ∈ Icc (0 : ℝ) ℓ, |f s - c| ≤ R_big := by
  let E : Set ℝ := {t : ℝ | t ∈ Icc (0 : ℝ) ℓ ∧ ∀ s ∈ Icc (0 : ℝ) t, |f s - c| ≤ R_big}
  have h0E : (0 : ℝ) ∈ E := ⟨⟨le_rfl, hℓp.le⟩, fun s hs => by
    rw [show s = 0 by linarith [hs.1, hs.2], h0, sub_self, abs_zero]
    exact hR0⟩
  have hBdd : BddAbove E := ⟨ℓ, fun _ ht => ht.1.2⟩
  let τ : ℝ := sSup E
  have hτ_mem : τ ∈ Icc (0 : ℝ) ℓ :=
    ⟨le_csSup hBdd h0E, csSup_le ⟨0, h0E⟩ fun _ ht => ht.1.2⟩
  have hτ_bd : ∀ s ∈ Icc (0 : ℝ) τ, |f s - c| ≤ R_big := by
    intro s hs
    by_cases hsτ : s < τ
    · obtain ⟨t, htE, hst⟩ := (lt_csSup_iff hBdd ⟨0, h0E⟩).mp hsτ
      exact htE.2 s ⟨hs.1, hst.le⟩
    · have heq : s = τ := le_antisymm hs.2 (not_lt.mp hsτ)
      rw [heq]
      by_cases hτ0 : τ = 0
      · rw [hτ0, h0, sub_self, abs_zero]
        exact hR0
      · have hτ0' : 0 < τ := lt_of_le_of_ne hτ_mem.1 (Ne.symm hτ0)
        have hcl : τ ∈ closure (Ico (0 : ℝ) τ) := by
          rw [closure_Ico hτ0'.ne]
          exact ⟨hτ0'.le, le_rfl⟩
        have : NeBot (𝓝[Ico (0 : ℝ) τ] τ) := mem_closure_iff_nhdsWithin_neBot.mp hcl
        have hc := (hcont τ hτ_mem).mono (show Ico (0 : ℝ) τ ⊆ Icc (0 : ℝ) ℓ from
          fun y hy => ⟨hy.1, hy.2.le.trans hτ_mem.2⟩)
        have hbound : ∀ᶠ y in 𝓝[Ico (0 : ℝ) τ] τ, |f y - c| ≤ R_big := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          obtain ⟨t, htE, hyt⟩ := (lt_csSup_iff hBdd ⟨0, h0E⟩).mp hy.2
          exact htE.2 y ⟨hy.1, hyt.le⟩
        exact le_of_tendsto (hc.sub continuousAt_const.continuousWithinAt).abs hbound
  have hτ_eq : τ = ℓ := by
    by_contra hlt
    have hτ_lt : τ < ℓ := lt_of_le_of_ne hτ_mem.2 hlt
    have hτ_small : |f τ - c| ≤ R_small := hboot τ hτ_mem hτ_bd
    have hcont_at := (hcont τ hτ_mem).tendsto
    have hev : ∀ᶠ s in 𝓝[Icc (0 : ℝ) ℓ] τ, f s ∈ Metric.ball (f τ) (R_big - R_small) :=
      hcont_at (Metric.ball_mem_nhds (f τ) (sub_pos.mpr hRlt))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ₁, hδ₁p, hδ₁⟩ := hev
    let τ' : ℝ := min ℓ (τ + δ₁ / 2)
    have hτ'_ge : 0 ≤ τ' := le_min hℓp.le (by linarith [hτ_mem.1, hδ₁p])
    have hτ'E : τ' ∈ E := by
      refine ⟨⟨hτ'_ge, min_le_left ..⟩, fun s hs => ?_⟩
      by_cases hsτ : s ≤ τ
      · exact hτ_bd s ⟨hs.1, hsτ⟩
      · have hdist : dist s τ < δ₁ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [not_le.mp hsτ])]
          linarith [hs.2, min_le_right ℓ (τ + δ₁ / 2), hδ₁p]
        have hb' := hδ₁ hdist ⟨hs.1, hs.2.trans (min_le_left ..)⟩
        rw [Metric.mem_ball, Real.dist_eq] at hb'
        linarith [abs_sub_le (f s) (f τ) c, hb', hτ_small]
    have hle := le_csSup hBdd hτ'E
    linarith [lt_min hτ_lt (by linarith : τ < τ + δ₁ / 2), hle]
  intro s hs
  exact hτ_bd s ⟨hs.1, hs.2.trans_eq hτ_eq.symm⟩

private theorem euler_limit_solves_floored_ode {ρ : Radii} {J : Data ρ} {w : Wing}
    {r D₁ P_max M_F M_Ψ ℓ_enh Llo Lhi : ℝ}
    {W : Plane → ℝ} {W_seq : ℕ → ℕ → Plane → ℝ} {η_i : ℕ → ℝ → ℝ} {η₀ : ℝ → ℝ}
    (u : Ultrafilter ℕ) (ul : (u : Filter ℕ) ≤ atTop)
    (rp : 0 < r) (hMF_nonneg : 0 ≤ M_F) (hMΨ1 : 1 ≤ M_Ψ) (hℓp : 0 < ℓ_enh)
    (hℓ_step : ℓ_enh * M_Ψ ≤ 1 / 256) (hℓ_den : M_F * (1 + M_Ψ) * ℓ_enh ≤ 1 / 32)
    (hW_seq_def : ∀ i m q, W_seq i m q = eulerSeq J w r (i + 1) (fun p => η_i i p.2) m q)
    (rjets : ∀ p : RealArg, ‖p‖ ≤ P_max + 1 →
      JetBound (𝕜 := ℝ) 8 M_F (fun q : RealArg => NumericRoot.scaledRates J w r q.2 q.1) p ∧
      FiniteJetBound 8 M_Ψ (flooredSlope J w r) p)
    (hbox : ∀ z y L : ℝ, z ∈ Icc (-ℓ_enh) ℓ_enh → |y| ≤ D₁ + 1 → L ∈ Icc Llo Lhi →
      ‖((z, y), L)‖ ≤ P_max + 1)
    (hslope_lip : ∀ z ∈ Icc (-ℓ_enh) ℓ_enh, ∀ y₁ y₂ : ℝ, |y₁| ≤ D₁ + 1 → |y₂| ≤ D₁ + 1 →
      ∀ L ∈ Icc Llo Lhi,
        |flooredSlope J w r ((z, y₁), L) - flooredSlope J w r ((z, y₂), L)| ≤ M_Ψ * |y₁ - y₂|)
    (hslope_lip_zy : ∀ z₁ z₂ : ℝ, z₁ ∈ Icc (-ℓ_enh) ℓ_enh → z₂ ∈ Icc (-ℓ_enh) ℓ_enh →
      ∀ y₁ y₂ : ℝ, |y₁| ≤ D₁ + 1 → |y₂| ≤ D₁ + 1 → ∀ L ∈ Icc Llo Lhi,
        |flooredSlope J w r ((z₁, y₁), L) - flooredSlope J w r ((z₂, y₂), L)| ≤
          M_Ψ * max |z₁ - z₂| |y₁ - y₂|)
    (hrates_lip : ∀ z₁ z₂ : ℝ, z₁ ∈ Icc (-ℓ_enh) ℓ_enh → z₂ ∈ Icc (-ℓ_enh) ℓ_enh →
      ∀ y₁ y₂ : ℝ, |y₁| ≤ D₁ + 1 → |y₂| ≤ D₁ + 1 → ∀ L ∈ Icc Llo Lhi,
        ‖NumericRoot.scaledRates J w r L (z₁, y₁) - NumericRoot.scaledRates J w r L (z₂, y₂)‖ ≤
          M_F * max |z₁ - z₂| |y₁ - y₂|)
    (hη_bd : ∀ i : ℕ, ∀ L ∈ Icc Llo Lhi, |η_i i L| ≤ D₁)
    (hη₀_bd : ∀ L ∈ Icc Llo Lhi, |η₀ L| ≤ D₁)
    (hη_lim : ∀ L ∈ Icc Llo Lhi, Tendsto (fun i => η_i i L) (u : Filter ℕ) (𝓝 (η₀ L)))
    (hW_lim : ∀ p ∈ Icc (-ℓ_enh) ℓ_enh ×ˢ Icc Llo Lhi,
      Tendsto (fun i => W_seq i (i + 1) p) (u : Filter ℕ) (𝓝 (W p)))
    (h0_scaled_bd : ∀ L ∈ Icc Llo Lhi, 1 / 16 ≤ (NumericRoot.scaledRates J w r L (0, η₀ L)).1) :
    ∀ L ∈ Icc Llo Lhi,
      (∀ z ∈ Icc (-ℓ_enh) ℓ_enh, HasDerivWithinAt (fun t => W (t, L))
        (flooredSlope J w r ((z, W (z, L)), L)) (Icc (-ℓ_enh) ℓ_enh) z) ∧
      (∀ z ∈ Icc (-ℓ_enh) ℓ_enh, |W (z, L) - η₀ L| ≤ M_Ψ * |z| ∧
        1 / 32 ≤ (NumericRoot.scaledRates J w r L (z, W (z, L))).1) ∧
      W (0, L) = η₀ L := by
  let I_z : Set ℝ := Icc (-ℓ_enh) ℓ_enh
  let Λ : Set ℝ := Icc Llo Lhi
  have hℓ_M_half : ℓ_enh * M_Ψ ≤ 1 / 2 := hℓ_step.trans (by norm_num)
  have hℓ_half : ℓ_enh ≤ 1 / 2 := by nlinarith only [hℓ_M_half, hMΨ1, hℓp]
  have _rp : 0 < r := rp
  intro L hL
  have hη0_loc : |η₀ L| ≤ D₁ := hη₀_bd L hL
  let vf : ℝ → ℝ → ℝ := fun z y => flooredSlope J w r ((z, y), L)
  let M_Ψnn : ℝ≥0 := ⟨M_Ψ, zero_le_one.trans hMΨ1⟩
  have h0_mem : (0 : ℝ) ∈ I_z := ⟨by linarith [hℓp], hℓp.le⟩
  have hPL : IsPicardLindelof vf ⟨0, h0_mem⟩ (η₀ L) 1 0 M_Ψnn M_Ψnn := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      apply LipschitzOnWith.of_dist_le_mul
      intro y₁ hy₁ y₂ hy₂
      rw [Real.dist_eq, Real.dist_eq]
      have hy₁' : |y₁| ≤ D₁ + 1 := by
        have h1 := mem_closedBall_iff_norm.mp hy₁
        rw [Real.norm_eq_abs, NNReal.coe_one] at h1
        have hadd : |y₁| ≤ |y₁ - η₀ L| + |η₀ L| := by
          simpa [sub_add_cancel] using abs_add_le (y₁ - η₀ L) (η₀ L)
        linarith only [hadd, h1, hη0_loc]
      have hy₂' : |y₂| ≤ D₁ + 1 := by
        have h2 := mem_closedBall_iff_norm.mp hy₂
        rw [Real.norm_eq_abs, NNReal.coe_one] at h2
        have hadd : |y₂| ≤ |y₂ - η₀ L| + |η₀ L| := by
          simpa [sub_add_cancel] using abs_add_le (y₂ - η₀ L) (η₀ L)
        linarith only [hadd, h2, hη0_loc]
      exact hslope_lip z hz y₁ y₂ hy₁' hy₂' L hL
    · intro y hy
      have hy' : |y| ≤ D₁ + 1 := by
        have h1 := mem_closedBall_iff_norm.mp hy
        rw [Real.norm_eq_abs, NNReal.coe_one] at h1
        have hadd : |y| ≤ |y - η₀ L| + |η₀ L| := by
          simpa [sub_add_cancel] using abs_add_le (y - η₀ L) (η₀ L)
        linarith only [hadd, h1, hη0_loc]
      have hcont : ContinuousOn (fun z => vf z y) I_z := by
        intro z hz
        exact (ContinuousAt.comp (g := flooredSlope J w r) (f := fun t : ℝ => (((t, y), L) : RealArg))
          ((rjets ((z, y), L) (hbox z y L hz hy' hL)).2.regular.continuousAt)
          (continuousAt_zSlice z y L)).continuousWithinAt
      exact hcont
    · intro z hz y hy
      have hy' : |y| ≤ D₁ + 1 := by
        have h1 := mem_closedBall_iff_norm.mp hy
        rw [Real.norm_eq_abs, NNReal.coe_one] at h1
        have hadd : |y| ≤ |y - η₀ L| + |η₀ L| := by
          simpa [sub_add_cancel] using abs_add_le (y - η₀ L) (η₀ L)
        linarith only [hadd, h1, hη0_loc]
      rw [Real.norm_eq_abs]
      exact (rjets ((z, y), L) (hbox z y L hz hy' hL)).2.value
    · change (M_Ψ : ℝ) * max (ℓ_enh - 0) (0 - (-ℓ_enh)) ≤ ((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ)
      rw [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_one, NNReal.coe_zero, sub_zero]
      nlinarith [hℓ_M_half]
  obtain ⟨β, hβ0, hβdrv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (x := η₀ L) (mem_closedBall_self le_rfl)
  have hβ_bd_dir (σ : ℝ) (hσ : |σ| = 1) (hd_dir : ∀ t ∈ Icc (0 : ℝ) ℓ_enh,
      HasDerivWithinAt (fun s => β (σ * s)) (vf (σ * t) (β (σ * t)) * σ) (Icc (0 : ℝ) ℓ_enh) t) :
      ∀ z ∈ Icc (0 : ℝ) ℓ_enh, |β (σ * z) - η₀ L| ≤ M_Ψ * z := by
    have hβ_cont : ContinuousOn (fun s => β (σ * s)) (Icc (0 : ℝ) ℓ_enh) := fun t ht =>
      (hd_dir t ht).continuousWithinAt
    have h_slope_on : ∀ τ ∈ Icc (0 : ℝ) ℓ_enh,
        (∀ s ∈ Icc (0 : ℝ) τ, |β (σ * s) - η₀ L| ≤ 1) →
        ∀ s ∈ Icc (0 : ℝ) τ, |β (σ * s) - η₀ L| ≤ M_Ψ * s := by
      intro τ hτ hτ_bd s hs
      by_cases hs0 : s = 0
      · rw [hs0, mul_zero, mul_zero, hβ0, sub_self, abs_zero]
      · have hs0' : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        have huni : UniqueDiffOn ℝ (Icc (0 : ℝ) s) := uniqueDiffOn_Icc hs0'
        have hsub : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) ℓ_enh := fun y hy => ⟨hy.1, hy.2.trans (hs.2.trans hτ.2)⟩
        have hdiff : ∀ t ∈ Icc (0 : ℝ) s, DifferentiableWithinAt ℝ (fun y => β (σ * y)) (Icc (0 : ℝ) s) t :=
          fun t ht => (hd_dir t (hsub ht)).differentiableWithinAt.mono hsub
        have hderiv_bd : ∀ t ∈ Icc (0 : ℝ) s, ‖derivWithin (fun y => β (σ * y)) (Icc (0 : ℝ) s) t‖ ≤ M_Ψ := by
          intro t ht
          have htI : t ∈ Icc (0 : ℝ) τ := ⟨ht.1, ht.2.trans hs.2⟩
          have ht_val : |β (σ * t)| ≤ D₁ + 1 := by
            have h1 := hτ_bd t htI
            have hadd : |β (σ * t)| ≤ |β (σ * t) - η₀ L| + |η₀ L| := by
              simpa [sub_add_cancel] using abs_add_le (β (σ * t) - η₀ L) (η₀ L)
            linarith only [hadd, h1, hη0_loc]
          have ht_z : σ * t ∈ I_z := by
            apply abs_le.mp
            rw [abs_mul, hσ, one_mul, abs_of_nonneg ht.1]
            exact ht.2.trans (hs.2.trans hτ.2)
          have hd := (hd_dir t (hsub ht)).mono hsub
          rw [hd.derivWithin (huni t ht), Real.norm_eq_abs, abs_mul, hσ, mul_one]
          exact (rjets ((σ * t, β (σ * t)), L) (hbox (σ * t) (β (σ * t)) L ht_z ht_val hL)).2.value
        have hm := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_derivWithin_le hdiff hderiv_bd
          (⟨le_rfl, hs.1⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) s) ⟨hs.1, le_rfl⟩
        simpa [hβ0, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] using hm
    have h_full := exit_time_full_interval (R_small := 1 / 2) (R_big := 1)
      (f := fun s => β (σ * s)) (c := η₀ L)
      hℓp zero_le_one (by norm_num) hβ_cont (by simp [hβ0]) fun τ hτ hτ_bd =>
        (h_slope_on τ hτ hτ_bd τ ⟨hτ.1, le_rfl⟩).trans (by nlinarith [hℓ_M_half, hτ.2])
    exact h_slope_on ℓ_enh ⟨hℓp.le, le_rfl⟩ (by simpa only using h_full)
  have hβ_bd : ∀ z ∈ I_z, |β z - η₀ L| ≤ M_Ψ * |z| := by
    intro z hz
    by_cases hz0 : 0 ≤ z
    · have hb := hβ_bd_dir 1 (by norm_num) (fun t ht => by
        simpa only [one_mul, mul_one] using
          ((hβdrv t ⟨by linarith [ht.1], ht.2⟩).mono
            (show Icc 0 ℓ_enh ⊆ I_z from fun y hy => ⟨by linarith [hy.1], hy.2⟩)))
        z ⟨hz0, hz.2⟩
      simpa [abs_of_nonneg hz0] using hb
    · have hz' : 0 ≤ -z := by linarith
      have hb := hβ_bd_dir (-1) (by norm_num) (fun t ht => by
        have hm : MapsTo (fun s : ℝ => -1 * s) (Icc (0 : ℝ) ℓ_enh) I_z := fun s hs =>
          ⟨by linarith [hs.2], by linarith [hs.1, hℓp.le]⟩
        have hd_in : HasDerivWithinAt (fun s : ℝ => -1 * s) (-1) (Icc (0 : ℝ) ℓ_enh) t := by
          simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-1 : ℝ)).hasDerivWithinAt
        exact (hβdrv (-1 * t) (hm ht)).comp (h := fun s : ℝ => -1 * s) t hd_in hm)
        (-z) ⟨hz', by linarith [hz.1]⟩
      simpa [abs_of_neg (not_le.mp hz0)] using hb
  have hβ_abs (z : ℝ) (hz : z ∈ I_z) : |β z| ≤ D₁ + 1 := by
    have hza : |z| ≤ ℓ_enh := abs_le.mpr hz
    have hb : |β z - η₀ L| ≤ 1 := (hβ_bd z hz).trans (by
      calc M_Ψ * |z| ≤ M_Ψ * ℓ_enh := mul_le_mul_of_nonneg_left hza (by positivity)
        _ ≤ 1 := by linarith only [hℓ_M_half])
    have hadd : |β z| ≤ |β z - η₀ L| + |η₀ L| := by
      simpa [sub_add_cancel] using abs_add_le (β z - η₀ L) (η₀ L)
    linarith only [hadd, hb, hη0_loc]
  have hW_eq_β : ∀ z ∈ I_z, W (z, L) = β z := by
    intro z hz
    have hlim_Wi : Tendsto (fun i => W_seq i (i + 1) (z, L)) (u : Filter ℕ) (𝓝 (W (z, L))) :=
      hW_lim (z, L) ⟨hz, hL⟩
    have hlim_η : Tendsto (fun i => η_i i L) (u : Filter ℕ) (𝓝 (η₀ L)) := hη_lim L hL
    have h_one_over : Tendsto (fun i : ℕ => 1 / ((i + 1 : ℕ) : ℝ)) (u : Filter ℕ) (𝓝 0) :=
      ((tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).mono_left ul)
    let C_err := M_Ψ * (1 + M_Ψ) * ℓ_enh ^ 2
    have hC_err0 : 0 ≤ C_err := by positivity
    have hW_err : ∀ i : ℕ, |W_seq i (i + 1) (z, L) - β z| ≤
        Real.exp M_Ψ * (|η_i i L - η₀ L| + (C_err / ((i + 1 : ℕ) : ℝ)) / M_Ψ) := by
      intro i
      let N_s := i + 1
      have hN_s : 0 < N_s := Nat.succ_pos i
      have hN0 : (0 : ℝ) < (N_s : ℝ) := by exact_mod_cast hN_s
      let h_s : ℝ := 1 / (N_s : ℝ)
      have h_sp : 0 < h_s := by dsimp [h_s]; positivity
      let s_m (m : ℕ) : ℝ := ((m : ℝ) / (N_s : ℝ)) * z
      have hs_mem (m : ℕ) (hm : m ≤ N_s) : s_m m ∈ I_z := by
        have hm1 : 0 ≤ (m : ℝ) / (N_s : ℝ) := by positivity
        have hm2 : (m : ℝ) / (N_s : ℝ) ≤ 1 := (div_le_one hN0).mpr (by exact_mod_cast hm)
        apply abs_le.mp
        rw [abs_mul, abs_of_nonneg hm1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hm2).trans (abs_le.mpr hz)
      let err (m : ℕ) : ℝ := |W_seq i m (z, L) - β (s_m m)|
      have ind_W : ∀ k ≤ N_s, |W_seq i k (z, L)| ≤ D₁ + ((k : ℝ) / (N_s : ℝ)) * (1 / 2) := by
        intro k hk
        induction k with
        | zero =>
          rw [hW_seq_def]
          change |η_i i L| ≤ D₁ + ((0 : ℕ) : ℝ) / (N_s : ℝ) * (1 / 2)
          rw [Nat.cast_zero, zero_div, zero_mul, add_zero]
          exact hη_bd i L hL
        | succ k ihk =>
          have hk' := ihk (Nat.le_of_lt hk)
          have hk1 : (k : ℝ) / (N_s : ℝ) ≤ 1 := (div_le_one hN0).mpr (by exact_mod_cast (Nat.le_of_lt hk))
          have hWk : |W_seq i k (z, L)| ≤ D₁ + 1 := hk'.trans (by nlinarith)
          have hs_k : s_m k ∈ I_z := hs_mem k (Nat.le_of_lt hk)
          have hΨ_bd := (rjets ((s_m k, W_seq i k (z, L)), L)
            (hbox (s_m k) (W_seq i k (z, L)) L hs_k hWk hL)).2.value
          have hst : |z * flooredSlope J w r ((s_m k, W_seq i k (z, L)), L)| ≤ 1 / 2 := by
            rw [abs_mul]
            exact (mul_le_mul (abs_le.mpr hz) hΨ_bd (abs_nonneg _) hℓp.le).trans hℓ_M_half
          have hstep_w : W_seq i (k + 1) (z, L) =
              W_seq i k (z, L) + h_s * (z * flooredSlope J w r ((s_m k, W_seq i k (z, L)), L)) := by
            rw [hW_seq_def, hW_seq_def]
            rfl
          rw [hstep_w]
          have h1 : |h_s * (z * flooredSlope J w r ((s_m k, W_seq i k (z, L)), L))| ≤ h_s * (1 / 2) := by
            rw [abs_mul, abs_of_pos h_sp]
            exact mul_le_mul_of_nonneg_left hst h_sp.le
          have htri := (abs_add_le (W_seq i k (z, L))
            (h_s * (z * flooredSlope J w r ((s_m k, W_seq i k (z, L)), L)))).trans (add_le_add hk' h1)
          have heq_f : ((↑(k + 1) : ℝ) / (N_s : ℝ)) = (k : ℝ) / (N_s : ℝ) + h_s := by
            dsimp [h_s]; push_cast; ring
          rw [heq_f]
          linarith only [htri]
      have hstep_err : ∀ m < N_s,
          err (m + 1) ≤ (1 + h_s * M_Ψ) * err m + h_s * (C_err / (N_s : ℝ)) := by
        intro m hm
        have hmN : m ≤ N_s := Nat.le_of_lt hm
        have hs_m : s_m m ∈ I_z := hs_mem m hmN
        have hs_m1 : s_m (m + 1) ∈ I_z := hs_mem (m + 1) hm
        have hsub_s : s_m (m + 1) - s_m m = h_s * z := by
          dsimp [s_m, h_s]; push_cast; ring
        have hWm_bd : |W_seq i m (z, L)| ≤ D₁ + 1 :=
          (ind_W m hmN).trans (by
            have : (m : ℝ) / (N_s : ℝ) ≤ 1 := (div_le_one hN0).mpr (by exact_mod_cast hmN)
            nlinarith)
        have hslope_diff : |vf (s_m m) (W_seq i m (z, L)) - vf (s_m m) (β (s_m m))| ≤ M_Ψ * err m :=
          hslope_lip (s_m m) hs_m (W_seq i m (z, L)) (β (s_m m)) hWm_bd (hβ_abs _ hs_m) L hL
        have hrem_taylor : |β (s_m (m + 1)) - β (s_m m) - h_s * z * vf (s_m m) (β (s_m m))| ≤
            h_s * (C_err / (N_s : ℝ)) := by
          by_cases hz0 : z = 0
          · have heq : s_m (m + 1) = s_m m := by simp [s_m, hz0]
            rw [heq, hz0, mul_zero, zero_mul, sub_self, sub_zero, abs_zero]
            positivity
          · have hne : s_m m ≠ s_m (m + 1) := by
              intro he
              have hdiff0 : h_s * z = 0 := by rw [← hsub_s, he, sub_self]
              exact hz0 ((mul_eq_zero.mp hdiff0).resolve_left h_sp.ne')
            have hu_sub : uIcc (s_m m) (s_m (m + 1)) ⊆ I_z := uIcc_subset_Icc hs_m hs_m1
            let rem_fn : ℝ → ℝ := fun t => β t - β (s_m m) - (t - s_m m) * vf (s_m m) (β (s_m m))
            have hrem_diff : ∀ t ∈ uIcc (s_m m) (s_m (m + 1)),
                DifferentiableWithinAt ℝ rem_fn (uIcc (s_m m) (s_m (m + 1))) t := by
              intro t ht
              have hbt := (hβdrv t (hu_sub ht)).differentiableWithinAt.mono hu_sub
              exact (hbt.sub (differentiableAt_const _).differentiableWithinAt).sub
                (((differentiableAt_id.sub (differentiableAt_const _)).mul_const _).differentiableWithinAt)
            have huni : UniqueDiffOn ℝ (uIcc (s_m m) (s_m (m + 1))) := by
              rcases lt_or_gt_of_ne hne with h1 | h2
              · simpa [uIcc_of_lt h1] using uniqueDiffOn_Icc h1
              · simpa [uIcc_of_gt h2] using uniqueDiffOn_Icc h2
            have hrem_drv_bd : ∀ t ∈ uIcc (s_m m) (s_m (m + 1)),
                ‖derivWithin rem_fn (uIcc (s_m m) (s_m (m + 1))) t‖ ≤
                  M_Ψ * (1 + M_Ψ) * ℓ_enh / (N_s : ℝ) := by
              intro t ht
              have hdt : HasDerivWithinAt rem_fn (vf t (β t) - vf (s_m m) (β (s_m m)))
                  (uIcc (s_m m) (s_m (m + 1))) t := by
                have hbt := (hβdrv t (hu_sub ht)).mono hu_sub
                have hlt : HasDerivWithinAt (fun y : ℝ => (y - s_m m) * vf (s_m m) (β (s_m m)))
                    (vf (s_m m) (β (s_m m))) (uIcc (s_m m) (s_m (m + 1))) t := by
                  simpa using (((hasDerivAt_id' t).sub_const (s_m m)).mul_const
                    (vf (s_m m) (β (s_m m)))).hasDerivWithinAt
                change HasDerivWithinAt
                  (fun y : ℝ => (β y - β (s_m m)) - (y - s_m m) * vf (s_m m) (β (s_m m)))
                  (vf t (β t) - vf (s_m m) (β (s_m m))) (uIcc (s_m m) (s_m (m + 1))) t
                exact (hbt.sub_const (β (s_m m))).sub hlt
              rw [hdt.derivWithin (huni t ht), Real.norm_eq_abs]
              have h_ts : |t - s_m m| ≤ h_s * |z| := by
                have h1 := abs_sub_left_of_mem_uIcc ht
                rw [hsub_s, abs_mul, abs_of_pos h_sp] at h1
                exact h1
              have h_β_diff : |β t - β (s_m m)| ≤ M_Ψ * |t - s_m m| := by
                have hsub_t : uIcc (s_m m) t ⊆ I_z := uIcc_subset_Icc hs_m (hu_sub ht)
                by_cases hteq : t = s_m m
                · rw [hteq, sub_self, sub_self, abs_zero, mul_zero]
                · have huni_t : UniqueDiffOn ℝ (uIcc (s_m m) t) := by
                    rcases lt_or_gt_of_ne (Ne.symm hteq) with h1 | h2
                    · simpa [uIcc_of_lt h1] using uniqueDiffOn_Icc h1
                    · simpa [uIcc_of_gt h2] using uniqueDiffOn_Icc h2
                  have hmd := (convex_uIcc (s_m m) t).norm_image_sub_le_of_norm_derivWithin_le
                    (fun y hy => (hβdrv y (hsub_t hy)).differentiableWithinAt.mono hsub_t)
                    (fun y hy => by
                      have hyz := hsub_t hy
                      have hdy := (hβdrv y hyz).mono hsub_t
                      rw [hdy.derivWithin (huni_t y hy), Real.norm_eq_abs]
                      exact (rjets ((y, β y), L) (hbox y (β y) L hyz (hβ_abs y hyz) hL)).2.value)
                    left_mem_uIcc right_mem_uIcc
                  simpa only [Real.norm_eq_abs] using hmd
              have hlip := hslope_lip_zy t (s_m m) (hu_sub ht) hs_m (β t) (β (s_m m))
                (hβ_abs t (hu_sub ht)) (hβ_abs _ hs_m) L hL
              have h_sℓ : 0 ≤ h_s * ℓ_enh := mul_nonneg h_sp.le hℓp.le
              have hmax : max |t - s_m m| |β t - β (s_m m)| ≤ (1 + M_Ψ) * (h_s * ℓ_enh) := by
                have h_ts' : |t - s_m m| ≤ h_s * ℓ_enh :=
                  h_ts.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hz) h_sp.le)
                refine max_le (h_ts'.trans (by nlinarith [hMΨ1, h_sℓ])) ?_
                calc |β t - β (s_m m)| ≤ M_Ψ * |t - s_m m| := h_β_diff
                  _ ≤ M_Ψ * (h_s * ℓ_enh) := mul_le_mul_of_nonneg_left h_ts' (by positivity)
                  _ ≤ (1 + M_Ψ) * (h_s * ℓ_enh) := by nlinarith [h_sℓ]
              exact hlip.trans ((mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq (by
                dsimp [h_s]; ring))
            have hmvt := (convex_uIcc (s_m m) (s_m (m + 1))).norm_image_sub_le_of_norm_derivWithin_le
              hrem_diff hrem_drv_bd left_mem_uIcc right_mem_uIcc
            have hrem0 : rem_fn (s_m m) = 0 := by simp [rem_fn]
            have hrem1 : rem_fn (s_m (m + 1)) = β (s_m (m + 1)) - β (s_m m) - h_s * z * vf (s_m m) (β (s_m m)) := by
              simp only [rem_fn, hsub_s]
            rw [hrem0, sub_zero, hrem1] at hmvt
            simp only [Real.norm_eq_abs, hsub_s, abs_mul, abs_of_pos h_sp] at hmvt
            exact hmvt.trans (by
              have hz' := abs_le.mpr hz
              calc M_Ψ * (1 + M_Ψ) * ℓ_enh / (N_s : ℝ) * (h_s * |z|)
                  ≤ M_Ψ * (1 + M_Ψ) * ℓ_enh / (N_s : ℝ) * (h_s * ℓ_enh) := by gcongr
                _ = h_s * (C_err / (N_s : ℝ)) := by dsimp [C_err, h_s]; ring)
        have hstep_id : W_seq i (m + 1) (z, L) - β (s_m (m + 1)) =
            (W_seq i m (z, L) - β (s_m m)) +
              h_s * z * (vf (s_m m) (W_seq i m (z, L)) - vf (s_m m) (β (s_m m))) -
              (β (s_m (m + 1)) - β (s_m m) - h_s * z * vf (s_m m) (β (s_m m))) := by
          have hstep_w : W_seq i (m + 1) (z, L) = W_seq i m (z, L) + h_s * (z * vf (s_m m) (W_seq i m (z, L))) := by
            rw [hW_seq_def, hW_seq_def]
            rfl
          rw [hstep_w]
          ring
        change |W_seq i (m + 1) (z, L) - β (s_m (m + 1))| ≤ _
        rw [hstep_id]
        have h_diff_bd : |h_s * z * (vf (s_m m) (W_seq i m (z, L)) - vf (s_m m) (β (s_m m)))| ≤
            h_s * |z| * (M_Ψ * err m) := by
          rw [abs_mul, abs_mul, abs_of_pos h_sp]
          exact mul_le_mul_of_nonneg_left hslope_diff (mul_nonneg h_sp.le (abs_nonneg z))
        have htri1 : |W_seq i m (z, L) - β (s_m m) +
            h_s * z * (vf (s_m m) (W_seq i m (z, L)) - vf (s_m m) (β (s_m m))) -
            (β (s_m (m + 1)) - β (s_m m) - h_s * z * vf (s_m m) (β (s_m m)))| ≤
            err m + h_s * |z| * (M_Ψ * err m) + h_s * (C_err / (N_s : ℝ)) :=
          (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl h_diff_bd)) hrem_taylor)
        have htri2 : err m + h_s * |z| * (M_Ψ * err m) ≤ (1 + h_s * M_Ψ) * err m := by
          have hz1 : |z| ≤ 1 := (abs_le.mpr hz).trans hℓ_half |>.trans (by norm_num)
          have h1 : h_s * |z| * (M_Ψ * err m) ≤ h_s * M_Ψ * err m := by
            have : 0 ≤ h_s * (M_Ψ * err m) := by dsimp [err]; positivity
            nlinarith
          linarith only [h1]
        linarith only [htri1, htri2]
      have hgron := discrete_linear_gronwall (a := err) hN_s (by positivity : 0 < M_Ψ)
        (by positivity : 0 ≤ C_err / (N_s : ℝ)) (fun _ _ => abs_nonneg _)
        (by simpa only [h_s] using hstep_err) N_s le_rfl
      have hsN : s_m N_s = z := by dsimp [s_m]; rw [div_self hN0.ne', one_mul]
      have heq_0 : err 0 = |η_i i L - η₀ L| := by
        dsimp [err]
        rw [hW_seq_def]
        simp [s_m, hβ0, eulerSeq]
      simpa only [err, hsN, heq_0] using hgron
    have h_rhs_lim : Tendsto (fun i : ℕ => Real.exp M_Ψ * (|η_i i L - η₀ L| +
        (C_err / ((i + 1 : ℕ) : ℝ)) / M_Ψ)) (u : Filter ℕ) (𝓝 0) := by
      have h1 : Tendsto (fun i => |η_i i L - η₀ L|) (u : Filter ℕ) (𝓝 0) := by
        simpa using (hlim_η.sub_const (η₀ L)).abs
      have h2 : Tendsto (fun i : ℕ => (C_err / ((i + 1 : ℕ) : ℝ)) / M_Ψ) (u : Filter ℕ) (𝓝 0) := by
        have h := ((h_one_over.const_mul C_err).div_const M_Ψ)
        simpa [div_eq_mul_inv, mul_comm, mul_assoc] using h
      simpa using (h1.add h2).const_mul (Real.exp M_Ψ)
    exact eq_of_sub_eq_zero (abs_eq_zero.mp (tendsto_nhds_unique (hlim_Wi.sub_const (β z)).abs
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs_lim
        (fun _ => abs_nonneg _) hW_err)))
  have hW_abs : ∀ z ∈ I_z, |W (z, L) - η₀ L| ≤ M_Ψ * |z| := fun z hz => by
    rw [hW_eq_β z hz]; exact hβ_bd z hz
  have hW_den : ∀ z ∈ I_z, 1 / 32 ≤ (NumericRoot.scaledRates J w r L (z, W (z, L))).1 := by
    intro z hz
    have h0_scaled := h0_scaled_bd L hL
    have hW_y : |W (z, L)| ≤ D₁ + 1 := by rw [hW_eq_β z hz]; exact hβ_abs z hz
    have hlip := hrates_lip z 0 hz h0_mem (W (z, L)) (η₀ L) hW_y (by linarith [hη0_loc]) L hL
    have h_fst : |(NumericRoot.scaledRates J w r L (z, W (z, L))).1 -
        (NumericRoot.scaledRates J w r L (0, η₀ L)).1| ≤
        M_F * max |z| |W (z, L) - η₀ L| :=
      (norm_fst_le _).trans (by simpa only [sub_zero] using hlip)
    have hmax : max |z| |W (z, L) - η₀ L| ≤ (1 + M_Ψ) * ℓ_enh := by
      have hza : |z| ≤ ℓ_enh := abs_le.mpr hz
      refine max_le (hza.trans (by nlinarith [hMΨ1, hℓp])) ?_
      calc |W (z, L) - η₀ L| ≤ M_Ψ * |z| := hW_abs z hz
        _ ≤ M_Ψ * ℓ_enh := mul_le_mul_of_nonneg_left hza (zero_le_one.trans hMΨ1)
        _ ≤ (1 + M_Ψ) * ℓ_enh := by nlinarith [hℓp]
    have hdiff : |(NumericRoot.scaledRates J w r L (z, W (z, L))).1 -
        (NumericRoot.scaledRates J w r L (0, η₀ L)).1| ≤ 1 / 32 :=
      h_fst.trans ((mul_le_mul_of_nonneg_left hmax hMF_nonneg).trans (by linarith [hℓ_den]))
    linarith [abs_sub_le_iff.mp hdiff, h0_scaled]
  refine ⟨fun z hz => ?_, fun z hz => ⟨hW_abs z hz, hW_den z hz⟩, by rw [hW_eq_β 0 h0_mem, hβ0]⟩
  have hdrv := hβdrv z hz
  refine hdrv.congr (fun t ht => hW_eq_β t ht) (hW_eq_β z hz) |>.congr_deriv ?_
  simp [vf, hW_eq_β z hz]

private theorem bridge_identifies_central_sheet {ρ : Radii} {J : Data ρ} {U : Uniform} {w : Wing}
    {d r D₁ P M_Ψ ℓ_enh : ℝ} {g W : Plane → ℝ} {η₀ : ℝ → ℝ}
    (valid : U.valid) (rp : 0 < r) (hMΨ1 : 1 ≤ M_Ψ) (hℓp : 0 < ℓ_enh)
    (hℓ_step : ℓ_enh * M_Ψ ≤ 1 / 256) (hℓ_rad : ℓ_enh * r ≤ U.δ / 2)
    (hη₀_def : ∀ L, η₀ L = g (0, L) / r^2)
    (hη₀_bd : ∀ L ∈ Icc U.Llo U.Lhi, |η₀ L| ≤ D₁)
    (hslope_lip : ∀ z ∈ Icc (-ℓ_enh) ℓ_enh, ∀ y₁ y₂ : ℝ, |y₁| ≤ D₁ + 1 → |y₂| ≤ D₁ + 1 →
      ∀ L ∈ Icc U.Llo U.Lhi,
        |flooredSlope J w r ((z, y₁), L) - flooredSlope J w r ((z, y₂), L)| ≤ M_Ψ * |y₁ - y₂|)
    (hW_reg : ContDiffOn ℝ 6 W (Icc (-ℓ_enh) ℓ_enh ×ˢ Icc U.Llo U.Lhi))
    (hW_ode : ∀ L ∈ Icc U.Llo U.Lhi,
      (∀ z ∈ Icc (-ℓ_enh) ℓ_enh, HasDerivWithinAt (fun t => W (t, L))
        (flooredSlope J w r ((z, W (z, L)), L)) (Icc (-ℓ_enh) ℓ_enh) z) ∧
      (∀ z ∈ Icc (-ℓ_enh) ℓ_enh, |W (z, L) - η₀ L| ≤ M_Ψ * |z| ∧
        1 / 32 ≤ (NumericRoot.scaledRates J w r L (z, W (z, L))).1) ∧
      W (0, L) = η₀ L)
    (hbridge5 : jetBounds (Function.curry g) (bridge U.δ w) (Icc U.Llo U.Lhi) 5 2
      (fun i => (P + D₁) / r ^ (i - 2)))
    (hlawAll : ∀ x ∈ collar U.δ w ∪ bridge U.δ w, ∀ L ∈ Icc U.Llo U.Lhi,
      ‖(x, g (x, L))‖ ≤ 3 * d / 8 ∧
        let v := parts J (r^2) (r^2 * L) (x, g (x, L))
        r^2 * v.2 = derivWithin (fun t => g (t, L)) (collar U.δ w ∪ bridge U.δ w) x * v.1 ∧
          v.1 ∈ Icc (r^2 / 16) (3 * r^2))
    (hg_diff_all : ∀ x ∈ collar U.δ w ∪ bridge U.δ w, ∀ L ∈ Icc U.Llo U.Lhi,
      DifferentiableWithinAt ℝ (fun t => g (t, L)) (collar U.δ w ∪ bridge U.δ w) x) :
    ∀ L ∈ Icc U.Llo U.Lhi, ∀ z ∈ Icc 0 ℓ_enh, g (outward w * r * z, L) = r^2 * W (z, L) := by
  let I_z : Set ℝ := Icc (-ℓ_enh) ℓ_enh
  intro L hL
  let β : ℝ → ℝ := fun z => g (outward w * r * z, L) / r^2
  have hβ0 : β 0 = η₀ L := by simp [β, hη₀_def]
  have hβ_cont : ContinuousOn β (Icc (0 : ℝ) ℓ_enh) := by
    have hmap_cont : ContinuousOn (fun t : ℝ => (outward w * r * t, L)) (Icc (0 : ℝ) ℓ_enh) :=
      ((continuous_const.mul continuous_id).prodMk continuous_const).continuousOn
    have hmaps : MapsTo (fun t : ℝ => (outward w * r * t, L)) (Icc (0 : ℝ) ℓ_enh)
        (bridge U.δ w ×ˢ Icc U.Llo U.Lhi) := by
      intro t ht
      have htr : r * t ≤ U.δ / 2 := (mul_le_mul_of_nonneg_left ht.2 rp.le).trans (by linarith [hℓ_rad])
      have ht_br : outward w * r * t ∈ bridge U.δ w := by
        cases w <;> simp only [bridge, outward, mem_Icc]
        · exact ⟨by linarith [htr, valid.1], by nlinarith [ht.1, rp]⟩
        · exact ⟨by nlinarith [ht.1, rp], by linarith [htr, valid.1]⟩
      exact ⟨ht_br, hL⟩
    have hg_cont := (hbridge5 0 (by decide) 0 (by decide)).1.comp hmap_cont hmaps
    exact hg_cont.div_const (r^2)
  have hβ_drv : ∀ z ∈ Icc (0 : ℝ) ℓ_enh,
      HasDerivWithinAt β (flooredSlope J w r ((z, β z), L)) (Icc (0 : ℝ) ℓ_enh) z := by
    intro z hz
    have hxr : r * z ≤ U.δ / 2 := (mul_le_mul_of_nonneg_left hz.2 rp.le).trans (by linarith [hℓ_rad])
    have hx_br : outward w * r * z ∈ bridge U.δ w := by
      cases w <;> simp only [bridge, outward, mem_Icc]
      · exact ⟨by linarith [hxr, valid.1], by nlinarith [hz.1, rp]⟩
      · exact ⟨by nlinarith [hz.1, rp], by linarith [hxr, valid.1]⟩
    have hmap : MapsTo (fun t : ℝ => outward w * r * t) (Icc (0 : ℝ) ℓ_enh) (bridge U.δ w) := by
      intro t ht
      have htr : r * t ≤ U.δ / 2 := (mul_le_mul_of_nonneg_left ht.2 rp.le).trans (by linarith [hℓ_rad])
      cases w <;> simp only [bridge, outward, mem_Icc]
      · exact ⟨by linarith [htr, valid.1], by nlinarith [ht.1, rp]⟩
      · exact ⟨by nlinarith [ht.1, rp], by linarith [htr, valid.1]⟩
    have hdg := (hbridge5 0 (by decide) 0 (by decide)).2 (outward w * r * z) hx_br L hL |>.2.1 (by decide)
    change DifferentiableWithinAt ℝ (fun t => g (t, L)) (bridge U.δ w) (outward w * r * z) at hdg
    have hlin : HasDerivWithinAt (fun t : ℝ => outward w * r * t) (outward w * r) (Icc (0 : ℝ) ℓ_enh) z := by
      simpa using ((hasDerivAt_id' z).const_mul (outward w * r)).hasDerivWithinAt
    have hcomp := (hdg.hasDerivWithinAt.comp z hlin hmap).div_const (r^2)
    have hlaw := (hlawAll (outward w * r * z) (Or.inr hx_br) L hL).2
    have hdg_eq : derivWithin (fun t => g (t, L)) (bridge U.δ w) (outward w * r * z) =
        derivWithin (fun t => g (t, L)) (collar U.δ w ∪ bridge U.δ w) (outward w * r * z) :=
      ((hg_diff_all _ (Or.inr hx_br) L hL).hasDerivWithinAt.mono subset_union_right).derivWithin
        (bridge_unique valid.1 w _ hx_br)
    have hnz : (parts J (r^2) (r^2 * L) (outward w * r * z, g (outward w * r * z, L))).1 ≠ 0 := by
      linarith [hlaw.2.1, sq_pos_of_pos rp]
    have hf_ge : 1 / 32 ≤ (NumericRoot.scaledRates J w r L (z, β z)).1 := by
      have hsc : (NumericRoot.scaledRates J w r L (z, β z)).1 =
          (parts J (r^2) (r^2 * L) (outward w * r * z, g (outward w * r * z, L))).1 / r^2 := by
        simp only [NumericRoot.scaledRates, rateRead_apply, scaledState_apply, physicalChart_apply,
          physicalRates, β]
        rw [mul_div_cancel₀ _ (sq_pos_of_pos rp).ne', show outward w * (r * z) = outward w * r * z by ring]
      rw [hsc, le_div_iff₀ (sq_pos_of_pos rp)]
      linarith [hlaw.2.1, sq_nonneg r]
    have hslope_eq : derivWithin (fun t => g (t, L)) (bridge U.δ w) (outward w * r * z) * (outward w * r) / r^2 =
        flooredSlope J w r ((z, β z), L) := by
      rw [hdg_eq, flooredSlope_eq_of_ge J w r ((z, β z), L) hf_ge]
      have hd_val := eq_div_of_mul_eq hnz hlaw.1.symm
      rw [hd_val]
      have hsc1 : (NumericRoot.scaledRates J w r L (z, β z)).1 =
          (parts J (r^2) (r^2 * L) (outward w * r * z, g (outward w * r * z, L))).1 / r^2 := by
        simp only [NumericRoot.scaledRates, rateRead_apply, scaledState_apply, physicalChart_apply,
          physicalRates, β]
        rw [mul_div_cancel₀ _ (sq_pos_of_pos rp).ne', show outward w * (r * z) = outward w * r * z by ring]
      have hsc2 : (NumericRoot.scaledRates J w r L (z, β z)).2 =
          outward w * (parts J (r^2) (r^2 * L) (outward w * r * z, g (outward w * r * z, L))).2 / r := by
        simp only [NumericRoot.scaledRates, rateRead_apply, scaledState_apply, physicalChart_apply,
          physicalRates, β]
        rw [mul_div_cancel₀ _ (sq_pos_of_pos rp).ne', show outward w * (r * z) = outward w * r * z by ring]
      rw [hsc1, hsc2]
      cases w <;> simp only [outward] <;> field_simp [rp.ne']
    exact hcomp.congr_deriv hslope_eq
  have hτ_uniq : ∀ τ ∈ Icc (0 : ℝ) ℓ_enh,
      (∀ s ∈ Icc (0 : ℝ) τ, |β s - η₀ L| ≤ 1 / 2) → EqOn β (fun z => W (z, L)) (Icc 0 τ) := by
    intro τ hτ_mem hτ_bd
    by_cases hτ0 : τ = 0
    · intro s hs
      dsimp only
      rw [show s = 0 by linarith [hs.1, hs.2, hτ0], hβ0, (hW_ode L hL).2.2]
    · let M_Ψnn : ℝ≥0 := ⟨M_Ψ, zero_le_one.trans hMΨ1⟩
      apply ODE_solution_unique_of_mem_Icc_right (v := fun z y => flooredSlope J w r ((z, y), L))
        (s := fun _ => Icc (-(D₁ + 1)) (D₁ + 1)) (K := M_Ψnn)
      · intro t ht
        apply LipschitzOnWith.of_dist_le_mul
        intro y₁ hy₁ y₂ hy₂
        rw [Real.dist_eq, Real.dist_eq]
        exact hslope_lip t ⟨by linarith [ht.1, hℓp], ht.2.le.trans hτ_mem.2⟩
          y₁ y₂ (abs_le.mpr hy₁) (abs_le.mpr hy₂) L hL
      · exact hβ_cont.mono fun t ht => ⟨ht.1, ht.2.trans hτ_mem.2⟩
      · intro t ht
        have ht' : t ∈ Icc (0 : ℝ) ℓ_enh := ⟨ht.1, ht.2.le.trans hτ_mem.2⟩
        exact (hβ_drv t ht').mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2.trans_le hτ_mem.2⟩)
      · intro t ht
        have h1 := hτ_bd t ⟨ht.1, ht.2.le⟩
        have hadd : |β t| ≤ |β t - η₀ L| + |η₀ L| := by
          simpa [sub_add_cancel] using abs_add_le (β t - η₀ L) (η₀ L)
        exact abs_le.mp (by linarith only [hadd, h1, hη₀_bd L hL])
      · exact (hW_reg.continuousOn).comp (continuous_id.prodMk continuous_const).continuousOn
          (fun t ht => ⟨⟨by linarith [ht.1, hℓp], ht.2.trans hτ_mem.2⟩, hL⟩)
      · intro t ht
        have htz : t ∈ I_z := ⟨by linarith [ht.1, hℓp], ht.2.le.trans hτ_mem.2⟩
        have hd := (hW_ode L hL).1 t htz
        exact hd.mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ⟨by linarith [ht.1, hℓp], ht.2.trans_le hτ_mem.2⟩)
      · intro t ht
        have htz : t ∈ I_z := ⟨by linarith [ht.1, hℓp], ht.2.le.trans hτ_mem.2⟩
        have h1 := ((hW_ode L hL).2.1 t htz).1
        have hta : |t| ≤ ℓ_enh := abs_le.mpr htz
        have h2 : |W (t, L) - η₀ L| ≤ 1 / 2 := h1.trans (by
          calc M_Ψ * |t| ≤ M_Ψ * ℓ_enh := mul_le_mul_of_nonneg_left hta (zero_le_one.trans hMΨ1)
            _ ≤ 1 / 2 := by linarith only [hℓ_step])
        have hadd : |W (t, L)| ≤ |W (t, L) - η₀ L| + |η₀ L| := by
          simpa [sub_add_cancel] using abs_add_le (W (t, L) - η₀ L) (η₀ L)
        exact abs_le.mp (by linarith only [hadd, h2, hη₀_bd L hL])
      · rw [hβ0, (hW_ode L hL).2.2]
  have h_full := exit_time_full_interval (R_small := 1 / 4) (R_big := 1 / 2)
    (f := β) (c := η₀ L) hℓp (by norm_num) (by norm_num)
    hβ_cont hβ0 fun τ hτ hτ_bd => by
      rw [hτ_uniq τ hτ hτ_bd ⟨hτ.1, le_rfl⟩]
      have htz : τ ∈ I_z := ⟨by linarith [hτ.1, hℓp], hτ.2⟩
      have hta : |τ| ≤ ℓ_enh := abs_le.mpr htz
      have h1 := ((hW_ode L hL).2.1 τ htz).1
      calc |W (τ, L) - η₀ L| ≤ M_Ψ * |τ| := h1
        _ ≤ M_Ψ * ℓ_enh := mul_le_mul_of_nonneg_left hta (zero_le_one.trans hMΨ1)
        _ ≤ 1 / 4 := by linarith only [hℓ_step]
  have h_uniq := hτ_uniq ℓ_enh ⟨hℓp.le, le_rfl⟩ h_full
  intro z hz
  have huniq := h_uniq hz
  change g (outward w * r * z, L) / r^2 = W (z, L) at huniq
  exact ((div_eq_iff (sq_pos_of_pos rp).ne').mp huniq).trans (mul_comm _ _)

/-- Construct the extended central sheet `W` across `z = 0` on `[-ℓ_enh, ℓ_enh] ×ˢ Λ`
with `jetBounds 5 2` (`fun _ => B_ext`), prove `W(z, L) = g(ς r z, L) / r^2` on the
overlap `[0, ℓ_enh]`, and glue `v` on the extended domain of `StatementA.enhanced`. -/
theorem enhanced_bridge_extension {ρ : Radii} {n : ℕ}
    {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
    {d r A E M W_s C K Q ℓ_s B D P P_max M_F M_Ψ M_Φ : ℝ}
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
    (small : ∀ i, U.driftHi * h i * r^2 < U.δ / 8)
    (curve : ∀ x, |x| < 3 * U.δ → JetBound (𝕜 := ℝ) 7 P φ x)
    (seed : ∀ i, HighBridgeSeed T J φ U w d r (h i) A E M W_s C K Q ℓ_s B (S i) (e i) (a i) (N i) (y i))
    (jets : ∀ i, ∀ L ∈ Icc U.Llo U.Lhi, ∀ t ∈ Icc (3 * U.δ / 4) (a i L), ∀ k ≤ N i L + 1,
      let q := scaledPhase T J φ w d r (h i) (S i) k
      ∃ c : TargetChart q (t, L), ContDiffAt ℝ 7 c.phase (target q (t, L)) ∧
        ContDiffAt ℝ 7 c.height (target q (t, L)) ∧
        ∀ m ≤ 7, ‖iteratedFDeriv ℝ m c.height (target q (t, L))‖ ≤ D)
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
      (seed i).glued_local valid rp r1 B0 (small i) curve (jets i) (0, q₀.2) ⟨zero_bridge, hq₀.2⟩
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
    (seed i).paste_joint valid rp r1 B0 P0 (small i) curve (jets i)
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

end CentralExtensionTheorem

end
end RKPilot.SmallStep.CompactFold.EnhancedFlow
