module
public import RKPilot.GeneralTableau.EnhancedFlowSelection
public import RKPilot.FoldCubic
import all RKPilot.GeneralTableau.BaseField
import all RKPilot.GeneralTableau.StageMap
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.ODE.ExistUnique

/-! First part of the discrete matched-collar machinery on the common R02 geometry:
1. Finite-jet calculus (`FiniteJetBound`) and parametric interval integrals (`[0, 1]`).
2. Signed Taylor remainder bound `taylor_mean_remainder_abs`.
3. Parametric Hadamard factorization `dividedFastRate` / `dividedFlowRate`, the exact
   normalized collar defect coefficient `collarDefectCoeff`, its algebraic equivalence to
   `r^(-4) * Cubic.defect` along any `FlowCollarData` witness, and uniform `jetBounds 3 1`.
4. Real-stage quantitative third-order RK defect expansion `real_stage_cubic_defect` and
   its specialization `collar_rk_graph_defect_expansion` with remainder `O(h^4 r^4)`. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar
open Set Filter Metric Physical ReferenceJets FlowLimit CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings AdmissionJets CommonGeometry
  EnhancedFlow
open scoped ContDiff Topology BigOperators
noncomputable section

section JetCalculus

theorem taylor_mean_remainder_abs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {R C τ : ℝ} {n : ℕ}
    (hR : 0 < R) (_hC : 0 ≤ C)
    (hf : ∀ y ∈ Icc (-R) R, ContDiffAt ℝ (n + 1 : ℕ) f y ∧ ‖iteratedDeriv (n + 1) f y‖ ≤ C)
    (hτ : |τ| ≤ R) :
    ‖f τ - ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * τ ^ k) • iteratedDeriv k f 0‖ ≤
      C * |τ| ^ (n + 1) / (n.factorial : ℝ) := by
  have hcont : ContDiffOn ℝ (n + 1 : ℕ) f (Icc (-R) R) :=
    fun y hy => (hf y hy).1.contDiffWithinAt
  have hpoly_eq (g : ℝ → E) (S : Set ℝ) (huni : UniqueDiffOn ℝ S)
      (h0 : (0 : ℝ) ∈ S)
      (hg0 : ContDiffAt ℝ (n + 1 : ℕ) g 0) (x : ℝ) :
      taylorWithinEval g n S 0 x =
        ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * x ^ k) • iteratedDeriv k g 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have heq : iteratedDerivWithin k g S 0 = iteratedDeriv k g 0 := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
        iteratedFDerivWithin_eq_iteratedFDeriv huni
          (hg0.of_le (by exact_mod_cast (show k ≤ n + 1 by omega))) h0]
    rw [heq, sub_zero]
  by_cases hsign : 0 ≤ τ
  · have hsub : Icc (0 : ℝ) R ⊆ Icc (-R) R := fun y hy => ⟨by linarith [hR, hy.1], hy.2⟩
    have huni := uniqueDiffOn_Icc hR
    have hrem := taylor_mean_remainder_bound (a := (0 : ℝ)) (b := R) (C := C) (x := τ) (n := n)
      (hcont.mono hsub) ⟨hsign, (abs_le.mp hτ).2⟩ fun y hy => by
        have hy_mem := hsub hy
        have h_eq : iteratedDerivWithin (n + 1) f (Icc (0 : ℝ) R) y = iteratedDeriv (n + 1) f y := by
          rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
            iteratedFDerivWithin_eq_iteratedFDeriv huni (hf y hy_mem).1 hy]
        rw [h_eq]
        exact (hf y hy_mem).2
    rw [sub_zero, hpoly_eq f (Icc (0 : ℝ) R) huni ⟨le_rfl, hR.le⟩ (hf 0 ⟨by linarith, hR.le⟩).1 τ] at hrem
    simpa only [abs_of_nonneg hsign] using hrem
  · let g : ℝ → E := fun t => f (-t)
    have hg_reg (y : ℝ) (hy : y ∈ Icc (0 : ℝ) R) :
        ContDiffAt ℝ (n + 1 : ℕ) g y ∧ ‖iteratedDeriv (n + 1) g y‖ ≤ C := by
      have hy' : -y ∈ Icc (-R) R := ⟨by linarith [hy.2], by linarith [hy.1, hR]⟩
      have hreg := (hf (-y) hy').1.comp y contDiffAt_id.neg
      refine ⟨hreg, ?_⟩
      have hid := iteratedDeriv_comp_neg (n + 1) f y
      have hid' : iteratedDeriv (n + 1) g y = ((-1 : ℝ) ^ (n + 1)) • iteratedDeriv (n + 1) f (-y) := by
        simpa [g] using hid
      rw [hid', norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact (hf (-y) hy').2
    have hcont_g : ContDiffOn ℝ (n + 1 : ℕ) g (Icc (0 : ℝ) R) :=
      fun y hy => (hg_reg y hy).1.contDiffWithinAt
    have huni := uniqueDiffOn_Icc hR
    have hτ_neg : 0 ≤ -τ := by linarith
    have hrem := taylor_mean_remainder_bound (a := (0 : ℝ)) (b := R) (C := C) (x := -τ) (n := n)
      hcont_g ⟨hτ_neg, by linarith [(abs_le.mp hτ).1]⟩
      fun y hy => by
        have h_eq : iteratedDerivWithin (n + 1) g (Icc (0 : ℝ) R) y = iteratedDeriv (n + 1) g y := by
          rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
            iteratedFDerivWithin_eq_iteratedFDeriv huni (hg_reg y hy).1 hy]
        rw [h_eq]
        exact (hg_reg y hy).2
    rw [sub_zero,
      hpoly_eq g (Icc (0 : ℝ) R) huni ⟨le_rfl, hR.le⟩ (hg_reg 0 ⟨le_rfl, hR.le⟩).1 (-τ)] at hrem
    have hsum : (∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * (-τ) ^ k) • iteratedDeriv k g 0) =
        ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * τ ^ k) • iteratedDeriv k f 0 := by
      apply Finset.sum_congr rfl
      intro k _
      have hgk : iteratedDeriv k g 0 = ((-1 : ℝ) ^ k) • iteratedDeriv k f 0 := by
        simpa [g] using iteratedDeriv_comp_neg k f 0
      rw [hgk, smul_smul, show (-τ) ^ k = (-1 : ℝ) ^ k * τ ^ k by rw [← mul_pow, neg_one_mul]]
      congr 1
      calc (k.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ k * τ ^ k) * (-1 : ℝ) ^ k
          = (k.factorial : ℝ)⁻¹ * τ ^ k * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by ring
        _ = (k.factorial : ℝ)⁻¹ * τ ^ k := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]
    have hgτ : g (-τ) = f τ := by simp [g]
    simpa only [hgτ, hsum, abs_of_neg (not_le.mp hsign)] using hrem

end JetCalculus

end
end RKPilot.SmallStep.CompactFold.MatchedCollar

namespace RKPilot.SmallStep.CompactFold.EnhancedFlow.FiniteJetBound
open Set Filter Metric
open scoped ContDiff Topology BigOperators
noncomputable section

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} {C D : ℝ} {f g : E → F} {x : E}

theorem const (c : F) (hc : ‖c‖ ≤ C) (n : ℕ) (x : E) :
    FiniteJetBound n C (fun _ : E => c) x := by
  refine ⟨contDiffAt_const, ?_⟩
  intro k _
  cases k with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hc
  | succ k =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
    exact (norm_nonneg c).trans hc

theorem add (jf : FiniteJetBound n C f x) (jg : FiniteJetBound n D g x) :
    FiniteJetBound n (C + D) (fun t => f t + g t) x := by
  refine ⟨jf.regular.add jg.regular, fun k hk => ?_⟩
  rw [fun_iteratedFDeriv_add_apply (jf.regular.of_le (by exact_mod_cast hk))
    (jg.regular.of_le (by exact_mod_cast hk))]
  exact (norm_add_le ..).trans (add_le_add (jf.bound k hk) (jg.bound k hk))

theorem sub (jf : FiniteJetBound n C f x) (jg : FiniteJetBound n D g x) :
    FiniteJetBound n (C + D) (fun t => f t - g t) x := by
  refine ⟨jf.regular.sub jg.regular, fun k hk => ?_⟩
  rw [fun_iteratedFDeriv_sub_apply (jf.regular.of_le (by exact_mod_cast hk))
    (jg.regular.of_le (by exact_mod_cast hk))]
  exact (norm_sub_le ..).trans (add_le_add (jf.bound k hk) (jg.bound k hk))

theorem smul (a : ℝ) (jf : FiniteJetBound n C f x) :
    FiniteJetBound n (|a| * C) (fun t => a • f t) x := by
  refine ⟨jf.regular.const_smul a, fun k hk => ?_⟩
  rw [iteratedFDeriv_const_smul_apply' (jf.regular.of_le (by exact_mod_cast hk)),
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (jf.bound k hk) (abs_nonneg a)

theorem neg (jf : FiniteJetBound n C f x) : FiniteJetBound n C (fun t => -f t) x := by
  have h := (jf.smul (-1 : ℝ)).mono le_rfl (by simp : |(-1 : ℝ)| * C ≤ C)
  simpa only [neg_one_smul] using h

theorem mul {f g : E → ℝ} (jf : FiniteJetBound n C f x) (jg : FiniteJetBound n D g x) :
    FiniteJetBound n ((2 : ℝ) ^ n * max 0 C * max 0 D) (fun t => f t * g t) x := by
  let C₀ := max 0 C
  let D₀ := max 0 D
  have hC₀ : 0 ≤ C₀ := le_max_left ..
  have hD₀ : 0 ≤ D₀ := le_max_left ..
  refine ⟨jf.regular.mul jg.regular, fun k hk => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((jf.regular.eventually (by simp)).and (jg.regular.eventually (by simp)))
  let s : Set E := ball x ε
  have hf_on : ContDiffOn ℝ (n : ℕ∞ω) f s := fun y hy => (hball hy).1.contDiffWithinAt
  have hg_on : ContDiffOn ℝ (n : ℕ∞ω) g s := fun y hy => (hball hy).2.contDiffWithinAt
  have hmul_on := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) hf_on hg_on isOpen_ball.uniqueDiffOn
    (mem_ball_self hε) (by exact_mod_cast hk)
  have hmul_eq : iteratedFDerivWithin ℝ k (fun y => f y * g y) s x =
      iteratedFDeriv ℝ k (fun y => f y * g y) x :=
    iteratedFDerivWithin_of_isOpen k isOpen_ball (mem_ball_self hε)
  have hf_eq (i : ℕ) : iteratedFDerivWithin ℝ i f s x = iteratedFDeriv ℝ i f x :=
    iteratedFDerivWithin_of_isOpen i isOpen_ball (mem_ball_self hε)
  have hg_eq (i : ℕ) : iteratedFDerivWithin ℝ i g s x = iteratedFDeriv ℝ i g x :=
    iteratedFDerivWithin_of_isOpen i isOpen_ball (mem_ball_self hε)
  rw [hmul_eq] at hmul_on
  have h1 : ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (k - i) g x‖ := by
    refine hmul_on.trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [hf_eq i, hg_eq (k - i)]
  refine h1.trans ?_
  calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
          ‖iteratedFDeriv ℝ (k - i) g x‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C₀ * D₀ := by
        apply Finset.sum_le_sum
        intro i hi
        have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left ((jf.bound i (hi_le.trans hk)).trans (le_max_right ..)) (by positivity))
          ((jg.bound (k - i) (by omega)).trans (le_max_right ..)) (norm_nonneg _) (by positivity)
    _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * C₀ * D₀ := by
        simp_rw [Finset.sum_mul]
    _ = (2 : ℝ) ^ k * C₀ * D₀ := by
        congr 2; exact_mod_cast Nat.sum_range_choose k
    _ ≤ (2 : ℝ) ^ n * C₀ * D₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hk) hC₀) hD₀

theorem fderiv_jet (jf : FiniteJetBound (n + 1) C f x) :
    FiniteJetBound n C (fderiv ℝ f) x := by
  refine ⟨jf.regular.fderiv_right (m := n) (by exact_mod_cast le_rfl), fun k hk => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact jf.bound (k + 1) (Nat.add_le_add_right hk 1)

theorem clm_apply [FiniteDimensional ℝ F] [FiniteDimensional ℝ Y]
    {L : E → (F →L[ℝ] Y)} {v : E → F}
    (jL : FiniteJetBound n C L x) (jv : FiniteJetBound n D v x) :
    FiniteJetBound n ((n.factorial : ℝ) *
      (compact_finite_jet_bound (isCompact_closedBall (0 : (F →L[ℝ] Y) × F) (max 1 (max C D)))
        (f := fun q : (F →L[ℝ] Y) × F => q.1 q.2)
        (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := Y)).contDiff.contDiffAt)
        n).choose * (max 1 (max C D)) ^ n)
      (fun t => L t (v t)) x := by
  let eval : (F →L[ℝ] Y) × F → Y := fun q => q.1 q.2
  let M := max 1 (max C D)
  have hM1 : 1 ≤ M := le_max_left ..
  let K : Set ((F →L[ℝ] Y) × F) := closedBall 0 M
  let spec := compact_finite_jet_bound (isCompact_closedBall (0 : (F →L[ℝ] Y) × F) M)
    (f := eval)
    (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := Y)).contDiff.contDiffAt) n
  have jpair : FiniteJetBound n M (fun t => (L t, v t)) x :=
    (jL.mono le_rfl ((le_max_left C D).trans (le_max_right 1 _))).prodMk
      (jv.mono le_rfl ((le_max_right C D).trans (le_max_right 1 _)))
  have hmem : (L x, v x) ∈ K := mem_closedBall_zero_iff.mpr jpair.value
  have hcomp := FiniteJetBound.comp (f := fun t => (L t, v t))
    (spec.choose_spec.2 (L x, v x) hmem) jpair hM1
  simpa only [Function.comp_def, eval] using hcomp

theorem parametric_interval_01 {u : Set Plane} (hu : IsOpen u) (z : Plane) (hz : z ∈ u)
    (F : Plane → ℝ → ℝ) (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ p ∈ u, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ (n : ℕ∞ω) F.uncurry (p, t) ∧
      ∀ k ≤ n, ‖iteratedFDeriv ℝ k F.uncurry (p, t)‖ ≤ C) :
    FiniteJetBound n C (fun p => ∫ t in (0 : ℝ)..1, F p t) z := by
  let t₀ : Set ℝ := Ioc 0 1
  have ht_sub : t₀ ⊆ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self
  have uniS : UniqueDiffOn ℝ (u ×ˢ t₀) := hu.uniqueDiffOn.prod (uniqueDiffOn_Ioc 0 1)
  have hcont : ContDiffOn ℝ (n : ℕ∞ω) F.uncurry (u ×ˢ t₀) :=
    fun q hq => (hF q.1 hq.1 q.2 (ht_sub hq.2)).1.contDiffWithinAt
  have hft := hcont.ftaylorSeriesWithin uniS
  have hbd : ∀ p ∈ u, ∀ t ∈ t₀, ∀ i : ℕ, (i : ℕ∞ω) ≤ n →
      ‖ftaylorSeriesWithin ℝ F.uncurry (u ×ˢ t₀) (p, t) i‖ ≤ C := by
    intro p hp t ht i hi
    have hi' : i ≤ n := by exact_mod_cast hi
    have hpt : (p, t) ∈ u ×ˢ t₀ := ⟨hp, ht⟩
    change ‖iteratedFDerivWithin ℝ i F.uncurry (u ×ˢ t₀) (p, t)‖ ≤ C
    rw [iteratedFDerivWithin_eq_iteratedFDeriv uniS
      ((hF p hp t (ht_sub ht)).1.of_le (by exact_mod_cast hi')) hpt]
    exact (hF p hp t (ht_sub ht)).2 i hi'
  have hsep : TopologicalSpace.IsSeparable t₀ :=
    isCompact_Icc.isSeparable.mono Ioc_subset_Icc_self
  have hmeas_lt : MeasureTheory.volume t₀ < ⊤ := by
    change MeasureTheory.volume (Ioc (0 : ℝ) 1) < ⊤
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hseries := hasFTaylorSeriesUpToOn_setIntegral_of_le_const (𝕜 := ℝ)
    (μ := MeasureTheory.volume) (n := (n : ℕ∞ω)) (C := fun _ => C) hu
    hsep measurableSet_Ioc hmeas_lt.ne hft hbd
  have heq : (fun p => ∫ t in (0 : ℝ)..1, F p t) = fun p => ∫ t in t₀, F p t :=
    funext fun p => intervalIntegral.integral_of_le zero_le_one
  rw [heq]
  have hcont_int : ContDiffAt ℝ (n : ℕ∞ω) (fun p => ∫ t in t₀, F p t) z :=
    (hseries.contDiffOn z hz).contDiffAt (hu.mem_nhds hz)
  refine ⟨hcont_int, fun k hk => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen k hu hz,
    ← hseries.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk) hu.uniqueDiffOn hz]
  have hcont_a : ContinuousOn
      (fun a => (ftaylorSeriesWithin ℝ F.uncurry (u ×ˢ t₀) (z, a) k).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ Plane ℝ)) t₀ := by
    apply (ContinuousLinearMap.continuous
      (ContinuousMultilinearMap.compContinuousLinearMapL _)).comp_continuousOn
    exact (hft.cont k (by exact_mod_cast hk)).comp (continuous_const.prodMk continuous_id).continuousOn
      fun a ha => ⟨hz, ha⟩
  have hbd_a : ∀ a ∈ t₀,
      ‖(ftaylorSeriesWithin ℝ F.uncurry (u ×ˢ t₀) (z, a) k).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ Plane ℝ)‖ ≤ C := by
    intro a ha
    refine ((ftaylorSeriesWithin ℝ F.uncurry (u ×ˢ t₀) (z, a) k).norm_compContinuousLinearMap_le
      (fun _ => ContinuousLinearMap.inl ℝ Plane ℝ)).trans ?_
    have hn1 : ‖ContinuousLinearMap.inl ℝ Plane ℝ‖ ≤ 1 :=
      ContinuousLinearMap.norm_inl_le_one ℝ Plane ℝ
    have hprod : ∏ _ : Fin k, ‖ContinuousLinearMap.inl ℝ Plane ℝ‖ ≤ 1 := by
      simpa [Finset.prod_const, Finset.card_fin] using pow_le_one₀ (norm_nonneg _) hn1
    exact (mul_le_mul (hbd z hz a ha k (by exact_mod_cast hk)) hprod (by positivity) hC).trans_eq (mul_one C)
  have hint : MeasureTheory.IntegrableOn
      (fun a => (ftaylorSeriesWithin ℝ F.uncurry (u ×ˢ t₀) (z, a) k).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ Plane ℝ)) t₀ MeasureTheory.volume :=
    MeasureTheory.IntegrableOn.of_bound hmeas_lt
      (hcont_a.aestronglyMeasurable measurableSet_Ioc) C
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc hbd_a)
  have _ := hint
  have hnorm_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const (C := C)
    (s := t₀) (μ := MeasureTheory.volume) hmeas_lt hbd_a
  have hvol : MeasureTheory.volume.real t₀ = 1 := by
    simp [t₀, MeasureTheory.measureReal_def, Real.volume_Ioc]
  rwa [hvol, mul_one] at hnorm_le

theorem clm_comp_left (L : F →L[ℝ] Y) {K : ℝ} (hL : ‖L‖ ≤ K) (hK : 0 ≤ K)
    (jf : FiniteJetBound n C f x) :
    FiniteJetBound n (K * C) (fun t => L (f t)) x := by
  refine ⟨L.contDiff.contDiffAt.comp x jf.regular, fun k hk => ?_⟩
  rw [show (fun t => L (f t)) = L ∘ f from rfl]
  exact (L.norm_iteratedFDeriv_comp_left jf.regular (by exact_mod_cast hk)).trans
    (mul_le_mul hL (jf.bound k hk) (norm_nonneg _) hK)

theorem congr_eventuallyEq {f₁ f₂ : E → F} (jf : FiniteJetBound n C f₁ x)
    (hev : f₁ =ᶠ[𝓝 x] f₂) : FiniteJetBound n C f₂ x := by
  refine ⟨jf.regular.congr_of_eventuallyEq hev.symm, fun k hk => ?_⟩
  have heq : iteratedFDeriv ℝ k f₂ x = iteratedFDeriv ℝ k f₁ x := by
    rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
    have hev' : f₂ =ᶠ[𝓝[univ] x] f₁ := by simpa only [nhdsWithin_univ] using hev.symm
    exact hev'.iteratedFDerivWithin_eq hev.symm.self_of_nhds k
  rw [heq]
  exact jf.bound k hk

end

end RKPilot.SmallStep.CompactFold.EnhancedFlow.FiniteJetBound

namespace RKPilot.SmallStep.CompactFold.MatchedCollar
open Set Filter Metric Physical ReferenceJets FlowLimit CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings AdmissionJets CommonGeometry
  EnhancedFlow
open scoped ContDiff Topology BigOperators
noncomputable section

section JetCalculus

theorem contDiffOn_of_jetBounds {g : Graph} {I Λ : Set ℝ} {p q : ℕ} {bound : ℕ → ℝ}
    (huni : UniqueDiffOn ℝ I) (hj : jetBounds g I Λ p q bound) {L : ℝ} (hL : L ∈ Λ) :
    ContDiffOn ℝ (p : ℕ∞ω) (g · L) I := by
  have hmix : ∀ k (g' : Graph),
      iteratedDerivWithin k (g' · L) I = fun x => mixed I Λ k 0 g' x L := by
    intro k
    induction k with
    | zero => intro g'; funext x; simp [mixed]
    | succ k ih =>
      intro g'
      funext x
      rw [iteratedDerivWithin_succ]
      have heq : (iteratedDerivWithin k (g' · L) I) = (fun x => (dx I)^[k] g' x L) := ih g'
      rw [heq]
      change derivWithin ((dx I)^[k] g' · L) I x = (dx I)^[k + 1] g' x L
      rw [Function.iterate_succ_apply']
      rfl
  apply (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv huni).mpr
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [hmix k g]
    exact (hj k hk 0 (Nat.zero_le q)).1.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => ⟨hx, hL⟩)
  · rw [hmix k g]
    intro x hx
    exact ((hj k (Nat.le_of_lt hk) 0 (Nat.zero_le q)).2 x hx L hL).2.1 hk

/-- Glue `ContDiffOn ℝ p (S.paste U.δ w · L) (collar U.δ w ∪ bridge U.δ w)` from
`admittedGraphs U φ r S p B` and regularity of `φ`. -/
theorem contDiffOn_paste_of_admittedGraphs {U : Uniform} {φ : ℝ → ℝ} {r B : ℝ}
    {S : Selection} {p : ℕ} (valid : U.valid)
    (hadm : admittedGraphs U φ r S p B)
    (hφ : ContDiffOn ℝ (p : ℕ∞ω) φ (collar U.δ w)) {L : ℝ} (hL : L ∈ Icc U.Llo U.Lhi) :
    ContDiffOn ℝ (p : ℕ∞ω) (S.paste U.δ w · L) (collar U.δ w ∪ bridge U.δ w) := by
  obtain ⟨hagree, _, hcol, hbr⟩ := hadm w
  have hm_sub : ContDiffOn ℝ (p : ℕ∞ω) (fun x => S.m w x L - φ x) (collar U.δ w) :=
    contDiffOn_of_jetBounds (collar_uniqueDiff valid w) hcol hL
  have hm : ContDiffOn ℝ (p : ℕ∞ω) (S.m w · L) (collar U.δ w) := by
    have : (S.m w · L) = fun x => (S.m w x L - φ x) + φ x := funext fun x => by ring
    rw [this]
    exact hm_sub.add hφ
  have hu : ContDiffOn ℝ (p : ℕ∞ω) (S.u w · L) (bridge U.δ w) :=
    contDiffOn_of_jetBounds (bridge_unique valid.1 w) hbr hL
  let I_all := collar U.δ w ∪ bridge U.δ w
  intro x hx
  have hcover : (x ∈ collar U.δ w ∧ (match w with | .attracting => x < -U.δ / 2 | .repelling => U.δ / 2 < x)) ∨
      (x ∈ bridge U.δ w ∧ (match w with | .attracting => -U.δ < x | .repelling => x < U.δ)) := by
    cases w with
    | attracting =>
      by_cases hlt : x < -U.δ / 2
      · exact Or.inl ⟨⟨by rcases hx with h | h <;> linarith [h.1, h.2, valid.1], hlt.le⟩, hlt⟩
      · exact Or.inr ⟨⟨by rcases hx with h | h <;> linarith [h.1, h.2, valid.1],
          by rcases hx with h | h <;> linarith [h.1, h.2, valid.1]⟩,
          by linarith [not_lt.mp hlt, valid.1]⟩
    | repelling =>
      by_cases hlt : U.δ / 2 < x
      · exact Or.inl ⟨⟨hlt.le, by rcases hx with h | h <;> linarith [h.1, h.2, valid.1]⟩, hlt⟩
      · exact Or.inr ⟨⟨by rcases hx with h | h <;> linarith [h.1, h.2, valid.1],
          by rcases hx with h | h <;> linarith [h.1, h.2, valid.1]⟩,
          by linarith [not_lt.mp hlt, valid.1]⟩
  rcases hcover with ⟨hxc, hxo⟩ | ⟨hxb, hxo⟩
  · let O : Set ℝ := match w with | .attracting => {y | y < -U.δ / 2} | .repelling => {y | U.δ / 2 < y}
    have hO : IsOpen O := by
      cases w
      · exact isOpen_lt continuous_id continuous_const
      · exact isOpen_lt continuous_const continuous_id
    have hsub : I_all ∩ O ⊆ collar U.δ w := by
      intro y hy
      cases w with
      | attracting =>
        rcases hy.1 with h | h
        · exact h
        · exact ⟨by linarith [h.1, valid.1], (hy.2 : y < -U.δ / 2).le⟩
      | repelling =>
        rcases hy.1 with h | h
        · exact h
        · exact ⟨(hy.2 : U.δ / 2 < y).le, by linarith [h.2, valid.1]⟩
    have hxO' : x ∈ O := by cases w <;> exact hxo
    have hev_eq : (S.paste U.δ w · L) =ᶠ[𝓝[I_all] x] (S.m w · L) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO.mem_nhds hxO')] with y hyI hyO
      have hyc : y ∈ collar U.δ w := hsub ⟨hyI, hyO⟩
      simp [Selection.paste, hyc]
    have hmem_c : collar U.δ w ∈ 𝓝[I_all] x := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO.mem_nhds hxO')] with y hyI hyO
      exact hsub ⟨hyI, hyO⟩
    have hm_all : ContDiffWithinAt ℝ (p : ℕ∞ω) (S.m w · L) I_all x :=
      (hm x hxc).mono_of_mem_nhdsWithin hmem_c
    exact hm_all.congr_of_eventuallyEq hev_eq (by simp [Selection.paste, hxc])
  · let O : Set ℝ := match w with | .attracting => {y | -U.δ < y} | .repelling => {y | y < U.δ}
    have hO : IsOpen O := by
      cases w
      · exact isOpen_lt continuous_const continuous_id
      · exact isOpen_lt continuous_id continuous_const
    have hsub : I_all ∩ O ⊆ bridge U.δ w := by
      intro y hy
      cases w with
      | attracting =>
        rcases hy.1 with h | h
        · exact ⟨(hy.2 : -U.δ < y).le, by linarith [h.2, valid.1]⟩
        · exact h
      | repelling =>
        rcases hy.1 with h | h
        · exact ⟨by linarith [h.1, valid.1], (hy.2 : y < U.δ).le⟩
        · exact h
    have hu_paste (y : ℝ) (hyb : y ∈ bridge U.δ w) : S.paste U.δ w y L = S.u w y L := by
      dsimp only [Selection.paste]
      split_ifs with hyc
      · exact hagree y ⟨hyc, hyb⟩ L hL
      · rfl
    have hxO' : x ∈ O := by cases w <;> exact hxo
    have hev_eq : (S.paste U.δ w · L) =ᶠ[𝓝[I_all] x] (S.u w · L) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO.mem_nhds hxO')] with y hyI hyO
      exact hu_paste y (hsub ⟨hyI, hyO⟩)
    have hmem_b : bridge U.δ w ∈ 𝓝[I_all] x := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO.mem_nhds hxO')] with y hyI hyO
      exact hsub ⟨hyI, hyO⟩
    have hu_all : ContDiffWithinAt ℝ (p : ℕ∞ω) (S.u w · L) I_all x :=
      (hu x hxb).mono_of_mem_nhdsWithin hmem_b
    exact hu_all.congr_of_eventuallyEq hev_eq (hu_paste x hxb)

end JetCalculus

section HadamardCollarCoeff

def collarPathArg (φ : ℝ → ℝ) (Sf : Plane → ℝ) (r : ℝ) (p : Plane) (t : ℝ) : Plane × Plane :=
  ((p.1, φ p.1 + t * r^2 * Sf p), (t * r^2, t * r^2 * p.2))

def dividedFastRate {ρ : Radii} (J : Data ρ) (φ : ℝ → ℝ) (Sf : Plane → ℝ) (r : ℝ) (p : Plane) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (fderiv ℝ (physicalRates J) (collarPathArg φ Sf r p t) ((0, Sf p), (1, p.2))).1

def dividedFlowRate {ρ : Radii} (J : Data ρ) (φ : ℝ → ℝ) (Sf : Plane → ℝ) (r : ℝ) (p : Plane) : Plane :=
  (dividedFastRate J φ Sf r p, (parts J (r^2) (r^2 * p.2) (p.1, φ p.1 + r^2 * Sf p)).2)

def collarGraphSlope (φ : ℝ → ℝ) (Sf : Plane → ℝ) (r : ℝ) (p : Plane) : ℝ :=
  deriv φ p.1 + r^2 * fderiv ℝ Sf p (1, 0)

def collarCubicHat {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n)
    (φ : ℝ → ℝ) (Sf : Plane → ℝ) (r : ℝ) (p : Plane) : Plane :=
  let y := (p.1, φ p.1 + r^2 * Sf p)
  let V := vector J (r^2) (r^2 * p.2)
  let Vhat := dividedFlowRate J φ Sf r
  Cubic.alpha T • iteratedFDeriv ℝ 2 V y (fun _ => Vhat p) +
    Cubic.beta T • (Vhat p).1 • fderiv ℝ V y (fderiv ℝ Vhat p (1, 0))

def collarDefectCoeff {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n)
    (φ : ℝ → ℝ) (Sf : Plane → ℝ) (w : Wing) (r : ℝ) : Graph :=
  fun x L => (w.sign) ^ 3 *
    ((collarCubicHat J T φ Sf r (x, L)).2 -
      collarGraphSlope φ Sf r (x, L) * (collarCubicHat J T φ Sf r (x, L)).1)

def cutCollarDefectCoeff {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n)
    (φ : ℝ → ℝ) (Sf χ : Plane → ℝ) (w : Wing) (r : ℝ) (p : Plane) : ℝ :=
  χ p * collarDefectCoeff J T φ Sf w r p.1 p.2

def collarVerticalDeriv {ρ : Radii} (J : Data ρ) (φ : ℝ → ℝ) (Sf : Plane → ℝ) (r : ℝ) (p : Plane) : Plane :=
  fderiv ℝ (fun q : Plane × ℝ => vector J (r^2) q.2 q.1) ((p.1, φ p.1 + r^2 * Sf p), r^2 * p.2) ((0, 1), 0)

def collarDampingCoeff {ρ : Radii} (J : Data ρ) (φ : ℝ → ℝ) (Sf : Plane → ℝ) (w : Wing) (r : ℝ) (p : Plane) : ℝ :=
  w.sign * (collarGraphSlope φ Sf r p * (collarVerticalDeriv J φ Sf r p).1 - (collarVerticalDeriv J φ Sf r p).2)

theorem sq_mul_dividedFastRate_eq {ρ : Radii} (J : Data ρ) {φ : ℝ → ℝ} {Sf : Plane → ℝ}
    {r : ℝ} {p : Plane}
    (hcrit : (parts J 0 0 (p.1, φ p.1)).1 = 0)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (physicalRates J) (collarPathArg φ Sf r p t)) :
    r^2 * dividedFastRate J φ Sf r p =
      (parts J (r^2) (r^2 * p.2) (p.1, φ p.1 + r^2 * Sf p)).1 := by
  let g : ℝ → ℝ := fun t => (physicalRates J (collarPathArg φ Sf r p t)).1
  let v : Plane × Plane := ((0, Sf p), (1, p.2))
  have harg (t : ℝ) : HasDerivAt (collarPathArg φ Sf r p) (r^2 • v) t := by
    have h1 : HasDerivAt (fun t : ℝ => (p.1, φ p.1 + t * r^2 * Sf p)) (0, r^2 * Sf p) t := by
      have h2 := ((hasDerivAt_id t).mul_const (r^2 * Sf p)).const_add (φ p.1)
      simpa [mul_assoc] using (hasDerivAt_const t p.1).prodMk h2
    have h3 : HasDerivAt (fun t : ℝ => (t * r^2, t * r^2 * p.2)) (r^2 * 1, r^2 * p.2) t := by
      have h4 := (hasDerivAt_id t).mul_const (r^2)
      have h5 := (hasDerivAt_id t).mul_const (r^2 * p.2)
      simpa [mul_assoc, one_mul] using h4.prodMk h5
    exact (h1.prodMk h3).congr_deriv (by ext <;> simp [v, smul_eq_mul])
  have hdrv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g (r^2 * (fderiv ℝ (physicalRates J) (collarPathArg φ Sf r p t) v).1) t := by
    have df := ((hreg t ht).differentiableAt (by decide)).hasFDerivAt
    have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (df.comp_hasDerivAt t (harg t))
    simpa only [g, Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      map_smul, Prod.smul_fst, smul_eq_mul] using hd
  have hcont : ContinuousOn (fun t => (fderiv ℝ (physicalRates J) (collarPathArg φ Sf r p t) v).1)
      (Icc 0 1) := by
    intro t ht
    have hdf : ContinuousAt (fun q => fderiv ℝ (physicalRates J) q) (collarPathArg φ Sf r p t) :=
      ((hreg t ht).fderiv_right (m := 1) (by decide)).continuousAt
    have hc_arg : Continuous (collarPathArg φ Sf r p) := by unfold collarPathArg; fun_prop
    exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).continuous.comp
      ((ContinuousLinearMap.apply ℝ Plane v).continuous)).continuousAt.comp
        (hdf.comp hc_arg.continuousAt)).continuousWithinAt
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hdrv t (by simpa only [uIcc_of_le zero_le_one] using ht))
    ((continuousOn_const.mul hcont).intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul] at hft
  have hg0 : g 0 = 0 := by
    simpa [g, collarPathArg, physicalRates] using hcrit
  have hg1 : g 1 = (parts J (r^2) (r^2 * p.2) (p.1, φ p.1 + r^2 * Sf p)).1 := by
    simp [g, collarPathArg, physicalRates]
  rw [hg1, hg0, sub_zero] at hft
  simpa only [dividedFastRate, v] using hft

theorem vector_eq_sq_smul_dividedFlowRate {ρ : Radii} (J : Data ρ) {φ : ℝ → ℝ} {Sf : Plane → ℝ}
    {r : ℝ} {p : Plane}
    (hcrit : (parts J 0 0 (p.1, φ p.1)).1 = 0)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (physicalRates J) (collarPathArg φ Sf r p t)) :
    vector J (r^2) (r^2 * p.2) (p.1, φ p.1 + r^2 * Sf p) =
      r^2 • dividedFlowRate J φ Sf r p := by
  ext
  · exact (sq_mul_dividedFastRate_eq J hcrit hreg).symm
  · rfl

theorem dividedFastRate_uniform_jet {ρ : Radii} {U : Uniform} {d P B D_phys : ℝ}
    (valid : U.valid) (_δ8 : U.δ ≤ 1 / 8) (_dp : 0 < d) (room : 3 * U.δ < d / 2)
    (_P1 : 1 ≤ P) (_B1 : 1 ≤ B) (_D1 : 1 ≤ D_phys) :
    ∃ M_div ≥ (1 : ℝ), ∀ {J : Data ρ} {φ : ℝ → ℝ} {Sf : Plane → ℝ} {r : ℝ},
      0 < r → r ≤ 1 →
      r^2 * (B + 1) ≤ d / 8 →
      r^2 * (max |U.Llo - 1| |U.Lhi + 1| + 1) ≤ d / 8 →
      (∀ x, |x| < 3 * U.δ → JetBound (𝕜 := ℝ) 7 P φ x ∧ |φ x| ≤ d / 4) →
      boundedJointJet 6 B Sf →
      (∀ q : Plane × Plane, ‖q‖ ≤ d / 2 → JetBound (𝕜 := ℝ) 7 D_phys (physicalRates J) q) →
      ∀ z ∈ chartRectangle U, FiniteJetBound 6 M_div (dividedFastRate J φ Sf r) z := by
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
  let M_φc : ℝ := ((6 : ℕ).factorial : ℝ) * B_φ * B_pt ^ 6
  let M_Sfc : ℝ := ((6 : ℕ).factorial : ℝ) * B_Sf * B_pt ^ 6
  let M_prod : ℝ := (2 : ℝ) ^ 6 * max 0 1 * max 0 M_Sfc
  let M_y : ℝ := M_φc + M_prod
  let M_arg : ℝ := max (max B_pt M_y) (max 1 ((2 : ℝ) ^ 6 * max 0 1 * max 0 B_pt))
  have hMarg1 : 1 ≤ M_arg := (le_max_left 1 _).trans (le_max_right ..)
  let M_df : ℝ := ((6 : ℕ).factorial : ℝ) * D_phys * M_arg ^ 6
  let M_dir : ℝ := max (max 0 M_Sfc) (max 1 B_pt)
  let C_op := (compact_finite_jet_bound (isCompact_closedBall (0 : (Plane × Plane →L[ℝ] Plane) × (Plane × Plane))
    (max 1 (max M_df M_dir)))
    (f := fun q : (Plane × Plane →L[ℝ] Plane) × (Plane × Plane) => q.1 q.2)
    (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane × Plane) (F := Plane)).contDiff.contDiffAt)
    6).choose
  let C_int := 1 * (((6 : ℕ).factorial : ℝ) * C_op * (max 1 (max M_df M_dir)) ^ 6)
  have hC_int0 : 0 ≤ C_int := by
    have hc1 := (compact_finite_jet_bound (isCompact_closedBall (0 : (Plane × Plane →L[ℝ] Plane) × (Plane × Plane))
      (max 1 (max M_df M_dir)))
      (f := fun q : (Plane × Plane →L[ℝ] Plane) × (Plane × Plane) => q.1 q.2)
      (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane × Plane) (F := Plane)).contDiff.contDiffAt)
      6).choose_spec.1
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
      ContDiffAt ℝ (6 : ℕ∞ω) F_int.uncurry (p, t) ∧
      ∀ k ≤ 6, ‖iteratedFDeriv ℝ k F_int.uncurry (p, t)‖ ≤ C_int := by
    intro p hp t ht
    obtain ⟨hp1, hp2, harg_bd⟩ := hin p hp t ht
    have hpt_bd : ‖((p, t) : Plane × ℝ)‖ ≤ B_pt := by
      rw [norm_prod_le_iff, norm_prod_le_iff]
      exact ⟨⟨hp1.le.trans ((le_max_left ..).trans (le_max_right 1 _)),
        hp2.trans ((le_max_right ..).trans (le_max_right 1 _))⟩,
        (Real.norm_eq_abs t ▸ abs_le.mpr ⟨by linarith [ht.1], ht.2⟩).trans hBpt1⟩
    have jx : FiniteJetBound 6 B_pt prjx (p, t) :=
      FiniteJetBound.linear prjx (hprjx.trans hBpt1)
        (by
          change |p.1| ≤ B_pt
          exact hp1.le.trans ((le_max_left ..).trans (le_max_right 1 _))) 6
    have jl : FiniteJetBound 6 B_pt prjl (p, t) :=
      FiniteJetBound.linear prjl (hprjl.trans hBpt1)
        (by
          change |p.2| ≤ B_pt
          exact hp2.trans ((le_max_right ..).trans (le_max_right 1 _))) 6
    have jp1 : FiniteJetBound 6 B_pt prj1 (p, t) :=
      FiniteJetBound.linear prj1 (hprj1.trans hBpt1)
        (by
          change ‖p‖ ≤ B_pt
          rw [norm_prod_le_iff]
          exact ⟨hp1.le.trans ((le_max_left ..).trans (le_max_right 1 _)),
            hp2.trans ((le_max_right ..).trans (le_max_right 1 _))⟩) 6
    have jt : FiniteJetBound 6 1 prj2 (p, t) :=
      FiniteJetBound.linear prj2 hprj2
        (by
          change |t| ≤ 1
          exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) 6
    have jφx : FiniteJetBound 6 M_φc (fun q : Plane × ℝ => φ (prjx q)) (p, t) :=
      FiniteJetBound.comp (f := prjx)
        ((FiniteJetBound.of_jetBound ((hφ p.1 hp1).1.mono (by decide : (6 : ℕ) ≤ 7) le_rfl)).mono le_rfl
          (le_max_right 1 P)) jx hBpt1
    have jSfp : FiniteJetBound 6 M_Sfc (fun q : Plane × ℝ => Sf (prj1 q)) (p, t) :=
      (⟨hSf.1.contDiffAt.of_le (by decide), fun k hk => (hSf.2 p k (by omega)).trans (le_max_right 1 B)⟩ :
        FiniteJetBound 6 B_Sf Sf p).comp jp1 hBpt1
    have jtr2 : FiniteJetBound 6 1 (fun q : Plane × ℝ => q.2 * r^2) (p, t) := by
      have hlin : (fun q : Plane × ℝ => q.2 * r^2) = fun q => r^2 • prj2 q :=
        funext fun q => mul_comm q.2 (r^2)
      rw [hlin]
      exact (jt.smul (r^2)).mono le_rfl
        (by rw [abs_of_nonneg (sq_nonneg r), mul_one]; exact pow_le_one₀ rp.le r1)
    have jy : FiniteJetBound 6 M_y (fun q : Plane × ℝ => φ (prjx q) + (q.2 * r^2) * Sf (prj1 q)) (p, t) :=
      jφx.add (jtr2.mul jSfp)
    have ju : FiniteJetBound 6 M_arg u_arg (p, t) := by
      have ju1 : FiniteJetBound 6 (max B_pt M_y) (fun q : Plane × ℝ => (q.1.1, φ q.1.1 + q.2 * r^2 * Sf q.1)) (p, t) := by
        have hpair := (jx.mono le_rfl (le_max_left ..)).prodMk (jy.mono le_rfl (le_max_right ..))
        simpa only [prjx, prj1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', mul_assoc] using hpair
      have ju2 : FiniteJetBound 6 (max 1 ((2 : ℝ) ^ 6 * max 0 1 * max 0 B_pt))
          (fun q : Plane × ℝ => (q.2 * r^2, q.2 * r^2 * q.1.2)) (p, t) :=
        (jtr2.mono le_rfl (le_max_left ..)).prodMk ((jtr2.mul jl).mono le_rfl (le_max_right ..))
      exact (ju1.mono le_rfl (le_max_left ..)).prodMk (ju2.mono le_rfl (le_max_right ..))
    have j_df : FiniteJetBound 6 M_df (fun q => fderiv ℝ (physicalRates J) (u_arg q)) (p, t) :=
      FiniteJetBound.comp (f := u_arg)
        (FiniteJetBound.of_jetBound (hphys (collarPathArg φ Sf r p t) harg_bd)).fderiv_jet ju hMarg1
    have j_dir : FiniteJetBound 6 M_dir dir_arg (p, t) := by
      have jd1 : FiniteJetBound 6 (max 0 M_Sfc) (fun q : Plane × ℝ => ((0 : ℝ), Sf q.1)) (p, t) :=
        ((FiniteJetBound.const (0 : ℝ) (by simp) 6 (p, t)).mono le_rfl (le_max_left ..)).prodMk
          (jSfp.mono le_rfl (le_max_right ..))
      have jd2 : FiniteJetBound 6 (max 1 B_pt) (fun q : Plane × ℝ => ((1 : ℝ), q.1.2)) (p, t) :=
        ((FiniteJetBound.const (1 : ℝ) (by simp) 6 (p, t)).mono le_rfl (le_max_left ..)).prodMk
          (jl.mono le_rfl (le_max_right ..))
      exact (jd1.mono le_rfl (le_max_left ..)).prodMk (jd2.mono le_rfl (le_max_right ..))
    have j_app := (j_df.clm_apply j_dir).clm_comp_left (ContinuousLinearMap.fst ℝ ℝ ℝ) hfst_norm zero_le_one
    have hfun : (fun q : Plane × ℝ => (ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((fderiv ℝ (physicalRates J) (u_arg q)) (dir_arg q))) = F_int.uncurry := funext fun _ => rfl
    rw [hfun] at j_app
    exact ⟨j_app.regular, fun k hk => j_app.bound k hk⟩
  have hparam := FiniteJetBound.parametric_interval_01 isOpen_ball z (mem_ball_self hε) F_int 6 C_int hC_int0 hF_bd
  have hdiv_eq : (fun p => ∫ t in (0 : ℝ)..1, F_int p t) = dividedFastRate J φ Sf r := rfl
  rw [hdiv_eq] at hparam
  exact hparam.mono le_rfl (le_max_right ..)

theorem dividedFlowRate_uniform_jet {ρ : Radii} {U : Uniform} {d P B D_phys : ℝ}
    (valid : U.valid) (_δ8 : U.δ ≤ 1 / 8) (dp : 0 < d) (room : 3 * U.δ < d / 2)
    (_P1 : 1 ≤ P) (_B1 : 1 ≤ B) (D1 : 1 ≤ D_phys) :
    ∃ M_flow ≥ (1 : ℝ), ∀ {J : Data ρ} {φ : ℝ → ℝ} {Sf : Plane → ℝ} {r : ℝ},
      0 < r → r ≤ 1 →
      r^2 * (B + 1) ≤ d / 8 →
      r^2 * (max |U.Llo - 1| |U.Lhi + 1| + 1) ≤ d / 8 →
      (∀ x, |x| < 3 * U.δ → JetBound (𝕜 := ℝ) 7 P φ x ∧ |φ x| ≤ d / 4) →
      boundedJointJet 6 B Sf →
      (∀ q : Plane × Plane, ‖q‖ ≤ d / 2 → JetBound (𝕜 := ℝ) 7 D_phys (physicalRates J) q) →
      ∀ z ∈ chartRectangle U, FiniteJetBound 6 M_flow (dividedFlowRate J φ Sf r) z := by
  obtain ⟨M_div, hM_div1, hdiv⟩ :=
    dividedFastRate_uniform_jet valid _δ8 dp room _P1 _B1 D1 (ρ := ρ)
  let L_max := max |U.Llo - 1| |U.Lhi + 1| + 1
  let B_pt := max 1 (max (3 * U.δ) L_max)
  have hBpt1 : 1 ≤ B_pt := le_max_left ..
  let B_Sf := max 1 B
  let B_φ := max 1 P
  let M_φc : ℝ := ((6 : ℕ).factorial : ℝ) * B_φ * B_pt ^ 6
  let M_Sfc : ℝ := ((6 : ℕ).factorial : ℝ) * B_Sf * B_pt ^ 6
  let M_y : ℝ := M_φc + 1 * M_Sfc
  let M_arg : ℝ := max (max B_pt M_y) (max 1 (1 * B_pt))
  have hMarg1 : 1 ≤ M_arg := by
    have : 1 ≤ B_pt := hBpt1
    exact this.trans ((le_max_left ..).trans (le_max_left ..))
  let M_part2 : ℝ := 1 * (((6 : ℕ).factorial : ℝ) * D_phys * M_arg ^ 6)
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
  have jx : FiniteJetBound 6 B_pt (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    FiniteJetBound.linear (ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_fst_le q)).trans hBpt1)
      (by
        change |z.1| ≤ B_pt
        exact hzx.le.trans ((le_max_left ..).trans (le_max_right 1 _))) 6
  have jl : FiniteJetBound 6 B_pt (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    FiniteJetBound.linear (ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_snd_le q)).trans hBpt1)
      (by
        change |z.2| ≤ B_pt
        exact hzl.trans ((le_max_right ..).trans (le_max_right 1 _))) 6
  have jid : FiniteJetBound 6 B_pt (ContinuousLinearMap.id ℝ Plane) z :=
    FiniteJetBound.linear (ContinuousLinearMap.id ℝ Plane)
      (ContinuousLinearMap.norm_id_le.trans hBpt1)
      (by
        change ‖z‖ ≤ B_pt
        rw [norm_prod_le_iff]
        exact ⟨hzx.le.trans ((le_max_left ..).trans (le_max_right 1 _)),
          hzl.trans ((le_max_right ..).trans (le_max_right 1 _))⟩) 6
  have jφx : FiniteJetBound 6 M_φc (fun q : Plane => φ q.1) z :=
    ((FiniteJetBound.of_jetBound ((hφ z.1 hzx).1.mono (by decide) le_rfl)).mono le_rfl
      (le_max_right 1 P)).comp jx hBpt1
  have jSfz : FiniteJetBound 6 M_Sfc Sf z := by
    have jid' : FiniteJetBound 6 B_Sf Sf z :=
      ⟨hSf.1.contDiffAt.of_le (by decide), fun k hk => (hSf.2 z k (by omega)).trans (le_max_right 1 B)⟩
    exact jid'.comp jid hBpt1
  have jy : FiniteJetBound 6 M_y (fun q : Plane => φ q.1 + r^2 * Sf q) z :=
    jφx.add ((jSfz.smul (r^2)).mono le_rfl (by
      rw [abs_of_nonneg (sq_nonneg r)]
      exact mul_le_mul_of_nonneg_right hr2_le1 (by positivity)))
  have jarg : FiniteJetBound 6 M_arg (fun q : Plane => ((q.1, φ q.1 + r^2 * Sf q), (r^2, r^2 * q.2))) z :=
    (((jx.mono le_rfl (le_max_left ..)).prodMk (jy.mono le_rfl (le_max_right ..))).mono le_rfl (le_max_left ..)).prodMk
      (((FiniteJetBound.const (r^2) hr2_norm 6 z).mono le_rfl (le_max_left ..)).prodMk
        (((jl.smul (r^2)).mono le_rfl (by
          rw [abs_of_nonneg (sq_nonneg r)]
          exact mul_le_mul_of_nonneg_right hr2_le1 (by positivity))).mono le_rfl (le_max_right ..))
          |>.mono le_rfl (le_max_right ..))
  have jp2 : FiniteJetBound 6 M_part2
      (fun q : Plane => (parts J (r^2) (r^2 * q.2) (q.1, φ q.1 + r^2 * Sf q)).2) z :=
    (FiniteJetBound.comp (f := fun q : Plane => ((q.1, φ q.1 + r^2 * Sf q), (r^2, r^2 * q.2)))
      (FiniteJetBound.of_jetBound ((hphys _ harg_bd).mono (by decide : (6 : ℕ) ≤ 7) le_rfl))
      jarg hMarg1).clm_comp_left
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_snd_le q))
      zero_le_one
  exact (hdiv_z.mono le_rfl (le_max_left ..)).prodMk (jp2.mono le_rfl (le_max_right ..))

def Vamb {ρ : Radii} (J : Data ρ) (r : ℝ) (q : Plane × ℝ) : Plane :=
  vector J (r^2) q.2 q.1

private def injPlane : Plane →L[ℝ] (Plane × ℝ) := ContinuousLinearMap.inl ℝ Plane ℝ

private theorem norm_injPlane : ‖injPlane‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by simp [injPlane])

private def precompFirst : (Plane × ℝ →L[ℝ] Plane) →L[ℝ] (Plane →L[ℝ] Plane) :=
  LinearMap.mkContinuous
    { toFun := fun L => L.comp injPlane
      map_add' := fun _ _ => ContinuousLinearMap.add_comp ..
      map_smul' := fun _ _ => ContinuousLinearMap.smul_comp .. }
    1
    (fun L => by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le L injPlane).trans
        (mul_le_of_le_one_right (norm_nonneg L) norm_injPlane))

private theorem norm_precompFirst : ‖precompFirst‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem fderiv_vector_eq {ρ : Radii} (J : Data ρ) (r μ : ℝ) (y₀ : Plane)
    (hreg : ContDiffAt ℝ 1 (Vamb J r) (y₀, μ)) :
    fderiv ℝ (vector J (r^2) μ) y₀ = precompFirst (fderiv ℝ (Vamb J r) (y₀, μ)) := by
  have df := (hreg.differentiableAt (by decide)).hasFDerivAt
  have harg : HasFDerivAt (fun y : Plane => (y, μ)) injPlane y₀ :=
    (hasFDerivAt_id y₀).prodMk (hasFDerivAt_const μ y₀)
  exact (df.comp y₀ harg).fderiv

private theorem iteratedFDeriv_two_diag_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x v : E) (hdf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    iteratedFDeriv ℝ 2 f x (fun _ => v) = (fderiv ℝ (fderiv ℝ f) x v) v := by
  have h1 : iteratedFDeriv ℝ 1 f = (continuousMultilinearCurryFin1 ℝ E F).symm ∘ fderiv ℝ f :=
    funext fun y => by ext m; simp [iteratedFDeriv_one_apply]
  have hder : HasFDerivAt (iteratedFDeriv ℝ 1 f)
      ((continuousMultilinearCurryFin1 ℝ E F).symm.toLinearIsometry.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ f) x)) x := by
    rw [h1]
    exact (continuousMultilinearCurryFin1 ℝ E F).symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp
      x hdf.hasFDerivAt
  rw [iteratedFDeriv_succ_apply_left, hder.fderiv]
  rfl

private theorem iteratedFDeriv_two_diag_vector_eq {ρ : Radii} (J : Data ρ) (r μ : ℝ) (y₀ v : Plane)
    (hreg : ContDiffAt ℝ 2 (Vamb J r) (y₀, μ)) :
    iteratedFDeriv ℝ 2 (vector J (r^2) μ) y₀ (fun _ => v) =
      ((fderiv ℝ (fderiv ℝ (Vamb J r)) (y₀, μ)) (injPlane v)) (injPlane v) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hreg.eventually (by simp))
  have hev : fderiv ℝ (vector J (r^2) μ) =ᶠ[𝓝 y₀]
      fun y => precompFirst (fderiv ℝ (Vamb J r) (y, μ)) := by
    have hopen : IsOpen {y : Plane | (y, μ) ∈ ball (y₀, μ) ε} :=
      isOpen_ball.preimage (continuous_id.prodMk continuous_const)
    have hmem : y₀ ∈ {y : Plane | (y, μ) ∈ ball (y₀, μ) ε} := by simp [mem_ball, hε]
    filter_upwards [hopen.mem_nhds hmem] with y hy
    exact fderiv_vector_eq J r μ y ((hball hy).of_le (by decide : (1 : ℕ∞ω) ≤ 2))
  have hdf := (hreg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide) |>.hasFDerivAt
  have harg : HasFDerivAt (fun y : Plane => (y, μ)) injPlane y₀ :=
    (hasFDerivAt_id y₀).prodMk (hasFDerivAt_const μ y₀)
  have hcomp := precompFirst.hasFDerivAt.comp y₀ (hdf.comp y₀ harg)
  have hd_orig : HasFDerivAt (fderiv ℝ (vector J (r^2) μ))
      (precompFirst.comp ((fderiv ℝ (fderiv ℝ (Vamb J r)) (y₀, μ)).comp injPlane)) y₀ :=
    hcomp.congr_of_eventuallyEq hev
  rw [iteratedFDeriv_two_diag_eq _ y₀ v hd_orig.differentiableAt, hd_orig.fderiv]
  rfl

private theorem Vamb_uniform_jet {ρ : Radii} {J : Data ρ} {d D_phys : ℝ}
    (_dp : 0 < d) (_D1 : 1 ≤ D_phys) {r : ℝ} (rp : 0 < r) (r1 : r ≤ 1)
    (hphys : ∀ q : Plane × Plane, ‖q‖ ≤ d / 2 → JetBound (𝕜 := ℝ) 7 D_phys (physicalRates J) q)
    (y : Plane) (μ : ℝ) (hy : ‖y‖ ≤ d / 2) (hr2 : r^2 ≤ d / 8) (hμ : |μ| ≤ d / 8) :
    FiniteJetBound 7 (((7 : ℕ).factorial : ℝ) * D_phys * (max 1 (d / 2)) ^ 7) (Vamb J r) (y, μ) := by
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
  have jL : FiniteJetBound 7 M_a L_emb (y, μ) :=
    FiniteJetBound.linear L_emb (hL_emb.trans hMa1) (hL_val.trans (le_max_right 1 (d / 2))) 7
  have jc : FiniteJetBound 7 (d / 8) (fun _ : Plane × ℝ => ((0 : Plane), (r^2, (0 : ℝ)))) (y, μ) :=
    FiniteJetBound.const _ (hshift_bd.trans hr2) 7 (y, μ)
  have jarg : FiniteJetBound 7 M_a (fun q : Plane × ℝ => (q.1, (r^2, q.2))) (y, μ) := by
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
      have hc : ContDiffAt ℝ 7 (fun _ : Plane × ℝ => ((0 : Plane), (r^2, (0 : ℝ)))) (y, μ) := contDiffAt_const
      rw [fun_iteratedFDeriv_add_apply (hc.of_le (by exact_mod_cast hk : ((k + 1 : ℕ) : ℕ∞ω) ≤ 7))
          (L_emb.contDiff.contDiffAt.of_le (by exact_mod_cast hk : ((k + 1 : ℕ) : ℕ∞ω) ≤ 7)),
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

theorem collarGraphSlope_uniform_jet {U : Uniform} {d P B : ℝ}
    (valid : U.valid) (_P1 : 1 ≤ P) (_B1 : 1 ≤ B) :
    ∃ M_slope ≥ (1 : ℝ), ∀ {φ : ℝ → ℝ} {Sf : Plane → ℝ} {r : ℝ},
      0 < r → r ≤ 1 →
      (∀ x, |x| < 3 * U.δ → JetBound (𝕜 := ℝ) 7 P φ x ∧ |φ x| ≤ d / 4) →
      boundedJointJet 6 B Sf →
      ∀ z ∈ chartRectangle U, FiniteJetBound 5 M_slope (collarGraphSlope φ Sf r) z := by
  let L_max := max |U.Llo - 1| |U.Lhi + 1| + 1
  let B_pt := max 1 (max (3 * U.δ) L_max)
  have hBpt1 : 1 ≤ B_pt := le_max_left ..
  let prjx : Plane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hprjx : ‖prjx‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa [prjx] using norm_fst_le q)
  let M_dφ : ℝ := (5 : ℕ).factorial * (compact_finite_jet_bound
    (isCompact_closedBall (0 : (ℝ →L[ℝ] ℝ) × ℝ) (max 1 (max P 1)))
    (f := fun q : (ℝ →L[ℝ] ℝ) × ℝ => q.1 q.2)
    (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contDiff.contDiffAt)
    5).choose * (max 1 (max P 1)) ^ 5
  let M_dφc : ℝ := ((5 : ℕ).factorial : ℝ) * (max 1 M_dφ) * B_pt ^ 5
  let M_dSf : ℝ := (5 : ℕ).factorial * (compact_finite_jet_bound
    (isCompact_closedBall (0 : (Plane →L[ℝ] ℝ) × Plane) (max 1 (max B 1)))
    (f := fun q : (Plane →L[ℝ] ℝ) × Plane => q.1 q.2)
    (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane) (F := ℝ)).contDiff.contDiffAt)
    5).choose * (max 1 (max B 1)) ^ 5
  let M_slope := max 1 (M_dφc + M_dSf)
  refine ⟨M_slope, le_max_left .., fun {φ Sf r} rp r1 hφ hSf z hz => ?_⟩
  have hzx : |z.1| < 3 * U.δ := by
    have : |z.1| ≤ 5 * U.δ / 2 := abs_le.mpr hz.1
    linarith [valid.1]
  have jx : FiniteJetBound 5 B_pt prjx z :=
    FiniteJetBound.linear prjx (hprjx.trans hBpt1)
      (by change |z.1| ≤ B_pt; exact hzx.le.trans ((le_max_left ..).trans (le_max_right 1 _))) 5
  have jdφ_raw : FiniteJetBound 5 M_dφ (fun x : ℝ => deriv φ x) z.1 := by
    have j1 := (FiniteJetBound.of_jetBound ((hφ z.1 hzx).1.mono (by decide : (6 : ℕ) ≤ 7) le_rfl)).fderiv_jet
    have jc := j1.clm_apply (FiniteJetBound.const (1 : ℝ) (by simp : ‖(1 : ℝ)‖ ≤ 1) 5 z.1)
    have hfun : (fun x : ℝ => fderiv ℝ φ x 1) = deriv φ := funext fun x => rfl
    rw [← hfun]
    exact jc
  have jdφ : FiniteJetBound 5 M_dφc (fun q : Plane => deriv φ (prjx q)) z :=
    FiniteJetBound.comp (f := prjx) (jdφ_raw.mono le_rfl (le_max_right 1 M_dφ)) jx hBpt1
  have jdSf : FiniteJetBound 5 M_dSf (fun q : Plane => fderiv ℝ Sf q (1, 0)) z := by
    have j1 : FiniteJetBound 6 B Sf z :=
      ⟨hSf.1.contDiffAt.of_le (by decide), fun k hk => hSf.2 z k (by omega)⟩
    have j2 := j1.fderiv_jet
    exact j2.clm_apply (FiniteJetBound.const ((1 : ℝ), (0 : ℝ))
      (by simp [Prod.norm_def] : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1) 5 z)
  have h0 : 0 ≤ M_dSf := by
    have hc := (compact_finite_jet_bound
      (isCompact_closedBall (0 : (Plane →L[ℝ] ℝ) × Plane) (max 1 (max B 1)))
      (f := fun q : (Plane →L[ℝ] ℝ) × Plane => q.1 q.2)
      (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane) (F := ℝ)).contDiff.contDiffAt)
      5).choose_spec.1
    positivity
  have jdSf_s : FiniteJetBound 5 M_dSf (fun q : Plane => r^2 • fderiv ℝ Sf q (1, 0)) z :=
    (jdSf.smul (r^2)).mono le_rfl (by
      rw [abs_of_nonneg (sq_nonneg r)]
      exact mul_le_of_le_one_left h0 (pow_le_one₀ rp.le r1))
  exact (jdφ.add jdSf_s).mono le_rfl (le_max_right ..)

theorem collarCubicHat_uniform_jet {ρ : Radii} {U : Uniform} {d P B D_phys A_cub : ℝ}
    (valid : U.valid) (δ8 : U.δ ≤ 1 / 8) (dp : 0 < d) (room : 3 * U.δ < d / 2)
    (P1 : 1 ≤ P) (B1 : 1 ≤ B) (D1 : 1 ≤ D_phys) (_Ac1 : 1 ≤ A_cub) :
    ∃ M_hat ≥ (1 : ℝ), ∀ {n : ℕ} {J : Data ρ} {T : Table n} {φ : ℝ → ℝ} {Sf : Plane → ℝ} {r : ℝ},
      0 < r → r ≤ 1 →
      r^2 * (B + 1) ≤ d / 8 →
      r^2 * (max |U.Llo - 1| |U.Lhi + 1| + 1) ≤ d / 8 →
      (|Cubic.alpha T| ≤ A_cub ∧ |Cubic.beta T| ≤ A_cub) →
      (∀ x, |x| < 3 * U.δ → JetBound (𝕜 := ℝ) 7 P φ x ∧ |φ x| ≤ d / 4) →
      boundedJointJet 6 B Sf →
      (∀ q : Plane × Plane, ‖q‖ ≤ d / 2 → JetBound (𝕜 := ℝ) 7 D_phys (physicalRates J) q) →
      ∀ z ∈ chartRectangle U, FiniteJetBound 5 M_hat (collarCubicHat J T φ Sf r) z := by
  obtain ⟨M_flow, hMf1, hflow⟩ :=
    dividedFlowRate_uniform_jet valid δ8 dp room P1 B1 D1 (ρ := ρ)
  let L_max := max |U.Llo - 1| |U.Lhi + 1| + 1
  let B_pt := max 1 (max (3 * U.δ) L_max)
  have hBpt1 : 1 ≤ B_pt := le_max_left ..
  let B_Sf := max 1 B
  let B_φ := max 1 P
  let M_φc : ℝ := ((5 : ℕ).factorial : ℝ) * B_φ * B_pt ^ 5
  let M_Sfc : ℝ := ((5 : ℕ).factorial : ℝ) * B_Sf * B_pt ^ 5
  let M_y : ℝ := M_φc + M_Sfc
  let M_z : ℝ := max (max B_pt M_y) B_pt
  have hMz1 : 1 ≤ M_z := hBpt1.trans ((le_max_left ..).trans (le_max_left ..))
  let M_amb := ((7 : ℕ).factorial : ℝ) * D_phys * (max 1 (d / 2)) ^ 7
  let M_z_amb := ((5 : ℕ).factorial : ℝ) * M_amb * M_z ^ 5
  let M_dV : ℝ := 1 * M_z_amb
  let M_d2V : ℝ := M_z_amb
  let M_Vinj : ℝ := 1 * M_flow
  let C1_d2V := (5 : ℕ).factorial * (compact_finite_jet_bound
    (isCompact_closedBall (0 : (Plane × ℝ →L[ℝ] (Plane × ℝ →L[ℝ] Plane)) × (Plane × ℝ)) (max 1 (max M_d2V M_Vinj)))
    (f := fun q : (Plane × ℝ →L[ℝ] (Plane × ℝ →L[ℝ] Plane)) × (Plane × ℝ) => q.1 q.2)
    (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane × ℝ) (F := Plane × ℝ →L[ℝ] Plane)).contDiff.contDiffAt)
    5).choose * (max 1 (max M_d2V M_Vinj)) ^ 5
  let C_br := (5 : ℕ).factorial * (compact_finite_jet_bound
    (isCompact_closedBall (0 : (Plane × ℝ →L[ℝ] Plane) × (Plane × ℝ)) (max 1 (max C1_d2V M_Vinj)))
    (f := fun q : (Plane × ℝ →L[ℝ] Plane) × (Plane × ℝ) => q.1 q.2)
    (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane × ℝ) (F := Plane)).contDiff.contDiffAt)
    5).choose * (max 1 (max C1_d2V M_Vinj)) ^ 5
  let C_dVhat := (5 : ℕ).factorial * (compact_finite_jet_bound
    (isCompact_closedBall (0 : (Plane →L[ℝ] Plane) × Plane) (max 1 (max M_flow 1)))
    (f := fun q : (Plane →L[ℝ] Plane) × Plane => q.1 q.2)
    (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane) (F := Plane)).contDiff.contDiffAt)
    5).choose * (max 1 (max M_flow 1)) ^ 5
  let C_ch0 := (5 : ℕ).factorial * (compact_finite_jet_bound
    (isCompact_closedBall (0 : (Plane →L[ℝ] Plane) × Plane) (max 1 (max M_dV C_dVhat)))
    (f := fun q : (Plane →L[ℝ] Plane) × Plane => q.1 q.2)
    (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane) (F := Plane)).contDiff.contDiffAt)
    5).choose * (max 1 (max M_dV C_dVhat)) ^ 5
  let C_ch1 := (2 : ℝ) ^ 5 * max 0 M_flow * max 0 (1 * C_ch0)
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
  have jVamb_z := Vamb_uniform_jet dp D1 rp r1 hphys (z.1, φ z.1 + r^2 * Sf z) (r^2 * z.2) hy_bdz hr2_dz hμ_dz
  have jx : FiniteJetBound 5 B_pt (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    FiniteJetBound.linear (ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_fst_le q)).trans hBpt1)
      (by change |z.1| ≤ B_pt; exact hp1z.le.trans ((le_max_left ..).trans (le_max_right 1 _))) 5
  have jl : FiniteJetBound 5 B_pt (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    FiniteJetBound.linear (ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_snd_le q)).trans hBpt1)
      (by change |z.2| ≤ B_pt; exact hp2z.trans ((le_max_right ..).trans (le_max_right 1 _))) 5
  have jid : FiniteJetBound 5 B_pt (ContinuousLinearMap.id ℝ Plane) z :=
    FiniteJetBound.linear (ContinuousLinearMap.id ℝ Plane)
      (ContinuousLinearMap.norm_id_le.trans hBpt1)
      (by change ‖z‖ ≤ B_pt; rw [norm_prod_le_iff]; exact ⟨hp1z.le.trans ((le_max_left ..).trans (le_max_right 1 _)),
        hp2z.trans ((le_max_right ..).trans (le_max_right 1 _))⟩) 5
  have jφx : FiniteJetBound 5 M_φc (fun q : Plane => φ q.1) z :=
    FiniteJetBound.comp (f := ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((FiniteJetBound.of_jetBound ((hφ z.1 hp1z).1.mono (by decide : (5 : ℕ) ≤ 7) le_rfl)).mono le_rfl (le_max_right 1 P))
      jx hBpt1
  have jSfz : FiniteJetBound 5 M_Sfc Sf z := by
    have jid' : FiniteJetBound 5 B_Sf Sf z :=
      ⟨hSf.1.contDiffAt.of_le (by decide), fun k hk => (hSf.2 z k (by omega)).trans (le_max_right 1 B)⟩
    exact jid'.comp jid hBpt1
  have hM_Sfc0 : 0 ≤ M_Sfc := by dsimp [M_Sfc, B_Sf]; positivity
  have hB_pt0 : 0 ≤ B_pt := by positivity
  have jzmap : FiniteJetBound 5 M_z zmap z :=
    ((jx.mono le_rfl (le_max_left ..)).prodMk
      ((jφx.add ((jSfz.smul (r^2)).mono le_rfl (by
        rw [abs_of_nonneg (sq_nonneg r)]
        exact mul_le_of_le_one_left hM_Sfc0 hr2_le1))).mono le_rfl (le_max_right ..))).mono le_rfl (le_max_left ..)
      |>.prodMk ((jl.smul (r^2)).mono le_rfl (by
        rw [abs_of_nonneg (sq_nonneg r)]
        exact (mul_le_of_le_one_left hB_pt0 hr2_le1).trans (le_max_right (max B_pt M_y) B_pt)))
  have hdV_amb : FiniteJetBound 5 M_dV (fun p => precompFirst (fderiv ℝ (Vamb J r) (zmap p))) z :=
    (FiniteJetBound.comp (f := zmap)
      (jVamb_z.mono (by omega : 6 ≤ 7) le_rfl).fderiv_jet jzmap hMz1).clm_comp_left
      precompFirst norm_precompFirst zero_le_one
  have hdV : FiniteJetBound 5 M_dV
      (fun p => fderiv ℝ (vector J (r^2) (r^2 * p.2)) (p.1, φ p.1 + r^2 * Sf p)) z := by
    refine hdV_amb.congr_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε)] with p hp
    obtain ⟨_, _, hy_bdp, hr2_dp, hμ_dp⟩ := hball_amb p hp
    exact (fderiv_vector_eq J r (r^2 * p.2) (p.1, φ p.1 + r^2 * Sf p)
      ((Vamb_uniform_jet dp D1 rp r1 hphys _ _ hy_bdp hr2_dp hμ_dp).regular.of_le (by decide))).symm
  have hd2V_amb : FiniteJetBound 5 M_d2V (fun p => fderiv ℝ (fderiv ℝ (Vamb J r)) (zmap p)) z :=
    FiniteJetBound.comp (f := zmap) jVamb_z.fderiv_jet.fderiv_jet jzmap hMz1
  have jVhat : FiniteJetBound 5 M_flow (dividedFlowRate J φ Sf r) z :=
    (hflow_all z hz).mono (by omega : 5 ≤ 6) le_rfl
  have jVhat_inj : FiniteJetBound 5 M_Vinj (fun p => injPlane (dividedFlowRate J φ Sf r p)) z :=
    jVhat.clm_comp_left injPlane norm_injPlane zero_le_one
  have j_br : FiniteJetBound 5 C_br
      (fun p => iteratedFDeriv ℝ 2 (vector J (r^2) (r^2 * p.2)) (p.1, φ p.1 + r^2 * Sf p)
        (fun _ => dividedFlowRate J φ Sf r p)) z := by
    have jstep := (hd2V_amb.clm_apply jVhat_inj).clm_apply jVhat_inj
    refine jstep.congr_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε)] with p hp
    obtain ⟨_, _, hy_bdp, hr2_dp, hμ_dp⟩ := hball_amb p hp
    exact (iteratedFDeriv_two_diag_vector_eq J r (r^2 * p.2) (p.1, φ p.1 + r^2 * Sf p)
      (dividedFlowRate J φ Sf r p)
      ((Vamb_uniform_jet dp D1 rp r1 hphys _ _ hy_bdp hr2_dp hμ_dp).regular.of_le (by decide : (2 : ℕ∞ω) ≤ 7))).symm
  have jdVhat : FiniteJetBound 5 C_dVhat (fun p => fderiv ℝ (dividedFlowRate J φ Sf r) p (1, 0)) z :=
    (hflow_all z hz).fderiv_jet.clm_apply (FiniteJetBound.const ((1 : ℝ), (0 : ℝ)) (by norm_num) 5 z)
  have j_ch0 := hdV.clm_apply jdVhat
  have j_Vhat1_raw := jVhat.clm_comp_left (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_fst_le q)) zero_le_one
  have j_Vhat1 : FiniteJetBound 5 M_flow (fun p => (dividedFlowRate J φ Sf r p).1) z := by
    rwa [one_mul] at j_Vhat1_raw
  have j_ch1 := j_Vhat1.mul (j_ch0.clm_comp_left (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_fst_le q)) zero_le_one)
  have j_ch2 := j_Vhat1.mul (j_ch0.clm_comp_left (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_snd_le q)) zero_le_one)
  have j_ch : FiniteJetBound 5 C_ch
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
      5).choose_spec.1
    positivity
  have hCch0 : 0 ≤ C_ch := by
    have h0 : 0 ≤ M_flow := by linarith [hMf1]
    dsimp [C_ch, C_ch1]; positivity
  have ht1 := (j_br.smul (Cubic.alpha T)).mono le_rfl (mul_le_mul_of_nonneg_right hT.1 hCbr0)
  have ht2 := (j_ch.smul (Cubic.beta T)).mono le_rfl (mul_le_mul_of_nonneg_right hT.2 hCch0)
  exact (ht1.add ht2).mono le_rfl (le_max_right ..)

theorem collarDefectCoeff_uniform_jet {ρ : Radii} {U : Uniform} {d P B D_phys A_cub : ℝ}
    (valid : U.valid) (δ8 : U.δ ≤ 1 / 8) (dp : 0 < d) (room : 3 * U.δ < d / 2)
    (P1 : 1 ≤ P) (B1 : 1 ≤ B) (D1 : 1 ≤ D_phys) (Ac1 : 1 ≤ A_cub) :
    ∃ M_def ≥ (1 : ℝ), ∀ {n : ℕ} {J : Data ρ} {T : Table n} {φ : ℝ → ℝ} {Sf : Plane → ℝ}
      {w : Wing} {r : ℝ},
      0 < r → r ≤ 1 →
      r^2 * (B + 1) ≤ d / 8 →
      r^2 * (max |U.Llo - 1| |U.Lhi + 1| + 1) ≤ d / 8 →
      (|Cubic.alpha T| ≤ A_cub ∧ |Cubic.beta T| ≤ A_cub) →
      (∀ x, |x| < 3 * U.δ → JetBound (𝕜 := ℝ) 7 P φ x ∧ |φ x| ≤ d / 4) →
      boundedJointJet 6 B Sf →
      (∀ q : Plane × Plane, ‖q‖ ≤ d / 2 → JetBound (𝕜 := ℝ) 7 D_phys (physicalRates J) q) →
      ∀ z ∈ chartRectangle U, FiniteJetBound 5 M_def (fun p => collarDefectCoeff J T φ Sf w r p.1 p.2) z := by
  obtain ⟨M_slope, _hMs1, hslope⟩ := collarGraphSlope_uniform_jet (d := d) valid P1 B1
  obtain ⟨M_hat, _hMh1, hhat⟩ :=
    collarCubicHat_uniform_jet valid δ8 dp room P1 B1 D1 Ac1 (ρ := ρ)
  let M_def := max 1 (1 * M_hat + (2 : ℝ) ^ 5 * max 0 M_slope * max 0 (1 * M_hat))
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
  have hsmul' : FiniteJetBound 5 (1 * M_hat + 2 ^ 5 * max 0 M_slope * max 0 (1 * M_hat))
      (fun p : Plane => (w.sign) ^ 3 • ((collarCubicHat J T φ Sf r p).2 -
        collarGraphSlope φ Sf r p * (collarCubicHat J T φ Sf r p).1)) z := by
    simpa only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] using hsmul
  rw [heq] at hsmul'
  exact hsmul'.mono le_rfl (le_max_right ..)

theorem chart_cutoff_finite_jet {U : Uniform} {w : Wing} {χ : Plane → ℝ} {K M : ℝ}
    (cut : ChartCutoff U w χ K) (_hM : 0 ≤ M) :
    ∃ B_cut ≥ (1 : ℝ), ∀ {f : Plane → ℝ},
      (∀ z ∈ chartRectangle U, FiniteJetBound 5 M f z) →
      boundedJointJet 5 B_cut (fun p => χ p * f p) := by
  have kc : IsCompact (chartRectangle U) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M_χ, _hMχ1, hχ⟩ := compact_finite_jet_bound kc (fun _ _ => cut.smooth.contDiffAt) 5
  let B_cut := max 1 ((2 : ℝ) ^ 5 * max 0 M_χ * max 0 M)
  have hBc1 : 1 ≤ B_cut := le_max_left ..
  refine ⟨B_cut, hBc1, fun {f} hf => ?_⟩
  have hall : ∀ z : Plane, FiniteJetBound 5 B_cut (fun p => χ p * f p) z := by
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
      exact (FiniteJetBound.const (0 : ℝ) (by simp; linarith [hBc1]) 5 z).congr_eventuallyEq hzero.symm
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => (hall z).regular, ?_⟩
  intro z k hk
  exact (hall z).bound k hk

theorem cutCollarDefectCoeff_boundedJointJet {ρ : Radii} {U : Uniform}
    {χ : Plane → ℝ} {w : Wing} {K d P B D_phys A_cub : ℝ}
    (valid : U.valid) (δ8 : U.δ ≤ 1 / 8) (dp : 0 < d) (room : 3 * U.δ < d / 2)
    (P1 : 1 ≤ P) (B1 : 1 ≤ B) (D1 : 1 ≤ D_phys) (Ac1 : 1 ≤ A_cub)
    (cut : ChartCutoff U w χ K) :
    ∃ B_cut ≥ (1 : ℝ), ∀ {n : ℕ} {J : Data ρ} {T : Table n} {φ : ℝ → ℝ} {Sf : Plane → ℝ} {r : ℝ},
      0 < r → r ≤ 1 →
      r^2 * (B + 1) ≤ d / 8 →
      r^2 * (max |U.Llo - 1| |U.Lhi + 1| + 1) ≤ d / 8 →
      (|Cubic.alpha T| ≤ A_cub ∧ |Cubic.beta T| ≤ A_cub) →
      (∀ x, |x| < 3 * U.δ → JetBound (𝕜 := ℝ) 7 P φ x ∧ |φ x| ≤ d / 4) →
      boundedJointJet 6 B Sf →
      (∀ q : Plane × Plane, ‖q‖ ≤ d / 2 → JetBound (𝕜 := ℝ) 7 D_phys (physicalRates J) q) →
      boundedJointJet 5 B_cut (cutCollarDefectCoeff J T φ Sf χ w r) := by
  obtain ⟨M_def, _hMd1, hdef⟩ :=
    collarDefectCoeff_uniform_jet valid δ8 dp room P1 B1 D1 Ac1 (ρ := ρ)
  obtain ⟨B_cut, hBc1, hcut⟩ := chart_cutoff_finite_jet cut (by linarith)
  exact ⟨B_cut, hBc1, fun rp r1 rbd lbd hT hφ hSf hphys =>
    hcut (hdef rp r1 rbd lbd hT hφ hSf hphys)⟩

theorem collarDampingCoeff_uniform_jet {ρ : Radii} {U : Uniform} {d P B D_phys : ℝ}
    (valid : U.valid) (_δ8 : U.δ ≤ 1 / 8) (dp : 0 < d) (room : 3 * U.δ < d / 2)
    (P1 : 1 ≤ P) (B1 : 1 ≤ B) (D1 : 1 ≤ D_phys) :
    ∃ M_damp ≥ (1 : ℝ), ∀ {J : Data ρ} {φ : ℝ → ℝ} {Sf : Plane → ℝ} {w : Wing} {r : ℝ},
      0 < r → r ≤ 1 →
      r^2 * (B + 1) ≤ d / 8 →
      r^2 * (max |U.Llo - 1| |U.Lhi + 1| + 1) ≤ d / 8 →
      (∀ x, |x| < 3 * U.δ → JetBound (𝕜 := ℝ) 7 P φ x ∧ |φ x| ≤ d / 4) →
      boundedJointJet 6 B Sf →
      (∀ q : Plane × Plane, ‖q‖ ≤ d / 2 → JetBound (𝕜 := ℝ) 7 D_phys (physicalRates J) q) →
      ∀ z ∈ chartRectangle U, FiniteJetBound 5 M_damp (collarDampingCoeff J φ Sf w r) z := by
  obtain ⟨M_slope, _hMs1, hslope⟩ := collarGraphSlope_uniform_jet (d := d) valid P1 B1
  let L_max := max |U.Llo - 1| |U.Lhi + 1| + 1
  let B_pt := max 1 (max (3 * U.δ) L_max)
  have hBpt1 : 1 ≤ B_pt := le_max_left ..
  let B_Sf := max 1 B
  let B_φ := max 1 P
  let M_φc : ℝ := ((5 : ℕ).factorial : ℝ) * B_φ * B_pt ^ 5
  let M_Sfc : ℝ := ((5 : ℕ).factorial : ℝ) * B_Sf * B_pt ^ 5
  let M_y : ℝ := M_φc + M_Sfc
  let M_z : ℝ := max (max B_pt M_y) B_pt
  have hMz1 : 1 ≤ M_z := hBpt1.trans ((le_max_left ..).trans (le_max_left ..))
  let M_amb := ((7 : ℕ).factorial : ℝ) * D_phys * (max 1 (d / 2)) ^ 7
  let M_dV : ℝ := ((5 : ℕ).factorial : ℝ) * M_amb * M_z ^ 5
  let M_vd := (5 : ℕ).factorial * (compact_finite_jet_bound
    (isCompact_closedBall (0 : (Plane × ℝ →L[ℝ] Plane) × (Plane × ℝ)) (max 1 (max M_dV 1)))
    (f := fun q : (Plane × ℝ →L[ℝ] Plane) × (Plane × ℝ) => q.1 q.2)
    (fun _ _ => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Plane × ℝ) (F := Plane)).contDiff.contDiffAt)
    5).choose * (max 1 (max M_dV 1)) ^ 5
  let M_damp := max 1 ((2 : ℝ) ^ 5 * max 0 M_slope * max 0 (1 * M_vd) + 1 * M_vd)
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
  have jVamb_z := Vamb_uniform_jet dp D1 rp r1 hphys (z.1, φ z.1 + r^2 * Sf z) (r^2 * z.2) hy_bdz hr2_dz hμ_dz
  have jx : FiniteJetBound 5 B_pt (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    FiniteJetBound.linear (ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_fst_le q)).trans hBpt1)
      (by change |z.1| ≤ B_pt; exact hp1z.le.trans ((le_max_left ..).trans (le_max_right 1 _))) 5
  have jl : FiniteJetBound 5 B_pt (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    FiniteJetBound.linear (ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => by simpa using norm_snd_le q)).trans hBpt1)
      (by change |z.2| ≤ B_pt; exact hp2z.trans ((le_max_right ..).trans (le_max_right 1 _))) 5
  have jid : FiniteJetBound 5 B_pt (ContinuousLinearMap.id ℝ Plane) z :=
    FiniteJetBound.linear (ContinuousLinearMap.id ℝ Plane)
      (ContinuousLinearMap.norm_id_le.trans hBpt1)
      (by change ‖z‖ ≤ B_pt; rw [norm_prod_le_iff]; exact ⟨hp1z.le.trans ((le_max_left ..).trans (le_max_right 1 _)),
        hp2z.trans ((le_max_right ..).trans (le_max_right 1 _))⟩) 5
  have jφx : FiniteJetBound 5 M_φc (fun q : Plane => φ q.1) z :=
    FiniteJetBound.comp (f := ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((FiniteJetBound.of_jetBound ((hφ z.1 hp1z).1.mono (by decide : (5 : ℕ) ≤ 7) le_rfl)).mono le_rfl (le_max_right 1 P))
      jx hBpt1
  have jSfz : FiniteJetBound 5 M_Sfc Sf z := by
    have jid' : FiniteJetBound 5 B_Sf Sf z :=
      ⟨hSf.1.contDiffAt.of_le (by decide), fun k hk => (hSf.2 z k (by omega)).trans (le_max_right 1 B)⟩
    exact jid'.comp jid hBpt1
  let zmap : Plane → Plane × ℝ := fun p => ((p.1, φ p.1 + r^2 * Sf p), r^2 * p.2)
  have hM_Sfc0 : 0 ≤ M_Sfc := by dsimp [M_Sfc, B_Sf]; positivity
  have hB_pt0 : 0 ≤ B_pt := by positivity
  have jzmap : FiniteJetBound 5 M_z zmap z :=
    ((jx.mono le_rfl (le_max_left ..)).prodMk
      ((jφx.add ((jSfz.smul (r^2)).mono le_rfl (by
        rw [abs_of_nonneg (sq_nonneg r)]
        exact mul_le_of_le_one_left hM_Sfc0 hr2_le1))).mono le_rfl (le_max_right ..))).mono le_rfl (le_max_left ..)
      |>.prodMk ((jl.smul (r^2)).mono le_rfl (by
        rw [abs_of_nonneg (sq_nonneg r)]
        exact (mul_le_of_le_one_left hB_pt0 hr2_le1).trans (le_max_right (max B_pt M_y) B_pt)))
  have jdf : FiniteJetBound 5 M_dV (fun p => fderiv ℝ (Vamb J r) (zmap p)) z :=
    FiniteJetBound.comp (f := zmap) (jVamb_z.mono (by omega : 6 ≤ 7) le_rfl).fderiv_jet jzmap hMz1
  have jvd : FiniteJetBound 5 M_vd (collarVerticalDeriv J φ Sf r) z :=
    jdf.clm_apply (FiniteJetBound.const (((0 : ℝ), (1 : ℝ)), (0 : ℝ))
      (by simp [Prod.norm_def]) 5 z)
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

theorem collarDefectCoeff_jetBounds {ρ : Radii} {J : Data ρ} {n : ℕ} {T : Table n} {U : Uniform}
    {φ : ℝ → ℝ} {Sf χ : Plane → ℝ} {w : Wing} {K B_cut r : ℝ}
    (valid : U.valid) (cut : ChartCutoff U w χ K)
    (hcut : boundedJointJet 5 B_cut (cutCollarDefectCoeff J T φ Sf χ w r)) :
    jetBounds (collarDefectCoeff J T φ Sf w r) (collar U.δ w) (Icc U.Llo U.Lhi) 3 1 (fun _ => B_cut) := by
  apply literal_mixed_bounds (n := 5) (f := cutCollarDefectCoeff J T φ Sf χ w r) (by decide)
  · exact collar_uniqueDiff valid w
  · exact uniqueDiffOn_Icc valid.2.1
  · intro p hp
    have hnb : p ∈ normalBase U w := cut.collar_base hp
    have hch : χ p = 1 := cut.plateau p hnb
    simp [Function.uncurry, cutCollarDefectCoeff, hch]
  · exact hcut

theorem fderiv_vector_along_collar {ρ : Radii} {J : Data ρ} {φ : ℝ → ℝ} {Sf : Plane → ℝ}
    {r : ℝ} {p : Plane}
    (hcrit : ∀ᶠ x in 𝓝 p.1, (parts J 0 0 (x, φ x)).1 = 0)
    (hreg_φ : ContDiffAt ℝ 1 φ p.1)
    (hreg_Sf : ContDiffAt ℝ 1 Sf p)
    (hreg_Vamb : ContDiffAt ℝ 2 (Vamb J r) ((p.1, φ p.1 + r^2 * Sf p), r^2 * p.2))
    (hreg_phys : ∀ᶠ x in 𝓝 p.1, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (physicalRates J) (collarPathArg φ Sf r (x, p.2) t))
    (hreg_Vhat : ContDiffAt ℝ 1 (dividedFlowRate J φ Sf r) p)
    (htang : (vector J (r^2) (r^2 * p.2) (p.1, φ p.1 + r^2 * Sf p)).2 =
      (vector J (r^2) (r^2 * p.2) (p.1, φ p.1 + r^2 * Sf p)).1 * collarGraphSlope φ Sf r p) :
    let y := (p.1, φ p.1 + r^2 * Sf p)
    let V := vector J (r^2) (r^2 * p.2)
    let Vhat := dividedFlowRate J φ Sf r
    fderiv ℝ V y (V y) = r^4 • ((Vhat p).1 • fderiv ℝ Vhat p (1, 0)) := by
  dsimp only
  let L := p.2
  let y_fn : ℝ → Plane := fun x => (x, φ x + r^2 * Sf (x, L))
  let y := y_fn p.1
  let V := vector J (r^2) (r^2 * L)
  let Vhat := dividedFlowRate J φ Sf r
  have hy_deriv : HasDerivAt y_fn ((1 : ℝ), collarGraphSlope φ Sf r p) p.1 := by
    have hSf1 : HasDerivAt (fun x => Sf (x, L)) (fderiv ℝ Sf p (1, 0)) p.1 := by
      have df := (hreg_Sf.differentiableAt (by decide)).hasFDerivAt
      have dh : HasDerivAt (fun x : ℝ => (x, L)) (1, (0 : ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 L)
      exact df.comp_hasDerivAt p.1 dh
    have hφ1 : HasDerivAt φ (deriv φ p.1) p.1 := (hreg_φ.differentiableAt (by decide)).hasDerivAt
    exact (hasDerivAt_id p.1).prodMk (hφ1.add (hSf1.const_mul (r^2)))
  have hV_reg : ContDiffAt ℝ 2 V y := by
    change ContDiffAt ℝ 2 (fun w => Vamb J r (w, r^2 * L)) y
    exact hreg_Vamb.comp y (contDiffAt_id.prodMk contDiffAt_const)
  have hV_deriv : HasDerivAt (V ∘ y_fn)
      (fderiv ℝ V y (1, collarGraphSlope φ Sf r p)) p.1 :=
    (hV_reg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt p.1 hy_deriv
  have hVhat_deriv : HasDerivAt (fun x => r^2 • Vhat (x, L))
      (r^2 • fderiv ℝ Vhat p (1, 0)) p.1 := by
    have df := (hreg_Vhat.differentiableAt (by decide)).hasFDerivAt
    have dh : HasDerivAt (fun x : ℝ => (x, L)) (1, (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 L)
    exact (df.comp_hasDerivAt p.1 dh).const_smul (r^2)
  have hev_eq : (V ∘ y_fn) =ᶠ[𝓝 p.1] fun x => r^2 • Vhat (x, L) := by
    filter_upwards [hcrit, hreg_phys] with x hx hrx
    exact vector_eq_sq_smul_dividedFlowRate (p := (x, L)) J hx hrx
  have hderiv_eq : fderiv ℝ V y (1, collarGraphSlope φ Sf r p) = r^2 • fderiv ℝ Vhat p (1, 0) :=
    (hV_deriv.congr_of_eventuallyEq hev_eq.symm).deriv.symm.trans hVhat_deriv.deriv
  have hVy_eq : V y = (r^2 * (Vhat p).1) • ((1 : ℝ), collarGraphSlope φ Sf r p) := by
    have hV1 : (V y).1 = r^2 * (Vhat p).1 :=
      (sq_mul_dividedFastRate_eq (p := p) J hcrit.self_of_nhds hreg_phys.self_of_nhds).symm
    have hV2 : (V y).2 = (V y).1 * collarGraphSlope φ Sf r p := htang
    ext
    · simp [hV1]
    · simp [hV2, hV1]
  change fderiv ℝ V y (V y) = r^4 • ((Vhat p).1 • fderiv ℝ Vhat p (1, 0))
  rw [hVy_eq, map_smul, hderiv_eq, smul_smul, smul_smul]
  ring_nf

theorem collarCubicHat_eq_cubic_defect {ρ : Radii} {n : ℕ} {J : Data ρ} {T : Table n}
    {φ : ℝ → ℝ} {Sf : Plane → ℝ} {r : ℝ} {p : Plane}
    (hcrit : ∀ᶠ x in 𝓝 p.1, (parts J 0 0 (x, φ x)).1 = 0)
    (hreg_φ : ContDiffAt ℝ 1 φ p.1)
    (hreg_Sf : ContDiffAt ℝ 1 Sf p)
    (hreg_Vamb : ContDiffAt ℝ 2 (Vamb J r) ((p.1, φ p.1 + r^2 * Sf p), r^2 * p.2))
    (hreg_phys : ∀ᶠ x in 𝓝 p.1, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (physicalRates J) (collarPathArg φ Sf r (x, p.2) t))
    (hreg_Vhat : ContDiffAt ℝ 1 (dividedFlowRate J φ Sf r) p)
    (htang : (vector J (r^2) (r^2 * p.2) (p.1, φ p.1 + r^2 * Sf p)).2 =
      (vector J (r^2) (r^2 * p.2) (p.1, φ p.1 + r^2 * Sf p)).1 * collarGraphSlope φ Sf r p) :
    let y := (p.1, φ p.1 + r^2 * Sf p)
    let V := vector J (r^2) (r^2 * p.2)
    r^4 • collarCubicHat J T φ Sf r p = Cubic.defect (Cubic.alpha T) (Cubic.beta T) V y := by
  dsimp only
  let y := (p.1, φ p.1 + r^2 * Sf p)
  let V := vector J (r^2) (r^2 * p.2)
  let Vhat := dividedFlowRate J φ Sf r
  have hVy : V y = r^2 • Vhat p :=
    vector_eq_sq_smul_dividedFlowRate J hcrit.self_of_nhds hreg_phys.self_of_nhds
  have hbr : r^4 • iteratedFDeriv ℝ 2 V y (fun _ => Vhat p) = Cubic.branched V y := by
    change _ = iteratedFDeriv ℝ 2 V y (fun _ => V y)
    rw [hVy, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin]
    congr 1
    ring
  have hch : r^4 • ((Vhat p).1 • fderiv ℝ V y (fderiv ℝ Vhat p (1, 0))) = Cubic.chain V y := by
    change _ = fderiv ℝ V y (fderiv ℝ V y (V y))
    have hfd := fderiv_vector_along_collar hcrit hreg_φ hreg_Sf hreg_Vamb hreg_phys hreg_Vhat htang
    dsimp only at hfd
    dsimp only [V, y, Vhat]
    rw [hfd, map_smul, map_smul]
  dsimp only [collarCubicHat, Cubic.defect]
  rw [smul_add, smul_comm (r^4) (Cubic.alpha T), smul_comm (r^4) (Cubic.beta T), hbr, hch]

theorem collarDefectCoeff_eq_cubic_defect {ρ : Radii} {n : ℕ} {J : Data ρ} {T : Table n}
    {φ : ℝ → ℝ} {Sf : Plane → ℝ} {w : Wing} {r : ℝ} {p : Plane}
    (hcrit : ∀ᶠ x in 𝓝 p.1, (parts J 0 0 (x, φ x)).1 = 0)
    (hreg_φ : ContDiffAt ℝ 1 φ p.1)
    (hreg_Sf : ContDiffAt ℝ 1 Sf p)
    (hreg_Vamb : ContDiffAt ℝ 2 (Vamb J r) ((p.1, φ p.1 + r^2 * Sf p), r^2 * p.2))
    (hreg_phys : ∀ᶠ x in 𝓝 p.1, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (physicalRates J) (collarPathArg φ Sf r (x, p.2) t))
    (hreg_Vhat : ContDiffAt ℝ 1 (dividedFlowRate J φ Sf r) p)
    (htang : (vector J (r^2) (r^2 * p.2) (p.1, φ p.1 + r^2 * Sf p)).2 =
      (vector J (r^2) (r^2 * p.2) (p.1, φ p.1 + r^2 * Sf p)).1 * collarGraphSlope φ Sf r p) :
    let y := (p.1, φ p.1 + r^2 * Sf p)
    let V := vector J (r^2) (r^2 * p.2)
    let D := Cubic.defect (Cubic.alpha T) (Cubic.beta T) V y
    r^4 * collarDefectCoeff J T φ Sf w r p.1 p.2 =
      (w.sign) ^ 3 * (D.2 - collarGraphSlope φ Sf r p * D.1) := by
  have hhat := collarCubicHat_eq_cubic_defect (T := T) hcrit hreg_φ hreg_Sf hreg_Vamb hreg_phys hreg_Vhat htang
  dsimp only at hhat ⊢
  have h1 : r^4 * (collarCubicHat J T φ Sf r p).1 =
      (Cubic.defect (Cubic.alpha T) (Cubic.beta T) (vector J (r^2) (r^2 * p.2)) (p.1, φ p.1 + r^2 * Sf p)).1 :=
    congrArg Prod.fst hhat
  have h2 : r^4 * (collarCubicHat J T φ Sf r p).2 =
      (Cubic.defect (Cubic.alpha T) (Cubic.beta T) (vector J (r^2) (r^2 * p.2)) (p.1, φ p.1 + r^2 * Sf p)).2 :=
    congrArg Prod.snd hhat
  dsimp only [collarDefectCoeff]
  linear_combination (w.sign ^ 3) * h2 - (w.sign ^ 3 * collarGraphSlope φ Sf r p) * h1

theorem collar_flow_second_deriv_bound {ρ : Radii} {J : Data ρ} {φ : ℝ → ℝ} {Sf : Plane → ℝ}
    {r M_flow : ℝ} {p : Plane} (hMf0 : 0 ≤ M_flow)
    (hcrit : ∀ᶠ x in 𝓝 p.1, (parts J 0 0 (x, φ x)).1 = 0)
    (hreg_φ : ContDiffAt ℝ 1 φ p.1)
    (hreg_Sf : ContDiffAt ℝ 1 Sf p)
    (hreg_Vamb : ContDiffAt ℝ 2 (Vamb J r) ((p.1, φ p.1 + r^2 * Sf p), r^2 * p.2))
    (hreg_phys : ∀ᶠ x in 𝓝 p.1, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (physicalRates J) (collarPathArg φ Sf r (x, p.2) t))
    (hflow_jet : FiniteJetBound 1 M_flow (dividedFlowRate J φ Sf r) p)
    (htang : (vector J (r^2) (r^2 * p.2) (p.1, φ p.1 + r^2 * Sf p)).2 =
      (vector J (r^2) (r^2 * p.2) (p.1, φ p.1 + r^2 * Sf p)).1 * collarGraphSlope φ Sf r p) :
    let y := (p.1, φ p.1 + r^2 * Sf p)
    let V := vector J (r^2) (r^2 * p.2)
    ‖V y‖ ≤ M_flow * r^2 ∧ ‖fderiv ℝ V y (V y)‖ ≤ M_flow ^ 2 * r^4 := by
  have hvhat0 : ‖dividedFlowRate J φ Sf r p‖ ≤ M_flow := by
    simpa only [norm_iteratedFDeriv_zero] using hflow_jet.bound 0 (by decide)
  have hvhat1 : ‖fderiv ℝ (dividedFlowRate J φ Sf r) p‖ ≤ M_flow := by
    rw [← norm_iteratedFDeriv_one]; exact hflow_jet.bound 1 (by decide)
  have hVy : vector J (r^2) (r^2 * p.2) (p.1, φ p.1 + r^2 * Sf p) = r^2 • dividedFlowRate J φ Sf r p :=
    vector_eq_sq_smul_dividedFlowRate J hcrit.self_of_nhds hreg_phys.self_of_nhds
  refine ⟨?_, ?_⟩
  · rw [hVy, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r), mul_comm]
    exact mul_le_mul_of_nonneg_right hvhat0 (sq_nonneg r)
  · have hfd := fderiv_vector_along_collar hcrit hreg_φ hreg_Sf hreg_Vamb hreg_phys
      (hflow_jet.regular.of_le (by decide)) htang
    dsimp only at hfd
    rw [hfd, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ r^4)]
    have h1 : |(dividedFlowRate J φ Sf r p).1| ≤ M_flow := (norm_fst_le _).trans hvhat0
    have h2 : ‖fderiv ℝ (dividedFlowRate J φ Sf r) p (1, 0)‖ ≤ M_flow := by
      have h10 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by
        calc ‖fderiv ℝ (dividedFlowRate J φ Sf r) p‖ * ‖((1 : ℝ), (0 : ℝ))‖
            ≤ M_flow * 1 := mul_le_mul hvhat1 h10 (norm_nonneg _) hMf0
          _ = M_flow := mul_one _)
    calc r^4 * (|(dividedFlowRate J φ Sf r p).1| * ‖fderiv ℝ (dividedFlowRate J φ Sf r) p (1, 0)‖)
        ≤ r^4 * (M_flow * M_flow) := mul_le_mul_of_nonneg_left
          (mul_le_mul h1 h2 (norm_nonneg _) hMf0) (by positivity)
      _ = M_flow ^ 2 * r^4 := by ring

end HadamardCollarCoeff

section RealStageDefect

private theorem half_absorb {x a b : ℝ} (_hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (hx : 0 ≤ x) (h : x ≤ a + b * x) : x ≤ 2 * a := by
  have : b * x ≤ (1 / 2 : ℝ) * x := mul_le_mul_of_nonneg_right hb1 hx
  linarith

private theorem mvt_second_order_plane {V : Plane → Plane} {d K : ℝ}
    (hreg : ∀ u, ‖u‖ ≤ d → ContDiffAt ℝ 2 V u)
    (hbd2 : ∀ u, ‖u‖ ≤ d → ‖iteratedFDeriv ℝ 2 V u‖ ≤ K)
    {q u : Plane} (hq : ‖q‖ ≤ d) (hu : ‖u‖ ≤ d) :
    ‖V u - V q - fderiv ℝ V q (u - q)‖ ≤ K * ‖u - q‖ ^ 2 := by
  let path : ℝ → Plane := fun θ => q + θ • (u - q)
  have hmem (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : ‖path θ‖ ≤ d := by
    have heq : path θ = (1 - θ) • q + θ • u := by
      dsimp [path]; ext <;> simp [smul_eq_mul] <;> ring
    rw [heq]
    calc ‖(1 - θ) • q + θ • u‖
        ≤ ‖(1 - θ) • q‖ + ‖θ • u‖ := norm_add_le ..
      _ = (1 - θ) * ‖q‖ + θ * ‖u‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr hθ.2), abs_of_nonneg hθ.1]
      _ ≤ (1 - θ) * d + θ * d := add_le_add
          (mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hθ.2))
          (mul_le_mul_of_nonneg_left hu hθ.1)
      _ = d := by ring
  have hpath (θ : ℝ) : HasDerivAt path (u - q) θ := by
    have h1 := ((hasDerivAt_id θ).smul_const (u - q)).const_add q
    simpa [path] using h1
  let g : ℝ → Plane := fun θ => (fderiv ℝ V (path θ) - fderiv ℝ V q) (u - q)
  have hdrv (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t => V (path t) - V q - t • fderiv ℝ V q (u - q)) (g θ) θ := by
    have dv := ((hreg (path θ) (hmem θ hθ)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt θ (hpath θ)
    have dl := (hasDerivAt_id θ).smul_const (fderiv ℝ V q (u - q))
    exact ((dv.sub_const (V q)).sub dl).congr_deriv (by simp [g, sub_apply])
  have hcont : ContinuousOn g (Icc 0 1) := by
    intro θ hθ
    have hdf : ContinuousAt (fun z => fderiv ℝ V z) (path θ) :=
      ((hreg (path θ) (hmem θ hθ)).fderiv_right (m := 1) (by decide)).continuousAt
    have hpc : Continuous path := by fun_prop
    exact (((ContinuousLinearMap.apply ℝ Plane (u - q)).continuous.comp
      (Continuous.sub continuous_id continuous_const)).continuousAt.comp
        (hdf.comp hpc.continuousAt)).continuousWithinAt
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ hθ => hdrv θ (by simpa [uIcc_of_le zero_le_one] using hθ))
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  have hrhs : (V (path 1) - V q - (1 : ℝ) • fderiv ℝ V q (u - q)) -
      (V (path 0) - V q - (0 : ℝ) • fderiv ℝ V q (u - q)) = V u - V q - fderiv ℝ V q (u - q) := by
    simp [path]
  rw [hrhs] at hft
  rw [← hft]
  have hconv : Convex ℝ (closedBall (0 : Plane) d) := convex_closedBall 0 d
  have hball_bd (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : ‖g θ‖ ≤ K * ‖u - q‖ ^ 2 := by
    have hdiff_on : ∀ z ∈ closedBall (0 : Plane) d, DifferentiableAt ℝ (fderiv ℝ V) z := fun z hz =>
      ((hreg z (mem_closedBall_zero_iff.mp hz)).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
    have hnorm_on : ∀ z ∈ closedBall (0 : Plane) d, ‖fderiv ℝ (fderiv ℝ V) z‖ ≤ K := fun z hz => by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact hbd2 z (mem_closedBall_zero_iff.mp hz)
    have hlip := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff_on hnorm_on
      (mem_closedBall_zero_iff.mpr hq) (mem_closedBall_zero_iff.mpr (hmem θ hθ))
    have hpq : path θ - q = θ • (u - q) := by dsimp [path]; abel
    rw [hpq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1] at hlip
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hbd2 q hq)
    calc ‖(fderiv ℝ V (path θ) - fderiv ℝ V q) (u - q)‖
        ≤ ‖fderiv ℝ V (path θ) - fderiv ℝ V q‖ * ‖u - q‖ := ContinuousLinearMap.le_opNorm ..
      _ ≤ (K * (θ * ‖u - q‖)) * ‖u - q‖ :=
          mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      _ ≤ (K * (1 * ‖u - q‖)) * ‖u - q‖ := by
          gcongr
          exact hθ.2
      _ = K * ‖u - q‖ ^ 2 := by ring
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hbd2 q hq)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := K * ‖u - q‖ ^ 2) fun θ hθ =>
      hball_bd θ (Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le zero_le_one] using hθ))
  simpa using hle

private theorem autonomous_ode_contDiffAt {V : Plane → Plane} {R d : ℝ}
    {γ : ℝ → Plane} (hreg : ∀ u, ‖u‖ ≤ d → ContDiffAt ℝ ω V u)
    (hγ : ∀ t ∈ Ioo (-R) R, ‖γ t‖ ≤ d ∧ HasDerivAt γ (V (γ t)) t) :
    ∀ k : ℕ, ∀ t ∈ Ioo (-R) R, ContDiffAt ℝ k γ t := by
  intro k
  induction k with
  | zero =>
    intro t ht
    exact contDiffAt_zero.mpr ⟨Ioo (-R) R, isOpen_Ioo.mem_nhds ht,
      fun s hs => (hγ s hs).2.continuousAt.continuousWithinAt⟩
  | succ k ih =>
    intro t ht
    have hV : ContDiffAt ℝ k (V ∘ γ) t :=
      ((hreg (γ t) (hγ t ht).1).of_le (by simp)).comp t (ih t ht)
    let L : Plane →L[ℝ] (ℝ →L[ℝ] Plane) :=
      ContinuousLinearMap.smulRightL ℝ ℝ Plane (1 : ℝ →L[ℝ] ℝ)
    let f' : ℝ → (ℝ →L[ℝ] Plane) := fun s => L (V (γ s))
    have hf' : ContDiffAt ℝ k f' t := L.contDiff.contDiffAt.comp t hV
    rw [Nat.cast_add, Nat.cast_one]
    refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨f', ⟨Ioo (-R) R, isOpen_Ioo.mem_nhds ht, ?_⟩, hf'⟩
    intro s hs
    have hd := (hγ s hs).2.hasFDerivAt
    have hL : ContinuousLinearMap.toSpanSingleton ℝ (V (γ s)) = f' s := by
      apply ContinuousLinearMap.ext
      intro r
      simp [f', L]
    exact hL ▸ hd

private theorem isLittleO_pow_inv_tendsto (k : ℕ) (hk : k ≤ 3) {f : ℝ → Plane}
    (hf : f =o[𝓝 0] (fun τ => τ^3)) :
    Tendsto (fun τ : ℝ => (τ ^ k)⁻¹ • f τ) (𝓝[≠] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hbound := hf.def (show (0 : ℝ) < ε / 2 by positivity)
  rw [Filter.eventually_iff_exists_mem] at hbound
  obtain ⟨U, hU, hUb⟩ := hbound
  have hmem : U ∩ ball (0 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
    Filter.inter_mem (nhdsWithin_le_nhds hU) (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one))
  filter_upwards [Filter.inter_mem hmem self_mem_nhdsWithin] with τ hτ
  rcases hτ with ⟨⟨hτU, hτball⟩, hτ0⟩
  have hτ_le : |τ| ≤ 1 := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hτball
    exact hτball.le
  have hft := hUb τ hτU
  rw [norm_pow, Real.norm_eq_abs] at hft
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_pow]
  have hpow : |τ| ^ 3 = |τ| ^ k * |τ| ^ (3 - k) := by
    rw [← pow_add]; congr 1; omega
  have hpow_pos : 0 < |τ| ^ k := pow_pos (abs_pos.mpr hτ0) k
  calc (|τ| ^ k)⁻¹ * ‖f τ‖
      ≤ (|τ| ^ k)⁻¹ * (ε / 2 * |τ| ^ 3) := mul_le_mul_of_nonneg_left hft (by positivity)
    _ = ε / 2 * |τ| ^ (3 - k) := by rw [hpow]; field_simp [hpow_pos.ne']
    _ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hτ_le) (by positivity)
    _ < ε := by linarith

private theorem cubic_poly_eq_of_isLittleO {c₀ c₁ c₂ c₃ : Plane}
    (ho : (fun τ : ℝ => c₀ + τ • c₁ + τ^2 • c₂ + τ^3 • c₃) =o[𝓝 0] (fun τ => τ^3)) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  let Q : ℝ → Plane := fun τ => c₀ + τ • c₁ + τ^2 • c₂ + τ^3 • c₃
  have hQ0 : Tendsto Q (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto (fun τ : ℝ => τ ^ 3) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_pow 3).continuousAt (x := (0 : ℝ))).tendsto
    exact ho.tendsto_zero_of_tendsto h0
  have hQc : Continuous Q := by dsimp [Q]; fun_prop
  have hc0 : c₀ = 0 := by
    have hlim : Q 0 = c₀ := by simp [Q]
    exact hlim ▸ tendsto_nhds_unique hQc.continuousAt hQ0
  have hc1 : c₁ = 0 := by
    have ht1 : Tendsto (fun τ : ℝ => (τ ^ 1)⁻¹ • Q τ) (𝓝[≠] 0) (𝓝 0) :=
      isLittleO_pow_inv_tendsto 1 (by decide) ho
    have hev : (fun τ : ℝ => (τ ^ 1)⁻¹ • Q τ) =ᶠ[𝓝[≠] 0] fun τ => c₁ + τ • c₂ + τ^2 • c₃ := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτ' : τ ≠ 0 := hτ
      change (τ ^ 1)⁻¹ • (c₀ + τ • c₁ + τ^2 • c₂ + τ^3 • c₃) = _
      rw [hc0, zero_add, pow_one, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        inv_mul_cancel₀ hτ', one_smul, show τ⁻¹ * τ ^ 2 = τ by field_simp [hτ'],
        show τ⁻¹ * τ ^ 3 = τ ^ 2 by field_simp [hτ']]
    have ht2 : Tendsto (fun τ : ℝ => c₁ + τ • c₂ + τ^2 • c₃) (𝓝[≠] 0) (𝓝 c₁) := by
      have hc : Continuous (fun τ : ℝ => c₁ + τ • c₂ + τ^2 • c₃) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique ht2 (ht1.congr' hev)
  have hc2 : c₂ = 0 := by
    have ht1 : Tendsto (fun τ : ℝ => (τ ^ 2)⁻¹ • Q τ) (𝓝[≠] 0) (𝓝 0) :=
      isLittleO_pow_inv_tendsto 2 (by decide) ho
    have hev : (fun τ : ℝ => (τ ^ 2)⁻¹ • Q τ) =ᶠ[𝓝[≠] 0] fun τ => c₂ + τ • c₃ := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτ' : τ ≠ 0 := hτ
      change (τ ^ 2)⁻¹ • (c₀ + τ • c₁ + τ^2 • c₂ + τ^3 • c₃) = _
      rw [hc0, hc1, smul_zero, zero_add, zero_add, smul_add, smul_smul, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero 2 hτ'), one_smul, show (τ ^ 2)⁻¹ * τ ^ 3 = τ by field_simp [hτ']]
    have ht2 : Tendsto (fun τ : ℝ => c₂ + τ • c₃) (𝓝[≠] 0) (𝓝 c₂) := by
      have hc : Continuous (fun τ : ℝ => c₂ + τ • c₃) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique ht2 (ht1.congr' hev)
  have hc3 : c₃ = 0 := by
    have ht1 : Tendsto (fun τ : ℝ => (τ ^ 3)⁻¹ • Q τ) (𝓝[≠] 0) (𝓝 0) :=
      isLittleO_pow_inv_tendsto 3 (by decide) ho
    have hev : (fun τ : ℝ => (τ ^ 3)⁻¹ • Q τ) =ᶠ[𝓝[≠] 0] fun _ => c₃ := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      change (τ ^ 3)⁻¹ • (c₀ + τ • c₁ + τ^2 • c₂ + τ^3 • c₃) = _
      rw [hc0, hc1, hc2, smul_zero, smul_zero, zero_add, zero_add, zero_add, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero 3 hτ), one_smul]
    exact tendsto_nhds_unique tendsto_const_nhds (ht1.congr' hev)
  exact ⟨hc0, hc1, hc2, hc3⟩

def stageC_E (K B_tab H M_v M_vv : ℝ) : ℝ :=
  2 * (4 * K * B_tab^2 * M_v^2 * H + B_tab * M_vv)

def stageC_Z1 (K B_tab H M_v M_vv : ℝ) : ℝ :=
  2 * B_tab * (M_v + stageC_E K B_tab H M_v M_vv * H)

def stageC_df1 (K B_tab H M_v M_vv : ℝ) : ℝ :=
  let C_E := stageC_E K B_tab H M_v M_vv
  let C_Z1 := stageC_Z1 K B_tab H M_v M_vv
  let C_E1 := 2 * (B_tab * C_E * H + H * B_tab * (K * (2 * B_tab * M_v * H) * C_Z1 + B_tab * M_vv))
  K * (2 * B_tab * M_v * H) * C_Z1 + K * C_E1 + B_tab * M_vv

def stageThirdDerivBound (K B_tab H M_v M_vv : ℝ) : ℝ :=
  let C_Z1 := stageC_Z1 K B_tab H M_v M_vv
  let C_df1 := stageC_df1 K B_tab H M_v M_vv
  let C_Z2 := 2 * (2 * B_tab * C_df1 + H * B_tab * K * C_Z1^2)
  let C_Z3 := 2 * (3 * B_tab * (K * C_Z1^2 + K * C_Z2) +
    H * B_tab * (K * C_Z1^3 + 3 * K * C_Z1 * C_Z2))
  B_tab * (K * C_Z1^3 + 3 * K * C_Z1 * C_Z2 + K * C_Z3)

private theorem stageC_E_nonneg {K B_tab H M_v M_vv : ℝ}
    (hK : 0 ≤ K) (hBt : 0 ≤ B_tab) (hH : 0 ≤ H) (hMvv : 0 ≤ M_vv) :
    0 ≤ stageC_E K B_tab H M_v M_vv := by
  dsimp [stageC_E]; positivity

private theorem stageC_Z1_nonneg {K B_tab H M_v M_vv : ℝ}
    (hK : 0 ≤ K) (hBt : 0 ≤ B_tab) (hH : 0 ≤ H) (hMv : 0 ≤ M_v) (hMvv : 0 ≤ M_vv) :
    0 ≤ stageC_Z1 K B_tab H M_v M_vv := by
  have hE := stageC_E_nonneg (M_v := M_v) hK hBt hH hMvv
  dsimp [stageC_Z1]; positivity

private theorem stageC_df1_nonneg {K B_tab H M_v M_vv : ℝ}
    (hK : 0 ≤ K) (hBt : 0 ≤ B_tab) (hH : 0 ≤ H) (hMv : 0 ≤ M_v) (hMvv : 0 ≤ M_vv) :
    0 ≤ stageC_df1 K B_tab H M_v M_vv := by
  have hE := stageC_E_nonneg (M_v := M_v) hK hBt hH hMvv
  have hZ1 := stageC_Z1_nonneg hK hBt hH hMv hMvv
  dsimp [stageC_df1]; positivity

private theorem stageThirdDerivBound_nonneg {K B_tab H M_v M_vv : ℝ}
    (hK : 0 ≤ K) (hBt : 0 ≤ B_tab) (hH : 0 ≤ H) (hMv : 0 ≤ M_v) (hMvv : 0 ≤ M_vv) :
    0 ≤ stageThirdDerivBound K B_tab H M_v M_vv := by
  have hZ1 := stageC_Z1_nonneg hK hBt hH hMv hMvv
  have hdf1 := stageC_df1_nonneg hK hBt hH hMv hMvv
  dsimp [stageThirdDerivBound]; positivity

def flowFourthDerivBound (K H M_v M_vv : ℝ) : ℝ :=
  let C_fl := 2 * (4 * K * M_v^2 * H^2 + H * M_vv)
  let C_H1 := M_v + C_fl
  let C_H2 := K * (2 * M_v * H) * C_H1 + K * C_fl + M_vv
  let C_H3 := K * C_H1^2 + K * C_H2
  K * C_H1^3 + 3 * K * C_H1 * C_H2 + K * C_H3

def cubicDefectBound (K B_tab H M_v M_vv : ℝ) : ℝ :=
  max 1 (stageThirdDerivBound K B_tab H M_v M_vv / 2 + flowFourthDerivBound K H M_v M_vv / 2)

private theorem stage_path_reg_equations {n : ℕ} {T : Table n} {V : Plane → Plane}
    {d K B_tab H : ℝ} (hd : 0 < d) (hK : 0 ≤ K) (hBt0 : 0 ≤ B_tab) (_hH : 0 < H)
    (row : A06.RowBound T.1 B_tab)
    (hreg : ∀ u, ‖u‖ ≤ d → ContDiffAt ℝ ω V u)
    (hV_lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u - V v‖ ≤ K * ‖u - v‖)
    (small_st : 2 * H * B_tab * K ≤ 1 / 2)
    {q : Plane} (s : StagePath T V d (2 * H) B_tab q) :
    (∀ i, ∀ t ∈ Ioo (-2 * H) (2 * H), ContDiffAt ℝ ω (fun τ => s.stages τ i) t) ∧
    (∀ t ∈ Ioo (-2 * H) (2 * H), ∀ i, ‖s.stages t i‖ ≤ d) ∧
    (∀ t ∈ Ioo (-2 * H) (2 * H), Stages T.1 V t q (s.stages t)) ∧
    (∀ i, ∀ t ∈ Ioo (-2 * H) (2 * H),
      deriv (fun τ => s.stages τ i) t =
        ∑ j, T.1 i j • V (s.stages t j) + t • ∑ j, T.1 i j • fderiv ℝ V (s.stages t j) (deriv (fun τ => s.stages τ j) t)) ∧
    (∀ i, ∀ t ∈ Ioo (-2 * H) (2 * H),
      iteratedDeriv 2 (fun τ => s.stages τ i) t =
        (2 : ℝ) • ∑ j, T.1 i j • fderiv ℝ V (s.stages t j) (deriv (fun τ => s.stages τ j) t) +
        t • ∑ j, T.1 i j • (iteratedFDeriv ℝ 2 V (s.stages t j) (fun _ => deriv (fun τ => s.stages τ j) t) +
          fderiv ℝ V (s.stages t j) (iteratedDeriv 2 (fun τ => s.stages τ j) t))) ∧
    (∀ i, ∀ t ∈ Ioo (-2 * H) (2 * H),
      iteratedDeriv 3 (fun τ => s.stages τ i) t =
        (3 : ℝ) • ∑ j, T.1 i j • (iteratedFDeriv ℝ 2 V (s.stages t j) (fun _ => deriv (fun τ => s.stages τ j) t) +
          fderiv ℝ V (s.stages t j) (iteratedDeriv 2 (fun τ => s.stages τ j) t)) +
        t • ∑ j, T.1 i j • (iteratedFDeriv ℝ 3 V (s.stages t j) (fun _ => deriv (fun τ => s.stages τ j) t) +
          iteratedFDeriv ℝ 2 V (s.stages t j) ![iteratedDeriv 2 (fun τ => s.stages τ j) t, deriv (fun τ => s.stages τ j) t] +
          2 • iteratedFDeriv ℝ 2 V (s.stages t j) ![deriv (fun τ => s.stages τ j) t, iteratedDeriv 2 (fun τ => s.stages τ j) t] +
          fderiv ℝ V (s.stages t j) (iteratedDeriv 3 (fun τ => s.stages τ j) t))) := by
  let Z := s.stages
  have hZ_in : ∀ t ∈ Ioo (-2 * H) (2 * H), ‖Z t‖ < d := fun t ht =>
    s.inside t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
  have hZ_in_i : ∀ t ∈ Ioo (-2 * H) (2 * H), ∀ i, ‖Z t i‖ ≤ d := fun t ht i =>
    (norm_le_pi_norm (Z t) i).trans (hZ_in t ht).le
  have hZ_rows : ∀ t ∈ Ioo (-2 * H) (2 * H), Stages T.1 V t q (Z t) :=
    fun t ht => s.rows t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
  have hZ_reg : ∀ t ∈ Ioo (-2 * H) (2 * H), ContDiffAt ℝ ω Z t := by
    intro t ht
    have hsm : |t| * B_tab * K ≤ 1 / 2 := by
      have : |t| ≤ 2 * H := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      calc |t| * B_tab * K ≤ 2 * H * B_tab * K := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hBt0) hK
        _ ≤ 1 / 2 := small_st
    obtain ⟨_, g, hg_reg, _, _, hg_ev⟩ := stage_germ (s := Z t) (hZ_in t ht) (hZ_rows t ht)
      hK row hV_lip hsm (fun i => hreg _ (hZ_in_i t ht i))
    have hg_ball : ∀ᶠ τ in 𝓝 t, ‖g (τ, q)‖ ≤ d ∧ Stages T.1 V τ q (g (τ, q)) ∧ |τ| ≤ 2 * H := by
      have h1 : ∀ᶠ τ in 𝓝 t, Stages T.1 V τ q (g (τ, q)) ∧ ∀ i, g (τ, q) i ∈ ball (0 : Plane) d :=
        (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hg_ev
      have h2 : ∀ᶠ τ in 𝓝 t, τ ∈ Ioo (-2 * H) (2 * H) := isOpen_Ioo.mem_nhds ht
      filter_upwards [h1, h2] with τ hτ1 hτ2
      refine ⟨(pi_norm_le_iff_of_nonneg hd.le).2 fun i => ?_, hτ1.1,
        by rw [abs_le]; constructor <;> linarith [hτ2.1, hτ2.2]⟩
      have hi := hτ1.2 i
      rw [mem_ball, dist_zero_right] at hi
      exact hi.le
    have hev : Z =ᶠ[𝓝 t] fun τ => g (τ, q) := by
      filter_upwards [hg_ball] with τ ⟨hb, hr, hτH⟩
      exact (s.unique τ hτH _ hb hr).symm
    exact (hg_reg.comp t (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq hev
  let Z₁ : ℝ → Fin n → Plane := fun t i => deriv (fun τ => Z τ i) t
  let Z₂ : ℝ → Fin n → Plane := fun t i => iteratedDeriv 2 (fun τ => Z τ i) t
  let Z₃ : ℝ → Fin n → Plane := fun t i => iteratedDeriv 3 (fun τ => Z τ i) t
  have hZi_reg : ∀ i, ∀ t ∈ Ioo (-2 * H) (2 * H), ContDiffAt ℝ ω (fun τ => Z τ i) t := fun i t ht =>
    (contDiffAt_pi.mp (hZ_reg t ht)) i
  let f : Fin n → ℝ → Plane := fun j τ => V (Z τ j)
  let f₁ : Fin n → ℝ → Plane := fun j t => fderiv ℝ V (Z t j) (Z₁ t j)
  let f₂ : Fin n → ℝ → Plane := fun j t =>
    iteratedFDeriv ℝ 2 V (Z t j) (fun _ => Z₁ t j) + fderiv ℝ V (Z t j) (Z₂ t j)
  let f₃ : Fin n → ℝ → Plane := fun j t =>
    iteratedFDeriv ℝ 3 V (Z t j) (fun _ => Z₁ t j) +
      iteratedFDeriv ℝ 2 V (Z t j) ![Z₂ t j, Z₁ t j] +
      2 • iteratedFDeriv ℝ 2 V (Z t j) ![Z₁ t j, Z₂ t j] +
      fderiv ℝ V (Z t j) (Z₃ t j)
  have hf_reg : ∀ j, ∀ t ∈ Ioo (-2 * H) (2 * H), ContDiffAt ℝ ω (f j) t := fun j t ht =>
    (hreg (Z t j) (hZ_in_i t ht j)).comp t (hZi_reg j t ht)
  have hf1_eq : ∀ j, ∀ t ∈ Ioo (-2 * H) (2 * H), deriv (f j) t = f₁ j t := fun j t ht => by
    have hv := ((hreg (Z t j) (hZ_in_i t ht j)).differentiableAt (by decide)).hasFDerivAt
    have hz := ((hZi_reg j t ht).differentiableAt (by decide)).hasDerivAt
    exact (hv.comp_hasDerivAt t hz).deriv
  have hf2_eq : ∀ j, ∀ t ∈ Ioo (-2 * H) (2 * H), iteratedDeriv 2 (f j) t = f₂ j t := fun j t ht =>
    iteratedDeriv_vcomp_two ((hreg (Z t j) (hZ_in_i t ht j)).of_le (by simp))
      ((hZi_reg j t ht).of_le (by simp))
  have hf3_eq : ∀ j, ∀ t ∈ Ioo (-2 * H) (2 * H), iteratedDeriv 3 (f j) t = f₃ j t := fun j t ht =>
    iteratedDeriv_vcomp_three ((hreg (Z t j) (hZ_in_i t ht j)).of_le (by simp))
      ((hZi_reg j t ht).of_le (by simp))
  have hZ_k_eq : ∀ i, ∀ k : ℕ, k ≤ 2 → ∀ t ∈ Ioo (-2 * H) (2 * H),
      iteratedDeriv (k + 1) (fun τ => Z τ i) t =
        ((k + 1 : ℕ) : ℝ) • ∑ j, T.1 i j • iteratedDeriv k (f j) t +
        t • ∑ j, T.1 i j • iteratedDeriv (k + 1) (f j) t := by
    intro i k _ t ht
    let S : ℝ → Plane := fun τ => ∑ j, T.1 i j • f j τ
    have hS_reg : ContDiffAt ℝ ω S t := ContDiffAt.sum fun j _ => (hf_reg j t ht).const_smul (T.1 i j)
    have hS_d (m : ℕ) : iteratedDeriv m S t = ∑ j, T.1 i j • iteratedDeriv m (f j) t := by
      dsimp only [S]
      rw [iteratedDeriv_fun_sum fun j _ => ((hf_reg j t ht).of_le (by simp)).const_smul (T.1 i j)]
      apply Finset.sum_congr rfl
      intro j _
      exact iteratedDeriv_const_smul_field (T.1 i j) (f j)
    have hev : (fun τ => Z τ i) =ᶠ[𝓝 t] fun τ => q + τ • S τ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
      exact hZ_rows τ hτ i
    rw [hev.iteratedDeriv_eq (k + 1), iteratedDeriv_const_add (by omega)]
    have hsm := iteratedDerivWithin_smul (n := k + 1) (f := (id : ℝ → ℝ)) (g := S)
      (Set.mem_univ t) uniqueDiffOn_univ (by fun_prop) (hS_reg.of_le (by simp)).contDiffWithinAt
    simp only [iteratedDerivWithin_univ] at hsm
    change iteratedDeriv (k + 1) ((id : ℝ → ℝ) • S) t = _
    rw [hsm]
    have hsum : ∑ m ∈ Finset.range (k + 2),
        ((k + 1).choose m) • (iteratedDeriv m (id : ℝ → ℝ) t • iteratedDeriv (k + 1 - m) S t) =
        t • iteratedDeriv (k + 1) S t + ((k + 1 : ℕ) : ℝ) • iteratedDeriv k S t := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, iteratedDeriv_zero, id_eq, Nat.sub_zero, one_smul]
      have htail : ∑ m ∈ Finset.range (k + 1),
          ((k + 1).choose (m + 1)) • (iteratedDeriv (m + 1) (id : ℝ → ℝ) t • iteratedDeriv (k + 1 - (m + 1)) S t) =
          ((k + 1 : ℕ) : ℝ) • iteratedDeriv k S t := by
        rw [Finset.sum_eq_single 0]
        · rw [zero_add, Nat.choose_one_right, Nat.add_sub_cancel, iteratedDeriv_one, deriv_id, one_smul]
          exact (Nat.cast_smul_eq_nsmul ℝ (k + 1) (iteratedDeriv k S t)).symm
        · intro m _ hm0
          rw [iteratedDeriv_id]
          have hne0 : m + 1 ≠ 0 := by omega
          have hne1 : m + 1 ≠ 1 := by omega
          simp only [hne0, hne1, ↓reduceIte, zero_smul, smul_zero]
        · simp
      rw [htail, add_comm]
    rw [hsum, add_comm, hS_d k, hS_d (k + 1)]
  refine ⟨hZi_reg, hZ_in_i, hZ_rows, ?_, ?_, ?_⟩
  · intro i t ht
    have h := hZ_k_eq i 0 (by decide) t ht
    simpa [Z₁, iteratedDeriv_zero, iteratedDeriv_one, one_smul, hf1_eq _ t ht] using h
  · intro i t ht
    have h := hZ_k_eq i 1 (by decide) t ht
    have heq1 : (∑ j, T.1 i j • iteratedDeriv 1 (f j) t) = ∑ j, T.1 i j • f₁ j t := by
      apply Finset.sum_congr rfl; intro j _; rw [iteratedDeriv_one, hf1_eq j t ht]
    have heq2 : (∑ j, T.1 i j • iteratedDeriv 2 (f j) t) = ∑ j, T.1 i j • f₂ j t := by
      apply Finset.sum_congr rfl; intro j _; rw [hf2_eq j t ht]
    rw [heq1, heq2] at h
    dsimp only [Z₂, Z₁, Z, f₁, f₂] at h ⊢
    exact h
  · intro i t ht
    have h := hZ_k_eq i 2 (by decide) t ht
    have heq2 : (∑ j, T.1 i j • iteratedDeriv 2 (f j) t) = ∑ j, T.1 i j • f₂ j t := by
      apply Finset.sum_congr rfl; intro j _; rw [hf2_eq j t ht]
    have heq3 : (∑ j, T.1 i j • iteratedDeriv 3 (f j) t) = ∑ j, T.1 i j • f₃ j t := by
      apply Finset.sum_congr rfl; intro j _; rw [hf3_eq j t ht]
    rw [heq2, heq3] at h
    dsimp only [Z₃, Z₂, Z₁, Z, f₂, f₃] at h ⊢
    exact h

private theorem stage_path_first_deriv_bound {n : ℕ} {T : Table n} {V : Plane → Plane}
    {d K B_tab H M_v M_vv r : ℝ}
    (hd : 0 < d) (hK : 1 ≤ K) (hBt1 : 1 ≤ B_tab) (hH : 0 < H)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hMv0 : 0 ≤ M_v) (hMvv0 : 0 ≤ M_vv)
    (row : A06.RowBound T.1 B_tab)
    (hreg : ∀ u, ‖u‖ ≤ d → ContDiffAt ℝ ω V u)
    (hjet : ∀ u, ‖u‖ ≤ d → JetBound (𝕜 := ℝ) 4 K V u)
    (small_st : 2 * H * B_tab * K ≤ 1 / 2)
    {q : Plane} (hq : ‖q‖ ≤ d / 2)
    (hVq : ‖V q‖ ≤ M_v * r^2) (hfVq : ‖fderiv ℝ V q (V q)‖ ≤ M_vv * r^4)
    (s : StagePath T V d (2 * H) B_tab q)
    (hZ_in_i : ∀ t ∈ Ioo (-2 * H) (2 * H), ∀ i, ‖s.stages t i‖ ≤ d)
    (hZ_rows : ∀ t ∈ Ioo (-2 * H) (2 * H), Stages T.1 V t q (s.stages t))
    (hZ₁_eq : ∀ i, ∀ t ∈ Ioo (-2 * H) (2 * H),
      deriv (fun τ => s.stages τ i) t =
        ∑ j, T.1 i j • V (s.stages t j) + t • ∑ j, T.1 i j • fderiv ℝ V (s.stages t j) (deriv (fun τ => s.stages τ j) t)) :
    (∀ t ∈ Icc (-H) H, ∀ i, ‖deriv (fun τ => s.stages τ i) t‖ ≤ stageC_Z1 K B_tab H M_v M_vv * r^2) ∧
    (∀ t ∈ Icc (-H) H, ∀ j, ‖fderiv ℝ V (s.stages t j) (deriv (fun τ => s.stages τ j) t)‖ ≤
      stageC_df1 K B_tab H M_v M_vv * r^4) := by
  have hK0 : 0 ≤ K := by linarith
  have hBt0 : 0 ≤ B_tab := by linarith
  have hV_bd2 : ∀ u, ‖u‖ ≤ d → ‖iteratedFDeriv ℝ 2 V u‖ ≤ K := fun u hu => (hjet u hu).2 2 (by decide)
  have hV_fd1 : ∀ u, ‖u‖ ≤ d → ‖fderiv ℝ V u‖ ≤ K := fun u hu => by
    rw [← norm_iteratedFDeriv_one]; exact (hjet u hu).2 1 (by decide)
  have hV_fd2 : ∀ u, ‖u‖ ≤ d → ‖fderiv ℝ (fderiv ℝ V) u‖ ≤ K := fun u hu => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hV_bd2 u hu
  let Z := s.stages
  let Z₁ : ℝ → Fin n → Plane := fun t i => deriv (fun τ => Z τ i) t
  let f : Fin n → ℝ → Plane := fun j τ => V (Z τ j)
  let f₁ : Fin n → ℝ → Plane := fun j t => fderiv ℝ V (Z t j) (Z₁ t j)
  have hIcc_sub : Icc (-H) H ⊆ Ioo (-2 * H) (2 * H) := fun t ht =>
    ⟨by linarith [ht.1, hH], by linarith [ht.2, hH]⟩
  have hr4 : 0 ≤ r^4 := pow_nonneg hr0 4
  have hr2 : 0 ≤ r^2 := sq_nonneg r
  have hr4_le_r2 : r^4 ≤ r^2 := by
    calc r^4 = r^2 * r^2 := by ring
      _ ≤ r^2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1) hr2
      _ = r^2 := mul_one _
  have htr : ∀ t ∈ Icc (-H) H, |t| ≤ H := fun t ht => abs_le.mpr ht
  have hsmall_t : ∀ t ∈ Icc (-H) H, |t| * B_tab * K ≤ 1 / 2 := fun t ht =>
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (htr t ht) hBt0) hK0).trans
      (by linarith [small_st, hBt0, hK0, hH])
  have hZ_travel : ∀ t ∈ Icc (-H) H, ∀ i, ‖Z t i - q‖ ≤ 2 * B_tab * |t| * M_v * r^2 := fun t ht i => by
    have htrv := s.travel t (by linarith [htr t ht]) i
    calc ‖Z t i - q‖ ≤ 2 * B_tab * |t| * ‖V q‖ := htrv
      _ ≤ 2 * B_tab * |t| * (M_v * r^2) := mul_le_mul_of_nonneg_left hVq (by positivity)
      _ = 2 * B_tab * |t| * M_v * r^2 := by ring
  let C_E := stageC_E K B_tab H M_v M_vv
  have hCE0 : 0 ≤ C_E := by dsimp [C_E, stageC_E]; positivity
  have hE_bd : ∀ t ∈ Icc (-H) H, ∀ i, ‖f i t - V q‖ ≤ C_E * |t| * r^4 := by
    intro t ht i
    have ht_oo := hIcc_sub ht
    let E := ‖fun j => f j t - V q‖
    have hEt : ∀ j, ‖f j t - V q‖ ≤ E := fun j => norm_le_pi_norm (fun k => f k t - V q) j
    have hrow_eq (j : Fin n) : f j t - V q =
        (V (Z t j) - V q - fderiv ℝ V q (Z t j - q)) +
        t • ∑ k, T.1 j k • (fderiv ℝ V q (f k t - V q) + fderiv ℝ V q (V q)) := by
      have hsub : Z t j - q = t • ∑ k, T.1 j k • f k t := by
        dsimp only [Z, f]
        rw [hZ_rows t ht_oo j, add_sub_cancel_left]
      have hadd : fderiv ℝ V q (Z t j - q) =
          t • ∑ k, T.1 j k • (fderiv ℝ V q (f k t - V q) + fderiv ℝ V q (V q)) := by
        rw [hsub, map_smul, map_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [map_smul, ← map_add, sub_add_cancel]
      rw [← hadd]
      change V (Z t j) - V q = (V (Z t j) - V q - fderiv ℝ V q (Z t j - q)) + fderiv ℝ V q (Z t j - q)
      abel
    have hbound_j (j : Fin n) : ‖f j t - V q‖ ≤
        (4 * K * B_tab^2 * M_v^2 * H * |t| * r^4 + |t| * B_tab * M_vv * r^4) +
        (|t| * B_tab * K) * E := by
      rw [hrow_eq j]
      refine (norm_add_le ..).trans ?_
      have hmvt : ‖V (Z t j) - V q - fderiv ℝ V q (Z t j - q)‖ ≤
          4 * K * B_tab^2 * M_v^2 * H * |t| * r^4 := by
        have hm := mvt_second_order_plane (fun u hu => (hreg u hu).of_le (by decide))
          hV_bd2 (by linarith [hq] : ‖q‖ ≤ d) (hZ_in_i t ht_oo j)
        have htrv := hZ_travel t ht j
        have h1 : ‖Z t j - q‖ ^ 2 ≤ (2 * B_tab * |t| * M_v * r^2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htrv 2
        have h2 : |t| ^ 2 ≤ H * |t| := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (htr t ht) (abs_nonneg _)
        calc ‖V (Z t j) - V q - fderiv ℝ V q (Z t j - q)‖
            ≤ K * ‖Z t j - q‖ ^ 2 := hm
          _ ≤ K * (2 * B_tab * |t| * M_v * r^2) ^ 2 := mul_le_mul_of_nonneg_left h1 hK0
          _ = 4 * K * B_tab^2 * M_v^2 * |t|^2 * r^4 := by ring
          _ ≤ 4 * K * B_tab^2 * M_v^2 * (H * |t|) * r^4 := by gcongr
          _ = 4 * K * B_tab^2 * M_v^2 * H * |t| * r^4 := by ring
      have hlin : ‖t • ∑ k, T.1 j k • (fderiv ℝ V q (f k t - V q) + fderiv ℝ V q (V q))‖ ≤
          |t| * B_tab * (K * E + M_vv * r^4) := by
        rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left
          (weighted_sum (M := K * E + M_vv * r^4) _ _ (row j) (by positivity) fun k => ?_)
          (abs_nonneg _)).trans_eq (by ring)
        refine (norm_add_le ..).trans (add_le_add ?_ hfVq)
        exact ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hV_fd1 q (by linarith)) (norm_nonneg _))).trans
          (mul_le_mul_of_nonneg_left (hEt k) hK0)
      linarith [hmvt, hlin]
    have hE_le : E ≤ (4 * K * B_tab^2 * M_v^2 * H * |t| * r^4 + |t| * B_tab * M_vv * r^4) +
        (|t| * B_tab * K) * E :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 hbound_j
    have hE_ab := half_absorb (by positivity) (hsmall_t t ht) (norm_nonneg _) hE_le
    calc ‖f i t - V q‖ ≤ E := hEt i
      _ ≤ 2 * (4 * K * B_tab^2 * M_v^2 * H * |t| * r^4 + |t| * B_tab * M_vv * r^4) := hE_ab
      _ = C_E * |t| * r^4 := by dsimp [C_E, stageC_E]; ring
  let C_Z1 := stageC_Z1 K B_tab H M_v M_vv
  have hCZ10 : 0 ≤ C_Z1 := by dsimp [C_Z1, stageC_Z1, stageC_E]; positivity
  have hZ₁_bd : ∀ t ∈ Icc (-H) H, ∀ i, ‖Z₁ t i‖ ≤ C_Z1 * r^2 := fun t ht i => by
    have ht_oo := hIcc_sub ht
    let N1 := ‖Z₁ t‖
    have hf_sz : ∀ j, ‖f j t‖ ≤ (M_v + C_E * H) * r^2 := fun j => by
      have tri := norm_le_norm_sub_add (f j t) (V q)
      have hE := (hE_bd t ht j).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (htr t ht) hCE0) hr4)
      calc ‖f j t‖ ≤ C_E * H * r^4 + M_v * r^2 := by linarith
        _ ≤ C_E * H * r^2 + M_v * r^2 := by gcongr
        _ = (M_v + C_E * H) * r^2 := by ring
    have hbd_j (j : Fin n) : ‖Z₁ t j‖ ≤ B_tab * ((M_v + C_E * H) * r^2) + (|t| * B_tab * K) * N1 := by
      dsimp only [Z₁, Z, f, f₁]
      rw [hZ₁_eq j t ht_oo]
      refine (norm_add_le ..).trans (add_le_add ?_ ?_)
      · exact weighted_sum _ _ (row j) (by positivity) hf_sz
      · rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left (weighted_sum (M := K * N1) _ _ (row j) (by positivity) fun k => ?_) (abs_nonneg _)).trans_eq (by ring)
        exact ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hV_fd1 _ (hZ_in_i t ht_oo k)) (norm_nonneg _))).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Z₁ t) k) hK0)
    have hN1 := half_absorb (by positivity) (hsmall_t t ht) (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 hbd_j)
    calc ‖Z₁ t i‖ ≤ N1 := norm_le_pi_norm (Z₁ t) i
      _ ≤ 2 * (B_tab * ((M_v + C_E * H) * r^2)) := hN1
      _ = C_Z1 * r^2 := by dsimp [C_Z1, stageC_Z1, C_E]; ring
  let C_E1 := 2 * (B_tab * C_E * H + H * B_tab * (K * (2 * B_tab * M_v * H) * C_Z1 + B_tab * M_vv))
  let C_df1 := stageC_df1 K B_tab H M_v M_vv
  have hE1_bd : ∀ t ∈ Icc (-H) H, ∀ i, ‖Z₁ t i - ∑ j, T.1 i j • V q‖ ≤ C_E1 * r^4 := by
    intro t ht i
    have ht_oo := hIcc_sub ht
    let E1 := ‖fun j => Z₁ t j - ∑ k, T.1 j k • V q‖
    have hE1j (j : Fin n) : ‖Z₁ t j - ∑ k, T.1 j k • V q‖ ≤ E1 :=
      norm_le_pi_norm (fun j => Z₁ t j - ∑ k, T.1 j k • V q) j
    have hf1_est (k : Fin n) :
        ‖f₁ k t‖ ≤ (K * (2 * B_tab * M_v * H) * C_Z1 + B_tab * M_vv) * r^4 + K * E1 := by
      have heq : f₁ k t = (fderiv ℝ V (Z t k) - fderiv ℝ V q) (Z₁ t k) +
          fderiv ℝ V q (Z₁ t k - ∑ m, T.1 k m • V q) +
          ∑ m, T.1 k m • fderiv ℝ V q (V q) := by
        dsimp [f₁]
        rw [sub_apply, map_sub, map_sum]
        simp_rw [map_smul]
        abel
      rw [heq]
      have h1 : ‖(fderiv ℝ V (Z t k) - fderiv ℝ V q) (Z₁ t k)‖ ≤ K * (2 * B_tab * M_v * H) * C_Z1 * r^4 := by
        have hconv : Convex ℝ (closedBall (0 : Plane) d) := convex_closedBall 0 d
        have hlip := hconv.norm_image_sub_le_of_norm_fderiv_le
          (fun z hz => ((hreg z (mem_closedBall_zero_iff.mp hz)).fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
          (fun z hz => hV_fd2 z (mem_closedBall_zero_iff.mp hz))
          (mem_closedBall_zero_iff.mpr (by linarith [hq] : ‖q‖ ≤ d))
          (mem_closedBall_zero_iff.mpr (hZ_in_i t ht_oo k))
        have htrv : ‖Z t k - q‖ ≤ 2 * B_tab * H * M_v * r^2 := by
          calc ‖Z t k - q‖ ≤ 2 * B_tab * |t| * M_v * r^2 := hZ_travel t ht k
            _ ≤ 2 * B_tab * H * M_v * r^2 := by gcongr; exact htr t ht
        calc ‖(fderiv ℝ V (Z t k) - fderiv ℝ V q) (Z₁ t k)‖
            ≤ ‖fderiv ℝ V (Z t k) - fderiv ℝ V q‖ * ‖Z₁ t k‖ := ContinuousLinearMap.le_opNorm ..
          _ ≤ (K * (2 * B_tab * H * M_v * r^2)) * (C_Z1 * r^2) :=
              mul_le_mul (hlip.trans (mul_le_mul_of_nonneg_left htrv hK0)) (hZ₁_bd t ht k) (norm_nonneg _) (by positivity)
          _ = K * (2 * B_tab * M_v * H) * C_Z1 * r^4 := by ring
      have h2 : ‖fderiv ℝ V q (Z₁ t k - ∑ m, T.1 k m • V q)‖ ≤ K * E1 :=
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hV_fd1 q (by linarith)) (norm_nonneg _))).trans
          (mul_le_mul_of_nonneg_left (hE1j k) hK0)
      have h3 : ‖∑ m, T.1 k m • fderiv ℝ V q (V q)‖ ≤ B_tab * (M_vv * r^4) :=
        weighted_sum _ _ (row k) (by positivity) fun _ => hfVq
      linarith [norm_add_le ((fderiv ℝ V (Z t k) - fderiv ℝ V q) (Z₁ t k) +
          fderiv ℝ V q (Z₁ t k - ∑ m, T.1 k m • V q)) (∑ m, T.1 k m • fderiv ℝ V q (V q)),
        norm_add_le ((fderiv ℝ V (Z t k) - fderiv ℝ V q) (Z₁ t k)) (fderiv ℝ V q (Z₁ t k - ∑ m, T.1 k m • V q))]
    have hbd_j (j : Fin n) : ‖Z₁ t j - ∑ k, T.1 j k • V q‖ ≤
        (B_tab * C_E * H + H * B_tab * (K * (2 * B_tab * M_v * H) * C_Z1 + B_tab * M_vv)) * r^4 +
        (|t| * B_tab * K) * E1 := by
      have hsub : Z₁ t j - ∑ k, T.1 j k • V q =
          ∑ k, T.1 j k • (f k t - V q) + t • ∑ k, T.1 j k • f₁ k t := by
        dsimp only [Z₁, Z, f, f₁]
        rw [hZ₁_eq j t ht_oo]; simp_rw [smul_sub, Finset.sum_sub_distrib]; abel
      rw [hsub]
      have hS1 : ‖∑ k, T.1 j k • (f k t - V q)‖ ≤ B_tab * (C_E * H * r^4) :=
        weighted_sum _ _ (row j) (by positivity) fun k =>
          (hE_bd t ht k).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (htr t ht) hCE0) hr4)
      have hpos_s2 : 0 ≤ (K * (2 * B_tab * M_v * H) * C_Z1 + B_tab * M_vv) * r^4 + K * E1 :=
        add_nonneg
          (mul_nonneg
            (add_nonneg (mul_nonneg (mul_nonneg hK0 (by positivity)) hCZ10) (mul_nonneg hBt0 hMvv0))
            hr4)
          (mul_nonneg hK0 (norm_nonneg _))
      have hS2 : ‖t • ∑ k, T.1 j k • f₁ k t‖ ≤
          |t| * B_tab * ((K * (2 * B_tab * M_v * H) * C_Z1 + B_tab * M_vv) * r^4 + K * E1) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left
          (weighted_sum (M := (K * (2 * B_tab * M_v * H) * C_Z1 + B_tab * M_vv) * r^4 + K * E1)
            _ _ (row j) hpos_s2 hf1_est) (abs_nonneg _)).trans_eq (by ring)
      have hS2' : |t| * B_tab * ((K * (2 * B_tab * M_v * H) * C_Z1 + B_tab * M_vv) * r^4) ≤
          H * B_tab * (K * (2 * B_tab * M_v * H) * C_Z1 + B_tab * M_vv) * r^4 := by
        have hpos_coef : 0 ≤ (K * (2 * B_tab * M_v * H) * C_Z1 + B_tab * M_vv) * r^4 := by positivity
        calc |t| * B_tab * ((K * (2 * B_tab * M_v * H) * C_Z1 + B_tab * M_vv) * r^4)
            ≤ H * B_tab * ((K * (2 * B_tab * M_v * H) * C_Z1 + B_tab * M_vv) * r^4) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (htr t ht) hBt0) hpos_coef
          _ = H * B_tab * (K * (2 * B_tab * M_v * H) * C_Z1 + B_tab * M_vv) * r^4 := by ring
      linarith [norm_add_le (∑ k, T.1 j k • (f k t - V q)) (t • ∑ k, T.1 j k • f₁ k t)]
    have hE1_pi : E1 ≤
        (B_tab * C_E * H + H * B_tab * (K * (2 * B_tab * M_v * H) * C_Z1 + B_tab * M_vv)) * r^4 +
        (|t| * B_tab * K) * E1 :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 hbd_j
    have hE1_le := half_absorb (b := |t| * B_tab * K) (by positivity) (hsmall_t t ht) (norm_nonneg _) hE1_pi
    calc ‖Z₁ t i - ∑ j, T.1 i j • V q‖ ≤ E1 := hE1j i
      _ ≤ 2 * ((B_tab * C_E * H + H * B_tab * (K * (2 * B_tab * M_v * H) * C_Z1 + B_tab * M_vv)) * r^4) := hE1_le
      _ = C_E1 * r^4 := by dsimp [C_E1]; ring
  refine ⟨hZ₁_bd, fun t ht j => ?_⟩
  have ht_oo := hIcc_sub ht
  have heq : f₁ j t = (fderiv ℝ V (Z t j) - fderiv ℝ V q) (Z₁ t j) +
      fderiv ℝ V q (Z₁ t j - ∑ m, T.1 j m • V q) +
      ∑ m, T.1 j m • fderiv ℝ V q (V q) := by
    dsimp [f₁]
    rw [sub_apply, map_sub, map_sum]
    simp_rw [map_smul]
    abel
  change ‖f₁ j t‖ ≤ C_df1 * r^4
  rw [heq]
  have h1 : ‖(fderiv ℝ V (Z t j) - fderiv ℝ V q) (Z₁ t j)‖ ≤ K * (2 * B_tab * M_v * H) * C_Z1 * r^4 := by
    have hconv : Convex ℝ (closedBall (0 : Plane) d) := convex_closedBall 0 d
    have hlip := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hreg z (mem_closedBall_zero_iff.mp hz)).fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
      (fun z hz => hV_fd2 z (mem_closedBall_zero_iff.mp hz))
      (mem_closedBall_zero_iff.mpr (by linarith [hq] : ‖q‖ ≤ d))
      (mem_closedBall_zero_iff.mpr (hZ_in_i t ht_oo j))
    have htrv : ‖Z t j - q‖ ≤ 2 * B_tab * H * M_v * r^2 := by
      calc ‖Z t j - q‖ ≤ 2 * B_tab * |t| * M_v * r^2 := hZ_travel t ht j
        _ ≤ 2 * B_tab * H * M_v * r^2 := by gcongr; exact htr t ht
    calc ‖(fderiv ℝ V (Z t j) - fderiv ℝ V q) (Z₁ t j)‖
        ≤ ‖fderiv ℝ V (Z t j) - fderiv ℝ V q‖ * ‖Z₁ t j‖ := ContinuousLinearMap.le_opNorm ..
      _ ≤ (K * (2 * B_tab * H * M_v * r^2)) * (C_Z1 * r^2) :=
          mul_le_mul (hlip.trans (mul_le_mul_of_nonneg_left htrv hK0)) (hZ₁_bd t ht j) (norm_nonneg _) (by positivity)
      _ = K * (2 * B_tab * M_v * H) * C_Z1 * r^4 := by ring
  have h2 : ‖fderiv ℝ V q (Z₁ t j - ∑ m, T.1 j m • V q)‖ ≤ K * (C_E1 * r^4) :=
    (ContinuousLinearMap.le_opNorm ..).trans (mul_le_mul (hV_fd1 q (by linarith)) (hE1_bd t ht j) (norm_nonneg _) hK0)
  have h3 : ‖∑ m, T.1 j m • fderiv ℝ V q (V q)‖ ≤ B_tab * (M_vv * r^4) :=
    weighted_sum _ _ (row j) (by positivity) fun _ => hfVq
  refine ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add h1 h2)) h3)).trans_eq ?_
  dsimp [C_df1, stageC_df1, C_E1, C_E, C_Z1]; ring

private theorem stage_path_third_deriv_bound {n : ℕ} {T : Table n} {V : Plane → Plane}
    {d K B_tab H M_v M_vv r : ℝ}
    (hd : 0 < d) (hK : 1 ≤ K) (hBt1 : 1 ≤ B_tab) (hH : 0 < H)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hMv0 : 0 ≤ M_v) (hMvv0 : 0 ≤ M_vv)
    (row : A06.RowBound T.1 B_tab) (wt : ∑ i, |T.2.1 i| ≤ B_tab)
    (hreg : ∀ u, ‖u‖ ≤ d → ContDiffAt ℝ ω V u)
    (hjet : ∀ u, ‖u‖ ≤ d → JetBound (𝕜 := ℝ) 4 K V u)
    (small_st : 2 * H * B_tab * K ≤ 1 / 2)
    {q : Plane} (hq : ‖q‖ ≤ d / 2)
    (hVq : ‖V q‖ ≤ M_v * r^2) (hfVq : ‖fderiv ℝ V q (V q)‖ ≤ M_vv * r^4)
    (s : StagePath T V d (2 * H) B_tab q) :
    (∀ i, ∀ t ∈ Ioo (-2 * H) (2 * H), ContDiffAt ℝ ω (fun τ => s.stages τ i) t) ∧
      (∀ t ∈ Icc (-H) H,
        ContDiffAt ℝ 3 (fun τ => ∑ i, T.2.1 i • V (s.stages τ i)) t ∧
        ‖iteratedDeriv 3 (fun τ => ∑ i, T.2.1 i • V (s.stages τ i)) t‖ ≤
          stageThirdDerivBound K B_tab H M_v M_vv * r^4) := by
  have hK0 : 0 ≤ K := by linarith
  have hBt0 : 0 ≤ B_tab := by linarith
  have hV_lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u - V v‖ ≤ K * ‖u - v‖ := fun u v hu hv => by
    have hconv : Convex ℝ (closedBall (0 : Plane) d) := convex_closedBall 0 d
    exact hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hreg z (mem_closedBall_zero_iff.mp hz)).differentiableAt (by decide)))
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact (hjet z (mem_closedBall_zero_iff.mp hz)).2 1 (by decide))
      (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
  have hV_bd2 : ∀ u, ‖u‖ ≤ d → ‖iteratedFDeriv ℝ 2 V u‖ ≤ K := fun u hu => (hjet u hu).2 2 (by decide)
  have hV_bd3 : ∀ u, ‖u‖ ≤ d → ‖iteratedFDeriv ℝ 3 V u‖ ≤ K := fun u hu => (hjet u hu).2 3 (by decide)
  have hV_fd1 : ∀ u, ‖u‖ ≤ d → ‖fderiv ℝ V u‖ ≤ K := fun u hu => by
    rw [← norm_iteratedFDeriv_one]; exact (hjet u hu).2 1 (by decide)
  obtain ⟨hZi_reg, hZ_in_i, hZ_rows, hZ₁_eq, hZ₂_eq, hZ₃_eq⟩ :=
    stage_path_reg_equations hd hK0 hBt0 hH row hreg hV_lip small_st s
  obtain ⟨hZ₁_bd, hf1_bd⟩ :=
    stage_path_first_deriv_bound hd hK hBt1 hH hr0 hr1 hMv0 hMvv0 row hreg hjet small_st hq hVq hfVq s
      hZ_in_i hZ_rows hZ₁_eq
  let Z := s.stages
  let Z₁ : ℝ → Fin n → Plane := fun t i => deriv (fun τ => Z τ i) t
  let Z₂ : ℝ → Fin n → Plane := fun t i => iteratedDeriv 2 (fun τ => Z τ i) t
  let Z₃ : ℝ → Fin n → Plane := fun t i => iteratedDeriv 3 (fun τ => Z τ i) t
  let f : Fin n → ℝ → Plane := fun j τ => V (Z τ j)
  let f₁ : Fin n → ℝ → Plane := fun j t => fderiv ℝ V (Z t j) (Z₁ t j)
  let f₂ : Fin n → ℝ → Plane := fun j t =>
    iteratedFDeriv ℝ 2 V (Z t j) (fun _ => Z₁ t j) + fderiv ℝ V (Z t j) (Z₂ t j)
  let f₃ : Fin n → ℝ → Plane := fun j t =>
    iteratedFDeriv ℝ 3 V (Z t j) (fun _ => Z₁ t j) +
      iteratedFDeriv ℝ 2 V (Z t j) ![Z₂ t j, Z₁ t j] +
      2 • iteratedFDeriv ℝ 2 V (Z t j) ![Z₁ t j, Z₂ t j] +
      fderiv ℝ V (Z t j) (Z₃ t j)
  have hf_reg : ∀ j, ∀ t ∈ Ioo (-2 * H) (2 * H), ContDiffAt ℝ ω (f j) t := fun j t ht =>
    (hreg (Z t j) (hZ_in_i t ht j)).comp t (hZi_reg j t ht)
  have hf3_eq : ∀ j, ∀ t ∈ Ioo (-2 * H) (2 * H), iteratedDeriv 3 (f j) t = f₃ j t := fun j t ht =>
    iteratedDeriv_vcomp_three ((hreg (Z t j) (hZ_in_i t ht j)).of_le (by simp))
      ((hZi_reg j t ht).of_le (by simp))
  have hIcc_sub : Icc (-H) H ⊆ Ioo (-2 * H) (2 * H) := fun t ht =>
    ⟨by linarith [ht.1, hH], by linarith [ht.2, hH]⟩
  have hr4 : 0 ≤ r^4 := pow_nonneg hr0 4
  have hr2 : 0 ≤ r^2 := sq_nonneg r
  have htr : ∀ t ∈ Icc (-H) H, |t| ≤ H := fun t ht => abs_le.mpr ht
  have hsmall_t : ∀ t ∈ Icc (-H) H, |t| * B_tab * K ≤ 1 / 2 := fun t ht =>
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (htr t ht) hBt0) hK0).trans
      (by linarith [small_st, hBt0, hK0, hH])
  let C_Z1 := stageC_Z1 K B_tab H M_v M_vv
  have hCZ10 : 0 ≤ C_Z1 := by dsimp [C_Z1, stageC_Z1, stageC_E]; positivity
  let C_df1 := stageC_df1 K B_tab H M_v M_vv
  have hCZ10 : 0 ≤ C_Z1 := by dsimp [C_Z1, stageC_Z1, stageC_E]; positivity
  have hCdf10 : 0 ≤ C_df1 := by dsimp [C_df1, stageC_df1, stageC_E, stageC_Z1]; positivity
  let C_Z2 := 2 * (2 * B_tab * C_df1 + H * B_tab * K * C_Z1^2)
  have hCZ20 : 0 ≤ C_Z2 := by positivity
  have hZ₂_bd : ∀ t ∈ Icc (-H) H, ∀ i, ‖Z₂ t i‖ ≤ C_Z2 * r^4 := fun t ht i => by
    have ht_oo := hIcc_sub ht
    let N2 := ‖Z₂ t‖
    have hbd_j (j : Fin n) : ‖Z₂ t j‖ ≤ (2 * B_tab * C_df1 + H * B_tab * K * C_Z1^2) * r^4 + (|t| * B_tab * K) * N2 := by
      dsimp only [Z₂, Z₁, Z, f₁, f₂]
      rw [hZ₂_eq j t ht_oo]
      have hT1 : ‖(2 : ℝ) • ∑ k, T.1 j k • f₁ k t‖ ≤ 2 * B_tab * C_df1 * r^4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two]
        calc 2 * ‖∑ k, T.1 j k • f₁ k t‖ ≤ 2 * (B_tab * (C_df1 * r^4)) :=
              mul_le_mul_of_nonneg_left (weighted_sum _ _ (row j) (by positivity) (hf1_bd t ht)) zero_le_two
          _ = 2 * B_tab * C_df1 * r^4 := by ring
      have hT2 : ‖t • ∑ k, T.1 j k • f₂ k t‖ ≤ H * B_tab * K * C_Z1^2 * r^4 + (|t| * B_tab * K) * N2 := by
        rw [norm_smul, Real.norm_eq_abs]
        have hf2_k (k : Fin n) : ‖f₂ k t‖ ≤ K * C_Z1^2 * r^4 + K * N2 := by
          dsimp [f₂]
          have ha : ‖iteratedFDeriv ℝ 2 V (Z t k) (fun _ => Z₁ t k)‖ ≤ K * C_Z1^2 * r^4 := by
            refine ((iteratedFDeriv ℝ 2 V (Z t k)).le_of_opNorm_le (hV_bd2 _ (hZ_in_i t ht_oo k)) _).trans ?_
            simp only [Finset.prod_const, Finset.card_fin]
            exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hZ₁_bd t ht k) 2) hK0).trans_eq (by ring)
          have hb : ‖fderiv ℝ V (Z t k) (Z₂ t k)‖ ≤ K * N2 :=
            (ContinuousLinearMap.le_opNorm ..).trans
              (mul_le_mul (hV_fd1 _ (hZ_in_i t ht_oo k)) (norm_le_pi_norm (Z₂ t) k) (norm_nonneg _) hK0)
          exact (norm_add_le ..).trans (add_le_add ha hb)
        have hw := weighted_sum _ _ (row j) (by positivity) hf2_k
        have hw' := mul_le_mul_of_nonneg_left hw (abs_nonneg t)
        calc |t| * ‖∑ k, T.1 j k • f₂ k t‖ ≤ |t| * (B_tab * (K * C_Z1^2 * r^4 + K * N2)) := hw'
          _ = |t| * B_tab * K * C_Z1^2 * r^4 + (|t| * B_tab * K) * N2 := by ring
          _ ≤ H * B_tab * K * C_Z1^2 * r^4 + (|t| * B_tab * K) * N2 := by gcongr; exact htr t ht
      linarith [norm_add_le ((2 : ℝ) • ∑ k, T.1 j k • f₁ k t) (t • ∑ k, T.1 j k • f₂ k t)]
    have hN2 := half_absorb (by positivity) (hsmall_t t ht) (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 hbd_j)
    calc ‖Z₂ t i‖ ≤ N2 := norm_le_pi_norm (Z₂ t) i
      _ ≤ 2 * ((2 * B_tab * C_df1 + H * B_tab * K * C_Z1^2) * r^4) := hN2
      _ = C_Z2 * r^4 := by dsimp [C_Z2]; ring
  let C_Z3 := 2 * (3 * B_tab * (K * C_Z1^2 + K * C_Z2) + H * B_tab * (K * C_Z1^3 + 3 * K * C_Z1 * C_Z2))
  have hZ₃_bd : ∀ t ∈ Icc (-H) H, ∀ i, ‖Z₃ t i‖ ≤ C_Z3 * r^4 := fun t ht i => by
    have ht_oo := hIcc_sub ht
    let N3 := ‖Z₃ t‖
    have hf2_bd (k : Fin n) : ‖f₂ k t‖ ≤ (K * C_Z1^2 + K * C_Z2) * r^4 := by
      dsimp [f₂]
      have ha : ‖iteratedFDeriv ℝ 2 V (Z t k) (fun _ => Z₁ t k)‖ ≤ K * C_Z1^2 * r^4 := by
        refine ((iteratedFDeriv ℝ 2 V (Z t k)).le_of_opNorm_le (hV_bd2 _ (hZ_in_i t ht_oo k)) _).trans ?_
        simp only [Finset.prod_const, Finset.card_fin]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hZ₁_bd t ht k) 2) hK0).trans_eq (by ring)
      have hb : ‖fderiv ℝ V (Z t k) (Z₂ t k)‖ ≤ K * C_Z2 * r^4 :=
        ((ContinuousLinearMap.le_opNorm ..).trans
          (mul_le_mul (hV_fd1 _ (hZ_in_i t ht_oo k)) (hZ₂_bd t ht k) (norm_nonneg _) hK0)).trans_eq (by ring)
      exact (norm_add_le ..).trans (add_le_add ha hb) |>.trans_eq (by ring)
    have hf3_bd (k : Fin n) : ‖f₃ k t‖ ≤ (K * C_Z1^3 + 3 * K * C_Z1 * C_Z2) * r^4 + K * N3 := by
      dsimp [f₃]
      have h6 : r^2 * r^2 * r^2 ≤ r^4 := by
        calc r^2 * r^2 * r^2 = r^4 * r^2 := by ring
          _ ≤ r^4 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1) hr4
          _ = r^4 := mul_one _
      have ha : ‖iteratedFDeriv ℝ 3 V (Z t k) (fun _ => Z₁ t k)‖ ≤ K * C_Z1^3 * r^4 := by
        refine ((iteratedFDeriv ℝ 3 V (Z t k)).le_of_opNorm_le (hV_bd3 _ (hZ_in_i t ht_oo k)) _).trans ?_
        simp only [Finset.prod_const, Finset.card_fin]
        calc K * ‖Z₁ t k‖ ^ 3 ≤ K * (C_Z1 * r^2) ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hZ₁_bd t ht k) 3) hK0
          _ = K * C_Z1^3 * (r^2 * r^2 * r^2) := by ring
          _ ≤ K * C_Z1^3 * r^4 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hK0 (pow_nonneg hCZ10 3))
      have hb1 : ‖iteratedFDeriv ℝ 2 V (Z t k) ![Z₂ t k, Z₁ t k]‖ ≤ K * C_Z1 * C_Z2 * r^4 := by
        refine ((iteratedFDeriv ℝ 2 V (Z t k)).le_of_opNorm_le (hV_bd2 _ (hZ_in_i t ht_oo k)) _).trans ?_
        rw [Fin.prod_univ_two]
        have hmul := mul_le_mul (hZ₂_bd t ht k) (hZ₁_bd t ht k) (norm_nonneg _) (mul_nonneg hCZ20 hr4)
        calc K * (‖Z₂ t k‖ * ‖Z₁ t k‖) ≤ K * ((C_Z2 * r^4) * (C_Z1 * r^2)) :=
              mul_le_mul_of_nonneg_left hmul hK0
          _ = K * C_Z1 * C_Z2 * r^4 * r^2 := by ring
          _ ≤ K * C_Z1 * C_Z2 * r^4 * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1)
                (mul_nonneg (mul_nonneg (mul_nonneg hK0 hCZ10) hCZ20) hr4)
          _ = K * C_Z1 * C_Z2 * r^4 := mul_one _
      have hb2 : ‖(2 : ℕ) • iteratedFDeriv ℝ 2 V (Z t k) ![Z₁ t k, Z₂ t k]‖ ≤ 2 * K * C_Z1 * C_Z2 * r^4 := by
        rw [← Nat.cast_smul_eq_nsmul ℝ 2, norm_smul, Real.norm_eq_abs, Nat.cast_ofNat, abs_of_pos zero_lt_two]
        have hmul := mul_le_mul (hZ₁_bd t ht k) (hZ₂_bd t ht k) (norm_nonneg _) (mul_nonneg hCZ10 hr2)
        have h2v : ‖iteratedFDeriv ℝ 2 V (Z t k) ![Z₁ t k, Z₂ t k]‖ ≤ K * ((C_Z1 * r^2) * (C_Z2 * r^4)) := by
          refine ((iteratedFDeriv ℝ 2 V (Z t k)).le_of_opNorm_le (hV_bd2 _ (hZ_in_i t ht_oo k)) _).trans ?_
          rw [Fin.prod_univ_two]
          exact mul_le_mul_of_nonneg_left hmul hK0
        calc 2 * ‖iteratedFDeriv ℝ 2 V (Z t k) ![Z₁ t k, Z₂ t k]‖
            ≤ 2 * (K * ((C_Z1 * r^2) * (C_Z2 * r^4))) := mul_le_mul_of_nonneg_left h2v zero_le_two
          _ = 2 * K * C_Z1 * C_Z2 * r^4 * r^2 := by ring
          _ ≤ 2 * K * C_Z1 * C_Z2 * r^4 * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1)
                (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hK0) hCZ10) hCZ20) hr4)
          _ = 2 * K * C_Z1 * C_Z2 * r^4 := mul_one _
      have hc : ‖fderiv ℝ V (Z t k) (Z₃ t k)‖ ≤ K * N3 :=
        (ContinuousLinearMap.le_opNorm ..).trans
          (mul_le_mul (hV_fd1 _ (hZ_in_i t ht_oo k)) (norm_le_pi_norm (Z₃ t) k) (norm_nonneg _) hK0)
      linarith [norm_add_le (iteratedFDeriv ℝ 3 V (Z t k) (fun _ => Z₁ t k) +
          iteratedFDeriv ℝ 2 V (Z t k) ![Z₂ t k, Z₁ t k] +
          (2 : ℕ) • iteratedFDeriv ℝ 2 V (Z t k) ![Z₁ t k, Z₂ t k]) (fderiv ℝ V (Z t k) (Z₃ t k)),
        norm_add_le (iteratedFDeriv ℝ 3 V (Z t k) (fun _ => Z₁ t k) +
          iteratedFDeriv ℝ 2 V (Z t k) ![Z₂ t k, Z₁ t k]) ((2 : ℕ) • iteratedFDeriv ℝ 2 V (Z t k) ![Z₁ t k, Z₂ t k]),
        norm_add_le (iteratedFDeriv ℝ 3 V (Z t k) (fun _ => Z₁ t k)) (iteratedFDeriv ℝ 2 V (Z t k) ![Z₂ t k, Z₁ t k])]
    have hbd_j (j : Fin n) : ‖Z₃ t j‖ ≤
        (3 * B_tab * (K * C_Z1^2 + K * C_Z2) + H * B_tab * (K * C_Z1^3 + 3 * K * C_Z1 * C_Z2)) * r^4 +
        (|t| * B_tab * K) * N3 := by
      dsimp only [Z₃, Z₂, Z₁, Z, f₂, f₃]
      rw [hZ₃_eq j t ht_oo]
      have h1 : ‖(3 : ℝ) • ∑ k, T.1 j k • f₂ k t‖ ≤ 3 * B_tab * (K * C_Z1^2 + K * C_Z2) * r^4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        calc 3 * ‖∑ k, T.1 j k • f₂ k t‖ ≤ 3 * (B_tab * ((K * C_Z1^2 + K * C_Z2) * r^4)) :=
              mul_le_mul_of_nonneg_left (weighted_sum _ _ (row j) (by positivity) hf2_bd) (by norm_num)
          _ = 3 * B_tab * (K * C_Z1^2 + K * C_Z2) * r^4 := by ring
      have h2 : ‖t • ∑ k, T.1 j k • f₃ k t‖ ≤
          H * B_tab * (K * C_Z1^3 + 3 * K * C_Z1 * C_Z2) * r^4 + (|t| * B_tab * K) * N3 := by
        rw [norm_smul, Real.norm_eq_abs]
        have hw := mul_le_mul_of_nonneg_left (weighted_sum _ _ (row j) (by positivity) hf3_bd) (abs_nonneg t)
        calc |t| * ‖∑ k, T.1 j k • f₃ k t‖
            ≤ |t| * (B_tab * ((K * C_Z1^3 + 3 * K * C_Z1 * C_Z2) * r^4 + K * N3)) := hw
          _ = |t| * B_tab * (K * C_Z1^3 + 3 * K * C_Z1 * C_Z2) * r^4 + (|t| * B_tab * K) * N3 := by ring
          _ ≤ H * B_tab * (K * C_Z1^3 + 3 * K * C_Z1 * C_Z2) * r^4 + (|t| * B_tab * K) * N3 := by
              gcongr; exact htr t ht
      linarith [norm_add_le ((3 : ℝ) • ∑ k, T.1 j k • f₂ k t) (t • ∑ k, T.1 j k • f₃ k t)]
    have hN3 := half_absorb (by positivity) (hsmall_t t ht) (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 hbd_j)
    calc ‖Z₃ t i‖ ≤ N3 := norm_le_pi_norm (Z₃ t) i
      _ ≤ 2 * ((3 * B_tab * (K * C_Z1^2 + K * C_Z2) + H * B_tab * (K * C_Z1^3 + 3 * K * C_Z1 * C_Z2)) * r^4) := hN3
      _ = C_Z3 * r^4 := by dsimp [C_Z3]; ring
  refine ⟨hZi_reg, fun t ht => ?_⟩
  have ht_oo := hIcc_sub ht
  have hreg_G : ContDiffAt ℝ 3 (fun τ => ∑ i, T.2.1 i • V (Z τ i)) t :=
    ContDiffAt.sum fun i _ => ((hf_reg i t ht_oo).of_le (by simp)).const_smul _
  have hd3_eq : iteratedDeriv 3 (fun τ => ∑ i, T.2.1 i • V (Z τ i)) t = ∑ i, T.2.1 i • f₃ i t := by
    rw [iteratedDeriv_fun_sum fun i _ => ((hf_reg i t ht_oo).of_le (by simp)).const_smul (T.2.1 i)]
    apply Finset.sum_congr rfl
    intro i _
    change iteratedDeriv 3 (T.2.1 i • f i) t = T.2.1 i • f₃ i t
    rw [iteratedDeriv_const_smul_field, hf3_eq i t ht_oo]
  refine ⟨hreg_G, ?_⟩
  rw [hd3_eq]
  refine (weighted_sum (M := (K * C_Z1^3 + 3 * K * C_Z1 * C_Z2 + K * C_Z3) * r^4) _ _ wt (by positivity) fun k => ?_).trans_eq
    (by dsimp only [stageThirdDerivBound, C_Z1, C_df1, C_Z2, C_Z3]; ring)
  dsimp [f₃]
  have h6 : r^2 * r^2 * r^2 ≤ r^4 := by
    calc r^2 * r^2 * r^2 = r^4 * r^2 := by ring
      _ ≤ r^4 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1) hr4
      _ = r^4 := mul_one _
  have ha : ‖iteratedFDeriv ℝ 3 V (Z t k) (fun _ => Z₁ t k)‖ ≤ K * C_Z1^3 * r^4 := by
    refine ((iteratedFDeriv ℝ 3 V (Z t k)).le_of_opNorm_le (hV_bd3 _ (hZ_in_i t ht_oo k)) _).trans ?_
    simp only [Finset.prod_const, Finset.card_fin]
    calc K * ‖Z₁ t k‖ ^ 3 ≤ K * (C_Z1 * r^2) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hZ₁_bd t ht k) 3) hK0
      _ = K * C_Z1^3 * (r^2 * r^2 * r^2) := by ring
      _ ≤ K * C_Z1^3 * r^4 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hK0 (pow_nonneg hCZ10 3))
  have hb1 : ‖iteratedFDeriv ℝ 2 V (Z t k) ![Z₂ t k, Z₁ t k]‖ ≤ K * C_Z1 * C_Z2 * r^4 := by
    refine ((iteratedFDeriv ℝ 2 V (Z t k)).le_of_opNorm_le (hV_bd2 _ (hZ_in_i t ht_oo k)) _).trans ?_
    rw [Fin.prod_univ_two]
    have hmul := mul_le_mul (hZ₂_bd t ht k) (hZ₁_bd t ht k) (norm_nonneg _) (mul_nonneg hCZ20 hr4)
    calc K * (‖Z₂ t k‖ * ‖Z₁ t k‖) ≤ K * ((C_Z2 * r^4) * (C_Z1 * r^2)) :=
          mul_le_mul_of_nonneg_left hmul hK0
      _ = K * C_Z1 * C_Z2 * r^4 * r^2 := by ring
      _ ≤ K * C_Z1 * C_Z2 * r^4 * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1)
            (mul_nonneg (mul_nonneg (mul_nonneg hK0 hCZ10) hCZ20) hr4)
      _ = K * C_Z1 * C_Z2 * r^4 := mul_one _
  have hb2 : ‖(2 : ℕ) • iteratedFDeriv ℝ 2 V (Z t k) ![Z₁ t k, Z₂ t k]‖ ≤ 2 * K * C_Z1 * C_Z2 * r^4 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ 2, norm_smul, Real.norm_eq_abs, Nat.cast_ofNat, abs_of_pos zero_lt_two]
    have hmul := mul_le_mul (hZ₁_bd t ht k) (hZ₂_bd t ht k) (norm_nonneg _) (mul_nonneg hCZ10 hr2)
    have h2v : ‖iteratedFDeriv ℝ 2 V (Z t k) ![Z₁ t k, Z₂ t k]‖ ≤ K * ((C_Z1 * r^2) * (C_Z2 * r^4)) := by
      refine ((iteratedFDeriv ℝ 2 V (Z t k)).le_of_opNorm_le (hV_bd2 _ (hZ_in_i t ht_oo k)) _).trans ?_
      rw [Fin.prod_univ_two]
      exact mul_le_mul_of_nonneg_left hmul hK0
    calc 2 * ‖iteratedFDeriv ℝ 2 V (Z t k) ![Z₁ t k, Z₂ t k]‖
        ≤ 2 * (K * ((C_Z1 * r^2) * (C_Z2 * r^4))) := mul_le_mul_of_nonneg_left h2v zero_le_two
      _ = 2 * K * C_Z1 * C_Z2 * r^4 * r^2 := by ring
      _ ≤ 2 * K * C_Z1 * C_Z2 * r^4 * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hK0) hCZ10) hCZ20) hr4)
      _ = 2 * K * C_Z1 * C_Z2 * r^4 := mul_one _
  have hc : ‖fderiv ℝ V (Z t k) (Z₃ t k)‖ ≤ K * C_Z3 * r^4 :=
    ((ContinuousLinearMap.le_opNorm ..).trans
      (mul_le_mul (hV_fd1 _ (hZ_in_i t ht_oo k)) (hZ₃_bd t ht k) (norm_nonneg _) hK0)).trans_eq (by ring)
  calc ‖iteratedFDeriv ℝ 3 V (Z t k) (fun _ => Z₁ t k) +
        iteratedFDeriv ℝ 2 V (Z t k) ![Z₂ t k, Z₁ t k] +
        (2 : ℕ) • iteratedFDeriv ℝ 2 V (Z t k) ![Z₁ t k, Z₂ t k] +
        fderiv ℝ V (Z t k) (Z₃ t k)‖
      ≤ K * C_Z1^3 * r^4 + K * C_Z1 * C_Z2 * r^4 + 2 * K * C_Z1 * C_Z2 * r^4 + K * C_Z3 * r^4 := by
        linarith [norm_add_le (iteratedFDeriv ℝ 3 V (Z t k) (fun _ => Z₁ t k) +
            iteratedFDeriv ℝ 2 V (Z t k) ![Z₂ t k, Z₁ t k] +
            (2 : ℕ) • iteratedFDeriv ℝ 2 V (Z t k) ![Z₁ t k, Z₂ t k]) (fderiv ℝ V (Z t k) (Z₃ t k)),
          norm_add_le (iteratedFDeriv ℝ 3 V (Z t k) (fun _ => Z₁ t k) +
            iteratedFDeriv ℝ 2 V (Z t k) ![Z₂ t k, Z₁ t k]) ((2 : ℕ) • iteratedFDeriv ℝ 2 V (Z t k) ![Z₁ t k, Z₂ t k]),
          norm_add_le (iteratedFDeriv ℝ 3 V (Z t k) (fun _ => Z₁ t k)) (iteratedFDeriv ℝ 2 V (Z t k) ![Z₂ t k, Z₁ t k])]
    _ = (K * C_Z1^3 + 3 * K * C_Z1 * C_Z2 + K * C_Z3) * r^4 := by ring

private theorem flow_third_deriv_bound {V : Plane → Plane}
    {d K H M_v M_vv r : ℝ}
    (hd : 0 < d) (hK : 1 ≤ K) (hH : 0 < H)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hMv0 : 0 ≤ M_v) (hMvv0 : 0 ≤ M_vv)
    (hreg : ∀ u, ‖u‖ ≤ d → ContDiffAt ℝ ω V u)
    (hjet : ∀ u, ‖u‖ ≤ d → JetBound (𝕜 := ℝ) 4 K V u)
    (small_fl : H * K ≤ 1 / 2)
    {q : Plane} (hq : ‖q‖ ≤ d / 2)
    (hVq : ‖V q‖ ≤ M_v * r^2) (hfVq : ‖fderiv ℝ V q (V q)‖ ≤ M_vv * r^4)
    {γ : ℝ → Plane} (hγ0 : γ 0 = q)
    (hγ : ∀ t ∈ Icc (-2 * H) (2 * H), ‖γ t‖ ≤ 3 * d / 4 ∧ HasDerivAt γ (V (γ t)) t) :
    (∀ k : ℕ, ∀ t ∈ Ioo (-2 * H) (2 * H), ContDiffAt ℝ k γ t) ∧
      (∀ t ∈ Icc (-H) H,
        ContDiffAt ℝ 3 (fun τ => V (γ τ)) t ∧
        ‖iteratedDeriv 3 (fun τ => V (γ τ)) t‖ ≤ flowFourthDerivBound K H M_v M_vv * r^4) := by
  have hK0 : 0 ≤ K := by linarith
  have hV_lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u - V v‖ ≤ K * ‖u - v‖ := fun u v hu hv => by
    have hconv : Convex ℝ (closedBall (0 : Plane) d) := convex_closedBall 0 d
    exact hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hreg z (mem_closedBall_zero_iff.mp hz)).differentiableAt (by decide)))
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact (hjet z (mem_closedBall_zero_iff.mp hz)).2 1 (by decide))
      (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
  have hV_bd2 : ∀ u, ‖u‖ ≤ d → ‖iteratedFDeriv ℝ 2 V u‖ ≤ K := fun u hu => (hjet u hu).2 2 (by decide)
  have hV_bd3 : ∀ u, ‖u‖ ≤ d → ‖iteratedFDeriv ℝ 3 V u‖ ≤ K := fun u hu => (hjet u hu).2 3 (by decide)
  have hV_fd1 : ∀ u, ‖u‖ ≤ d → ‖fderiv ℝ V u‖ ≤ K := fun u hu => by
    rw [← norm_iteratedFDeriv_one]; exact (hjet u hu).2 1 (by decide)
  have hV_fd2 : ∀ u, ‖u‖ ≤ d → ‖fderiv ℝ (fderiv ℝ V) u‖ ≤ K := fun u hu => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hV_bd2 u hu
  have hIcc_sub : Icc (-H) H ⊆ Ioo (-2 * H) (2 * H) := fun t ht =>
    ⟨by linarith [ht.1, hH], by linarith [ht.2, hH]⟩
  have hr4 : 0 ≤ r^4 := pow_nonneg hr0 4
  have hr2 : 0 ≤ r^2 := sq_nonneg r
  have hr4_le_r2 : r^4 ≤ r^2 := by
    calc r^4 = r^2 * r^2 := by ring
      _ ≤ r^2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1) hr2
      _ = r^2 := mul_one _
  have hγ_oo : ∀ t ∈ Ioo (-2 * H) (2 * H), ‖γ t‖ ≤ d ∧ HasDerivAt γ (V (γ t)) t := fun t ht =>
    let h := hγ t ⟨ht.1.le, ht.2.le⟩
    ⟨h.1.trans (by linarith), h.2⟩
  have hγ_reg : ∀ k : ℕ, ∀ t ∈ Ioo (-2 * H) (2 * H), ContDiffAt ℝ k γ t :=
    fun k t ht => autonomous_ode_contDiffAt hreg (fun s hs => hγ_oo s (by simpa [neg_mul] using hs)) k t
      (by simpa [neg_mul] using ht)
  let H_fl : ℝ → Plane := fun t => V (γ t)
  have hHfl_reg : ∀ t ∈ Icc (-H) H, ContDiffAt ℝ 3 H_fl t := fun t ht =>
    ((hreg (γ t) ((hγ t ⟨by linarith [ht.1, hH], by linarith [ht.2, hH]⟩).1.trans (by linarith))).of_le (by simp)).comp
      t (hγ_reg 3 t (hIcc_sub ht))
  have hHfl_cont : ContinuousOn H_fl (Icc (-H) H) := fun t ht => (hHfl_reg t ht).continuousAt.continuousWithinAt
  have hγ_cont : ContinuousOn γ (Icc (-H) H) := fun t ht =>
    (hγ_oo t (hIcc_sub ht)).2.continuousAt.continuousWithinAt
  have hγ_in_d : ∀ t ∈ Icc (-H) H, ‖γ t‖ ≤ d := fun t ht =>
    (hγ t ⟨by linarith [ht.1, hH], by linarith [ht.2, hH]⟩).1.trans (by linarith)
  have hγ_diff_q : ∀ t ∈ Icc (-H) H, ‖γ t - q‖ ≤ 2 * M_v * H * r^2 := by
    obtain ⟨t_max, ht_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn (⟨0, ⟨by linarith, hH.le⟩⟩ : (Icc (-H) H).Nonempty)
      (hγ_cont.sub continuousOn_const).norm
    let D_γ := ‖γ t_max - q‖
    have hD_le : D_γ ≤ H * (M_v * r^2 + K * D_γ) := by
      have hint : IntervalIntegrable H_fl MeasureTheory.volume 0 t_max :=
        (hHfl_cont.mono (uIcc_subset_Icc ⟨by linarith, hH.le⟩ ht_mem)).intervalIntegrable
      have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => (hγ s ⟨by linarith [uIcc_subset_Icc ⟨by linarith, hH.le⟩ ht_mem hs |>.1, hH],
          by linarith [uIcc_subset_Icc ⟨by linarith, hH.le⟩ ht_mem hs |>.2, hH]⟩).2)
        hint
      rw [hγ0] at hft
      have hD_eq : D_γ = ‖∫ s in (0 : ℝ)..t_max, H_fl s‖ := by
        dsimp only [D_γ]
        rw [hft]
      have hbd_s : ∀ s ∈ uIoc 0 t_max, ‖H_fl s‖ ≤ M_v * r^2 + K * D_γ := fun s hs => by
        have hsI : s ∈ Icc (-H) H := uIcc_subset_Icc ⟨by linarith, hH.le⟩ ht_mem (uIoc_subset_uIcc hs)
        have tri := norm_le_norm_sub_add (V (γ s)) (V q)
        have hlip := hV_lip (γ s) q (hγ_in_d s hsI) (by linarith [hq])
        have hmx : ‖γ s - q‖ ≤ D_γ := ht_max hsI
        have hKmx := mul_le_mul_of_nonneg_left hmx hK0
        dsimp only [H_fl]
        linarith [hVq]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t_max)
        (C := M_v * r^2 + K * D_γ) hbd_s
      rw [sub_zero] at hle
      calc D_γ = ‖∫ s in (0 : ℝ)..t_max, H_fl s‖ := hD_eq
        _ ≤ (M_v * r^2 + K * D_γ) * |t_max| := hle
        _ ≤ (M_v * r^2 + K * D_γ) * H :=
            mul_le_mul_of_nonneg_left (abs_le.mpr ht_mem)
              (add_nonneg (mul_nonneg hMv0 hr2) (mul_nonneg hK0 (norm_nonneg _)))
        _ = H * (M_v * r^2 + K * D_γ) := by ring
    have hD_ab := half_absorb (by positivity) (by linarith [small_fl]) (norm_nonneg _)
      (by linarith [hD_le] : D_γ ≤ H * M_v * r^2 + (H * K) * D_γ)
    intro t ht
    exact (ht_max ht).trans (hD_ab.trans_eq (by ring))
  let C_fl := 2 * (4 * K * M_v^2 * H^2 + H * M_vv)
  have hCfl0 : 0 ≤ C_fl := by positivity
  have hfl_diff : ∀ t ∈ Icc (-H) H, ‖H_fl t - V q‖ ≤ C_fl * r^4 := by
    obtain ⟨t_max, ht_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn (⟨0, ⟨by linarith, hH.le⟩⟩ : (Icc (-H) H).Nonempty)
      (hHfl_cont.sub continuousOn_const).norm
    let D_fl := ‖H_fl t_max - V q‖
    have hint : IntervalIntegrable (fun s => fderiv ℝ V q (H_fl s)) MeasureTheory.volume 0 t_max :=
      ((ContinuousLinearMap.continuous _).comp_continuousOn (hHfl_cont.mono (uIcc_subset_Icc ⟨by linarith, hH.le⟩ ht_mem))).intervalIntegrable
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => ((fderiv ℝ V q).hasFDerivAt.comp_hasDerivAt s
        (hγ s ⟨by linarith [uIcc_subset_Icc ⟨by linarith, hH.le⟩ ht_mem hs |>.1, hH],
          by linarith [uIcc_subset_Icc ⟨by linarith, hH.le⟩ ht_mem hs |>.2, hH]⟩).2))
      hint
    simp only [Function.comp_apply, hγ0] at hft
    have hdecomp : H_fl t_max - V q = (V (γ t_max) - V q - fderiv ℝ V q (γ t_max - q)) +
        ∫ s in (0 : ℝ)..t_max, (fderiv ℝ V q (H_fl s - V q) + fderiv ℝ V q (V q)) := by
      have heq_int : ∫ s in (0 : ℝ)..t_max, (fderiv ℝ V q (H_fl s - V q) + fderiv ℝ V q (V q)) =
          ∫ s in (0 : ℝ)..t_max, fderiv ℝ V q (H_fl s) := by
        apply intervalIntegral.integral_congr
        intro s _; dsimp only; rw [← map_add, sub_add_cancel]
      rw [heq_int, hft, ← map_sub]
      dsimp [H_fl]; abel
    have hmvt : ‖V (γ t_max) - V q - fderiv ℝ V q (γ t_max - q)‖ ≤ 4 * K * M_v^2 * H^2 * r^4 := by
      have hm := mvt_second_order_plane (fun u hu => (hreg u hu).of_le (by decide))
        hV_bd2 (by linarith [hq] : ‖q‖ ≤ d) (hγ_in_d t_max ht_mem)
      have h1 : ‖γ t_max - q‖ ^ 2 ≤ (2 * M_v * H * r^2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hγ_diff_q t_max ht_mem) 2
      calc _ ≤ K * (2 * M_v * H * r^2) ^ 2 := hm.trans (mul_le_mul_of_nonneg_left h1 hK0)
        _ = 4 * K * M_v^2 * H^2 * r^4 := by ring
    have hint_bd : ‖∫ s in (0 : ℝ)..t_max, (fderiv ℝ V q (H_fl s - V q) + fderiv ℝ V q (V q))‖ ≤
        H * M_vv * r^4 + (H * K) * D_fl := by
      have hbd_s : ∀ s ∈ uIcc 0 t_max, ‖fderiv ℝ V q (H_fl s - V q) + fderiv ℝ V q (V q)‖ ≤ K * D_fl + M_vv * r^4 := by
        intro s hs
        have hsI := uIcc_subset_Icc ⟨by linarith, hH.le⟩ ht_mem hs
        refine (norm_add_le ..).trans (add_le_add ?_ hfVq)
        exact ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hV_fd1 q (by linarith)) (norm_nonneg _))).trans
          (mul_le_mul_of_nonneg_left (ht_max hsI) hK0)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t_max)
        (C := K * D_fl + M_vv * r^4) (fun s hs => hbd_s s (uIoc_subset_uIcc hs))
      rw [sub_zero] at hle
      calc _ ≤ (K * D_fl + M_vv * r^4) * |t_max| := hle
        _ ≤ (K * D_fl + M_vv * r^4) * H := mul_le_mul_of_nonneg_left (abs_le.mpr ht_mem) (by positivity)
        _ = H * M_vv * r^4 + (H * K) * D_fl := by ring
    have hD_le : D_fl ≤ (4 * K * M_v^2 * H^2 + H * M_vv) * r^4 + (H * K) * D_fl := by
      change ‖H_fl t_max - V q‖ ≤ _
      rw [hdecomp]
      linarith [norm_add_le (V (γ t_max) - V q - fderiv ℝ V q (γ t_max - q))
        (∫ s in (0 : ℝ)..t_max, (fderiv ℝ V q (H_fl s - V q) + fderiv ℝ V q (V q)))]
    have hD_ab := half_absorb (by positivity) (by linarith [small_fl]) (norm_nonneg _) hD_le
    intro t ht
    exact (ht_max ht).trans (hD_ab.trans_eq (by dsimp [C_fl]; ring))
  let C_H1 := M_v + C_fl
  let C_H2 := K * (2 * M_v * H) * C_H1 + K * C_fl + M_vv
  let C_H3 := K * C_H1^2 + K * C_H2
  let C_H4 := K * C_H1^3 + 3 * K * C_H1 * C_H2 + K * C_H3
  have hCH10 : 0 ≤ C_H1 := by positivity
  have hCH20 : 0 ≤ C_H2 := by positivity
  have hH1_bd : ∀ t ∈ Icc (-H) H, ‖H_fl t‖ ≤ C_H1 * r^2 := fun t ht => by
    have tri := norm_le_norm_sub_add (H_fl t) (V q)
    calc ‖H_fl t‖ ≤ C_fl * r^4 + M_v * r^2 := by linarith [hfl_diff t ht]
      _ ≤ C_fl * r^2 + M_v * r^2 := by gcongr
      _ = C_H1 * r^2 := by dsimp [C_H1]; ring
  let γ₂ : ℝ → Plane := fun t => fderiv ℝ V (γ t) (H_fl t)
  let γ₃ : ℝ → Plane := fun t => iteratedFDeriv ℝ 2 V (γ t) (fun _ => H_fl t) + fderiv ℝ V (γ t) (γ₂ t)
  let γ₄ : ℝ → Plane := fun t =>
    iteratedFDeriv ℝ 3 V (γ t) (fun _ => H_fl t) +
      iteratedFDeriv ℝ 2 V (γ t) ![γ₂ t, H_fl t] +
      (2 : ℕ) • iteratedFDeriv ℝ 2 V (γ t) ![H_fl t, γ₂ t] +
      fderiv ℝ V (γ t) (γ₃ t)
  have hγ_d1_ev : ∀ t ∈ Ioo (-2 * H) (2 * H), deriv γ =ᶠ[𝓝 t] H_fl := fun t ht => by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    exact (hγ_oo τ hτ).2.deriv
  have hγ_d1 : ∀ t ∈ Ioo (-2 * H) (2 * H), deriv γ t = H_fl t := fun t ht => (hγ_oo t ht).2.deriv
  have hγ_d2 : ∀ t ∈ Ioo (-2 * H) (2 * H), iteratedDeriv 2 γ t = γ₂ t := fun t ht => by
    rw [iteratedDeriv_succ', iteratedDeriv_one, (hγ_d1_ev t ht).deriv_eq]
    have hdrv := ((hreg (γ t) (hγ_oo t ht).1).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      t (hγ_oo t ht).2
    exact hdrv.deriv
  have hγ_d3 : ∀ t ∈ Ioo (-2 * H) (2 * H), iteratedDeriv 3 γ t = γ₃ t := fun t ht => by
    rw [iteratedDeriv_succ', (hγ_d1_ev t ht).iteratedDeriv_eq 2]
    change iteratedDeriv 2 (V ∘ γ) t = γ₃ t
    rw [iteratedDeriv_vcomp_two ((hreg (γ t) (hγ_oo t ht).1).of_le (by simp))
      ((hγ_reg 2 t ht).of_le (by simp)), hγ_d1 t ht, hγ_d2 t ht]
  have hγ₂_bd : ∀ t ∈ Icc (-H) H, ‖γ₂ t‖ ≤ C_H2 * r^4 := fun t ht => by
    have heq : γ₂ t = (fderiv ℝ V (γ t) - fderiv ℝ V q) (H_fl t) +
        fderiv ℝ V q (H_fl t - V q) + fderiv ℝ V q (V q) := by
      dsimp [γ₂]; rw [sub_apply, map_sub]; abel
    rw [heq]
    have hconv : Convex ℝ (closedBall (0 : Plane) d) := convex_closedBall 0 d
    have hlip := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hreg z (mem_closedBall_zero_iff.mp hz)).fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
      (fun z hz => hV_fd2 z (mem_closedBall_zero_iff.mp hz))
      (mem_closedBall_zero_iff.mpr (by linarith [hq] : ‖q‖ ≤ d))
      (mem_closedBall_zero_iff.mpr (hγ_in_d t ht))
    have h1 : ‖(fderiv ℝ V (γ t) - fderiv ℝ V q) (H_fl t)‖ ≤ K * (2 * M_v * H) * C_H1 * r^4 := by
      calc _ ≤ (K * (2 * M_v * H * r^2)) * (C_H1 * r^2) :=
            (ContinuousLinearMap.le_opNorm ..).trans (mul_le_mul (hlip.trans
              (mul_le_mul_of_nonneg_left (hγ_diff_q t ht) hK0)) (hH1_bd t ht) (norm_nonneg _) (by positivity))
        _ = K * (2 * M_v * H) * C_H1 * r^4 := by ring
    have h2 : ‖fderiv ℝ V q (H_fl t - V q)‖ ≤ K * C_fl * r^4 :=
      ((ContinuousLinearMap.le_opNorm ..).trans (mul_le_mul (hV_fd1 q (by linarith)) (hfl_diff t ht)
        (norm_nonneg _) hK0)).trans_eq (by ring)
    refine ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add h1 h2)) hfVq)).trans_eq ?_
    dsimp [C_H2]; ring
  have hγ₃_bd : ∀ t ∈ Icc (-H) H, ‖γ₃ t‖ ≤ C_H3 * r^4 := fun t ht => by
    dsimp [γ₃]
    have ha : ‖iteratedFDeriv ℝ 2 V (γ t) (fun _ => H_fl t)‖ ≤ K * C_H1^2 * r^4 := by
      refine ((iteratedFDeriv ℝ 2 V (γ t)).le_of_opNorm_le (hV_bd2 _ (hγ_in_d t ht)) _).trans ?_
      simp only [Finset.prod_const, Finset.card_fin]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hH1_bd t ht) 2) hK0).trans_eq (by ring)
    have hb : ‖fderiv ℝ V (γ t) (γ₂ t)‖ ≤ K * C_H2 * r^4 :=
      ((ContinuousLinearMap.le_opNorm ..).trans
        (mul_le_mul (hV_fd1 _ (hγ_in_d t ht)) (hγ₂_bd t ht) (norm_nonneg _) hK0)).trans_eq (by ring)
    exact (norm_add_le ..).trans (add_le_add ha hb) |>.trans_eq (by dsimp [C_H3]; ring)
  refine ⟨hγ_reg, fun t ht => ?_⟩
  have ht_oo := hIcc_sub ht
  have hd3 : iteratedDeriv 3 (fun τ => V (γ τ)) t = γ₄ t := by
    have hV3 := iteratedDeriv_vcomp_three ((hreg (γ t) (hγ_oo t ht_oo).1).of_le (by simp))
      ((hγ_reg 3 t ht_oo).of_le (by simp))
    change iteratedDeriv 3 (V ∘ γ) t = γ₄ t
    rw [hV3, hγ_d1 t ht_oo, hγ_d2 t ht_oo, hγ_d3 t ht_oo]
  refine ⟨hHfl_reg t ht, ?_⟩
  rw [hd3]
  dsimp [γ₄]
  have h6 : r^2 * r^2 * r^2 ≤ r^4 := by
    calc r^2 * r^2 * r^2 = r^4 * r^2 := by ring
      _ ≤ r^4 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1) hr4
      _ = r^4 := mul_one _
  have ha : ‖iteratedFDeriv ℝ 3 V (γ t) (fun _ => H_fl t)‖ ≤ K * C_H1^3 * r^4 := by
    refine ((iteratedFDeriv ℝ 3 V (γ t)).le_of_opNorm_le (hV_bd3 _ (hγ_in_d t ht)) _).trans ?_
    simp only [Finset.prod_const, Finset.card_fin]
    calc K * ‖H_fl t‖ ^ 3 ≤ K * (C_H1 * r^2) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hH1_bd t ht) 3) hK0
      _ = K * C_H1^3 * (r^2 * r^2 * r^2) := by ring
      _ ≤ K * C_H1^3 * r^4 := by gcongr
  have hb1 : ‖iteratedFDeriv ℝ 2 V (γ t) ![γ₂ t, H_fl t]‖ ≤ K * C_H1 * C_H2 * r^4 := by
    refine ((iteratedFDeriv ℝ 2 V (γ t)).le_of_opNorm_le (hV_bd2 _ (hγ_in_d t ht)) _).trans ?_
    rw [Fin.prod_univ_two]
    calc K * (‖γ₂ t‖ * ‖H_fl t‖) ≤ K * ((C_H2 * r^4) * (C_H1 * r^2)) := by
          gcongr; exact hγ₂_bd t ht; exact hH1_bd t ht
      _ = K * C_H1 * C_H2 * r^4 * r^2 := by ring
      _ ≤ K * C_H1 * C_H2 * r^4 * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = K * C_H1 * C_H2 * r^4 := mul_one _
  have hb2 : ‖(2 : ℕ) • iteratedFDeriv ℝ 2 V (γ t) ![H_fl t, γ₂ t]‖ ≤ 2 * K * C_H1 * C_H2 * r^4 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ 2, norm_smul, Real.norm_eq_abs, Nat.cast_ofNat, abs_of_pos zero_lt_two]
    calc 2 * ‖iteratedFDeriv ℝ 2 V (γ t) ![H_fl t, γ₂ t]‖
        ≤ 2 * (K * ((C_H1 * r^2) * (C_H2 * r^4))) := by
          gcongr
          refine ((iteratedFDeriv ℝ 2 V (γ t)).le_of_opNorm_le (hV_bd2 _ (hγ_in_d t ht)) _).trans ?_
          rw [Fin.prod_univ_two]
          gcongr; exact hH1_bd t ht; exact hγ₂_bd t ht
      _ = 2 * K * C_H1 * C_H2 * r^4 * r^2 := by ring
      _ ≤ 2 * K * C_H1 * C_H2 * r^4 * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = 2 * K * C_H1 * C_H2 * r^4 := mul_one _
  have hc : ‖fderiv ℝ V (γ t) (γ₃ t)‖ ≤ K * C_H3 * r^4 :=
    ((ContinuousLinearMap.le_opNorm ..).trans
      (mul_le_mul (hV_fd1 _ (hγ_in_d t ht)) (hγ₃_bd t ht) (norm_nonneg _) hK0)).trans_eq (by ring)
  calc ‖iteratedFDeriv ℝ 3 V (γ t) (fun _ => H_fl t) +
        iteratedFDeriv ℝ 2 V (γ t) ![γ₂ t, H_fl t] +
        (2 : ℕ) • iteratedFDeriv ℝ 2 V (γ t) ![H_fl t, γ₂ t] +
        fderiv ℝ V (γ t) (γ₃ t)‖
      ≤ K * C_H1^3 * r^4 + K * C_H1 * C_H2 * r^4 + 2 * K * C_H1 * C_H2 * r^4 + K * C_H3 * r^4 := by
        linarith [norm_add_le (iteratedFDeriv ℝ 3 V (γ t) (fun _ => H_fl t) +
            iteratedFDeriv ℝ 2 V (γ t) ![γ₂ t, H_fl t] +
            (2 : ℕ) • iteratedFDeriv ℝ 2 V (γ t) ![H_fl t, γ₂ t]) (fderiv ℝ V (γ t) (γ₃ t)),
          norm_add_le (iteratedFDeriv ℝ 3 V (γ t) (fun _ => H_fl t) +
            iteratedFDeriv ℝ 2 V (γ t) ![γ₂ t, H_fl t]) ((2 : ℕ) • iteratedFDeriv ℝ 2 V (γ t) ![H_fl t, γ₂ t]),
          norm_add_le (iteratedFDeriv ℝ 3 V (γ t) (fun _ => H_fl t)) (iteratedFDeriv ℝ 2 V (γ t) ![γ₂ t, H_fl t])]
    _ = flowFourthDerivBound K H M_v M_vv * r^4 := by dsimp only [flowFourthDerivBound, C_fl, C_H1, C_H2, C_H3, C_H4]; ring

theorem real_stage_cubic_defect {n : ℕ} {T : Table n}
    (hT : orderTwo T) {V : Plane → Plane}
    {d K B_tab H M_v M_vv r : ℝ}
    (hd : 0 < d) (hK : 1 ≤ K) (hBt1 : 1 ≤ B_tab) (hH : 0 < H)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hMv0 : 0 ≤ M_v) (hMvv0 : 0 ≤ M_vv)
    (row : A06.RowBound T.1 B_tab) (wt : ∑ i, |T.2.1 i| ≤ B_tab)
    (hreg : ∀ u, ‖u‖ ≤ d → ContDiffAt ℝ ω V u)
    (hjet : ∀ u, ‖u‖ ≤ d → JetBound (𝕜 := ℝ) 4 K V u)
    (small_st : 2 * H * B_tab * K ≤ 1 / 2)
    (stay : 2 * H * B_tab * K ≤ d / 4)
    (small_fl : H * K ≤ 1 / 2)
    (q : Plane) (hq : ‖q‖ ≤ d / 2)
    (hVq : ‖V q‖ ≤ M_v * r^2) (hfVq : ‖fderiv ℝ V q (V q)‖ ≤ M_vv * r^4)
    (γ : ℝ → Plane) (hγ0 : γ 0 = q)
    (hγ : ∀ t ∈ Icc (-2 * H) (2 * H), ‖γ t‖ ≤ 3 * d / 4 ∧ HasDerivAt γ (V (γ t)) t) :
    ∃ s : StagePath T V d (2 * H) B_tab q,
      ∀ τ ∈ Icc (-H) H,
        ‖s.out τ - γ τ - τ^3 • Cubic.defect (Cubic.alpha T) (Cubic.beta T) V q‖ ≤
          cubicDefectBound K B_tab H M_v M_vv * |τ|^4 * r^4 := by
  have hK0 : 0 ≤ K := by linarith
  have hV_bd : ∀ u, ‖u‖ ≤ d → ‖V u‖ ≤ K := fun u hu => by
    simpa only [norm_iteratedFDeriv_zero] using (hjet u hu).2 0 (by decide)
  have hV_lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u - V v‖ ≤ K * ‖u - v‖ := fun u v hu hv => by
    have hconv : Convex ℝ (closedBall (0 : Plane) d) := convex_closedBall 0 d
    exact hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hreg z (mem_closedBall_zero_iff.mp hz)).differentiableAt (by decide)))
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact (hjet z (mem_closedBall_zero_iff.mp hz)).2 1 (by decide))
      (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
  obtain ⟨s⟩ := stage_path T V hd (by linarith : 0 ≤ 2 * H) hBt1 hK row small_st stay hV_bd hV_lip q hq
  refine ⟨s, ?_⟩
  obtain ⟨hZi_reg, hG_bd⟩ := stage_path_third_deriv_bound hd hK hBt1 hH hr0 hr1 hMv0 hMvv0 row wt
    hreg hjet small_st hq hVq hfVq s
  obtain ⟨hγ_reg, hH_bd⟩ := flow_third_deriv_bound hd hK hH hr0 hr1 hMv0 hMvv0
    hreg hjet small_fl hq hVq hfVq hγ0 hγ
  let G : ℝ → Plane := fun t => ∑ i, T.2.1 i • V (s.stages t i)
  let H_fl : ℝ → Plane := fun t => V (γ t)
  let C_G3 := stageThirdDerivBound K B_tab H M_v M_vv
  let C_H4 := flowFourthDerivBound K H M_v M_vv
  have hBt0 : 0 ≤ B_tab := by linarith
  have hCG30 : 0 ≤ C_G3 := stageThirdDerivBound_nonneg hK0 hBt0 hH.le hMv0 hMvv0
  have hCH40 : 0 ≤ C_H4 := by dsimp [C_H4, flowFourthDerivBound]; positivity
  have hHfl_cont : ContinuousOn H_fl (Icc (-H) H) := fun t ht => (hH_bd t ht).1.continuousAt.continuousWithinAt
  have htr : ∀ t ∈ Icc (-H) H, |t| ≤ H := fun t ht => abs_le.mpr ht
  have hr4 : 0 ≤ r^4 := pow_nonneg hr0 4
  let a₁ := G 0 - H_fl 0
  let a₂ := deriv G 0 - (2 : ℝ)⁻¹ • deriv H_fl 0
  let a₃ := (2 : ℝ)⁻¹ • iteratedDeriv 2 G 0 - (6 : ℝ)⁻¹ • iteratedDeriv 2 H_fl 0
  have hpoly_rem : ∀ τ ∈ Icc (-H) H,
      ‖(s.out τ - γ τ) - (τ • a₁ + τ^2 • a₂ + τ^3 • a₃)‖ ≤
        (C_G3 / 2 + C_H4 / 2) * |τ|^4 * r^4 := by
    intro τ hτ
    have hτ_abs : |τ| ≤ H := htr τ hτ
    have hremG := taylor_mean_remainder_abs (n := 2) hH (by positivity : 0 ≤ C_G3 * r^4)
      (fun t ht => hG_bd t ht) hτ_abs
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
      pow_zero, pow_one, mul_one, iteratedDeriv_zero, iteratedDeriv_one] at hremG
    have hGs : ‖s.out τ - (q + τ • G 0 + τ^2 • deriv G 0 + ((2 : ℝ)⁻¹ * τ^3) • iteratedDeriv 2 G 0)‖ ≤
        (C_G3 / 2) * |τ|^4 * r^4 := by
      have hout_eq : s.out τ - (q + τ • G 0 + τ^2 • deriv G 0 + ((2 : ℝ)⁻¹ * τ^3) • iteratedDeriv 2 G 0) =
          τ • (G τ - (G 0 + τ • deriv G 0 + ((2 : ℝ)⁻¹ * τ^2) • iteratedDeriv 2 G 0)) := by
        change (q + τ • G τ) - _ = _
        ext <;> simp [smul_eq_mul] <;> ring
      rw [hout_eq, norm_smul, Real.norm_eq_abs]
      calc |τ| * ‖G τ - _‖ ≤ |τ| * (C_G3 * r^4 * |τ|^3 / 2) :=
            mul_le_mul_of_nonneg_left (by simpa [Nat.factorial] using hremG) (abs_nonneg _)
        _ = (C_G3 / 2) * |τ|^4 * r^4 := by ring
    let P_fl : ℝ → Plane := fun t => H_fl 0 + t • deriv H_fl 0 + ((2 : ℝ)⁻¹ * t^2) • iteratedDeriv 2 H_fl 0
    have hrem_int (t : ℝ) (ht : t ∈ uIcc 0 τ) : ‖H_fl t - P_fl t‖ ≤ (C_H4 / 2) * |τ|^3 * r^4 := by
      have htI : t ∈ Icc (-H) H := uIcc_subset_Icc ⟨by linarith, hH.le⟩ hτ ht
      have ht_abs : |t| ≤ H := htr t htI
      have ht_le_τ : |t| ≤ |τ| := by
        rcases le_or_gt 0 τ with h0 | h0
        · rw [uIcc_of_le h0] at ht
          rw [abs_of_nonneg ht.1, abs_of_nonneg h0]; exact ht.2
        · rw [uIcc_of_ge h0.le] at ht
          rw [abs_of_nonpos ht.2, abs_of_nonpos h0.le]; linarith [ht.1]
      have hrt := taylor_mean_remainder_abs (n := 2) hH (by positivity : 0 ≤ C_H4 * r^4)
        (fun s hs => hH_bd s hs) ht_abs
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
        pow_zero, pow_one, mul_one, iteratedDeriv_zero, iteratedDeriv_one] at hrt
      calc ‖H_fl t - P_fl t‖ ≤ C_H4 * r^4 * |t|^3 / 2 := by simpa [P_fl, Nat.factorial] using hrt
        _ ≤ C_H4 * r^4 * |τ|^3 / 2 := by gcongr
        _ = (C_H4 / 2) * |τ|^3 * r^4 := by ring
    have hint_Pfl : IntervalIntegrable P_fl MeasureTheory.volume 0 τ :=
      (by dsimp [P_fl]; fun_prop : Continuous P_fl).intervalIntegrable 0 τ
    have hint_Hfl : IntervalIntegrable H_fl MeasureTheory.volume 0 τ :=
      (hHfl_cont.mono (uIcc_subset_Icc ⟨by linarith, hH.le⟩ hτ)).intervalIntegrable
    have hft_γ := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => (hγ s ⟨by linarith [uIcc_subset_Icc ⟨by linarith, hH.le⟩ hτ hs |>.1, hH],
        by linarith [uIcc_subset_Icc ⟨by linarith, hH.le⟩ hτ hs |>.2, hH]⟩).2) hint_Hfl
    rw [hγ0] at hft_γ
    have hft_P : ∫ t in (0 : ℝ)..τ, P_fl t =
        τ • H_fl 0 + ((2 : ℝ)⁻¹ * τ^2) • deriv H_fl 0 + ((6 : ℝ)⁻¹ * τ^3) • iteratedDeriv 2 H_fl 0 := by
      have hdrv_P : ∀ t ∈ uIcc 0 τ,
          HasDerivAt (fun x => x • H_fl 0 + ((2 : ℝ)⁻¹ * x^2) • deriv H_fl 0 + ((6 : ℝ)⁻¹ * x^3) • iteratedDeriv 2 H_fl 0)
            (P_fl t) t := fun t _ => by
        have d1 : HasDerivAt (fun x : ℝ => x • H_fl 0) (H_fl 0) t := by
          simpa using (hasDerivAt_id t).smul_const (H_fl 0)
        have d2 : HasDerivAt (fun x : ℝ => ((2 : ℝ)⁻¹ * x^2) • deriv H_fl 0) (t • deriv H_fl 0) t := by
          convert (((hasDerivAt_pow 2 t).const_mul ((2 : ℝ)⁻¹)).smul_const (deriv H_fl 0)) using 1
          congr 1; norm_num; ring
        have d3 : HasDerivAt (fun x : ℝ => ((6 : ℝ)⁻¹ * x^3) • iteratedDeriv 2 H_fl 0)
            (((2 : ℝ)⁻¹ * t^2) • iteratedDeriv 2 H_fl 0) t := by
          convert (((hasDerivAt_pow 3 t).const_mul ((6 : ℝ)⁻¹)).smul_const (iteratedDeriv 2 H_fl 0)) using 1
          congr 1; norm_num; ring
        exact (d1.add d2).add d3
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hdrv_P hint_Pfl
      simpa using this
    have hγs : ‖γ τ - (q + τ • H_fl 0 + ((2 : ℝ)⁻¹ * τ^2) • deriv H_fl 0 + ((6 : ℝ)⁻¹ * τ^3) • iteratedDeriv 2 H_fl 0)‖ ≤
        (C_H4 / 2) * |τ|^4 * r^4 := by
      have heq : γ τ - (q + τ • H_fl 0 + ((2 : ℝ)⁻¹ * τ^2) • deriv H_fl 0 + ((6 : ℝ)⁻¹ * τ^3) • iteratedDeriv 2 H_fl 0) =
          ∫ t in (0 : ℝ)..τ, (H_fl t - P_fl t) := by
        rw [intervalIntegral.integral_sub hint_Hfl hint_Pfl, hft_γ, hft_P]
        abel
      rw [heq]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
        (C := (C_H4 / 2) * |τ|^3 * r^4) (fun t ht => hrem_int t (uIoc_subset_uIcc ht))
      rw [sub_zero] at hle
      exact hle.trans_eq (by ring)
    have halg : (s.out τ - γ τ) - (τ • a₁ + τ^2 • a₂ + τ^3 • a₃) =
        (s.out τ - (q + τ • G 0 + τ^2 • deriv G 0 + ((2 : ℝ)⁻¹ * τ^3) • iteratedDeriv 2 G 0)) -
        (γ τ - (q + τ • H_fl 0 + ((2 : ℝ)⁻¹ * τ^2) • deriv H_fl 0 + ((6 : ℝ)⁻¹ * τ^3) • iteratedDeriv 2 H_fl 0)) := by
      dsimp [a₁, a₂, a₃]; ext <;> simp [smul_eq_mul] <;> ring
    rw [halg]
    exact (norm_sub_le ..).trans (add_le_add hGs hγs |>.trans_eq (by ring))
  have hexp : (fun τ => s.out τ - γ τ - τ^3 • Cubic.defect (Cubic.alpha T) (Cubic.beta T) V q) =o[𝓝 0] (fun τ => τ^3) := by
    have h0_oo : (0 : ℝ) ∈ Ioo (-2 * H) (2 * H) := ⟨by linarith, by linarith⟩
    have hstage_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), Stages T.1 V τ q (s.stages τ) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_oo] with τ hτ
      exact s.rows τ (by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2])
    have hode_ev : deriv γ =ᶠ[𝓝 (0 : ℝ)] V ∘ γ := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_oo] with τ hτ
      exact (hγ τ ⟨hτ.1.le, hτ.2.le⟩).2.deriv
    exact Cubic.signed_step_expansion hT
      ((hreg q (by linarith [hq])).of_le (by simp))
      (fun i => (hZi_reg i 0 h0_oo).of_le (by simp))
      hstage_ev
      ((hγ_reg 3 0 h0_oo).of_le (by simp))
      hγ0 hode_ev
  have ho_poly : (fun τ : ℝ => (0 : Plane) + τ • a₁ + τ^2 • a₂ + τ^3 • (a₃ - Cubic.defect (Cubic.alpha T) (Cubic.beta T) V q)) =o[𝓝 (0 : ℝ)] (fun τ : ℝ => τ^3) := by
    have ho_rem : (fun τ => (s.out τ - γ τ) - (τ • a₁ + τ^2 • a₂ + τ^3 • a₃)) =o[𝓝 0] (fun τ => τ^3) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hδ : 0 < min H (c / max 1 ((C_G3 / 2 + C_H4 / 2) * r^4)) := by positivity
      filter_upwards [Metric.ball_mem_nhds 0 hδ] with τ hτ
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hτ
      have hτH : τ ∈ Icc (-H) H := abs_le.mp (hτ.le.trans (min_le_left ..))
      have hbd := hpoly_rem τ hτH
      have hmax : (C_G3 / 2 + C_H4 / 2) * r^4 ≤ max 1 ((C_G3 / 2 + C_H4 / 2) * r^4) := le_max_right ..
      have hpos : 0 < max 1 ((C_G3 / 2 + C_H4 / 2) * r^4) := by positivity
      have hτc : |τ| ≤ c / max 1 ((C_G3 / 2 + C_H4 / 2) * r^4) := hτ.le.trans (min_le_right ..)
      rw [norm_pow, Real.norm_eq_abs]
      calc ‖(s.out τ - γ τ) - (τ • a₁ + τ^2 • a₂ + τ^3 • a₃)‖
          ≤ (C_G3 / 2 + C_H4 / 2) * r^4 * |τ| * |τ|^3 := hbd.trans_eq (by ring)
        _ ≤ max 1 ((C_G3 / 2 + C_H4 / 2) * r^4) * (c / max 1 ((C_G3 / 2 + C_H4 / 2) * r^4)) * |τ|^3 := by gcongr
        _ = c * |τ|^3 := by field_simp [hpos.ne']
    have hdiff := hexp.sub ho_rem
    refine hdiff.congr' (Filter.Eventually.of_forall fun τ => ?_) (Filter.Eventually.of_forall fun _ => rfl)
    ext <;> simp [smul_eq_mul] <;> ring
  obtain ⟨_, ha1, ha2, ha3⟩ := cubic_poly_eq_of_isLittleO ho_poly
  have ha3' : a₃ = Cubic.defect (Cubic.alpha T) (Cubic.beta T) V q := sub_eq_zero.mp ha3
  intro τ hτ
  have hpr := hpoly_rem τ hτ
  rw [ha1, ha2, ha3', smul_zero, smul_zero, zero_add, zero_add] at hpr
  exact hpr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) hr4)

private def clampCoord (d x : ℝ) : ℝ := max (-d) (min d x)

private theorem abs_clampCoord_le {d : ℝ} (hd : 0 ≤ d) (x : ℝ) : |clampCoord d x| ≤ d := by
  dsimp [clampCoord]
  rcases le_total (min d x) (-d) with h | h
  · rw [max_eq_left h, abs_neg, abs_of_nonneg hd]
  · rw [max_eq_right h]
    exact abs_le.mpr ⟨h, min_le_left d x⟩

private theorem clampCoord_eq_self {d x : ℝ} (hx : |x| ≤ d) : clampCoord d x = x := by
  rcases abs_le.mp hx with ⟨hlo, hhi⟩
  dsimp [clampCoord]
  rw [min_eq_right hhi, max_eq_right hlo]

private theorem abs_clampCoord_sub_le (d x y : ℝ) : |clampCoord d x - clampCoord d y| ≤ |x - y| := by
  have hmin : |min d x - min d y| ≤ |x - y| := by
    rcases le_total x d with hx | hx <;> rcases le_total y d with hy | hy
    · rw [min_eq_right hx, min_eq_right hy]
    · rw [min_eq_right hx, min_eq_left hy]
      exact abs_le.mpr ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
    · rw [min_eq_left hx, min_eq_right hy]
      exact abs_le.mpr ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
    · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]
      exact abs_nonneg _
  have hmax (a b : ℝ) : |max (-d) a - max (-d) b| ≤ |a - b| := by
    rcases le_total (-d) a with ha | ha <;> rcases le_total (-d) b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb]
      exact abs_le.mpr ⟨by linarith [abs_nonneg (a - b)], by linarith [le_abs_self (a - b)]⟩
    · rw [max_eq_left ha, max_eq_right hb]
      exact abs_le.mpr ⟨by linarith [neg_abs_le (a - b)], by linarith [abs_nonneg (a - b)]⟩
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
  exact (hmax (min d x) (min d y)).trans hmin

theorem exists_autonomous_ode_solution {V : Plane → Plane} {d K H : ℝ}
    (hd : 0 < d) (hK : 0 ≤ K) (hH : 0 < H)
    (hV_bd : ∀ u, ‖u‖ ≤ d → ‖V u‖ ≤ K)
    (hV_lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u - V v‖ ≤ K * ‖u - v‖)
    {q : Plane} (hq : ‖q‖ ≤ d / 2) (hstay : 3 * H * K ≤ d / 4) :
    ∃ γ : ℝ → Plane, γ 0 = q ∧
      ∀ t ∈ Icc (-2 * H) (2 * H), ‖γ t‖ ≤ 3 * d / 4 ∧ HasDerivAt γ (V (γ t)) t := by
  let cl : Plane → Plane := fun u => (clampCoord d u.1, clampCoord d u.2)
  have hcl_bd (u : Plane) : ‖cl u‖ ≤ d :=
    norm_prod_le_iff.mpr ⟨abs_clampCoord_le hd.le u.1, abs_clampCoord_le hd.le u.2⟩
  have hcl_eq {u : Plane} (hu : ‖u‖ ≤ d) : cl u = u := by
    obtain ⟨hu1, hu2⟩ := norm_prod_le_iff.mp hu
    exact Prod.ext (clampCoord_eq_self hu1) (clampCoord_eq_self hu2)
  have hcl_lip (u v : Plane) : ‖cl u - cl v‖ ≤ ‖u - v‖ :=
    norm_prod_le_iff.mpr
      ⟨(abs_clampCoord_sub_le d u.1 v.1).trans (norm_fst_le (u - v)),
       (abs_clampCoord_sub_le d u.2 v.2).trans (norm_snd_le (u - v))⟩
  let V_glob : Plane → Plane := fun u => V (cl u)
  let a : NNReal := ⟨d / 4, by positivity⟩
  let K' : NNReal := ⟨K, hK⟩
  let tmin : ℝ := -3 * H
  let tmax : ℝ := 3 * H
  have ht0 : (0 : ℝ) ∈ Icc tmin tmax := ⟨by linarith, by linarith⟩
  have hPL : IsPicardLindelof (fun _ u => V_glob u) ⟨0, ht0⟩ q a 0 K' K' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t _
      refine LipschitzOnWith.of_dist_le_mul fun u _ v _ => ?_
      rw [dist_eq_norm, dist_eq_norm]
      exact (hV_lip (cl u) (cl v) (hcl_bd u) (hcl_bd v)).trans
        (mul_le_mul_of_nonneg_left (hcl_lip u v) hK)
    · intro x _
      exact continuousOn_const
    · intro t _ x _
      exact hV_bd (cl x) (hcl_bd x)
    · simp only [NNReal.coe_zero, sub_zero, tmin, tmax]
      have hmax : max (3 * H) (0 - -3 * H) = 3 * H := by
        rw [show (0 : ℝ) - -3 * H = 3 * H by ring, max_self]
      rw [hmax]
      change K * (3 * H) ≤ d / 4
      linarith [hstay]
  obtain ⟨γ, hγ0, hγd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hγ_sub (t : ℝ) (ht : t ∈ Icc (-2 * H) (2 * H)) : ‖γ t - q‖ ≤ 2 * H * K := by
    have hsub : Icc (-2 * H) (2 * H) ⊆ Icc tmin tmax := fun s hs =>
      ⟨by linarith [hs.1, hH], by linarith [hs.2, hH]⟩
    have hconv : Convex ℝ (Icc (-2 * H) (2 * H)) := convex_Icc ..
    have hdiff : ∀ s ∈ Icc (-2 * H) (2 * H), DifferentiableWithinAt ℝ γ (Icc (-2 * H) (2 * H)) s :=
      fun s hs => ((hγd s (hsub hs)).mono hsub).differentiableWithinAt
    have hdrv_bd : ∀ s ∈ Icc (-2 * H) (2 * H), ‖derivWithin γ (Icc (-2 * H) (2 * H)) s‖ ≤ K := by
      intro s hs
      have huni : UniqueDiffOn ℝ (Icc (-2 * H) (2 * H)) := uniqueDiffOn_Icc (by linarith)
      rw [((hγd s (hsub hs)).mono hsub).derivWithin (huni s hs)]
      exact hV_bd (cl (γ s)) (hcl_bd (γ s))
    have hmvt := hconv.norm_image_sub_le_of_norm_derivWithin_le hdiff hdrv_bd
      (x := (0 : ℝ)) (y := t) ⟨by linarith [hH], by linarith [hH]⟩ ht
    rw [hγ0] at hmvt
    have ht_abs : ‖t - 0‖ ≤ 2 * H := by
      rw [sub_zero, Real.norm_eq_abs, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hmvt.trans (mul_le_mul_of_nonneg_left ht_abs hK |>.trans_eq (by ring))
  refine ⟨γ, hγ0, fun t ht => ?_⟩
  have hnorm : ‖γ t‖ ≤ 3 * d / 4 := by
    have h1 := norm_le_norm_sub_add (γ t) q
    have h2 : ‖γ t - q‖ ≤ d / 4 := (hγ_sub t ht).trans (by linarith [hstay, mul_nonneg hH.le hK])
    linarith
  have hcl_γ : cl (γ t) = γ t := hcl_eq (hnorm.trans (by linarith))
  have ht_oo : t ∈ Ioo tmin tmax := ⟨by linarith [ht.1, hH], by linarith [ht.2, hH]⟩
  have hdrv : HasDerivAt γ (V (γ t)) t := by
    have hd1 := (hγd t ⟨ht_oo.1.le, ht_oo.2.le⟩).hasDerivAt (Icc_mem_nhds ht_oo.1 ht_oo.2)
    simpa [V_glob, hcl_γ] using hd1
  exact ⟨hnorm, hdrv⟩

def wingInterval (δ : ℝ) : Wing → Set ℝ
  | .attracting => Icc (-2 * δ) 0
  | .repelling => Icc 0 (2 * δ)

theorem collar_union_bridge_eq_Icc {δ : ℝ} (hδ : 0 < δ) (w : Wing) :
    collar δ w ∪ bridge δ w = wingInterval δ w := by
  ext x
  cases w <;> simp only [collar, bridge, wingInterval, mem_union, mem_Icc] <;> constructor <;> intro h
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · by_cases hx : x ≤ -δ / 2
    · exact Or.inl ⟨h.1, hx⟩
    · exact Or.inr ⟨by linarith, h.2⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · by_cases hx : δ / 2 ≤ x
    · exact Or.inl ⟨hx, h.2⟩
    · exact Or.inr ⟨h.1, by linarith⟩

private def clampIcc (a b x : ℝ) : ℝ := max a (min b x)

private theorem abs_clampIcc_sub_le {a b : ℝ} (_hab : a ≤ b) (x y : ℝ) :
    |clampIcc a b x - clampIcc a b y| ≤ |x - y| := by
  have hmin : |min b x - min b y| ≤ |x - y| := by
    rcases le_total x b with hx | hx <;> rcases le_total y b with hy | hy
    · rw [min_eq_right hx, min_eq_right hy]
    · rw [min_eq_right hx, min_eq_left hy]
      exact abs_le.mpr ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
    · rw [min_eq_left hx, min_eq_right hy]
      exact abs_le.mpr ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
    · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]
      exact abs_nonneg _
  have hmax (u v : ℝ) : |max a u - max a v| ≤ |u - v| := by
    rcases le_total a u with hu | hu <;> rcases le_total a v with hv | hv
    · rw [max_eq_right hu, max_eq_right hv]
    · rw [max_eq_right hu, max_eq_left hv]
      exact abs_le.mpr ⟨by linarith [abs_nonneg (u - v)], by linarith [le_abs_self (u - v)]⟩
    · rw [max_eq_left hu, max_eq_right hv]
      exact abs_le.mpr ⟨by linarith [neg_abs_le (u - v)], by linarith [abs_nonneg (u - v)]⟩
    · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]
      exact abs_nonneg _
  exact (hmax (min b x) (min b y)).trans hmin

theorem paste_first_deriv_lip_of_admittedGraphs {U : Uniform} {φ : ℝ → ℝ} {r B P_φ : ℝ}
    {S : Selection} {p : ℕ} {w : Wing} (valid : U.valid)
    (hp2 : 2 ≤ p) (hr0 : 0 < r) (hr1 : r ≤ 1) (hB0 : 0 ≤ B) (_hP0 : 0 ≤ P_φ)
    (hadm : admittedGraphs U φ r S p B)
    (hφ : ContDiffOn ℝ (p : ℕ∞ω) φ (collar U.δ w))
    (hφ1 : ∀ x ∈ collar U.δ w, |derivWithin φ (collar U.δ w) x| ≤ P_φ)
    (hφ2 : ∀ x ∈ collar U.δ w, |derivWithin (derivWithin φ (collar U.δ w)) (collar U.δ w) x| ≤ P_φ)
    {L : ℝ} (hL : L ∈ Icc U.Llo U.Lhi) :
    let I_w := collar U.δ w ∪ bridge U.δ w
    let g := fun x => S.paste U.δ w x L
    ContDiffOn ℝ 2 g I_w ∧
    (∀ x ∈ I_w, |derivWithin g I_w x| ≤ P_φ + B) ∧
    (∀ x ∈ I_w, ∀ y ∈ I_w, |derivWithin g I_w x - derivWithin g I_w y| ≤ (P_φ + B) * |x - y|) := by
  dsimp only
  let I_w := collar U.δ w ∪ bridge U.δ w
  let g := fun x => S.paste U.δ w x L
  let I_c := collar U.δ w
  let I_b := bridge U.δ w
  let Λ := Icc U.Llo U.Lhi
  obtain ⟨hagree, _, hcol, hbr⟩ := hadm w
  have hgp : ContDiffOn ℝ (p : ℕ∞ω) g I_w :=
    contDiffOn_paste_of_admittedGraphs valid hadm hφ hL
  have hg2 : ContDiffOn ℝ 2 g I_w := hgp.of_le (by exact_mod_cast hp2)
  have hIw_eq : I_w = wingInterval U.δ w := collar_union_bridge_eq_Icc valid.1 w
  have hIw_conv : Convex ℝ I_w := by
    rw [hIw_eq]; cases w <;> exact convex_Icc ..
  have hIw_uni : UniqueDiffOn ℝ I_w := by
    rw [hIw_eq]; cases w <;> exact uniqueDiffOn_Icc (by linarith [valid.1])
  have hIc_uni : UniqueDiffOn ℝ I_c := collar_uniqueDiff valid w
  have hIb_uni : UniqueDiffOn ℝ I_b := bridge_unique valid.1 w
  have hgm_eq : ∀ x ∈ I_c, g x = S.m w x L := fun x hx => by
    simp only [g, Selection.paste, ite_eq_left_iff]; exact fun hn => False.elim (hn hx)
  have hgu_eq : ∀ x ∈ I_b, g x = S.u w x L := fun x hx => by
    dsimp [g, Selection.paste]; split_ifs with hc
    · exact hagree x ⟨hc, hx⟩ L hL
    · rfl
  have hm_sub : ContDiffOn ℝ (p : ℕ∞ω) (fun x => S.m w x L - φ x) I_c :=
    contDiffOn_of_jetBounds hIc_uni hcol hL
  have hr2_le1 : r^2 ≤ 1 := pow_le_one₀ hr0.le hr1
  have hBr2 : B * r^2 ≤ B := (mul_le_mul_of_nonneg_left hr2_le1 hB0).trans_eq (mul_one B)
  have hg_d1_reg : ContDiffOn ℝ 1 (derivWithin g I_w) I_w :=
    hg2.derivWithin hIw_uni (m := 1) (by decide)
  have hg_d1_diff : DifferentiableOn ℝ (derivWithin g I_w) I_w :=
    hg_d1_reg.differentiableOn one_ne_zero
  have hderiv1_c : ∀ x ∈ I_c, derivWithin g I_w x = derivWithin (S.m w · L) I_c x := by
    intro x hx
    have hd := ((hg2.differentiableOn (by decide) x (Or.inl hx)).hasDerivWithinAt.mono subset_union_left).derivWithin (hIc_uni x hx)
    rw [← hd]
    exact derivWithin_congr (fun y hy => hgm_eq y hy) (hgm_eq x hx)
  have hderiv1_b : ∀ x ∈ I_b, derivWithin g I_w x = derivWithin (S.u w · L) I_b x := by
    intro x hx
    have hd := ((hg2.differentiableOn (by decide) x (Or.inr hx)).hasDerivWithinAt.mono subset_union_right).derivWithin (hIb_uni x hx)
    rw [← hd]
    exact derivWithin_congr (fun y hy => hgu_eq y hy) (hgu_eq x hx)
  have hm_sub2 : ContDiffOn ℝ 2 (fun x => S.m w x L - φ x) I_c := hm_sub.of_le (by exact_mod_cast hp2)
  have hφ2_reg : ContDiffOn ℝ 2 φ I_c := hφ.of_le (by exact_mod_cast hp2)
  have hd1_bd : ∀ x ∈ I_w, |derivWithin g I_w x| ≤ P_φ + B := by
    intro x hx
    rcases hx with hxc | hxb
    · rw [hderiv1_c x hxc]
      have hd_eq : derivWithin (S.m w · L) I_c x =
          derivWithin (fun y => S.m w y L - φ y) I_c x + derivWithin φ I_c x := by
        have h1 := ((hm_sub2.differentiableOn (by decide) x hxc).hasDerivWithinAt).add
          ((hφ2_reg.differentiableOn (by decide) x hxc).hasDerivWithinAt)
        rw [← h1.derivWithin (hIc_uni x hxc)]
        exact derivWithin_congr (fun y _ => by dsimp; ring) (by dsimp; ring)
      have hb1 : |derivWithin (fun y => S.m w y L - φ y) I_c x| ≤ B := by
        change |mixed I_c Λ 1 0 (fun x L => S.m w x L - φ x) x L| ≤ B
        exact ((hcol 1 (by omega) 0 (by omega)).2 x hxc L hL).1.trans hBr2
      rw [hd_eq]
      exact (abs_add_le ..).trans (add_le_add hb1 (hφ1 x hxc) |>.trans_eq (add_comm ..))
    · rw [hderiv1_b x hxb]
      have hb1 : |derivWithin (S.u w · L) I_b x| ≤ B := by
        change |mixed I_b Λ 1 0 (S.u w) x L| ≤ B
        have hb := ((hbr 1 (by omega) 0 (by omega)).2 x hxb L hL).1
        simpa [Nat.sub_eq_zero_of_le] using hb
      linarith
  have hd2_bd : ∀ x ∈ I_w, |derivWithin (derivWithin g I_w) I_w x| ≤ P_φ + B := by
    intro x hx
    rcases hx with hxc | hxb
    · have hfd := ((hg_d1_diff x (Or.inl hxc)).hasDerivWithinAt.mono subset_union_left).derivWithin (hIc_uni x hxc)
      have hcongr : derivWithin (derivWithin g I_w) I_c x = derivWithin (derivWithin (S.m w · L) I_c) I_c x :=
        derivWithin_congr (fun y hy => hderiv1_c y hy) (hderiv1_c x hxc)
      rw [← hfd, hcongr]
      have hsub_d : DifferentiableOn ℝ (derivWithin (fun y => S.m w y L - φ y) I_c) I_c :=
        (hm_sub2.derivWithin hIc_uni (m := 1) (by decide)).differentiableOn one_ne_zero
      have hφ_d : DifferentiableOn ℝ (derivWithin φ I_c) I_c :=
        (hφ2_reg.derivWithin hIc_uni (m := 1) (by decide)).differentiableOn one_ne_zero
      have hm_d_eq : ∀ y ∈ I_c, derivWithin (S.m w · L) I_c y =
          derivWithin (fun z => S.m w z L - φ z) I_c y + derivWithin φ I_c y := fun y hy => by
        have h1 := ((hm_sub2.differentiableOn (by decide) y hy).hasDerivWithinAt).add
          ((hφ2_reg.differentiableOn (by decide) y hy).hasDerivWithinAt)
        rw [← h1.derivWithin (hIc_uni y hy)]
        exact derivWithin_congr (fun z _ => by dsimp; ring) (by dsimp; ring)
      have hsum_d := ((hsub_d x hxc).hasDerivWithinAt.add (hφ_d x hxc).hasDerivWithinAt).derivWithin (hIc_uni x hxc)
      rw [derivWithin_congr (fun y hy => hm_d_eq y hy) (hm_d_eq x hxc)]
      change |derivWithin (derivWithin (fun y => S.m w y L - φ y) I_c + derivWithin φ I_c) I_c x| ≤ P_φ + B
      rw [hsum_d]
      have hb2 : |derivWithin (derivWithin (fun y => S.m w y L - φ y) I_c) I_c x| ≤ B := by
        change |mixed I_c Λ 2 0 (fun x L => S.m w x L - φ x) x L| ≤ B
        exact ((hcol 2 hp2 0 (by omega)).2 x hxc L hL).1.trans hBr2
      exact (abs_add_le ..).trans (add_le_add hb2 (hφ2 x hxc) |>.trans_eq (add_comm ..))
    · have hfd := ((hg_d1_diff x (Or.inr hxb)).hasDerivWithinAt.mono subset_union_right).derivWithin (hIb_uni x hxb)
      have hcongr : derivWithin (derivWithin g I_w) I_b x = derivWithin (derivWithin (S.u w · L) I_b) I_b x :=
        derivWithin_congr (fun y hy => hderiv1_b y hy) (hderiv1_b x hxb)
      rw [← hfd, hcongr]
      have hb2 : |derivWithin (derivWithin (S.u w · L) I_b) I_b x| ≤ B := by
        change |mixed I_b Λ 2 0 (S.u w) x L| ≤ B
        have hb := ((hbr 2 hp2 0 (by omega)).2 x hxb L hL).1
        simpa [Nat.sub_self] using hb
      linarith
  have hdlip : ∀ x ∈ I_w, ∀ y ∈ I_w, |derivWithin g I_w x - derivWithin g I_w y| ≤ (P_φ + B) * |x - y| := by
    intro x hx y hy
    simpa only [Real.norm_eq_abs] using hIw_conv.norm_image_sub_le_of_norm_derivWithin_le hg_d1_diff
      (fun z hz => by simpa only [Real.norm_eq_abs] using hd2_bd z hz) hy hx
  exact ⟨hg2, hd1_bd, hdlip⟩

private theorem flow_quadratic_step_bound {V : Plane → Plane} {d K H M_v M_vv r : ℝ}
    (_hd : 0 < d) (hK : 1 ≤ K) (hH : 0 < H) (hr0 : 0 ≤ r) (_hMv0 : 0 ≤ M_v) (_hMvv0 : 0 ≤ M_vv)
    (hreg : ∀ u, ‖u‖ ≤ d → ContDiffAt ℝ ω V u)
    (hjet : ∀ u, ‖u‖ ≤ d → JetBound (𝕜 := ℝ) 4 K V u)
    (small_fl : H * K ≤ 1 / 2)
    {q : Plane} (hq : ‖q‖ ≤ d / 2)
    (hVq : ‖V q‖ ≤ M_v * r^2) (hfVq : ‖fderiv ℝ V q (V q)‖ ≤ M_vv * r^4)
    {γ : ℝ → Plane} (hγ0 : γ 0 = q)
    (hγ : ∀ t ∈ Icc (-2 * H) (2 * H), ‖γ t‖ ≤ 3 * d / 4 ∧ HasDerivAt γ (V (γ t)) t) :
    ∀ τ ∈ Icc (-H) H, ‖γ τ - q - τ • V q‖ ≤ 2 * (4 * K * M_v^2 * H + M_vv) * |τ|^2 * r^4 := by
  have hK0 : 0 ≤ K := by linarith
  have hV_fd2 : ∀ u, ‖u‖ ≤ d → ‖fderiv ℝ (fderiv ℝ V) u‖ ≤ K := fun u hu => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hjet u hu).2 2 (by decide)
  have hV_lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u - V v‖ ≤ K * ‖u - v‖ := fun u v hu hv => by
    have hconv : Convex ℝ (closedBall (0 : Plane) d) := convex_closedBall 0 d
    exact hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hreg z (mem_closedBall_zero_iff.mp hz)).differentiableAt (by decide))
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact (hjet z (mem_closedBall_zero_iff.mp hz)).2 1 (by decide))
      (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
  have hIcc_sub : Icc (-H) H ⊆ Icc (-2 * H) (2 * H) := fun t ht => ⟨by linarith [ht.1, hH], by linarith [ht.2, hH]⟩
  have hγ_in_d : ∀ t ∈ Icc (-H) H, ‖γ t‖ ≤ d := fun t ht => by linarith [(hγ t (hIcc_sub ht)).1, _hd]
  have hγ_cont : ContinuousOn (fun t => V (γ t)) (Icc (-H) H) := fun t ht =>
    ((hreg (γ t) (hγ_in_d t ht)).continuousAt.comp (hγ t (hIcc_sub ht)).2.continuousAt).continuousWithinAt
  have hγ_travel : ∀ t ∈ Icc (-H) H, ‖γ t - q‖ ≤ 2 * |t| * M_v * r^2 := by
    let M_tr := sSup ((fun t => ‖γ t - q‖) '' Icc (-H) H)
    have hcont_n : ContinuousOn (fun t => ‖γ t - q‖) (Icc (-H) H) :=
      ContinuousOn.norm (ContinuousOn.sub (fun t ht => (hγ t (hIcc_sub ht)).2.continuousAt.continuousWithinAt) continuousOn_const)
    have hM_tr_bd : ∀ t ∈ Icc (-H) H, ‖γ t - q‖ ≤ M_tr := fun t ht =>
      le_csSup (isCompact_Icc.bddAbove_image hcont_n) (mem_image_of_mem _ ht)
    have hM_tr0 : 0 ≤ M_tr := (norm_nonneg (γ 0 - q)).trans (hM_tr_bd 0 ⟨by linarith, hH.le⟩)
    have hM_tr_le : M_tr ≤ 2 * (H * M_v * r^2) := by
      apply half_absorb (b := H * K) (by positivity) small_fl hM_tr0
      rw [csSup_le_iff (isCompact_Icc.bddAbove_image hcont_n) ⟨‖γ 0 - q‖, 0, ⟨by linarith, hH.le⟩, rfl⟩]
      rintro _ ⟨t, ht, rfl⟩
      have hfl_eq : γ t - q = ∫ u in (0 : ℝ)..t, V (γ u) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu =>
            (hγ u (hIcc_sub (uIcc_subset_Icc ⟨by linarith, hH.le⟩ ht hu))).2)
            (hγ_cont.mono (uIcc_subset_Icc ⟨by linarith, hH.le⟩ ht)).intervalIntegrable, hγ0]
      dsimp only; rw [hfl_eq]
      have ht_abs : |t| ≤ H := abs_le.mpr ht
      have hVu : ∀ u ∈ uIcc (0 : ℝ) t, ‖V (γ u)‖ ≤ M_v * r^2 + K * M_tr := fun u hu => by
        have huI := uIcc_subset_Icc ⟨by linarith, hH.le⟩ ht hu
        calc ‖V (γ u)‖ ≤ ‖V (γ u) - V q‖ + ‖V q‖ := norm_le_norm_sub_add ..
          _ ≤ K * ‖γ u - q‖ + M_v * r^2 := add_le_add (hV_lip _ _ (hγ_in_d u huI) (by linarith)) hVq
          _ ≤ M_v * r^2 + K * M_tr := by linarith [mul_le_mul_of_nonneg_left (hM_tr_bd u huI) hK0]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => hVu u (uIoc_subset_uIcc hu)).trans
        (by rw [sub_zero]; calc (M_v * r^2 + K * M_tr) * |t| ≤ (M_v * r^2 + K * M_tr) * H := by gcongr
          _ = H * M_v * r^2 + (H * K) * M_tr := by ring)
    intro t ht
    have hfl_eq : γ t - q = ∫ u in (0 : ℝ)..t, V (γ u) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu =>
          (hγ u (hIcc_sub (uIcc_subset_Icc ⟨by linarith, hH.le⟩ ht hu))).2)
          (hγ_cont.mono (uIcc_subset_Icc ⟨by linarith, hH.le⟩ ht)).intervalIntegrable, hγ0]
    rw [hfl_eq]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_v * r^2 + K * M_tr) fun u hu => ?_).trans ?_
    · have huI := uIcc_subset_Icc ⟨by linarith, hH.le⟩ ht (uIoc_subset_uIcc hu)
      calc ‖V (γ u)‖ ≤ ‖V (γ u) - V q‖ + ‖V q‖ := norm_le_norm_sub_add ..
        _ ≤ K * ‖γ u - q‖ + M_v * r^2 := add_le_add (hV_lip _ _ (hγ_in_d u huI) (by linarith)) hVq
        _ ≤ M_v * r^2 + K * M_tr := by linarith [mul_le_mul_of_nonneg_left (hM_tr_bd u huI) hK0]
    · rw [sub_zero]
      have hK_Mtr : K * M_tr ≤ 2 * (H * K) * M_v * r^2 := by
        calc K * M_tr ≤ K * (2 * (H * M_v * r^2)) := mul_le_mul_of_nonneg_left hM_tr_le hK0
          _ = 2 * (H * K) * M_v * r^2 := by ring
      have h_lin : M_v * r^2 + K * M_tr ≤ 2 * M_v * r^2 := by
        nlinarith [mul_le_mul_of_nonneg_right small_fl (mul_nonneg _hMv0 (pow_nonneg hr0 2))]
      exact (mul_le_mul_of_nonneg_right h_lin (abs_nonneg t)).trans_eq (by ring)
  intro τ hτ
  have hτ_le_H : |τ| ≤ H := abs_le.mpr hτ
  have hτ0 : 0 ≤ |τ| := abs_nonneg τ
  let Iτ := Icc (-|τ|) |τ|
  have hIτ_sub : Iτ ⊆ Icc (-H) H := fun u hu => ⟨by linarith [hu.1, hτ_le_H], by linarith [hu.2, hτ_le_H]⟩
  have hcont_diff : ContinuousOn (fun u => V (γ u) - V q) Iτ :=
    (hγ_cont.mono hIτ_sub).sub continuousOn_const
  let M_d := sSup ((fun u => ‖V (γ u) - V q‖) '' Iτ)
  have hM_d_bd : ∀ u ∈ Iτ, ‖V (γ u) - V q‖ ≤ M_d := fun u hu =>
    le_csSup (isCompact_Icc.bddAbove_image hcont_diff.norm) (mem_image_of_mem _ hu)
  have hM_d0 : 0 ≤ M_d := (norm_nonneg (V (γ 0) - V q)).trans (hM_d_bd 0 ⟨by linarith, hτ0⟩)
  have hM_d_le : M_d ≤ 2 * ((4 * K * M_v^2 * H + M_vv) * |τ| * r^4) := by
    apply half_absorb (b := H * K) (by positivity) small_fl hM_d0
    rw [csSup_le_iff (isCompact_Icc.bddAbove_image hcont_diff.norm)
      ⟨‖V (γ 0) - V q‖, 0, ⟨by linarith, hτ0⟩, rfl⟩]
    rintro _ ⟨u, hu, rfl⟩
    have huI : u ∈ Icc (-H) H := hIτ_sub hu
    have hu_abs : |u| ≤ |τ| := abs_le.mpr hu
    have hfl_u : γ u - q - u • V q = ∫ s in (0 : ℝ)..u, (V (γ s) - V q) := by
      have hi1 : γ u - q = ∫ s in (0 : ℝ)..u, V (γ s) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs =>
            (hγ s (hIcc_sub (uIcc_subset_Icc ⟨by linarith, hH.le⟩ huI hs))).2)
            (hγ_cont.mono (uIcc_subset_Icc ⟨by linarith, hH.le⟩ huI)).intervalIntegrable, hγ0]
      have hi2 : u • V q = ∫ _ in (0 : ℝ)..u, V q := by simp
      rw [hi1, hi2, ← intervalIntegral.integral_sub
        (hγ_cont.mono (uIcc_subset_Icc ⟨by linarith, hH.le⟩ huI)).intervalIntegrable intervalIntegrable_const]
    have hsub_u : ‖γ u - q - u • V q‖ ≤ |τ| * M_d := by
      rw [hfl_u]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_d) fun s hs => ?_).trans ?_
      · have hsτ : s ∈ Iτ := uIcc_subset_Icc ⟨by linarith, hτ0⟩ hu (uIoc_subset_uIcc hs)
        exact hM_d_bd s hsτ
      · rw [sub_zero, mul_comm]; exact mul_le_mul_of_nonneg_right hu_abs hM_d0
    have hquad := mvt_second_order_plane (V := V) (d := d) (K := K)
      (fun z hz => (hreg z hz).of_le (by decide))
      (fun z hz => by rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]; exact hV_fd2 z hz)
      (by linarith [hq, _hd] : ‖q‖ ≤ d) (hγ_in_d u huI)
    have h1 : ‖V (γ u) - V q - fderiv ℝ V q (γ u - q)‖ ≤ 4 * K * M_v^2 * H * |τ| * r^4 := by
      have ht := hγ_travel u huI
      calc ‖V (γ u) - V q - fderiv ℝ V q (γ u - q)‖
          ≤ K * ‖γ u - q‖^2 := hquad
        _ ≤ K * (2 * |u| * M_v * r^2)^2 := by gcongr
        _ = 4 * K * M_v^2 * |u|^2 * r^4 := by ring
        _ ≤ 4 * K * M_v^2 * (H * |τ|) * r^4 := by
            gcongr; calc |u|^2 = |u| * |u| := sq |u|
              _ ≤ H * |τ| := mul_le_mul (abs_le.mpr huI) hu_abs (abs_nonneg u) hH.le
        _ = 4 * K * M_v^2 * H * |τ| * r^4 := by ring
    have h2 : ‖fderiv ℝ V q (γ u - q - u • V q)‖ ≤ (H * K) * M_d := by
      have hfd1 : ‖fderiv ℝ V q‖ ≤ K := by rw [← norm_iteratedFDeriv_one]; exact (hjet q (by linarith)).2 1 (by decide)
      calc ‖fderiv ℝ V q (γ u - q - u • V q)‖
          ≤ ‖fderiv ℝ V q‖ * ‖γ u - q - u • V q‖ := ContinuousLinearMap.le_opNorm ..
        _ ≤ K * (|τ| * M_d) := mul_le_mul hfd1 hsub_u (norm_nonneg _) hK0
        _ ≤ K * (H * M_d) := by gcongr
        _ = (H * K) * M_d := by ring
    have h3 : ‖u • fderiv ℝ V q (V q)‖ ≤ M_vv * |τ| * r^4 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |u| * ‖fderiv ℝ V q (V q)‖ ≤ |τ| * (M_vv * r^4) := mul_le_mul hu_abs hfVq (norm_nonneg _) hτ0
        _ = M_vv * |τ| * r^4 := by ring
    have heq : V (γ u) - V q = (V (γ u) - V q - fderiv ℝ V q (γ u - q)) +
        fderiv ℝ V q (γ u - q - u • V q) + u • fderiv ℝ V q (V q) := by
      simp only [map_sub, map_smul]; abel
    dsimp only; rw [heq]
    linarith [norm_add_le ((V (γ u) - V q - fderiv ℝ V q (γ u - q)) + fderiv ℝ V q (γ u - q - u • V q))
        (u • fderiv ℝ V q (V q)),
      norm_add_le (V (γ u) - V q - fderiv ℝ V q (γ u - q)) (fderiv ℝ V q (γ u - q - u • V q))]
  have hfl_τ : γ τ - q - τ • V q = ∫ s in (0 : ℝ)..τ, (V (γ s) - V q) := by
    have hi1 : γ τ - q = ∫ s in (0 : ℝ)..τ, V (γ s) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs =>
          (hγ s (hIcc_sub (uIcc_subset_Icc ⟨by linarith, hH.le⟩ hτ hs))).2)
          (hγ_cont.mono (uIcc_subset_Icc ⟨by linarith, hH.le⟩ hτ)).intervalIntegrable, hγ0]
    have hi2 : τ • V q = ∫ _ in (0 : ℝ)..τ, V q := by simp
    rw [hi1, hi2, ← intervalIntegral.integral_sub
      (hγ_cont.mono (uIcc_subset_Icc ⟨by linarith, hH.le⟩ hτ)).intervalIntegrable intervalIntegrable_const]
  rw [hfl_τ]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_d) fun s hs =>
    hM_d_bd s (uIcc_subset_Icc ⟨neg_nonpos.mpr hτ0, hτ0⟩ ⟨neg_abs_le τ, le_abs_self τ⟩ (uIoc_subset_uIcc hs))).trans ?_
  rw [sub_zero, mul_comm]
  exact (mul_le_mul_of_nonneg_left hM_d_le hτ0).trans_eq (by ring)

def collarRawDefectBound (K B_tab H M_v M_vv P_φ B_gr DriftHi A_cub : ℝ) : ℝ :=
  let C_cd := cubicDefectBound K B_tab H M_v M_vv
  (1 + P_φ + B_gr) * C_cd + (P_φ + B_gr) * (A_cub + C_cd * H)^2 * H^2 +
    (P_φ + B_gr) * DriftHi * (A_cub + C_cd * H)

def collarStepStepLipBound (K H M_v M_vv B_tab A_cub : ℝ) : ℝ :=
  2 * (4 * K * M_v^2 * H + M_vv) + A_cub * H + cubicDefectBound K B_tab H M_v M_vv * H^2

private theorem exists_clamped_collar_flow {ρ : Radii} {J : Data ρ} {U : Uniform}
    {S : Selection} {w : Wing} {d K H P_φ r L : ℝ}
    (valid : U.valid) (hd : 0 < d) (hK : 1 ≤ K) (hH : 0 < H) (hr0 : 0 < r) (hr1 : r ≤ 1) (hP0 : 0 ≤ P_φ)
    (hflow : flowOK U φ J r S)
    (hg_reg : ContDiffOn ℝ 2 (fun x => S.paste U.δ w x L) (collar U.δ w ∪ bridge U.δ w))
    (hg_d1 : ∀ x ∈ collar U.δ w ∪ bridge U.δ w,
      |derivWithin (fun u => S.paste U.δ w u L) (collar U.δ w ∪ bridge U.δ w) x| ≤ P_φ + U.graphBound)
    (hg_lip : ∀ x ∈ collar U.δ w ∪ bridge U.δ w, ∀ y ∈ collar U.δ w ∪ bridge U.δ w,
      |derivWithin (fun u => S.paste U.δ w u L) (collar U.δ w ∪ bridge U.δ w) x -
        derivWithin (fun u => S.paste U.δ w u L) (collar U.δ w ∪ bridge U.δ w) y| ≤
        (P_φ + U.graphBound) * |x - y|)
    (hreg_V : ∀ u, ‖u‖ ≤ d → ContDiffAt ℝ ω (vector J (r^2) (r^2 * L)) u)
    (hjet_V : ∀ u, ‖u‖ ≤ d → JetBound (𝕜 := ℝ) 4 K (vector J (r^2) (r^2 * L)) u)
    (hgraph_bd : ∀ p ∈ U.graphRegion, ‖p‖ ≤ d / 2)
    (hstay_drift : 2 * H * U.driftHi ≤ U.δ / 4)
    (hL : L ∈ Icc U.Llo U.Lhi) {x : ℝ} (hx : x ∈ collar U.δ w)
    {γ : ℝ → Plane} (hγ0 : γ 0 = (x, S.m w x L))
    (hγ : ∀ t ∈ Icc (-2 * H) (2 * H), ‖γ t‖ ≤ 3 * d / 4 ∧ HasDerivAt γ (vector J (r^2) (r^2 * L) (γ t)) t) :
    ∀ h ∈ Ioc 0 H,
      let τ := w.sign * h
      (γ τ).1 ∈ collar U.δ w ∪ bridge U.δ w ∧
      (γ τ).2 = S.paste U.δ w (γ τ).1 L ∧
      h * U.driftLo * r^2 ≤ w.sign * ((γ τ).1 - x) ∧
      w.sign * ((γ τ).1 - x) ≤ h * U.driftHi * r^2 := by
  intro h hh
  let I_w := collar U.δ w ∪ bridge U.δ w
  let g := fun u => S.paste U.δ w u L
  let V := vector J (r^2) (r^2 * L)
  have hK0 : 0 ≤ K := by linarith
  have hIw_eq : I_w = wingInterval U.δ w := collar_union_bridge_eq_Icc valid.1 w
  let a : ℝ := if w = .attracting then -2 * U.δ else 0
  let b : ℝ := if w = .attracting then 0 else 2 * U.δ
  have hab : a ≤ b := by cases w <;> dsimp [a, b] <;> linarith [valid.1]
  have hIw_ab : I_w = Icc a b := by rw [hIw_eq]; cases w <;> simp [wingInterval, a, b]
  let cl : ℝ → ℝ := clampIcc a b
  have hcl_mem (u : ℝ) : cl u ∈ I_w := by
    rw [hIw_ab]; exact ⟨le_max_left .., max_le hab (min_le_left ..)⟩
  have hcl_eq {u : ℝ} (hu : u ∈ I_w) : cl u = u := by
    rw [hIw_ab] at hu
    dsimp [cl, clampIcc]
    rw [min_eq_right hu.2, max_eq_right hu.1]
  have hcl_lip (u v : ℝ) : |cl u - cl v| ≤ |u - v| := abs_clampIcc_sub_le hab u v
  have hg_in_d (u : ℝ) (hu : u ∈ I_w) : ‖(u, g u)‖ ≤ d := by
    have hgr := (hflow.1 w).2.1 u hu L hL
    exact (hgraph_bd _ hgr).trans (by linarith)
  have hg_lip_0 : ∀ u ∈ I_w, ∀ v ∈ I_w, |g u - g v| ≤ (P_φ + U.graphBound) * |u - v| := by
    have hconv : Convex ℝ I_w := by rw [hIw_ab]; exact convex_Icc a b
    intro u hu v hv
    simpa only [Real.norm_eq_abs] using hconv.norm_image_sub_le_of_norm_derivWithin_le
      (hg_reg.differentiableOn (by decide))
      (fun z hz => by simpa only [Real.norm_eq_abs] using hg_d1 z hz) hv hu
  have hV_lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u - V v‖ ≤ K * ‖u - v‖ := fun u v hu hv => by
    have hconv : Convex ℝ (closedBall (0 : Plane) d) := convex_closedBall 0 d
    exact hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hreg_V z (mem_closedBall_zero_iff.mp hz)).differentiableAt (by decide))
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact (hjet_V z (mem_closedBall_zero_iff.mp hz)).2 1 (by decide))
      (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
  let v1D : ℝ → ℝ := fun u => (V (cl u, g (cl u))).1
  have hv1D_bd (u : ℝ) : U.driftLo * r^2 ≤ v1D u ∧ v1D u ≤ U.driftHi * r^2 := by
    have hfl := hflow.2 w (cl u) (hcl_mem u) L hL
    exact ⟨hfl.2.1, hfl.2.2⟩
  have hv1D_norm (u : ℝ) : ‖v1D u‖ ≤ U.driftHi * r^2 := by
    have ⟨hlo, hhi⟩ := hv1D_bd u
    have hlo0 : 0 ≤ U.driftLo * r^2 := mul_nonneg valid.2.2.2.1.le (pow_nonneg hr0.le 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (hlo0.trans hlo)]
    exact hhi
  have hL_lip0 : 0 ≤ K * (1 + P_φ + U.graphBound) := by
    have := valid.2.2.1.le
    positivity
  let L_lip : NNReal := ⟨K * (1 + P_φ + U.graphBound), hL_lip0⟩
  let K_bd : NNReal := ⟨U.driftHi * r^2, mul_nonneg valid.2.2.2.2.1.le (pow_nonneg hr0.le 2)⟩
  let a_rad : NNReal := ⟨2 * H * U.driftHi + 1, by have := valid.2.2.2.2.1.le; positivity⟩
  have hv1D_lip : LipschitzWith L_lip v1D := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [Real.dist_eq]
    have h1 : ‖(V (cl u, g (cl u))).1 - (V (cl v, g (cl v))).1‖ ≤
        ‖V (cl u, g (cl u)) - V (cl v, g (cl v))‖ := norm_fst_le (V (cl u, g (cl u)) - V (cl v, g (cl v)))
    have h2 : ‖V (cl u, g (cl u)) - V (cl v, g (cl v))‖ ≤
        K * ‖((cl u, g (cl u)) : Plane) - (cl v, g (cl v))‖ :=
      hV_lip _ _ (hg_in_d _ (hcl_mem u)) (hg_in_d _ (hcl_mem v))
    have h3 : ‖((cl u, g (cl u)) : Plane) - (cl v, g (cl v))‖ ≤
        (1 + P_φ + U.graphBound) * |u - v| := by
      change max |cl u - cl v| |g (cl u) - g (cl v)| ≤ _
      refine max_le ((hcl_lip u v).trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith [valid.2.2.1]))) ?_
      exact (hg_lip_0 _ (hcl_mem u) _ (hcl_mem v)).trans
        (mul_le_mul (by linarith) (hcl_lip u v) (abs_nonneg _) (by linarith [valid.2.2.1]))
    exact (h1.trans h2).trans (by
      calc K * ‖((cl u, g (cl u)) : Plane) - (cl v, g (cl v))‖
          ≤ K * ((1 + P_φ + U.graphBound) * |u - v|) := mul_le_mul_of_nonneg_left h3 hK0
        _ = (L_lip : ℝ) * dist u v := by
            rw [Real.dist_eq]
            change K * ((1 + P_φ + U.graphBound) * |u - v|) = (K * (1 + P_φ + U.graphBound)) * |u - v|
            ring)
  let tmin : ℝ := -2 * H
  let tmax : ℝ := 2 * H
  have ht0 : (0 : ℝ) ∈ Icc tmin tmax := by
    dsimp [tmin, tmax]; exact ⟨by linarith [hH], by linarith [hH]⟩
  have hPL : IsPicardLindelof (fun _ => v1D) ⟨0, ht0⟩ x a_rad 0 K_bd L_lip := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t _; exact hv1D_lip.lipschitzOnWith
    · intro _ _; exact continuousOn_const
    · intro _ _ y _; exact hv1D_norm y
    · change (U.driftHi * r^2) * max (tmax - 0) (0 - tmin) ≤ (2 * H * U.driftHi + 1) - 0
      rw [show (tmax : ℝ) - 0 = 2 * H by dsimp [tmax]; ring,
        show (0 : ℝ) - tmin = 2 * H by dsimp [tmin]; ring, max_self, sub_zero]
      have hr2_1 : r^2 ≤ 1 := pow_le_one₀ hr0.le hr1
      nlinarith [valid.2.2.2.2.1.le, mul_le_mul_of_nonneg_left hr2_1 valid.2.2.2.2.1.le]
  obtain ⟨xs, hxs0, hxsd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hr2_le1 : r^2 ≤ 1 := pow_le_one₀ hr0.le hr1
  have hxs_sub (t : ℝ) (ht : t ∈ Icc (-H) H) :
      |t| * U.driftLo * r^2 ≤ (if 0 ≤ t then 1 else -1) * (xs t - x) ∧
      (if 0 ≤ t then 1 else -1) * (xs t - x) ≤ |t| * U.driftHi * r^2 := by
    have hsub : Icc (-H) H ⊆ Icc tmin tmax := fun s hs => ⟨by linarith [hs.1, hH], by linarith [hs.2, hH]⟩
    have h_int : xs t - x = ∫ u in (0 : ℝ)..t, v1D (xs u) := by
      have hdrv : ∀ u ∈ uIcc (0 : ℝ) t, HasDerivAt xs (v1D (xs u)) u := by
        intro u hu
        have huI : u ∈ Ioo tmin tmax := by
          have := uIcc_subset_Icc ⟨by linarith [hH], hH.le⟩ ht hu
          exact ⟨by linarith [this.1, hH], by linarith [this.2, hH]⟩
        exact (hxsd u ⟨huI.1.le, huI.2.le⟩).hasDerivAt (Icc_mem_nhds huI.1 huI.2)
      have hcont_xs : ContinuousOn xs (Icc (-H) H) := fun u hu => by
        have huI : u ∈ Ioo tmin tmax := ⟨by linarith [hu.1, hH], by linarith [hu.2, hH]⟩
        exact ((hxsd u ⟨huI.1.le, huI.2.le⟩).hasDerivAt (Icc_mem_nhds huI.1 huI.2)).continuousAt.continuousWithinAt
      have hcont_v : ContinuousOn (fun u => v1D (xs u)) (uIcc 0 t) :=
        hv1D_lip.continuous.comp_continuousOn (hcont_xs.mono (uIcc_subset_Icc ⟨by linarith, hH.le⟩ ht))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdrv hcont_v.intervalIntegrable, hxs0]
    by_cases ht0' : 0 ≤ t
    · rw [show (if 0 ≤ t then (1 : ℝ) else -1) = 1 from by simp only [ht0', ↓reduceIte],
        one_mul, abs_of_nonneg ht0', h_int]
      have hcont_v : IntervalIntegrable (fun u => v1D (xs u)) MeasureTheory.volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0']
        have hc : ContinuousOn (fun u => v1D (xs u)) (Icc 0 t) :=
          hv1D_lip.continuous.comp_continuousOn fun u hu =>
            ((hxsd u (hsub ⟨by linarith [hu.1, hH], hu.2.trans ht.2⟩)).continuousWithinAt.mono
              (fun z hz => hsub ⟨by linarith [hz.1, hH], hz.2.trans ht.2⟩))
        exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hle := intervalIntegral.integral_mono_on ht0' intervalIntegrable_const hcont_v
        fun u _ => (hv1D_bd (xs u)).1
      have hri := intervalIntegral.integral_mono_on ht0' hcont_v intervalIntegrable_const
        fun u _ => (hv1D_bd (xs u)).2
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle hri
      exact ⟨by linarith, by linarith⟩
    · have ht_lt : t < 0 := not_le.mp ht0'
      rw [show (if 0 ≤ t then (1 : ℝ) else -1) = -1 from by simp only [ht_lt.not_ge, ↓reduceIte],
        abs_of_neg ht_lt]
      have hrev : -(xs t - x) = ∫ u in t..0, v1D (xs u) := by
        rw [h_int, ← intervalIntegral.integral_symm]
      rw [show (-1 : ℝ) * (xs t - x) = -(xs t - x) by ring, hrev]
      have hcont_v : IntervalIntegrable (fun u => v1D (xs u)) MeasureTheory.volume t 0 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_lt.le]
        have hc : ContinuousOn (fun u => v1D (xs u)) (Icc t 0) :=
          hv1D_lip.continuous.comp_continuousOn fun u hu =>
            ((hxsd u (hsub ⟨ht.1.trans hu.1, by linarith [hu.2, hH]⟩)).continuousWithinAt.mono
              (fun z hz => hsub ⟨ht.1.trans hz.1, by linarith [hz.2, hH]⟩))
        exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hle := intervalIntegral.integral_mono_on ht_lt.le intervalIntegrable_const hcont_v
        fun u _ => (hv1D_bd (xs u)).1
      have hri := intervalIntegral.integral_mono_on ht_lt.le hcont_v intervalIntegrable_const
        fun u _ => (hv1D_bd (xs u)).2
      simp only [intervalIntegral.integral_const, zero_sub, smul_eq_mul] at hle hri
      exact ⟨by linarith, by linarith⟩
  let τ := w.sign * h
  have hτ_mem : τ ∈ Icc (-H) H := by
    cases w <;> simp only [τ, Wing.sign, one_mul, neg_one_mul, mem_Icc] <;> constructor <;> linarith [hh.1, hh.2]
  let J_w : Set ℝ := if w = .attracting then Icc 0 h else Icc (-h) 0
  have h_xs_in_Iw : ∀ t ∈ J_w, xs t ∈ I_w := by
    intro t ht
    cases w with
    | attracting =>
      dsimp only [J_w] at ht; simp only [ite_true] at ht
      have htI : t ∈ Icc (-H) H := ⟨by linarith [ht.1, hH], ht.2.trans hh.2⟩
      have hsub := hxs_sub t htI
      rw [show (if 0 ≤ t then (1 : ℝ) else -1) = 1 from by split_ifs <;> linarith [ht.1],
        one_mul, abs_of_nonneg ht.1] at hsub
      have h0 : 0 ≤ t * U.driftLo * r^2 := mul_nonneg (mul_nonneg ht.1 valid.2.2.2.1.le) (pow_nonneg hr0.le 2)
      have hx_ab : x ∈ Icc (-2 * U.δ) (-U.δ / 2) := hx
      have hup : t * U.driftHi * r^2 ≤ U.δ / 4 := by
        calc t * U.driftHi * r^2 ≤ H * U.driftHi * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (ht.2.trans hh.2) valid.2.2.2.2.1.le) hr2_le1
                (pow_nonneg hr0.le 2) (mul_nonneg hH.le valid.2.2.2.2.1.le)
          _ ≤ U.δ / 4 := by linarith [hstay_drift, mul_nonneg hH.le valid.2.2.2.2.1.le]
      rw [hIw_eq]
      exact ⟨by linarith [hx_ab.1, hsub.1, h0], by linarith [hx_ab.2, hsub.2, hup]⟩
    | repelling =>
      dsimp only [J_w] at ht; simp only [reduceCtorEq, ↓reduceIte] at ht
      have htI : t ∈ Icc (-H) H := ⟨by linarith [ht.1, hh.2], by linarith [ht.2, hH]⟩
      have hsub := hxs_sub t htI
      by_cases h0 : 0 ≤ t
      · have : t = 0 := le_antisymm ht.2 h0; subst this; rw [hxs0]; exact Or.inl hx
      · have ht_lt : t < 0 := not_le.mp h0
        rw [show (if 0 ≤ t then (1 : ℝ) else -1) = -1 from by simp only [ht_lt.not_ge, ↓reduceIte],
          abs_of_neg ht_lt] at hsub
        have hpos : 0 ≤ (-t) * U.driftLo * r^2 :=
          mul_nonneg (mul_nonneg (by linarith) valid.2.2.2.1.le) (pow_nonneg hr0.le 2)
        have hx_ab : x ∈ Icc (U.δ / 2) (2 * U.δ) := hx
        have hup : (-t) * U.driftHi * r^2 ≤ U.δ / 4 := by
          calc (-t) * U.driftHi * r^2 ≤ H * U.driftHi * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [ht.1, hh.2]) valid.2.2.2.2.1.le)
                  hr2_le1 (pow_nonneg hr0.le 2) (mul_nonneg hH.le valid.2.2.2.2.1.le)
            _ ≤ U.δ / 4 := by linarith [hstay_drift, mul_nonneg hH.le valid.2.2.2.2.1.le]
        rw [hIw_eq]
        exact ⟨by linarith [hx_ab.1, hsub.2, hup], by linarith [hx_ab.2, hsub.1, hpos]⟩
  let γ_gr : ℝ → Plane := fun t => (xs t, g (xs t))
  have hγ_gr_0 : γ_gr 0 = (x, S.m w x L) := by
    dsimp [γ_gr, g, Selection.paste]; rw [hxs0]; split_ifs; rfl
  have hγ_gr_drv : ∀ t ∈ J_w, HasDerivWithinAt γ_gr (V (γ_gr t)) J_w t := by
    intro t ht
    have hIw_t : xs t ∈ I_w := h_xs_in_Iw t ht
    have ht_oo : t ∈ Ioo tmin tmax := by
      cases w with
      | attracting =>
        dsimp only [J_w] at ht; simp only [ite_true] at ht
        exact ⟨by linarith [ht.1, hh.1, hh.2], by linarith [ht.2, hh.1, hh.2]⟩
      | repelling =>
        dsimp only [J_w] at ht; simp only [reduceCtorEq, ↓reduceIte] at ht
        exact ⟨by linarith [ht.1, hh.1, hh.2], by linarith [ht.2, hh.1, hh.2]⟩
    have hxs_at : HasDerivAt xs (v1D (xs t)) t :=
      (hxsd t ⟨ht_oo.1.le, ht_oo.2.le⟩).hasDerivAt (Icc_mem_nhds ht_oo.1 ht_oo.2)
    have hxs_within : HasDerivWithinAt xs (v1D (xs t)) J_w t := hxs_at.hasDerivWithinAt
    have hmap : MapsTo xs J_w I_w := fun s hs => h_xs_in_Iw s hs
    have hg_at : HasDerivWithinAt g (derivWithin g I_w (xs t)) I_w (xs t) :=
      ((hg_reg.differentiableOn (by decide) _ hIw_t).hasDerivWithinAt)
    have hg_comp := hg_at.comp t hxs_within hmap
    have hv_eq : V (γ_gr t) = (v1D (xs t), derivWithin g I_w (xs t) * v1D (xs t)) := by
      have htang := (hflow.2 w (xs t) hIw_t L hL).1
      have hV1 : (V (γ_gr t)).1 = v1D (xs t) := by
        dsimp [V, v1D, γ_gr]; rw [hcl_eq hIw_t]
      have hV2 : (V (γ_gr t)).2 = derivWithin g I_w (xs t) * v1D (xs t) := by
        dsimp only [V, vector, g, γ_gr] at hV1 ⊢
        rw [← hV1]
        exact htang
      ext <;> simp [hV1, hV2]
    rw [hv_eq]
    exact hxs_within.prodMk hg_comp
  have hγ_eq_τ : γ τ = γ_gr τ := by
    have hV_lip_on : ∀ t ∈ Icc (-2 * H) (2 * H), LipschitzOnWith ⟨K, hK0⟩ V (closedBall 0 d) := fun _ _ =>
      LipschitzOnWith.of_dist_le_mul fun u hu v hv => by
        rw [dist_eq_norm, dist_eq_norm]
        exact hV_lip u v (mem_closedBall_zero_iff.mp hu) (mem_closedBall_zero_iff.mp hv)
    have hγ_sub (t : ℝ) (ht : t ∈ Icc (-2 * H) (2 * H)) : γ t ∈ closedBall (0 : Plane) d :=
      mem_closedBall_zero_iff.mpr (by linarith [(hγ t ht).1, hd])
    have hγ_gr_sub : ∀ t ∈ J_w, γ_gr t ∈ closedBall (0 : Plane) d := fun t ht =>
      mem_closedBall_zero_iff.mpr (hg_in_d _ (h_xs_in_Iw t ht))
    have hγ_cont_all : ContinuousOn γ (Icc (-2 * H) (2 * H)) := fun t ht =>
      (hγ t ht).2.continuousAt.continuousWithinAt
    cases w with
    | attracting =>
      have hJw : J_w = Icc 0 h := by simp [J_w]
      have hsub : Icc 0 h ⊆ Icc (-2 * H) (2 * H) := fun t ht => ⟨by linarith [ht.1, hH], ht.2.trans (by linarith [hh.2])⟩
      have hxs_c : ContinuousOn xs (Icc 0 h) := fun t ht => by
        have ht_oo : t ∈ Ioo tmin tmax := ⟨by linarith [ht.1, hH], by linarith [ht.2, hh.2]⟩
        exact ((hxsd t ⟨ht_oo.1.le, ht_oo.2.le⟩).hasDerivAt (Icc_mem_nhds ht_oo.1 ht_oo.2)).continuousAt.continuousWithinAt
      have hγgr_cont_a : ContinuousOn γ_gr (Icc 0 h) :=
        hxs_c.prodMk (hg_reg.continuousOn.comp hxs_c fun t ht => h_xs_in_Iw t (hJw ▸ ht))
      have heq_on := ODE_solution_unique_of_mem_Icc_right (v := fun _ u => V u)
        (s := fun _ => closedBall (0 : Plane) d)
        (fun t ht => hV_lip_on t (hsub ⟨ht.1, ht.2.le⟩))
        (hγ_cont_all.mono hsub)
        (fun t ht => (hγ t (hsub ⟨ht.1, ht.2.le⟩)).2.hasDerivWithinAt)
        (fun t ht => hγ_sub t (hsub ⟨ht.1, ht.2.le⟩))
        hγgr_cont_a
        (fun t ht => (((hJw ▸ hγ_gr_drv t (hJw ▸ ⟨ht.1, ht.2.le⟩))).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2))
            fun s hs => by
              simp only [mem_inter_iff, mem_Ici, mem_Iio] at hs
              exact ⟨by linarith [ht.1, hs.1, hs.2], by linarith [hs.1, hs.2]⟩)))
        (fun t ht => hγ_gr_sub t (hJw ▸ ⟨ht.1, ht.2.le⟩)) (hγ0.trans hγ_gr_0.symm)
      exact heq_on (show τ ∈ Icc 0 h by simp only [τ, Wing.sign, one_mul, mem_Icc]; exact ⟨hh.1.le, le_rfl⟩)
    | repelling =>
      have hJw : J_w = Icc (-h) 0 := by simp [J_w]
      have hsub : Icc (-h) 0 ⊆ Icc (-2 * H) (2 * H) := fun t ht => ⟨by linarith [ht.1, hh.2], by linarith [ht.2, hH]⟩
      have hxs_c : ContinuousOn xs (Icc (-h) 0) := fun t ht => by
        have ht_oo : t ∈ Ioo tmin tmax := ⟨by linarith [ht.1, hh.2], by linarith [ht.2, hH]⟩
        exact ((hxsd t ⟨ht_oo.1.le, ht_oo.2.le⟩).hasDerivAt (Icc_mem_nhds ht_oo.1 ht_oo.2)).continuousAt.continuousWithinAt
      have hγgr_cont_r : ContinuousOn γ_gr (Icc (-h) 0) :=
        hxs_c.prodMk (hg_reg.continuousOn.comp hxs_c fun t ht => h_xs_in_Iw t (hJw ▸ ht))
      have heq_on := ODE_solution_unique_of_mem_Icc_left (v := fun _ u => V u)
        (s := fun _ => closedBall (0 : Plane) d)
        (fun t ht => hV_lip_on t (hsub ⟨ht.1.le, ht.2⟩))
        (hγ_cont_all.mono hsub)
        (fun t ht => (hγ t (hsub ⟨ht.1.le, ht.2⟩)).2.hasDerivWithinAt)
        (fun t ht => hγ_sub t (hsub ⟨ht.1.le, ht.2⟩))
        hγgr_cont_r
        (fun t ht => (((hJw ▸ hγ_gr_drv t (hJw ▸ ⟨ht.1.le, ht.2⟩))).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (inter_mem_nhdsWithin (Iic t) (Ioi_mem_nhds ht.1))
            fun s hs => by
              simp only [mem_inter_iff, mem_Iic, mem_Ioi] at hs
              exact ⟨by linarith [hs.1, hs.2], by linarith [ht.2, hs.1, hs.2]⟩)))
        (fun t ht => hγ_gr_sub t (hJw ▸ ⟨ht.1.le, ht.2⟩)) (hγ0.trans hγ_gr_0.symm)
      exact heq_on (show τ ∈ Icc (-h) 0 by simp only [τ, Wing.sign, neg_one_mul, mem_Icc]; exact ⟨le_rfl, by linarith [hh.1]⟩)
  have hτ_mem_w : τ ∈ J_w := by
    cases w
    · dsimp only [J_w, τ]; simp only [ite_true, Wing.sign, one_mul, mem_Icc]; exact ⟨hh.1.le, le_rfl⟩
    · dsimp only [J_w, τ]; simp only [reduceCtorEq, ↓reduceIte, Wing.sign, neg_one_mul, mem_Icc]; exact ⟨le_rfl, by linarith [hh.1]⟩
  have hτ_in_Iw : xs τ ∈ I_w := h_xs_in_Iw τ hτ_mem_w
  have hsub := hxs_sub τ hτ_mem
  have hxs_eq : (γ τ).1 = xs τ := congrArg Prod.fst hγ_eq_τ
  have hgs_eq : (γ τ).2 = g (xs τ) := congrArg Prod.snd hγ_eq_τ
  refine ⟨by rw [hxs_eq]; exact hτ_in_Iw, by rw [hxs_eq, hgs_eq], ?_, ?_⟩
  · rw [hxs_eq]
    dsimp only [τ] at hsub ⊢
    cases w
    · simp only [Wing.sign, one_mul] at hsub ⊢
      rw [show (if 0 ≤ h then (1 : ℝ) else -1) = 1 by split_ifs <;> linarith [hh.1],
        one_mul, abs_of_pos hh.1] at hsub
      exact hsub.1
    · simp only [Wing.sign, neg_one_mul] at hsub ⊢
      rw [show (if 0 ≤ -h then (1 : ℝ) else -1) = -1 by split_ifs <;> linarith [hh.1],
        neg_one_mul, abs_of_neg (by linarith [hh.1] : -h < 0), neg_neg] at hsub
      exact hsub.1
  · rw [hxs_eq]
    dsimp only [τ] at hsub ⊢
    cases w
    · simp only [Wing.sign, one_mul] at hsub ⊢
      rw [show (if 0 ≤ h then (1 : ℝ) else -1) = 1 by split_ifs <;> linarith [hh.1],
        one_mul, abs_of_pos hh.1] at hsub
      exact hsub.2
    · simp only [Wing.sign, neg_one_mul] at hsub ⊢
      rw [show (if 0 ≤ -h then (1 : ℝ) else -1) = -1 by split_ifs <;> linarith [hh.1],
        neg_one_mul, abs_of_neg (by linarith [hh.1] : -h < 0), neg_neg] at hsub
      exact hsub.2

theorem collar_rk_graph_defect_expansion {ρ : Radii} {J : Data ρ} {n : ℕ} {T : Table n}
    {U : Uniform} {φ : ℝ → ℝ} {Sf : Plane → ℝ} {S : Selection} {w : Wing}
    {d K B_tab H M_v M_vv P_φ A_cub r : ℝ}
    (valid : U.valid) (hd : 0 < d) (hK : 1 ≤ K) (hBt1 : 1 ≤ B_tab) (hH : 0 < H)
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hMv0 : 0 ≤ M_v) (hMvv0 : 0 ≤ M_vv) (hP0 : 0 ≤ P_φ) (hAc0 : 0 ≤ A_cub)
    (hT : orderTwo T) (row : A06.RowBound T.1 B_tab) (wt : ∑ i, |T.2.1 i| ≤ B_tab)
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
    (hV_fl_bd : ∀ x ∈ collar U.δ w, ∀ L ∈ Icc U.Llo U.Lhi,
      ‖vector J (r^2) (r^2 * L) (x, S.m w x L)‖ ≤ M_v * r^2 ∧
      ‖fderiv ℝ (vector J (r^2) (r^2 * L)) (x, S.m w x L) (vector J (r^2) (r^2 * L) (x, S.m w x L))‖ ≤ M_vv * r^4)
    (hD_bd : ∀ x ∈ collar U.δ w, ∀ L ∈ Icc U.Llo U.Lhi,
      ‖Cubic.defect (Cubic.alpha T) (Cubic.beta T) (vector J (r^2) (r^2 * L)) (x, S.m w x L)‖ ≤ A_cub * r^4)
    (small_st : 2 * H * B_tab * K ≤ 1 / 2) (stay : 2 * H * B_tab * K ≤ d / 4)
    (small_fl : H * K ≤ 1 / 2) (hstay_ode : 3 * H * K ≤ d / 4)
    (hstay_drift : 2 * H * U.driftHi ≤ U.δ / 4)
    (hcub_stay : (A_cub + cubicDefectBound K B_tab H M_v M_vv * H) * H^2 ≤ U.driftLo / 2)
    {x L h : ℝ} (hx : x ∈ collar U.δ w) (hL : L ∈ Icc U.Llo U.Lhi) (hh : h ∈ Ioc 0 H) :
    ∃ s : StagePath T (vector J (r^2) (r^2 * L)) d (2 * H) B_tab (x, S.m w x L),
      let τ := w.sign * h
      let out := s.out τ
      out.1 ∈ collar U.δ w ∪ bridge U.δ w ∧
      |out.2 - S.paste U.δ w out.1 L - h^3 * r^4 * collarDefectCoeff J T φ Sf w r x L| ≤
        collarRawDefectBound K B_tab H M_v M_vv P_φ U.graphBound U.driftHi A_cub * h^4 * r^4 ∧
      ‖out - (x, S.m w x L) - τ • vector J (r^2) (r^2 * L) (x, S.m w x L)‖ ≤
        collarStepStepLipBound K H M_v M_vv B_tab A_cub * h^2 * r^4 := by
  let V := vector J (r^2) (r^2 * L)
  let q : Plane := (x, S.m w x L)
  let I_w := collar U.δ w ∪ bridge U.δ w
  let g := fun u => S.paste U.δ w u L
  have hK0 : 0 ≤ K := by linarith
  have hV_bd : ∀ u, ‖u‖ ≤ d → ‖V u‖ ≤ K := fun u hu => by
    simpa only [norm_iteratedFDeriv_zero] using (hjet_V L hL u hu).2 0 (by decide)
  have hV_lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u - V v‖ ≤ K * ‖u - v‖ := fun u v hu hv => by
    have hconv : Convex ℝ (closedBall (0 : Plane) d) := convex_closedBall 0 d
    exact hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hreg_V L hL z (mem_closedBall_zero_iff.mp hz)).differentiableAt (by decide))
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact (hjet_V L hL z (mem_closedBall_zero_iff.mp hz)).2 1 (by decide))
      (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
  have hq_norm : ‖q‖ ≤ d / 2 := hgraph_bd q (by simpa [q, Selection.paste, hx] using (hflow.1 w).2.1 x (Or.inl hx) L hL)
  obtain ⟨γ, hγ0, hγ⟩ := exists_autonomous_ode_solution hd hK0 hH hV_bd hV_lip hq_norm hstay_ode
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
  have hcl := exists_clamped_collar_flow valid hd hK hH hr0 hr1 hP0 hflow hg_reg hg_d1 hg_lip
    (hreg_V L hL) (hjet_V L hL) hgraph_bd hstay_drift hL hx hγ0 hγ h hh
  rcases hcl with ⟨hγ_Iw, hγ_gr, hγ_lo, hγ_hi⟩
  have hV_q := hV_fl_bd x hx L hL
  obtain ⟨s, hs_def⟩ := real_stage_cubic_defect hT hd hK hBt1 hH hr0.le hr1 hMv0 hMvv0 row wt
    (hreg_V L hL) (hjet_V L hL) small_st stay small_fl q hq_norm hV_q.1 hV_q.2 γ hγ0 hγ
  refine ⟨s, ?_⟩
  let τ := w.sign * h
  let out := s.out τ
  let D := Cubic.defect (Cubic.alpha T) (Cubic.beta T) V q
  let C_cd := cubicDefectBound K B_tab H M_v M_vv
  have hCcd0 : 0 ≤ C_cd := le_trans zero_le_one (le_max_left ..)
  have hτ_abs : |τ| = h := by cases w <;> simp [τ, Wing.sign, abs_of_pos hh.1]
  have hτ_mem : τ ∈ Icc (-H) H := abs_le.mp (by rw [hτ_abs]; exact hh.2)
  have hdef := hs_def τ hτ_mem
  rw [hτ_abs] at hdef
  have hD_bd' := hD_bd x hx L hL
  have hD1 : |D.1| ≤ A_cub * r^4 := (norm_fst_le D).trans hD_bd'
  have hh0 : 0 ≤ h := hh.1.le
  have hdrlo0 : 0 ≤ U.driftLo := valid.2.2.2.1.le
  have hdrhi0 : 0 ≤ U.driftHi := valid.2.2.2.2.1.le
  have hgb0 : 0 ≤ U.graphBound := valid.2.2.1.le
  have hPB0 : 0 ≤ P_φ + U.graphBound := by linarith
  have hAC0 : 0 ≤ A_cub + C_cd * H := by positivity
  have hout_γ : ‖out - γ τ‖ ≤ (A_cub + C_cd * H) * h^3 * r^4 := by
    have h1 := norm_le_norm_sub_add (out - γ τ) (τ^3 • D)
    have h2 : ‖τ^3 • D‖ ≤ A_cub * h^3 * r^4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow, hτ_abs]
      exact (mul_le_mul_of_nonneg_left hD_bd' (pow_nonneg hh0 3)).trans_eq (by ring)
    have h4 : C_cd * h^4 * r^4 ≤ C_cd * H * h^3 * r^4 := by
      calc C_cd * h^4 * r^4 = C_cd * h * h^3 * r^4 := by ring
        _ ≤ C_cd * H * h^3 * r^4 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh.2 hCcd0) (pow_nonneg hh0 3))
            (pow_nonneg hr0.le 4)
    linarith [hdef, h2, h4]
  have hout_γ1 : |out.1 - (γ τ).1| ≤ (A_cub + C_cd * H) * h^3 * r^4 :=
    (norm_fst_le _).trans hout_γ
  have hout_Iw : out.1 ∈ I_w := by
    have hcub_h : (A_cub + C_cd * H) * h^3 * r^4 ≤ (U.driftLo / 2) * h * r^2 := by
      have hr42 : r^4 ≤ r^2 := by
        calc r^4 = r^2 * r^2 := by ring
          _ ≤ 1 * r^2 := by gcongr; exact pow_le_one₀ hr0.le hr1
          _ = r^2 := one_mul _
      calc (A_cub + C_cd * H) * h^3 * r^4
          = ((A_cub + C_cd * H) * h^2) * h * r^4 := by ring
        _ ≤ ((A_cub + C_cd * H) * H^2) * h * r^4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh0 hh.2 2) hAC0) hh0)
              (pow_nonneg hr0.le 4)
        _ ≤ (U.driftLo / 2) * h * r^4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcub_stay hh0) (pow_nonneg hr0.le 4)
        _ ≤ (U.driftLo / 2) * h * r^2 :=
            mul_le_mul_of_nonneg_left hr42 (mul_nonneg (by positivity) hh0)
    have hw_sub : (U.driftLo / 2) * h * r^2 ≤ w.sign * (out.1 - x) ∧
        w.sign * (out.1 - x) ≤ (U.driftHi + U.driftLo / 2) * h * r^2 := by
      have habs : |w.sign * (out.1 - (γ τ).1)| ≤ (U.driftLo / 2) * h * r^2 := by
        rw [abs_mul, show |w.sign| = 1 by cases w <;> simp [Wing.sign], one_mul]
        exact hout_γ1.trans hcub_h
      rw [show w.sign * (out.1 - x) = w.sign * ((γ τ).1 - x) + w.sign * (out.1 - (γ τ).1) by ring]
      exact ⟨by linarith [(abs_le.mp habs).1, hγ_lo], by linarith [(abs_le.mp habs).2, hγ_hi]⟩
    have hlo_hi : U.driftLo ≤ U.driftHi := by
      have hfl := (hflow.2 w x (Or.inl hx) L hL).2
      have : U.driftLo * r^2 ≤ U.driftHi * r^2 := hfl.1.trans hfl.2
      exact (mul_le_mul_iff_left₀ (pow_pos hr0 2)).mp this
    have hup : (U.driftHi + U.driftLo / 2) * h * r^2 ≤ U.δ / 2 := by
      calc (U.driftHi + U.driftLo / 2) * h * r^2
          ≤ (2 * U.driftHi) * H * 1 :=
            mul_le_mul (mul_le_mul (by linarith) hh.2 hh0 (by positivity))
              (pow_le_one₀ hr0.le hr1) (pow_nonneg hr0.le 2) (by positivity)
        _ = 2 * H * U.driftHi := by ring
        _ ≤ U.δ / 4 := hstay_drift
        _ ≤ U.δ / 2 := by linarith [valid.1]
    dsimp only [I_w]
    rw [collar_union_bridge_eq_Icc valid.1 w]
    cases w with
    | attracting =>
      simp only [Wing.sign, one_mul] at hw_sub
      have h0 : 0 ≤ (U.driftLo / 2) * h * r^2 := mul_nonneg (mul_nonneg (by positivity) hh0) (pow_nonneg hr0.le 2)
      exact ⟨by linarith [hx.1, hw_sub.1, h0], by linarith [hx.2, hw_sub.2, hup]⟩
    | repelling =>
      simp only [Wing.sign, neg_one_mul] at hw_sub
      have h0 : 0 ≤ (U.driftLo / 2) * h * r^2 := mul_nonneg (mul_nonneg (by positivity) hh0) (pow_nonneg hr0.le 2)
      exact ⟨by linarith [hx.1, hw_sub.2, hup], by linarith [hx.2, hw_sub.1, h0]⟩
  have hg_conv : Convex ℝ I_w := by
    dsimp only [I_w]; rw [collar_union_bridge_eq_Icc valid.1 w]; cases w <;> exact convex_Icc ..
  have hg_quad : |g out.1 - g (γ τ).1 - derivWithin g I_w (γ τ).1 * (out.1 - (γ τ).1)| ≤
      (P_φ + U.graphBound) * |out.1 - (γ τ).1|^2 := by
    have hrem := NumericRoot.vector_quadratic_remainder (E := ℝ) (F := ℝ) hg_conv hPB0
      (D := fun z => ContinuousLinearMap.toSpanSingleton ℝ (derivWithin g I_w z))
      (fun z hz => ((hg_reg.differentiableOn (by decide) z hz).hasDerivWithinAt).hasFDerivWithinAt)
      (fun a ha b hb => by
        have eq : ContinuousLinearMap.toSpanSingleton ℝ (derivWithin g I_w b) -
            ContinuousLinearMap.toSpanSingleton ℝ (derivWithin g I_w a) =
            ContinuousLinearMap.toSpanSingleton ℝ (derivWithin g I_w b - derivWithin g I_w a) := by
          ext; simp [ContinuousLinearMap.toSpanSingleton_apply]
        rw [eq, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, Real.norm_eq_abs]
        exact hg_lip b hb a ha) hγ_Iw hout_Iw
    rw [mul_comm (derivWithin g I_w (γ τ).1)]
    simpa only [Real.norm_eq_abs, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using hrem
  have hg_slope_diff : |derivWithin g I_w (γ τ).1 - derivWithin g I_w x| ≤
      (P_φ + U.graphBound) * U.driftHi * h * r^2 := by
    have h1 := hg_lip (γ τ).1 hγ_Iw x (Or.inl hx)
    have hdx_abs : |(γ τ).1 - x| ≤ U.driftHi * h * r^2 := by
      have hdr_pos : 0 ≤ h * U.driftLo * r^2 := mul_nonneg (mul_nonneg hh0 hdrlo0) (pow_nonneg hr0.le 2)
      have hxs_eq : |(γ τ).1 - x| = w.sign * ((γ τ).1 - x) := by
        dsimp only [τ]
        cases w with
        | attracting =>
          simp only [Wing.sign, one_mul] at hγ_lo ⊢
          exact abs_of_nonneg (by linarith [hdr_pos, hγ_lo])
        | repelling =>
          simp only [Wing.sign, neg_one_mul] at hγ_lo ⊢
          rw [← abs_neg, abs_of_nonneg (by linarith [hdr_pos, hγ_lo])]
      rw [hxs_eq]; exact hγ_hi.trans_eq (by ring)
    exact h1.trans ((mul_le_mul_of_nonneg_left hdx_abs hPB0).trans_eq (by ring))
  have hg_x_slope : derivWithin g I_w x = collarGraphSlope φ Sf r (x, L) := by
    have hIc_uni := collar_uniqueDiff valid w
    have hgm_eq : ∀ u ∈ collar U.δ w, g u = φ u + r^2 * Sf (u, L) := fun u hu => by
      dsimp [g, Selection.paste]; split_ifs; exact hSm_eq u hu L hL
    have hd_sub := ((hg_reg.differentiableOn (by decide) x (Or.inl hx)).hasDerivWithinAt.mono subset_union_left).derivWithin (hIc_uni x hx)
    rw [← hd_sub, derivWithin_congr hgm_eq (hgm_eq x hx)]
    have hSf1 : HasDerivAt (fun u => Sf (u, L)) (fderiv ℝ Sf (x, L) (1, 0)) x :=
      ((hSf_reg x hx L hL).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x L))
    have hφ1' : HasDerivAt φ (deriv φ x) x := ((hφ_reg x hx).1.differentiableAt (by decide)).hasDerivAt
    exact (hφ1'.add (hSf1.const_mul (r^2))).hasDerivWithinAt.derivWithin (hIc_uni x hx)
  have hhtang : (vector J (r^2) (r^2 * L) (x, φ x + r^2 * Sf (x, L))).2 =
      (vector J (r^2) (r^2 * L) (x, φ x + r^2 * Sf (x, L))).1 * collarGraphSlope φ Sf r (x, L) := by
    have hfl := (hflow.2 w x (Or.inl hx) L hL).1
    change r^2 * (parts J (r^2) (r^2 * L) (x, g x)).2 = derivWithin g I_w x * (parts J (r^2) (r^2 * L) (x, g x)).1 at hfl
    have hgx : g x = φ x + r^2 * Sf (x, L) := by
      dsimp [g, Selection.paste]; split_ifs; exact hSm_eq x hx L hL
    rw [hgx, hg_x_slope] at hfl
    exact hfl.trans (mul_comm _ _)
  have hcoeff := collarDefectCoeff_eq_cubic_defect (T := T) (w := w) (hcrit x hx) ((hφ_reg x hx).1.of_le (by decide))
    (hSf_reg x hx L hL) (hVamb_reg x hx L hL) (hphys_reg x hx L hL) (hVhat_reg x hx L hL) hhtang
  dsimp only at hcoeff
  have hD_eq : Cubic.defect (Cubic.alpha T) (Cubic.beta T) V q =
      Cubic.defect (Cubic.alpha T) (Cubic.beta T) (vector J (r^2) (r^2 * L)) (x, φ x + r^2 * Sf (x, L)) := by
    dsimp [V, q]; rw [hSm_eq x hx L hL]
  have hterm_id : τ^3 * (D.2 - derivWithin g I_w x * D.1) =
      h^3 * r^4 * collarDefectCoeff J T φ Sf w r x L := by
    rw [hg_x_slope]
    rw [← hD_eq] at hcoeff
    have hτ3 : τ^3 = h^3 * (w.sign)^3 := by dsimp [τ]; ring
    rw [hτ3, mul_assoc, hcoeff.symm]
    ring
  have hraw_rem : |out.2 - g out.1 - h^3 * r^4 * collarDefectCoeff J T φ Sf w r x L| ≤
      collarRawDefectBound K B_tab H M_v M_vv P_φ U.graphBound U.driftHi A_cub * h^4 * r^4 := by
    have heq : out.2 - g out.1 - h^3 * r^4 * collarDefectCoeff J T φ Sf w r x L =
        (out.2 - (γ τ).2 - τ^3 * D.2) -
        (g out.1 - g (γ τ).1 - derivWithin g I_w (γ τ).1 * (out.1 - (γ τ).1)) -
        (derivWithin g I_w (γ τ).1 - derivWithin g I_w x) * (out.1 - (γ τ).1) -
        derivWithin g I_w x * (out.1 - (γ τ).1 - τ^3 * D.1) := by
      have hγ_gr' : (γ τ).2 = g (γ τ).1 := hγ_gr
      rw [← hterm_id, ← hγ_gr']; ring
    rw [heq]
    have ht1 : |out.2 - (γ τ).2 - τ^3 * D.2| ≤ C_cd * h^4 * r^4 := (norm_snd_le _).trans hdef
    have ht2 : |g out.1 - g (γ τ).1 - derivWithin g I_w (γ τ).1 * (out.1 - (γ τ).1)| ≤
        (P_φ + U.graphBound) * (A_cub + C_cd * H)^2 * H^2 * h^4 * r^4 := by
      have hr84 : r^8 ≤ r^4 := by
        calc r^8 = r^4 * r^4 := by ring
          _ ≤ 1 * r^4 := by gcongr; exact pow_le_one₀ hr0.le hr1
          _ = r^4 := one_mul _
      calc |g out.1 - g (γ τ).1 - derivWithin g I_w (γ τ).1 * (out.1 - (γ τ).1)|
          ≤ (P_φ + U.graphBound) * |out.1 - (γ τ).1|^2 := hg_quad
        _ ≤ (P_φ + U.graphBound) * ((A_cub + C_cd * H) * h^3 * r^4)^2 := by gcongr
        _ = (P_φ + U.graphBound) * (A_cub + C_cd * H)^2 * h^2 * h^4 * r^8 := by ring
        _ ≤ (P_φ + U.graphBound) * (A_cub + C_cd * H)^2 * H^2 * h^4 * r^4 := by
            gcongr
            exact hh.2
    have ht3 : |(derivWithin g I_w (γ τ).1 - derivWithin g I_w x) * (out.1 - (γ τ).1)| ≤
        (P_φ + U.graphBound) * U.driftHi * (A_cub + C_cd * H) * h^4 * r^4 := by
      have hr64 : r^6 ≤ r^4 := by
        calc r^6 = r^2 * r^4 := by ring
          _ ≤ 1 * r^4 := by gcongr; exact pow_le_one₀ hr0.le hr1
          _ = r^4 := one_mul _
      rw [abs_mul]
      calc |derivWithin g I_w (γ τ).1 - derivWithin g I_w x| * |out.1 - (γ τ).1|
          ≤ ((P_φ + U.graphBound) * U.driftHi * h * r^2) * ((A_cub + C_cd * H) * h^3 * r^4) :=
            mul_le_mul hg_slope_diff hout_γ1 (abs_nonneg _) (by positivity)
        _ = (P_φ + U.graphBound) * U.driftHi * (A_cub + C_cd * H) * h^4 * r^6 := by ring
        _ ≤ (P_φ + U.graphBound) * U.driftHi * (A_cub + C_cd * H) * h^4 * r^4 := by gcongr
    have ht4 : |derivWithin g I_w x * (out.1 - (γ τ).1 - τ^3 * D.1)| ≤
        (P_φ + U.graphBound) * C_cd * h^4 * r^4 := by
      rw [abs_mul]
      calc |derivWithin g I_w x| * |out.1 - (γ τ).1 - τ^3 * D.1|
          ≤ (P_φ + U.graphBound) * (C_cd * h^4 * r^4) :=
            mul_le_mul (hg_d1 x (Or.inl hx)) ((norm_fst_le _).trans hdef) (abs_nonneg _) (by linarith)
        _ = (P_φ + U.graphBound) * C_cd * h^4 * r^4 := by ring
    dsimp only [collarRawDefectBound]
    have h12 := (abs_sub ((out.2 - (γ τ).2 - τ^3 * D.2) -
        (g out.1 - g (γ τ).1 - derivWithin g I_w (γ τ).1 * (out.1 - (γ τ).1)) -
        (derivWithin g I_w (γ τ).1 - derivWithin g I_w x) * (out.1 - (γ τ).1))
        (derivWithin g I_w x * (out.1 - (γ τ).1 - τ^3 * D.1))).trans
      (add_le_add
        ((abs_sub ((out.2 - (γ τ).2 - τ^3 * D.2) -
            (g out.1 - g (γ τ).1 - derivWithin g I_w (γ τ).1 * (out.1 - (γ τ).1)))
            ((derivWithin g I_w (γ τ).1 - derivWithin g I_w x) * (out.1 - (γ τ).1))).trans
          (add_le_add
            (abs_sub (out.2 - (γ τ).2 - τ^3 * D.2)
              (g out.1 - g (γ τ).1 - derivWithin g I_w (γ τ).1 * (out.1 - (γ τ).1)))
            le_rfl))
        le_rfl)
    linarith [h12, ht1, ht2, ht3, ht4]
  have hflow_q := flow_quadratic_step_bound hd hK hH hr0.le hMv0 hMvv0 (hreg_V L hL) (hjet_V L hL)
    small_fl hq_norm hV_q.1 hV_q.2 hγ0 hγ τ hτ_mem
  rw [hτ_abs] at hflow_q
  have hout_lin : ‖out - q - τ • V q‖ ≤
      collarStepStepLipBound K H M_v M_vv B_tab A_cub * h^2 * r^4 := by
    have heq : out - q - τ • V q = (out - γ τ - τ^3 • D) + τ^3 • D + (γ τ - q - τ • V q) := by abel
    rw [heq]
    have hD_h2 : ‖τ^3 • D‖ ≤ A_cub * H * h^2 * r^4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow, hτ_abs]
      calc h^3 * ‖D‖ ≤ h^3 * (A_cub * r^4) := mul_le_mul_of_nonneg_left hD_bd' (by positivity)
        _ = h * A_cub * h^2 * r^4 := by ring
        _ ≤ H * A_cub * h^2 * r^4 := by gcongr; exact hh.2
        _ = A_cub * H * h^2 * r^4 := by ring
    have hcd_h2 : C_cd * h^4 * r^4 ≤ C_cd * H^2 * h^2 * r^4 := by
      calc C_cd * h^4 * r^4 = C_cd * h^2 * h^2 * r^4 := by ring
        _ ≤ C_cd * H^2 * h^2 * r^4 := by gcongr; exact hh.2
    have htri := (norm_add_le ((out - γ τ - τ^3 • D) + τ^3 • D) (γ τ - q - τ • V q)).trans
      (add_le_add (norm_add_le (out - γ τ - τ^3 • D) (τ^3 • D)) le_rfl)
    dsimp only [collarStepStepLipBound]
    linarith [htri, hdef, hD_h2, hcd_h2, hflow_q]
  exact ⟨hout_Iw, hraw_rem, hout_lin⟩

end RealStageDefect

end
end RKPilot.SmallStep.CompactFold.MatchedCollar
