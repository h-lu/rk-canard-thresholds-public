module
public import RKPilot.GeneralTableau.DotMatchedStripChord
import all RKPilot.GeneralTableau.MatchedCollarResolvent
import all RKPilot.GeneralTableau.AdmissionFlowJetLimit
import Mathlib.Tactic.Choose

/-! The transport iteration of MatchedCollarResolvent at higher order.
The small speed is now charged eleven times. A Bernoulli lower bound
avoids an additional smallness assumption on the time step. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical AdmissionJets MatchedCollar
open scoped ContDiff Topology BigOperators
noncomputable section

def resolventSupBudget_high (c₀ M_b M_c M_R : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 12, resolventBudget c₀ M_b M_c M_R k

theorem resolventBudget_le_sup_high {c₀ M_b M_c M_R : ℝ}
    (hc₀ : 0 < c₀) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c) (hMR : 0 ≤ M_R) {k : ℕ} (hk : k ≤ 11) :
    resolventBudget c₀ M_b M_c M_R k ≤ resolventSupBudget_high c₀ M_b M_c M_R :=
  Finset.single_le_sum (fun j _ => resolventBudget_nonneg hc₀ hMb hMc hMR j)
    (Finset.mem_range.mpr (by omega))

theorem resolventSupBudget_nonneg_high {c₀ M_b M_c M_R : ℝ}
    (hc₀ : 0 < c₀) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c) (hMR : 0 ≤ M_R) :
    0 ≤ resolventSupBudget_high c₀ M_b M_c M_R :=
  (resolventBudget_nonneg hc₀ hMb hMc hMR 0).trans (resolventBudget_le_sup_high hc₀ hMb hMc hMR (by omega))


private theorem eleventh_contraction {c₀ M_b t : ℝ}
    (hc₀ : 0 ≤ c₀) (hMb : 0 ≤ M_b) (ht0 : 0 ≤ t)
    (htb : t * M_b ≤ 1) (htc : t * c₀ ≤ 1)
    (h_small : 11 * M_b ≤ c₀ / 4)
    {k : ℕ} (hk : k ≤ 11) :
    (1 - t * c₀) * (1 + t * M_b) ^ k ≤ 1 - (c₀ / 2) * t := by
  let u := t*M_b
  have up : 0 ≤ u := mul_nonneg ht0 hMb
  have sm : 11*u ≤ t*c₀/4 := by
    dsimp [u]; linarith only [mul_le_mul_of_nonneg_left h_small ht0]
  have kp : (k:ℝ) ≤ 11 := by exact_mod_cast hk
  have den : 1-t*c₀/4 ≤ (1-u)^k := by
    have b := one_add_mul_sub_le_pow (by unfold u; linarith only [htb] : -(1:ℝ) ≤ 1-u) k
    linarith only [b,mul_le_mul_of_nonneg_right kp up,sm]
  have pp : 0 < 1-u := by linarith only [sm,htc]
  have e : 1+u ≤ (1-u)⁻¹ := by
    rw [← one_div]; exact (le_div_iff₀ pp).mpr (by nlinarith only [sq_nonneg u])
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [up]) e k)
    (sub_nonneg.mpr htc)).trans
  rw [inv_pow,← div_eq_mul_inv]
  apply (div_le_iff₀ (pow_pos pp k)).mpr
  have m := mul_le_mul_of_nonneg_left den (by linarith only [htc] : 0≤1-c₀/2*t)
  nlinarith only [m,mul_nonneg ht0 hc₀,sq_nonneg (t*c₀)]

private theorem transportFlow_bounds_high {b_g : Plane → ℝ} {M_b t : ℝ}
    (_hMb : 0 ≤ M_b) (ht0 : 0 ≤ t)
    (hb : boundedJointJet 11 M_b b_g) :
    ContDiff ℝ 11 (transportFlow b_g t) ∧
    (∀ p, ‖fderiv ℝ (transportFlow b_g t) p‖ ≤ 1 + t * M_b) ∧
    (∀ p, ∀ m, 2 ≤ m → m ≤ 11 → ‖iteratedFDeriv ℝ m (transportFlow b_g t) p‖ ≤ t * M_b) := by
  let inlL : ℝ →L[ℝ] Plane := ContinuousLinearMap.inl ℝ ℝ ℝ
  have hinl_norm : ‖inlL‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    simp only [inlL, ContinuousLinearMap.inl_apply, Prod.norm_def, Real.norm_eq_abs, norm_zero]
    exact max_le le_rfl (abs_nonneg x)
  have hflow_eq : transportFlow b_g t = fun p : Plane => id p + (-t) • inlL (b_g p) := by
    funext p; ext <;> simp [transportFlow, inlL, smul_eq_mul]; ring
  have hreg_b : ContDiff ℝ 11 b_g := hb.1
  have hreg_inl : ContDiff ℝ 11 (fun p : Plane => (-t) • inlL (b_g p)) :=
    (inlL.contDiff.comp hreg_b).const_smul (-t)
  have hreg_flow : ContDiff ℝ 11 (transportFlow b_g t) := by
    rw [hflow_eq]; exact contDiff_id.add hreg_inl
  refine ⟨hreg_flow, fun p => ?_, fun p m hm2 hm5 => ?_⟩
  · rw [hflow_eq]
    have df1 : HasFDerivAt (fun x : Plane => id x) (ContinuousLinearMap.id ℝ Plane) p := hasFDerivAt_id p
    have df2 : HasFDerivAt (fun x : Plane => (-t) • inlL (b_g x))
        ((-t) • (inlL.comp (fderiv ℝ b_g p))) p := by
      have h1 := ((hreg_b.differentiable (by decide) p).hasFDerivAt)
      exact (inlL.hasFDerivAt.comp p h1).const_smul (-t)
    change ‖fderiv ℝ ((fun x : Plane => id x) + fun x : Plane => (-t) • inlL (b_g x)) p‖ ≤ 1 + t * M_b
    rw [(df1.add df2).fderiv]
    have hid_norm : ‖ContinuousLinearMap.id ℝ Plane‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hcomp_norm : ‖inlL.comp (fderiv ℝ b_g p)‖ ≤ M_b := by
      calc ‖inlL.comp (fderiv ℝ b_g p)‖ ≤ ‖inlL‖ * ‖fderiv ℝ b_g p‖ := ContinuousLinearMap.opNorm_comp_le ..
        _ ≤ 1 * M_b := mul_le_mul hinl_norm (by rw [← norm_iteratedFDeriv_one]; exact hb.2 p 1 (by decide))
            (norm_nonneg _) zero_le_one
        _ = M_b := one_mul M_b
    calc ‖ContinuousLinearMap.id ℝ Plane + (-t) • inlL.comp (fderiv ℝ b_g p)‖
        ≤ ‖ContinuousLinearMap.id ℝ Plane‖ + ‖(-t) • inlL.comp (fderiv ℝ b_g p)‖ := norm_add_le ..
      _ ≤ 1 + t * M_b := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0]
          exact add_le_add hid_norm (mul_le_mul_of_nonneg_left hcomp_norm ht0)
  · rw [hflow_eq]
    have hid0 : iteratedFDeriv ℝ m (id : Plane → Plane) p = 0 := by
      have hm_eq : m = (m - 1) + 1 := by omega
      rw [hm_eq, iteratedFDeriv_succ_eq_comp_right]
      have hfd1 : fderiv ℝ (id : Plane → Plane) = fun _ => ContinuousLinearMap.id ℝ Plane := by
        funext x; exact (hasFDerivAt_id x).fderiv
      rw [hfd1, iteratedFDeriv_const_of_ne (by omega)]
      simp
    have hm_inf : (m : ℕ∞ω) ≤ (11 : ℕ∞ω) := by exact_mod_cast hm5
    have hadd := iteratedFDeriv_add_apply (f := (id : Plane → Plane))
      (g := fun x : Plane => (-t) • inlL (b_g x))
      (contDiff_id.contDiffAt.of_le (by simp : (m : ℕ∞ω) ≤ ω))
      (hreg_inl.contDiffAt.of_le hm_inf) (i := m) (x := p)
    rw [show (fun x : Plane => id x + (-t) • inlL (b_g x)) =
        (id : Plane → Plane) + fun x : Plane => (-t) • inlL (b_g x) from rfl]
    rw [hadd, hid0, zero_add]
    have hsm : iteratedFDeriv ℝ m (fun x : Plane => (-t) • inlL (b_g x)) p =
        (-t) • iteratedFDeriv ℝ m (inlL ∘ b_g) p := by
      change iteratedFDeriv ℝ m ((-t) • (inlL ∘ b_g)) p = _
      exact iteratedFDeriv_const_smul_apply' (R := ℝ) (a := -t)
        ((inlL.contDiff.comp hreg_b).contDiffAt.of_le hm_inf)
    rw [hsm, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0]
    refine mul_le_mul_of_nonneg_left ?_ ht0
    rw [inlL.iteratedFDeriv_comp_left (hreg_b.contDiffAt.of_le hm_inf) (by simp)]
    calc ‖inlL.compContinuousMultilinearMap (iteratedFDeriv ℝ m b_g p)‖
        ≤ ‖inlL‖ * ‖iteratedFDeriv ℝ m b_g p‖ := ContinuousLinearMap.norm_compContinuousMultilinearMap_le ..
      _ ≤ 1 * M_b := mul_le_mul hinl_norm (hb.2 p m hm5) (norm_nonneg _) zero_le_one
      _ = M_b := one_mul M_b

theorem transportStep_jet_invariant_high {b_g c_g R_g U : Plane → ℝ} {c₀ M_b M_c M_R t : ℝ}
    (hc₀ : 0 < c₀) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c) (hMR : 0 ≤ M_R)
    (hc_lo : ∀ p, c₀ ≤ c_g p) (h_small : 11 * M_b ≤ c₀ / 4)
    (hb : boundedJointJet 11 M_b b_g) (hc : boundedJointJet 11 M_c c_g) (hR : boundedJointJet 11 M_R R_g)
    (ht0 : 0 ≤ t) (ht : t ≤ transportTimeBound c₀ M_b M_c)
    (hU : ContDiff ℝ 11 U)
    (hUB : ∀ p, ∀ k ≤ 11, ‖iteratedFDeriv ℝ k U p‖ ≤ resolventBudget c₀ M_b M_c M_R k) :
    ContDiff ℝ 11 (transportStep b_g c_g R_g t U) ∧
    ∀ p, ∀ k ≤ 11, ‖iteratedFDeriv ℝ k (transportStep b_g c_g R_g t U) p‖ ≤
      resolventBudget c₀ M_b M_c M_R k := by
  have hc₀_le : c₀ ≤ M_c := (hc_lo 0).trans ((le_abs_self _).trans (by
    simpa [norm_iteratedFDeriv_zero] using hc.2 0 0 (by decide)))
  obtain ⟨htMc, htc0, htMb, _⟩ := time_bound_props hc₀ hc₀_le hMb hMc ht0 ht
  obtain ⟨hΦ_reg, hΦ_fd1, hΦ_m⟩ := transportFlow_bounds_high hMb ht0 hb
  have hmul_reg : ContDiff ℝ 11 (fun p => (1 - t * c_g p) * U (transportFlow b_g t p)) :=
    (contDiff_const.sub (contDiff_const.mul hc.1)).mul (hU.comp hΦ_reg)
  have hstep_reg : ContDiff ℝ 11 (transportStep b_g c_g R_g t U) :=
    hmul_reg.add (contDiff_const.mul hR.1)
  refine ⟨hstep_reg, fun p k hk => ?_⟩
  let B := resolventBudget c₀ M_b M_c M_R
  have hB0 : ∀ j, 0 ≤ B j := fun j => resolventBudget_nonneg hc₀ hMb hMc hMR j
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    dsimp [transportStep]
    have h1c_0 : 0 ≤ 1 - t * c_g p := by
      have hcp : c_g p ≤ M_c := (le_abs_self _).trans (by simpa [norm_iteratedFDeriv_zero] using hc.2 p 0 (by decide))
      nlinarith
    have h1c_le : 1 - t * c_g p ≤ 1 - t * c₀ := by nlinarith [hc_lo p]
    have hU_0 : |U (transportFlow b_g t p)| ≤ B 0 := by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hUB (transportFlow b_g t p) 0 (by decide)
    have hR_0 : |R_g p| ≤ M_R := by
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hR.2 p 0 (by decide)
    calc |(1 - t * c_g p) * U (transportFlow b_g t p) + t * R_g p|
        ≤ |(1 - t * c_g p) * U (transportFlow b_g t p)| + |t * R_g p| := abs_add_le ..
      _ = (1 - t * c_g p) * |U (transportFlow b_g t p)| + t * |R_g p| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1c_0, abs_of_nonneg ht0]
      _ ≤ (1 - t * c₀) * B 0 + t * M_R := by
          gcongr
          linarith [htc0]
      _ = B 0 - t * (c₀ * B 0 - M_R) := by ring
      _ = B 0 - t * M_R := by
          have : c₀ * B 0 = 2 * M_R := by dsimp [B]; rw [resolventBudget_zero]; field_simp [hc₀.ne']
          rw [this]; ring_nf
      _ ≤ B 0 := by linarith [mul_nonneg ht0 hMR]
  | succ k =>
    have hadd_f : iteratedFDeriv ℝ (k + 1) (transportStep b_g c_g R_g t U) p =
        iteratedFDeriv ℝ (k + 1) (fun q => (1 - t * c_g q) * U (transportFlow b_g t q)) p +
        iteratedFDeriv ℝ (k + 1) (fun q => t * R_g q) p :=
      iteratedFDeriv_add_apply (hmul_reg.contDiffAt.of_le (by exact_mod_cast hk))
        ((contDiff_const.mul hR.1).contDiffAt.of_le (by exact_mod_cast hk))
    have hR_term : ‖iteratedFDeriv ℝ (k + 1) (fun q => t * R_g q) p‖ ≤ t * M_R := by
      change ‖iteratedFDeriv ℝ (k + 1) (fun q => t • R_g q) p‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' (hR.1.contDiffAt.of_le (by exact_mod_cast hk)),
        norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_left (hR.2 p (k + 1) hk) ht0
    have hmul_le := norm_iteratedFDeriv_mul_le (f := fun q => 1 - t * c_g q)
      (g := U ∘ transportFlow b_g t)
      (contDiff_const.sub (contDiff_const.mul hc.1))
      (hU.comp hΦ_reg) p (n := k + 1) (by exact_mod_cast hk)
    rw [Finset.sum_range_succ'] at hmul_le
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at hmul_le
    have hf0 : ‖iteratedFDeriv ℝ 0 (fun q => 1 - t * c_g q) p‖ ≤ 1 - t * c₀ := by
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have hcp : c_g p ≤ M_c := (le_abs_self _).trans (by simpa [norm_iteratedFDeriv_zero] using hc.2 p 0 (by decide))
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith [hc_lo p]
    have hfi : ∀ i : ℕ, 1 ≤ i → i ≤ k + 1 → ‖iteratedFDeriv ℝ i (fun q => 1 - t * c_g q) p‖ ≤ t * M_c := by
      intro i hi1 hik
      have hik5 : (i : ℕ∞ω) ≤ (11 : ℕ∞ω) := by exact_mod_cast (hik.trans hk)
      have heq : (fun q => 1 - t * c_g q) = (fun _ : Plane => (1 : ℝ)) + fun q => (-t) • c_g q := by
        funext q; simp; ring
      rw [heq, iteratedFDeriv_add_apply (f := fun _ : Plane => (1 : ℝ)) (g := fun q => (-t) • c_g q)
          (contDiff_const.contDiffAt.of_le (by simp : (i : ℕ∞ω) ≤ ω))
          ((hc.1.const_smul (-t)).contDiffAt.of_le hik5),
        iteratedFDeriv_const_of_ne (by omega)]
      simp only [Pi.zero_apply, zero_add]
      rw [iteratedFDeriv_const_smul_apply' (R := ℝ) (a := -t) (hc.1.contDiffAt.of_le hik5),
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_left (hc.2 p i (hik.trans hk)) ht0
    have hcomp_j : ∀ (j : ℕ) (hj : j ≤ k + 1) (q : Plane),
        ‖iteratedFDeriv ℝ j (U ∘ transportFlow b_g t) q‖ ≤
          (1 + t * M_b) ^ j * B j + (t * M_b) * compTail j 2 1 B := by
      intro j hj q
      have hsp := norm_iteratedFDeriv_comp_split j
        (hU.of_le (by exact_mod_cast (hj.trans hk)))
        (hΦ_reg.of_le (by exact_mod_cast (hj.trans hk)))
        (by positivity) (by positivity) (fun m _ => hB0 m)
        (fun z m hm => hUB z m (by omega)) hΦ_fd1
        (fun z m hm1 hm2 => hΦ_m z m hm1 (hm2.trans (hj.trans hk))) q
      have hUB_j : ‖iteratedFDeriv ℝ j U (transportFlow b_g t q)‖ ≤ B j := hUB _ j (hj.trans hk)
      have hmono := compTail_mono (k := j) (by positivity) (by linarith : 1 + t * M_b ≤ 2)
        (by positivity) htMb (fun m _ => hB0 m) (fun m _ => le_rfl)
      have hpow_le : (1 + t * M_b) ^ j * ‖iteratedFDeriv ℝ j U (transportFlow b_g t q)‖ ≤
          (1 + t * M_b) ^ j * B j :=
        mul_le_mul_of_nonneg_left hUB_j (pow_nonneg (by positivity) j)
      have hta_le : (t * M_b) * compTail j (1 + t * M_b) (t * M_b) B ≤
          (t * M_b) * compTail j 2 1 B :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
      exact hsp.trans (add_le_add hpow_le hta_le)
    have htop_term : ‖iteratedFDeriv ℝ 0 (fun q => 1 - t * c_g q) p‖ *
          ‖iteratedFDeriv ℝ (k + 1) (U ∘ transportFlow b_g t) p‖ ≤
        (1 - (c₀ / 2) * t) * B (k + 1) + t * (M_b * compTail (k + 1) 2 1 B) := by
      have h1c_le1 : 1 - t * c₀ ≤ 1 := by nlinarith
      have hbin := eleventh_contraction hc₀.le hMb ht0 htMb (by linarith) h_small hk
      calc ‖iteratedFDeriv ℝ 0 (fun q => 1 - t * c_g q) p‖ *
              ‖iteratedFDeriv ℝ (k + 1) (U ∘ transportFlow b_g t) p‖
          ≤ (1 - t * c₀) * ((1 + t * M_b) ^ (k + 1) * B (k + 1) + (t * M_b) * compTail (k + 1) 2 1 B) :=
            mul_le_mul hf0 (hcomp_j (k + 1) le_rfl p) (norm_nonneg _) (by nlinarith)
        _ = ((1 - t * c₀) * (1 + t * M_b) ^ (k + 1)) * B (k + 1) +
            (1 - t * c₀) * (t * (M_b * compTail (k + 1) 2 1 B)) := by ring
        _ ≤ (1 - (c₀ / 2) * t) * B (k + 1) + 1 * (t * (M_b * compTail (k + 1) 2 1 B)) := by
            have hct0 : 0 ≤ compTail (k + 1) 2 1 B := compTail_nonneg zero_le_two zero_le_one fun j _ => hB0 j
            gcongr; exact hB0 _
        _ = (1 - (c₀ / 2) * t) * B (k + 1) + t * (M_b * compTail (k + 1) 2 1 B) := by ring
    have hsum_term : ∑ i ∈ Finset.range (k + 1), ↑((k + 1).choose (i + 1)) *
          ‖iteratedFDeriv ℝ (i + 1) (fun q => 1 - t * c_g q) p‖ *
          ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (U ∘ transportFlow b_g t) p‖ ≤
        t * (M_c * ∑ i : Fin (k + 1), ((k + 1).choose (i.1 + 1) : ℝ) *
          (2 ^ (k + 1 - (i.1 + 1)) * B (k + 1 - (i.1 + 1)) + compTail (k + 1 - (i.1 + 1)) 2 1 B)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi1 : 1 ≤ i.1 + 1 := by omega
      have hik : i.1 + 1 ≤ k + 1 := by omega
      have hsub_le : (1 + t * M_b) ^ (k + 1 - (i.1 + 1)) * B (k + 1 - (i.1 + 1)) +
            (t * M_b) * compTail (k + 1 - (i.1 + 1)) 2 1 B ≤
          2 ^ (k + 1 - (i.1 + 1)) * B (k + 1 - (i.1 + 1)) + compTail (k + 1 - (i.1 + 1)) 2 1 B := by
        have hct0 : 0 ≤ compTail (k + 1 - (i.1 + 1)) 2 1 B :=
          compTail_nonneg zero_le_two zero_le_one fun j _ => hB0 j
        have hB_s := hB0 (k + 1 - (i.1 + 1))
        have h21 : 1 + t * M_b ≤ 2 := by linarith
        exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h21 _) hB_s)
          ((mul_le_mul_of_nonneg_right htMb hct0).trans_eq (one_mul _))
      calc ↑((k + 1).choose (i.1 + 1)) * ‖iteratedFDeriv ℝ (i.1 + 1) (fun q => 1 - t * c_g q) p‖ *
              ‖iteratedFDeriv ℝ (k + 1 - (i.1 + 1)) (U ∘ transportFlow b_g t) p‖
          ≤ ↑((k + 1).choose (i.1 + 1)) * (t * M_c) *
              (2 ^ (k + 1 - (i.1 + 1)) * B (k + 1 - (i.1 + 1)) + compTail (k + 1 - (i.1 + 1)) 2 1 B) := by
            have h1 := hfi (i.1 + 1) hi1 hik
            have h2 := (hcomp_j (k + 1 - (i.1 + 1)) (by omega) p).trans hsub_le
            have hchoose0 : (0 : ℝ) ≤ ((k + 1).choose (i.1 + 1) : ℝ) := Nat.cast_nonneg _
            have hf_le : ↑((k + 1).choose (i.1 + 1)) * ‖iteratedFDeriv ℝ (i.1 + 1) (fun q => 1 - t * c_g q) p‖ ≤
                ↑((k + 1).choose (i.1 + 1)) * (t * M_c) := mul_le_mul_of_nonneg_left h1 hchoose0
            exact mul_le_mul hf_le h2 (norm_nonneg _) (by positivity)
        _ = t * (M_c * (↑((k + 1).choose (i.1 + 1)) *
              (2 ^ (k + 1 - (i.1 + 1)) * B (k + 1 - (i.1 + 1)) + compTail (k + 1 - (i.1 + 1)) 2 1 B))) := by ring
    have hcomb : ‖iteratedFDeriv ℝ (k + 1) (transportStep b_g c_g R_g t U) p‖ ≤
        (1 - (c₀ / 2) * t) * B (k + 1) + t * stepSourceTerm M_b M_c M_R B (k + 1) := by
      have htri : ‖iteratedFDeriv ℝ (k + 1) (transportStep b_g c_g R_g t U) p‖ ≤
          ‖iteratedFDeriv ℝ (k + 1) (fun q => (1 - t * c_g q) * U (transportFlow b_g t q)) p‖ +
          ‖iteratedFDeriv ℝ (k + 1) (fun q => t * R_g q) p‖ := by
        rw [hadd_f]; exact norm_add_le ..
      have hmul_eq : ‖iteratedFDeriv ℝ (k + 1) (fun q => (1 - t * c_g q) * U (transportFlow b_g t q)) p‖ ≤
          ∑ i ∈ Finset.range (k + 1), ↑((k + 1).choose (i + 1)) *
            ‖iteratedFDeriv ℝ (i + 1) (fun q => 1 - t * c_g q) p‖ *
            ‖iteratedFDeriv ℝ (k + 1 - (i + 1)) (U ∘ transportFlow b_g t) p‖ +
          ‖iteratedFDeriv ℝ 0 (fun q => 1 - t * c_g q) p‖ *
            ‖iteratedFDeriv ℝ (k + 1) (U ∘ transportFlow b_g t) p‖ := hmul_le
      dsimp [stepSourceTerm]
      linarith [htri, hmul_eq, htop_term, hsum_term, hR_term]
    have hstep_eq : t * stepSourceTerm M_b M_c M_R B (k + 1) = (c₀ / 2) * t * B (k + 1) := by
      dsimp [B]; rw [resolventBudget_succ]; field_simp [hc₀.ne']
    linarith

theorem transportStep_iter_residual_high {b_g c_g R_g : Plane → ℝ} {c₀ M_b M_c M_R t : ℝ}
    (hc₀ : 0 < c₀) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c) (hMR : 0 ≤ M_R)
    (hc_lo : ∀ p, c₀ ≤ c_g p) (h_small : 11 * M_b ≤ c₀ / 4)
    (hb : boundedJointJet 11 M_b b_g) (hc : boundedJointJet 11 M_c c_g) (hR : boundedJointJet 11 M_R R_g)
    (htp : 0 < t) (ht : t ≤ transportTimeBound c₀ M_b M_c) (N : ℕ) :
    let V := (transportStep b_g c_g R_g t)^[N] (fun _ => 0)
    ContDiff ℝ 11 V ∧
    (∀ p, ∀ k ≤ 11, ‖iteratedFDeriv ℝ k V p‖ ≤ resolventBudget c₀ M_b M_c M_R k) ∧
    (∀ p, |(transportStep b_g c_g R_g t V p - V p) / t| ≤ (1 - t * c₀) ^ N * M_R) := by
  have hc₀_le : c₀ ≤ M_c := (hc_lo 0).trans ((le_abs_self _).trans (by
    simpa [norm_iteratedFDeriv_zero] using hc.2 0 0 (by decide)))
  obtain ⟨htMc, htc0, _, _⟩ := time_bound_props hc₀ hc₀_le hMb hMc htp.le ht
  have h_reg_and_jet : ∀ n : ℕ,
      ContDiff ℝ 11 ((transportStep b_g c_g R_g t)^[n] (fun _ => 0)) ∧
      (∀ p, ∀ k ≤ 11, ‖iteratedFDeriv ℝ k ((transportStep b_g c_g R_g t)^[n] (fun _ => 0)) p‖ ≤
        resolventBudget c₀ M_b M_c M_R k) := by
    intro n
    induction n with
    | zero =>
      refine ⟨contDiff_const, fun p k _ => ?_⟩
      cases k with
      | zero =>
        change ‖iteratedFDeriv ℝ 0 (fun _ : Plane => (0 : ℝ)) p‖ ≤ _
        rw [norm_iteratedFDeriv_zero, norm_zero]
        exact resolventBudget_nonneg hc₀ hMb hMc hMR 0
      | succ k =>
        change ‖iteratedFDeriv ℝ (k + 1) (fun _ : Plane => (0 : ℝ)) p‖ ≤ _
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
        simp [resolventBudget_nonneg hc₀ hMb hMc hMR (k + 1)]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact transportStep_jet_invariant_high hc₀ hMb hMc hMR hc_lo h_small hb hc hR htp.le ht ih.1 ih.2
  have h_diff : ∀ n : ℕ, ∀ p,
      |transportStep b_g c_g R_g t ((transportStep b_g c_g R_g t)^[n] (fun _ => 0)) p -
        (transportStep b_g c_g R_g t)^[n] (fun _ => 0) p| ≤ (1 - t * c₀) ^ n * (t * M_R) := by
    intro n
    induction n with
    | zero =>
      intro p
      simp only [Function.iterate_zero_apply, pow_zero, one_mul, transportStep, sub_zero, mul_zero]
      rw [zero_add, abs_mul, abs_of_pos htp]
      exact mul_le_mul_of_nonneg_left (by simpa [norm_iteratedFDeriv_zero] using hR.2 p 0 (by decide)) htp.le
    | succ n ih =>
      intro p
      rw [Function.iterate_succ_apply', pow_succ']
      exact (transportStep_c0_contract hc₀ hMc hc_lo (smaller_joint hc (by decide) le_rfl) htp.le htMc ih p).trans_eq (by ring)
  refine ⟨(h_reg_and_jet N).1, (h_reg_and_jet N).2, fun p => ?_⟩
  rw [abs_div, abs_of_pos htp, div_le_iff₀ htp]
  exact (h_diff N p).trans_eq (by ring)

theorem transportStep_global_pde_high {b_g c_g R_g : Plane → ℝ} {c₀ M_b M_c M_R : ℝ}
    (hc₀ : 0 < c₀) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c) (hMR : 0 ≤ M_R)
    (hc_lo : ∀ p, c₀ ≤ c_g p) (h_small : 11 * M_b ≤ c₀ / 4)
    (hb : boundedJointJet 11 M_b b_g) (hc : boundedJointJet 11 M_c c_g) (hR : boundedJointJet 11 M_R R_g) :
    let B_res := resolventSupBudget_high c₀ M_b M_c M_R
    ∃ U : Plane → ℝ, boundedJointJet 10 B_res U ∧
      ∀ p : Plane, b_g p * fderiv ℝ U p (1, 0) + c_g p * U p = R_g p := by
  let B_res := resolventSupBudget_high c₀ M_b M_c M_R
  have hB0 : 0 ≤ B_res := resolventSupBudget_nonneg_high hc₀ hMb hMc hMR
  have hc₀_le : c₀ ≤ M_c := (hc_lo 0).trans ((le_abs_self _).trans (by
    simpa [norm_iteratedFDeriv_zero] using hc.2 0 0 (by decide)))
  let t₀ := transportTimeBound c₀ M_b M_c
  have ht₀p : 0 < t₀ := transportTimeBound_pos hc₀ hMb hMc
  let t : ℕ → ℝ := fun m => t₀ / ((m : ℝ) + 1)
  have ht_pos (m : ℕ) : 0 < t m := div_pos ht₀p (by positivity)
  have ht_le (m : ℕ) : t m ≤ t₀ := div_le_self ht₀p.le (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1)
  have hpow_ex (m : ℕ) : ∃ N : ℕ, (1 - t m * c₀) ^ N ≤ 1 / ((m : ℝ) + 1) := by
    obtain ⟨_, htc0, _, _⟩ := time_bound_props hc₀ hc₀_le hMb hMc (ht_pos m).le (ht_le m)
    have h0 : 0 ≤ 1 - t m * c₀ := by linarith
    have h1 : 1 - t m * c₀ < 1 := by linarith [mul_pos (ht_pos m) hc₀]
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity) h1
    exact ⟨N, hN.le⟩
  choose N hN using hpow_ex
  let W : ℕ → Plane → ℝ := fun m => (transportStep b_g c_g R_g (t m))^[N m] (fun _ => 0)
  have hW_props (m : ℕ) :=
    transportStep_iter_residual_high hc₀ hMb hMc hMR hc_lo h_small hb hc hR (ht_pos m) (ht_le m) (N m)
  have hW_reg (m : ℕ) : ContDiff ℝ 11 (W m) := (hW_props m).1
  have hW_cap (m : ℕ) (p : Plane) (k : ℕ) (hk : k ≤ 11) : ‖iteratedFDeriv ℝ k (W m) p‖ ≤ B_res :=
    ((hW_props m).2.1 p k hk).trans (resolventBudget_le_sup_high hc₀ hMb hMc hMR hk)
  obtain ⟨U, hU_reg, hU_cap, hU_lim, hU_fd⟩ := AdmissionJets.global_joint_limit
    (Ultrafilter.of atTop) 10 hB0 (fun m => (hW_reg m).of_le (by decide))
    (fun m p k hk => hW_cap m p k hk)
  refine ⟨U, ⟨hU_reg, hU_cap⟩, fun p => ?_⟩
  let uF : Filter ℕ := ((Ultrafilter.of atTop : Ultrafilter ℕ) : Filter ℕ)
  have h_inv_tend : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) uF (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left (Ultrafilter.of_le (f := (atTop : Filter ℕ)))
  have ht_tend : Tendsto t uF (𝓝 0) := by
    have h1 := h_inv_tend.const_mul t₀
    simpa [t, div_eq_mul_inv, mul_comm] using h1
  have h_res_lim : Tendsto (fun m : ℕ => (transportStep b_g c_g R_g (t m) (W m) p - W m p) / t m) uF (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa [mul_zero] using h_inv_tend.mul_const M_R)
      (fun _ => norm_nonneg _) fun m => ?_)
    exact ((hW_props m).2.2 p).trans (mul_le_mul_of_nonneg_right (by simpa only [one_div] using hN m) hMR)
  have h_tay_lim : Tendsto (fun m : ℕ =>
      (transportStep b_g c_g R_g (t m) (W m) p - W m p) / t m -
        (R_g p - b_g p * fderiv ℝ (W m) p (1, 0) - c_g p * W m p)) uF (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa [zero_mul] using ht_tend.mul_const (M_c * M_b * B_res + M_b^2 * B_res))
      (fun _ => norm_nonneg _) fun m => ?_)
    exact transportStep_taylor_pde hMb hMc hB0 (smaller_joint hb (by decide) le_rfl)
      (smaller_joint hc (by decide) le_rfl) (ht_pos m) ((hW_reg m).of_le (by decide))
      (fun q k hk => hW_cap m q k (by omega)) p
  have h_pde_W : Tendsto (fun m : ℕ => R_g p - b_g p * fderiv ℝ (W m) p (1, 0) - c_g p * W m p) uF (𝓝 0) := by
    have hsub := h_res_lim.sub h_tay_lim
    simpa using hsub
  have h_pde_U : Tendsto (fun m : ℕ => R_g p - b_g p * fderiv ℝ (W m) p (1, 0) - c_g p * W m p) uF
      (𝓝 (R_g p - b_g p * fderiv ℝ U p (1, 0) - c_g p * U p)) := by
    have hfd_dir : Tendsto (fun m : ℕ => fderiv ℝ (W m) p (1, 0)) uF (𝓝 (fderiv ℝ U p (1, 0))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.tendsto _).comp (hU_fd (by decide) p)
    exact (tendsto_const_nhds.sub (hfd_dir.const_mul (b_g p))).sub ((hU_lim p).const_mul (c_g p))
  have hzero : R_g p - b_g p * fderiv ℝ U p (1, 0) - c_g p * U p = 0 :=
    tendsto_nhds_unique h_pde_U h_pde_W
  linarith

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
