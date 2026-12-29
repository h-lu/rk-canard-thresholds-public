module
public import RKPilot.GeneralTableau.MatchedCollarDefect
import all RKPilot.GeneralTableau.AdmissionFlowJetLimit
import all RKPilot.GeneralTableau.AdmissionMixedReadback

/-! Global transport resolvent (`b_g * U_x + c_g * U = R_g`) on `Plane` via order-5
jet-invariant transport-step contraction and `AdmissionJets.global_joint_limit`,
yielding `collarJet` with literal `jetBounds ... 3 1` and exact collar PDE. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar
open Set Filter Metric Physical AdmissionJets
open scoped ContDiff Topology BigOperators
noncomputable section

section CompSplit

def compTail : ℕ → ℝ → ℝ → (ℕ → ℝ) → ℝ
  | 0, _, _, _ => 0
  | k + 1, L₁, α, B =>
      L₁ * compTail k L₁ α (fun j => B (j + 1)) +
      ∑ i : Fin k, (k.choose i.1 : ℝ) *
        (L₁ ^ i.1 * B (i.1 + 1) + α * compTail i.1 L₁ α (fun j => B (j + 1)))
termination_by k => k
decreasing_by all_goals omega

theorem compTail_nonneg {k : ℕ} {L₁ α : ℝ} {B : ℕ → ℝ}
    (hL₁ : 0 ≤ L₁) (hα : 0 ≤ α) (hB : ∀ j < k, 0 ≤ B j) :
    0 ≤ compTail k L₁ α B := by
  induction k using Nat.strong_induction_on generalizing B with
  | ind k ih =>
    cases k with
    | zero => simp [compTail]
    | succ k =>
      rw [compTail]
      have ht1 : 0 ≤ compTail k L₁ α (fun j => B (j + 1)) :=
        ih k (Nat.lt_succ_self k) fun j hj => hB (j + 1) (by omega)
      have hs : 0 ≤ ∑ i : Fin k, (k.choose i.1 : ℝ) *
          (L₁ ^ i.1 * B (i.1 + 1) + α * compTail i.1 L₁ α (fun j => B (j + 1))) := by
        refine Finset.sum_nonneg fun i _ => ?_
        have hi0 : 0 ≤ compTail i.1 L₁ α (fun j => B (j + 1)) :=
          ih i.1 (by omega) fun j hj => hB (j + 1) (by omega)
        have hB_i : 0 ≤ B (i.1 + 1) := hB (i.1 + 1) (by omega)
        positivity
      exact add_nonneg (mul_nonneg hL₁ ht1) hs

theorem compTail_mono {k : ℕ} {L₁ L₁' α α' : ℝ} {B B' : ℕ → ℝ}
    (hL₁0 : 0 ≤ L₁) (hL₁ : L₁ ≤ L₁') (hα0 : 0 ≤ α) (hα : α ≤ α')
    (hB0 : ∀ j < k, 0 ≤ B j) (hB : ∀ j < k, B j ≤ B' j) :
    compTail k L₁ α B ≤ compTail k L₁' α' B' := by
  induction k using Nat.strong_induction_on generalizing B B' with
  | ind k ih =>
    cases k with
    | zero => simp [compTail]
    | succ k =>
      rw [compTail, compTail]
      have hL₁'0 : 0 ≤ L₁' := hL₁0.trans hL₁
      have hα'0 : 0 ≤ α' := hα0.trans hα
      have ht0 : 0 ≤ compTail k L₁ α (fun j => B (j + 1)) :=
        compTail_nonneg hL₁0 hα0 fun j hj => hB0 (j + 1) (by omega)
      have ht_le : compTail k L₁ α (fun j => B (j + 1)) ≤ compTail k L₁' α' (fun j => B' (j + 1)) :=
        ih k (Nat.lt_succ_self k) (fun j hj => hB0 (j + 1) (by omega)) (fun j hj => hB (j + 1) (by omega))
      have h1 : L₁ * compTail k L₁ α (fun j => B (j + 1)) ≤
          L₁' * compTail k L₁' α' (fun j => B' (j + 1)) :=
        mul_le_mul hL₁ ht_le ht0 hL₁'0
      have h2 : ∑ i : Fin k, (k.choose i.1 : ℝ) *
            (L₁ ^ i.1 * B (i.1 + 1) + α * compTail i.1 L₁ α (fun j => B (j + 1))) ≤
          ∑ i : Fin k, (k.choose i.1 : ℝ) *
            (L₁' ^ i.1 * B' (i.1 + 1) + α' * compTail i.1 L₁' α' (fun j => B' (j + 1))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi_le : compTail i.1 L₁ α (fun j => B (j + 1)) ≤
            compTail i.1 L₁' α' (fun j => B' (j + 1)) :=
          ih i.1 (by omega) (fun j hj => hB0 (j + 1) (by omega)) (fun j hj => hB (j + 1) (by omega))
        have hi0 : 0 ≤ compTail i.1 L₁ α (fun j => B (j + 1)) :=
          compTail_nonneg hL₁0 hα0 fun j hj => hB0 (j + 1) (by omega)
        have hBi0 : 0 ≤ B (i.1 + 1) := hB0 (i.1 + 1) (by omega)
        have hBi : B (i.1 + 1) ≤ B' (i.1 + 1) := hB (i.1 + 1) (by omega)
        gcongr
      exact add_le_add h1 h2

theorem norm_iteratedFDeriv_comp_split (k : ℕ) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {U : Plane → G} {Φ : Plane → Plane} {L₁ α : ℝ} {B : ℕ → ℝ},
      ContDiff ℝ (k : ℕ∞ω) U → ContDiff ℝ (k : ℕ∞ω) Φ →
      0 ≤ L₁ → 0 ≤ α → (∀ j < k, 0 ≤ B j) →
      (∀ p, ∀ j < k, ‖iteratedFDeriv ℝ j U p‖ ≤ B j) →
      (∀ p, ‖fderiv ℝ Φ p‖ ≤ L₁) →
      (∀ p, ∀ m, 2 ≤ m → m ≤ k → ‖iteratedFDeriv ℝ m Φ p‖ ≤ α) →
      ∀ p, ‖iteratedFDeriv ℝ k (U ∘ Φ) p‖ ≤
        L₁ ^ k * ‖iteratedFDeriv ℝ k U (Φ p)‖ + α * compTail k L₁ α B := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      intro G _ _ U Φ L₁ α B _ _ _ _ _ _ _ _ p
      simp [compTail, norm_iteratedFDeriv_zero]
    | succ k =>
      intro G _ _ U Φ L₁ α B hU hΦ hL₁ hα hB0 hUB hΦ1 hΦm p
      have hU' : ContDiff ℝ (k : ℕ∞ω) (fderiv ℝ U) := hU.fderiv_right (by norm_cast)
      have hΦ' : ContDiff ℝ (k : ℕ∞ω) (fderiv ℝ Φ) := hΦ.fderiv_right (by norm_cast)
      have hcomp_eq : fderiv ℝ (U ∘ Φ) = fun z =>
          ContinuousLinearMap.compL ℝ Plane Plane G (fderiv ℝ U (Φ z)) (fderiv ℝ Φ z) := by
        funext z
        exact fderiv_comp z (hU.differentiable (by norm_cast) (Φ z))
          (hΦ.differentiable (by norm_cast) z)
      rw [← norm_iteratedFDeriv_fderiv, hcomp_eq]
      have hbi := (ContinuousLinearMap.compL ℝ Plane Plane G).norm_iteratedFDeriv_le_of_bilinear_of_le_one
        (hU'.comp (hΦ.of_le (by norm_cast; omega))) hΦ' p (n := k) le_rfl
        (ContinuousLinearMap.norm_compL_le ℝ Plane Plane G)
      refine hbi.trans ?_
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul,
        norm_iteratedFDeriv_zero]
      have htop : ‖iteratedFDeriv ℝ k (fderiv ℝ U ∘ Φ) p‖ * ‖fderiv ℝ Φ p‖ ≤
          L₁ ^ (k + 1) * ‖iteratedFDeriv ℝ (k + 1) U (Φ p)‖ +
            α * (L₁ * compTail k L₁ α (fun j => B (j + 1))) := by
        have hk_ih := ih k (Nat.lt_succ_self k) hU' (hΦ.of_le (by norm_cast; omega)) hL₁ hα
          (fun j hj => hB0 (j + 1) (by omega))
          (fun q j hj => by rw [norm_iteratedFDeriv_fderiv]; exact hUB q (j + 1) (by omega))
          hΦ1 (fun q m hm1 hm2 => hΦm q m hm1 (by omega)) p
        rw [norm_iteratedFDeriv_fderiv] at hk_ih
        calc ‖iteratedFDeriv ℝ k (fderiv ℝ U ∘ Φ) p‖ * ‖fderiv ℝ Φ p‖
            ≤ (L₁ ^ k * ‖iteratedFDeriv ℝ (k + 1) U (Φ p)‖ + α * compTail k L₁ α (fun j => B (j + 1))) * L₁ :=
              mul_le_mul hk_ih (hΦ1 p) (norm_nonneg _) ((norm_nonneg _).trans hk_ih)
          _ = L₁ ^ (k + 1) * ‖iteratedFDeriv ℝ (k + 1) U (Φ p)‖ +
              α * (L₁ * compTail k L₁ α (fun j => B (j + 1))) := by ring
      have hrest : ∑ i ∈ Finset.range k, ↑(k.choose i) * ‖iteratedFDeriv ℝ i (fderiv ℝ U ∘ Φ) p‖ *
            ‖iteratedFDeriv ℝ (k - i) (fderiv ℝ Φ) p‖ ≤
          α * ∑ i : Fin k, (k.choose i.1 : ℝ) *
            (L₁ ^ i.1 * B (i.1 + 1) + α * compTail i.1 L₁ α (fun j => B (j + 1))) := by
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_le_sum fun i _ => ?_
        have hik : i.1 < k := i.2
        have hΦ_hi : ‖iteratedFDeriv ℝ (k - i.1) (fderiv ℝ Φ) p‖ ≤ α := by
          rw [norm_iteratedFDeriv_fderiv]
          exact hΦm p (k - i.1 + 1) (by omega) (by omega)
        have hi_ih := ih i.1 (by omega) (hU'.of_le (by norm_cast; omega)) (hΦ.of_le (by norm_cast; omega)) hL₁ hα
          (fun j hj => hB0 (j + 1) (by omega))
          (fun q j hj => by rw [norm_iteratedFDeriv_fderiv]; exact hUB q (j + 1) (by omega))
          hΦ1 (fun q m hm1 hm2 => hΦm q m hm1 (by omega)) p
        rw [norm_iteratedFDeriv_fderiv] at hi_ih
        have hi_bd : ‖iteratedFDeriv ℝ i.1 (fderiv ℝ U ∘ Φ) p‖ ≤
            L₁ ^ i.1 * B (i.1 + 1) + α * compTail i.1 L₁ α (fun j => B (j + 1)) := by
          have h1 : L₁ ^ i.1 * ‖iteratedFDeriv ℝ (i.1 + 1) U (Φ p)‖ ≤ L₁ ^ i.1 * B (i.1 + 1) :=
            mul_le_mul_of_nonneg_left (hUB (Φ p) (i.1 + 1) (by omega)) (pow_nonneg hL₁ i.1)
          linarith
        have h_mul : ↑(k.choose i.1) * ‖iteratedFDeriv ℝ i.1 (fderiv ℝ U ∘ Φ) p‖ ≤
            ↑(k.choose i.1) * (L₁ ^ i.1 * B (i.1 + 1) + α * compTail i.1 L₁ α (fun j => B (j + 1))) :=
          mul_le_mul_of_nonneg_left hi_bd (Nat.cast_nonneg _)
        calc ↑(k.choose i.1) * ‖iteratedFDeriv ℝ i.1 (fderiv ℝ U ∘ Φ) p‖ * ‖iteratedFDeriv ℝ (k - i.1) (fderiv ℝ Φ) p‖
            ≤ (↑(k.choose i.1) * (L₁ ^ i.1 * B (i.1 + 1) + α * compTail i.1 L₁ α (fun j => B (j + 1)))) * α :=
              mul_le_mul h_mul hΦ_hi (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans hi_bd))
          _ = α * (↑(k.choose i.1) * (L₁ ^ i.1 * B (i.1 + 1) + α * compTail i.1 L₁ α (fun j => B (j + 1)))) := by ring
      rw [compTail]
      linarith

end CompSplit

section GlobalTransportResolvent

def transportFlow (b_g : Plane → ℝ) (t : ℝ) (p : Plane) : Plane :=
  (p.1 - t * b_g p, p.2)

def transportStep (b_g c_g R_g : Plane → ℝ) (t : ℝ) (U : Plane → ℝ) (p : Plane) : ℝ :=
  (1 - t * c_g p) * U (transportFlow b_g t p) + t * R_g p

def transportTimeBound (c₀ M_b M_c : ℝ) : ℝ :=
  min (1 / (2 * (M_c + 1))) (min (1 / (M_b + 1)) (c₀ / (104 * (M_b + 1)^2 + 1)))

theorem transportTimeBound_pos {c₀ M_b M_c : ℝ}
    (hc₀ : 0 < c₀) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c) :
    0 < transportTimeBound c₀ M_b M_c := by
  dsimp [transportTimeBound]; positivity

theorem compTail_congr {k : ℕ} {L₁ α : ℝ} {B₁ B₂ : ℕ → ℝ}
    (hB : ∀ j < k, B₁ j = B₂ j) :
    compTail k L₁ α B₁ = compTail k L₁ α B₂ := by
  induction k using Nat.strong_induction_on generalizing B₁ B₂ with
  | ind k ih =>
    cases k with
    | zero => simp [compTail]
    | succ k =>
      rw [compTail, compTail]
      have ht := ih k (Nat.lt_succ_self k) fun j hj => hB (j + 1) (by omega)
      have hs : ∑ i : Fin k, (k.choose i.1 : ℝ) *
            (L₁ ^ i.1 * B₁ (i.1 + 1) + α * compTail i.1 L₁ α (fun j => B₁ (j + 1))) =
          ∑ i : Fin k, (k.choose i.1 : ℝ) *
            (L₁ ^ i.1 * B₂ (i.1 + 1) + α * compTail i.1 L₁ α (fun j => B₂ (j + 1))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi := ih i.1 (by omega) fun j hj => hB (j + 1) (by omega)
        have hBi : B₁ (i.1 + 1) = B₂ (i.1 + 1) := hB (i.1 + 1) (by omega)
        rw [hi, hBi]
      rw [ht, hs]

def stepSourceTerm (M_b M_c M_R : ℝ) (B : ℕ → ℝ) (k : ℕ) : ℝ :=
  M_b * compTail k 2 1 B +
    M_c * ∑ i : Fin k, ((k.choose (i.1 + 1) : ℝ) *
      (2 ^ (k - (i.1 + 1)) * B (k - (i.1 + 1)) + compTail (k - (i.1 + 1)) 2 1 B)) +
    M_R

theorem stepSourceTerm_congr {M_b M_c M_R : ℝ} {B₁ B₂ : ℕ → ℝ} {k : ℕ}
    (hB : ∀ j < k, B₁ j = B₂ j) :
    stepSourceTerm M_b M_c M_R B₁ k = stepSourceTerm M_b M_c M_R B₂ k := by
  dsimp [stepSourceTerm]
  rw [compTail_congr hB]
  have hs : ∑ i : Fin k, ((k.choose (i.1 + 1) : ℝ) *
        (2 ^ (k - (i.1 + 1)) * B₁ (k - (i.1 + 1)) + compTail (k - (i.1 + 1)) 2 1 B₁)) =
      ∑ i : Fin k, ((k.choose (i.1 + 1) : ℝ) *
        (2 ^ (k - (i.1 + 1)) * B₂ (k - (i.1 + 1)) + compTail (k - (i.1 + 1)) 2 1 B₂)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB _ (by omega), compTail_congr (fun j hj => hB j (by omega))]
  rw [hs]

def resolventBudget (c₀ M_b M_c M_R : ℝ) (k : ℕ) : ℝ :=
  match k with
  | 0 => (2 / c₀) * M_R
  | k + 1 => (2 / c₀) * stepSourceTerm M_b M_c M_R
      (fun j => if _hj : j < k + 1 then resolventBudget c₀ M_b M_c M_R j else 0) (k + 1)
termination_by k
decreasing_by exact _hj

theorem resolventBudget_zero (c₀ M_b M_c M_R : ℝ) :
    resolventBudget c₀ M_b M_c M_R 0 = (2 / c₀) * M_R := by
  rw [resolventBudget]

theorem resolventBudget_succ (c₀ M_b M_c M_R : ℝ) (k : ℕ) :
    resolventBudget c₀ M_b M_c M_R (k + 1) =
      (2 / c₀) * stepSourceTerm M_b M_c M_R (resolventBudget c₀ M_b M_c M_R) (k + 1) := by
  conv_lhs => rw [resolventBudget]
  congr 1
  exact stepSourceTerm_congr fun j hj => by simp [hj]

theorem resolventBudget_nonneg {c₀ M_b M_c M_R : ℝ}
    (hc₀ : 0 < c₀) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c) (hMR : 0 ≤ M_R) (k : ℕ) :
    0 ≤ resolventBudget c₀ M_b M_c M_R k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [resolventBudget_zero]; positivity
    | succ k =>
      rw [resolventBudget_succ]
      dsimp [stepSourceTerm]
      have hct : 0 ≤ compTail (k + 1) 2 1 (resolventBudget c₀ M_b M_c M_R) :=
        compTail_nonneg zero_le_two zero_le_one fun j hj => ih j hj
      have hs : 0 ≤ ∑ i : Fin (k + 1), (((k + 1).choose (i.1 + 1) : ℝ) *
          (2 ^ (k + 1 - (i.1 + 1)) * resolventBudget c₀ M_b M_c M_R (k + 1 - (i.1 + 1)) +
            compTail (k + 1 - (i.1 + 1)) 2 1 (resolventBudget c₀ M_b M_c M_R))) := by
        refine Finset.sum_nonneg fun i _ => ?_
        have hB : 0 ≤ resolventBudget c₀ M_b M_c M_R (k + 1 - (i.1 + 1)) := ih _ (by omega)
        have hci : 0 ≤ compTail (k + 1 - (i.1 + 1)) 2 1 (resolventBudget c₀ M_b M_c M_R) :=
          compTail_nonneg zero_le_two zero_le_one fun j hj => ih j (by omega)
        positivity
      positivity

def resolventSupBudget (c₀ M_b M_c M_R : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 6, resolventBudget c₀ M_b M_c M_R k

theorem resolventBudget_le_sup {c₀ M_b M_c M_R : ℝ}
    (hc₀ : 0 < c₀) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c) (hMR : 0 ≤ M_R) {k : ℕ} (hk : k ≤ 5) :
    resolventBudget c₀ M_b M_c M_R k ≤ resolventSupBudget c₀ M_b M_c M_R :=
  Finset.single_le_sum (fun j _ => resolventBudget_nonneg hc₀ hMb hMc hMR j)
    (Finset.mem_range.mpr (by omega))

theorem resolventSupBudget_nonneg {c₀ M_b M_c M_R : ℝ}
    (hc₀ : 0 < c₀) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c) (hMR : 0 ≤ M_R) :
    0 ≤ resolventSupBudget c₀ M_b M_c M_R :=
  (resolventBudget_nonneg hc₀ hMb hMc hMR 0).trans (resolventBudget_le_sup hc₀ hMb hMc hMR (by omega))

private theorem binomial_five_contraction {c₀ M_b t : ℝ}
    (hc₀ : 0 ≤ c₀) (hMb : 0 ≤ M_b) (ht0 : 0 ≤ t)
    (htb : t * M_b ≤ 1) (htc : t * c₀ ≤ 1)
    (h_small : 5 * M_b ≤ c₀ / 4) (h_sq : 26 * t * M_b^2 ≤ c₀ / 4)
    {k : ℕ} (hk : k ≤ 5) :
    (1 - t * c₀) * (1 + t * M_b) ^ k ≤ 1 - (c₀ / 2) * t := by
  let u := t * M_b
  have hu0 : 0 ≤ u := mul_nonneg ht0 hMb
  have hu1 : u ≤ 1 := htb
  have h1u : 1 ≤ 1 + u := by linarith
  have hpow_le : (1 + u) ^ k ≤ (1 + u) ^ 5 := pow_le_pow_right₀ h1u hk
  have hpow5 : (1 + u) ^ 5 ≤ 1 + 5 * u + 26 * u^2 := by
    have h2 : u^3 ≤ u^2 := by nlinarith [sq_nonneg u]
    have h3 : u^4 ≤ u^2 := by nlinarith [sq_nonneg u]
    have h4 : u^5 ≤ u^2 := by nlinarith [sq_nonneg u]
    nlinarith [show (1 + u)^5 = 1 + 5*u + 10*u^2 + 10*u^3 + 5*u^4 + u^5 by ring]
  have hc_nonneg : 0 ≤ 1 - t * c₀ := sub_nonneg.mpr htc
  have hmul : (1 - t * c₀) * (1 + u)^k ≤ 1 - t * c₀ + 5 * u + 26 * u^2 := by
    calc (1 - t * c₀) * (1 + u)^k ≤ (1 - t * c₀) * (1 + 5 * u + 26 * u^2) :=
          mul_le_mul_of_nonneg_left (hpow_le.trans hpow5) hc_nonneg
      _ ≤ 1 * (1 + 5 * u + 26 * u^2) - (t * c₀) * 1 := by
          have : 0 ≤ (t * c₀) * (5 * u + 26 * u^2) := by positivity
          nlinarith
      _ = 1 - t * c₀ + 5 * u + 26 * u^2 := by ring
  have h5u : 5 * u ≤ t * (c₀ / 4) := by
    calc 5 * u = t * (5 * M_b) := by dsimp [u]; ring
      _ ≤ t * (c₀ / 4) := mul_le_mul_of_nonneg_left h_small ht0
  have h26u : 26 * u^2 ≤ t * (c₀ / 4) := by
    calc 26 * u^2 = t * (26 * t * M_b^2) := by dsimp [u]; ring
      _ ≤ t * (c₀ / 4) := mul_le_mul_of_nonneg_left h_sq ht0
  linarith

private theorem transportFlow_bounds {b_g : Plane → ℝ} {M_b t : ℝ}
    (_hMb : 0 ≤ M_b) (ht0 : 0 ≤ t)
    (hb : boundedJointJet 5 M_b b_g) :
    ContDiff ℝ 5 (transportFlow b_g t) ∧
    (∀ p, ‖fderiv ℝ (transportFlow b_g t) p‖ ≤ 1 + t * M_b) ∧
    (∀ p, ∀ m, 2 ≤ m → m ≤ 5 → ‖iteratedFDeriv ℝ m (transportFlow b_g t) p‖ ≤ t * M_b) := by
  let inlL : ℝ →L[ℝ] Plane := ContinuousLinearMap.inl ℝ ℝ ℝ
  have hinl_norm : ‖inlL‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    simp only [inlL, ContinuousLinearMap.inl_apply, Prod.norm_def, Real.norm_eq_abs, norm_zero]
    exact max_le le_rfl (abs_nonneg x)
  have hflow_eq : transportFlow b_g t = fun p : Plane => id p + (-t) • inlL (b_g p) := by
    funext p; ext <;> simp [transportFlow, inlL, smul_eq_mul]; ring
  have hreg_b : ContDiff ℝ 5 b_g := hb.1
  have hreg_inl : ContDiff ℝ 5 (fun p : Plane => (-t) • inlL (b_g p)) :=
    (inlL.contDiff.comp hreg_b).const_smul (-t)
  have hreg_flow : ContDiff ℝ 5 (transportFlow b_g t) := by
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
    have hm_inf : (m : ℕ∞ω) ≤ (5 : ℕ∞ω) := by exact_mod_cast hm5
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

private theorem time_bound_props {c₀ M_b M_c t : ℝ}
    (_hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ M_c) (_hMb : 0 ≤ M_b) (_hMc : 0 ≤ M_c)
    (ht0 : 0 ≤ t) (ht : t ≤ transportTimeBound c₀ M_b M_c) :
    t * M_c ≤ 1 / 2 ∧ t * c₀ ≤ 1 / 2 ∧ t * M_b ≤ 1 ∧ 26 * t * M_b^2 ≤ c₀ / 4 := by
  have ht1 : t ≤ 1 / (2 * (M_c + 1)) := ht.trans (min_le_left ..)
  have ht2 : t ≤ 1 / (M_b + 1) := ht.trans ((min_le_right ..).trans (min_le_left ..))
  have ht3 : t ≤ c₀ / (104 * (M_b + 1)^2 + 1) := ht.trans ((min_le_right ..).trans (min_le_right ..))
  have hm1 : t * (2 * (M_c + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp ht1
  have hm2 : t * (M_b + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp ht2
  have hm3 : t * (104 * (M_b + 1)^2 + 1) ≤ c₀ := (le_div_iff₀ (by positivity)).mp ht3
  have htc : t * M_c ≤ 1 / 2 := by nlinarith
  have htc0 : t * c₀ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hc₀_le ht0).trans htc
  have htb : t * M_b ≤ 1 := by nlinarith
  have hsq : 26 * t * M_b^2 ≤ c₀ / 4 := by
    have hmb2 : 4 * 26 * M_b^2 ≤ 104 * (M_b + 1)^2 + 1 := by nlinarith
    have h1 : 4 * (26 * t * M_b^2) ≤ t * (104 * (M_b + 1)^2 + 1) := by
      calc 4 * (26 * t * M_b^2) = t * (4 * 26 * M_b^2) := by ring
        _ ≤ t * (104 * (M_b + 1)^2 + 1) := mul_le_mul_of_nonneg_left hmb2 ht0
    linarith
  exact ⟨htc, htc0, htb, hsq⟩

theorem transportStep_jet_invariant {b_g c_g R_g U : Plane → ℝ} {c₀ M_b M_c M_R t : ℝ}
    (hc₀ : 0 < c₀) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c) (hMR : 0 ≤ M_R)
    (hc_lo : ∀ p, c₀ ≤ c_g p) (h_small : 5 * M_b ≤ c₀ / 4)
    (hb : boundedJointJet 5 M_b b_g) (hc : boundedJointJet 5 M_c c_g) (hR : boundedJointJet 5 M_R R_g)
    (ht0 : 0 ≤ t) (ht : t ≤ transportTimeBound c₀ M_b M_c)
    (hU : ContDiff ℝ 5 U)
    (hUB : ∀ p, ∀ k ≤ 5, ‖iteratedFDeriv ℝ k U p‖ ≤ resolventBudget c₀ M_b M_c M_R k) :
    ContDiff ℝ 5 (transportStep b_g c_g R_g t U) ∧
    ∀ p, ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (transportStep b_g c_g R_g t U) p‖ ≤
      resolventBudget c₀ M_b M_c M_R k := by
  have hc₀_le : c₀ ≤ M_c := (hc_lo 0).trans ((le_abs_self _).trans (by
    simpa [norm_iteratedFDeriv_zero] using hc.2 0 0 (by decide)))
  obtain ⟨htMc, htc0, htMb, hsq⟩ := time_bound_props hc₀ hc₀_le hMb hMc ht0 ht
  obtain ⟨hΦ_reg, hΦ_fd1, hΦ_m⟩ := transportFlow_bounds hMb ht0 hb
  have hmul_reg : ContDiff ℝ 5 (fun p => (1 - t * c_g p) * U (transportFlow b_g t p)) :=
    (contDiff_const.sub (contDiff_const.mul hc.1)).mul (hU.comp hΦ_reg)
  have hstep_reg : ContDiff ℝ 5 (transportStep b_g c_g R_g t U) :=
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
      have hik5 : (i : ℕ∞ω) ≤ (5 : ℕ∞ω) := by exact_mod_cast (hik.trans hk)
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
      have hbin := binomial_five_contraction hc₀.le hMb ht0 htMb (by linarith) h_small hsq hk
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

theorem transportStep_c0_contract {b_g c_g R_g U W : Plane → ℝ} {c₀ M_c t M : ℝ}
    (_hc₀ : 0 < c₀) (_hMc : 0 ≤ M_c)
    (hc_lo : ∀ p, c₀ ≤ c_g p) (hc : boundedJointJet 5 M_c c_g)
    (ht0 : 0 ≤ t) (ht : t * M_c ≤ 1 / 2)
    (hUW : ∀ q, |U q - W q| ≤ M) :
    ∀ p, |transportStep b_g c_g R_g t U p - transportStep b_g c_g R_g t W p| ≤ (1 - t * c₀) * M := by
  intro p
  have heq : transportStep b_g c_g R_g t U p - transportStep b_g c_g R_g t W p =
      (1 - t * c_g p) * (U (transportFlow b_g t p) - W (transportFlow b_g t p)) := by
    dsimp [transportStep]; ring
  have h1c_0 : 0 ≤ 1 - t * c_g p := by
    have hcp : c_g p ≤ M_c := (le_abs_self _).trans (by simpa [norm_iteratedFDeriv_zero] using hc.2 p 0 (by decide))
    nlinarith
  have h1c_le : 1 - t * c_g p ≤ 1 - t * c₀ := by nlinarith [hc_lo p]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hUW 0)
  rw [heq, abs_mul, abs_of_nonneg h1c_0]
  exact mul_le_mul h1c_le (hUW (transportFlow b_g t p)) (abs_nonneg _) (h1c_0.trans h1c_le)

theorem transportStep_iter_residual {b_g c_g R_g : Plane → ℝ} {c₀ M_b M_c M_R t : ℝ}
    (hc₀ : 0 < c₀) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c) (hMR : 0 ≤ M_R)
    (hc_lo : ∀ p, c₀ ≤ c_g p) (h_small : 5 * M_b ≤ c₀ / 4)
    (hb : boundedJointJet 5 M_b b_g) (hc : boundedJointJet 5 M_c c_g) (hR : boundedJointJet 5 M_R R_g)
    (htp : 0 < t) (ht : t ≤ transportTimeBound c₀ M_b M_c) (N : ℕ) :
    let V := (transportStep b_g c_g R_g t)^[N] (fun _ => 0)
    ContDiff ℝ 5 V ∧
    (∀ p, ∀ k ≤ 5, ‖iteratedFDeriv ℝ k V p‖ ≤ resolventBudget c₀ M_b M_c M_R k) ∧
    (∀ p, |(transportStep b_g c_g R_g t V p - V p) / t| ≤ (1 - t * c₀) ^ N * M_R) := by
  have hc₀_le : c₀ ≤ M_c := (hc_lo 0).trans ((le_abs_self _).trans (by
    simpa [norm_iteratedFDeriv_zero] using hc.2 0 0 (by decide)))
  obtain ⟨htMc, htc0, _, _⟩ := time_bound_props hc₀ hc₀_le hMb hMc htp.le ht
  have h_reg_and_jet : ∀ n : ℕ,
      ContDiff ℝ 5 ((transportStep b_g c_g R_g t)^[n] (fun _ => 0)) ∧
      (∀ p, ∀ k ≤ 5, ‖iteratedFDeriv ℝ k ((transportStep b_g c_g R_g t)^[n] (fun _ => 0)) p‖ ≤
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
      exact transportStep_jet_invariant hc₀ hMb hMc hMR hc_lo h_small hb hc hR htp.le ht ih.1 ih.2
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
      exact (transportStep_c0_contract hc₀ hMc hc_lo hc htp.le htMc ih p).trans_eq (by ring)
  refine ⟨(h_reg_and_jet N).1, (h_reg_and_jet N).2, fun p => ?_⟩
  rw [abs_div, abs_of_pos htp, div_le_iff₀ htp]
  exact (h_diff N p).trans_eq (by ring)

theorem transportStep_taylor_pde {b_g c_g R_g U : Plane → ℝ} {M_b M_c t B_max : ℝ}
    (_hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c) (hBm : 0 ≤ B_max)
    (hb : boundedJointJet 5 M_b b_g) (hc : boundedJointJet 5 M_c c_g)
    (htp : 0 < t)
    (hU : ContDiff ℝ 2 U) (hUB : ∀ p, ∀ k ≤ 2, ‖iteratedFDeriv ℝ k U p‖ ≤ B_max) :
    ∀ p, |(transportStep b_g c_g R_g t U p - U p) / t -
        (R_g p - b_g p * fderiv ℝ U p (1, 0) - c_g p * U p)| ≤
      t * (M_c * M_b * B_max + M_b^2 * B_max) := by
  intro p
  let Φp := transportFlow b_g t p
  have hΦ_diff : Φp - p = (-t * b_g p) • ((1, 0) : Plane) := by
    ext <;> simp [Φp, transportFlow, smul_eq_mul]
  have hbp : |b_g p| ≤ M_b := by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hb.2 p 0 (by decide)
  have hcp : |c_g p| ≤ M_c := by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hc.2 p 0 (by decide)
  have hΦ_norm : ‖Φp - p‖ ≤ t * M_b := by
    rw [hΦ_diff, norm_smul, Real.norm_eq_abs, show ‖((1, 0) : Plane)‖ = 1 by norm_num [Prod.norm_def], mul_one,
      abs_mul, abs_neg, abs_of_pos htp]
    exact mul_le_mul_of_nonneg_left hbp htp.le
  have hU_lip : ∀ x y : Plane, ‖fderiv ℝ U y - fderiv ℝ U x‖ ≤ B_max * ‖y - x‖ := by
    intro x y
    exact (convex_univ : Convex ℝ univ).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hU.fderiv_right (by decide)).differentiable one_ne_zero z)
      (fun z _ => by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hUB z 2 (by decide))
      (mem_univ x) (mem_univ y)
  have hquad : |U Φp - U p - (-t * b_g p) * fderiv ℝ U p (1, 0)| ≤ B_max * (t * M_b)^2 := by
    have hr := NumericRoot.vector_quadratic_remainder (E := Plane) (F := ℝ) (convex_univ : Convex ℝ univ) hBm
      (fun z _ => (hU.differentiable (by decide) z).hasFDerivAt.hasFDerivWithinAt)
      (fun x _ y _ => hU_lip x y) (mem_univ p) (mem_univ Φp)
    rw [hΦ_diff, map_smul, smul_eq_mul, Real.norm_eq_abs] at hr
    have hΦ_eq_norm : ‖(-t * b_g p) • ((1, 0) : Plane)‖ ≤ t * M_b := hΦ_diff ▸ hΦ_norm
    exact hr.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΦ_eq_norm 2) hBm)
  have hlin : |U Φp - U p| ≤ B_max * (t * M_b) := by
    have hr := (convex_univ : Convex ℝ univ).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hU.differentiable (by decide) z)
      (fun z _ => by rw [← norm_iteratedFDeriv_one]; exact hUB z 1 (by decide))
      (mem_univ p) (mem_univ Φp)
    exact hr.trans (mul_le_mul_of_nonneg_left hΦ_norm hBm)
  have heq : (transportStep b_g c_g R_g t U p - U p) / t -
      (R_g p - b_g p * fderiv ℝ U p (1, 0) - c_g p * U p) =
      (U Φp - U p - (-t * b_g p) * fderiv ℝ U p (1, 0)) / t - c_g p * (U Φp - U p) := by
    dsimp [transportStep, Φp]
    field_simp [htp.ne']
    ring
  rw [heq]
  have h1 : |(U Φp - U p - (-t * b_g p) * fderiv ℝ U p (1, 0)) / t| ≤ t * (M_b^2 * B_max) := by
    rw [abs_div, abs_of_pos htp, div_le_iff₀ htp]
    exact hquad.trans_eq (by ring)
  have h2 : |c_g p * (U Φp - U p)| ≤ t * (M_c * M_b * B_max) := by
    rw [abs_mul]
    exact (mul_le_mul hcp hlin (abs_nonneg _) hMc).trans_eq (by ring)
  exact (abs_sub ..).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem transportStep_global_pde {b_g c_g R_g : Plane → ℝ} {c₀ M_b M_c M_R : ℝ}
    (hc₀ : 0 < c₀) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c) (hMR : 0 ≤ M_R)
    (hc_lo : ∀ p, c₀ ≤ c_g p) (h_small : 5 * M_b ≤ c₀ / 4)
    (hb : boundedJointJet 5 M_b b_g) (hc : boundedJointJet 5 M_c c_g) (hR : boundedJointJet 5 M_R R_g) :
    let B_res := resolventSupBudget c₀ M_b M_c M_R
    ∃ U : Plane → ℝ, boundedJointJet 4 B_res U ∧
      ∀ p : Plane, b_g p * fderiv ℝ U p (1, 0) + c_g p * U p = R_g p := by
  let B_res := resolventSupBudget c₀ M_b M_c M_R
  have hB0 : 0 ≤ B_res := resolventSupBudget_nonneg hc₀ hMb hMc hMR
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
    transportStep_iter_residual hc₀ hMb hMc hMR hc_lo h_small hb hc hR (ht_pos m) (ht_le m) (N m)
  have hW_reg (m : ℕ) : ContDiff ℝ 5 (W m) := (hW_props m).1
  have hW_cap (m : ℕ) (p : Plane) (k : ℕ) (hk : k ≤ 5) : ‖iteratedFDeriv ℝ k (W m) p‖ ≤ B_res :=
    ((hW_props m).2.1 p k hk).trans (resolventBudget_le_sup hc₀ hMb hMc hMR hk)
  obtain ⟨U, hU_reg, hU_cap, hU_lim, hU_fd⟩ := AdmissionJets.global_joint_limit
    (Ultrafilter.of atTop) 4 hB0 (fun m => (hW_reg m).of_le (by decide))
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
    exact transportStep_taylor_pde hMb hMc hB0 hb hc (ht_pos m) ((hW_reg m).of_le (by decide))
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

theorem collar_resolvent_solution {U_geom : Uniform} {w : Wing}
    {b_w c_w R_w b_g c_g R_g : Plane → ℝ} {c₀ M_b M_c M_R : ℝ}
    (valid : U_geom.valid) (hc₀ : 0 < c₀) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c) (hMR : 0 ≤ M_R)
    (hc_lo : ∀ p, c₀ ≤ c_g p) (h_small : 5 * M_b ≤ c₀ / 4)
    (hb : boundedJointJet 5 M_b b_g) (hc : boundedJointJet 5 M_c c_g) (hR : boundedJointJet 5 M_R R_g)
    (hb_eq : ∀ x ∈ collar U_geom.δ w, ∀ L ∈ Icc U_geom.Llo U_geom.Lhi, b_g (x, L) = b_w (x, L))
    (hc_eq : ∀ x ∈ collar U_geom.δ w, ∀ L ∈ Icc U_geom.Llo U_geom.Lhi, c_g (x, L) = c_w (x, L))
    (hR_eq : ∀ x ∈ collar U_geom.δ w, ∀ L ∈ Icc U_geom.Llo U_geom.Lhi, R_g (x, L) = R_w (x, L)) :
    let B_res := resolventSupBudget c₀ M_b M_c M_R
    ∃ U : Plane → ℝ, boundedJointJet 4 B_res U ∧
      jetBounds (fun x L => U (x, L)) (collar U_geom.δ w) (Icc U_geom.Llo U_geom.Lhi) 3 1 (fun _ => B_res) ∧
      (∀ p : Plane, b_g p * fderiv ℝ U p (1, 0) + c_g p * U p = R_g p) ∧
      (∀ x ∈ collar U_geom.δ w, ∀ L ∈ Icc U_geom.Llo U_geom.Lhi,
        b_w (x, L) * derivWithin (fun u => U (u, L)) (collar U_geom.δ w) x +
          c_w (x, L) * U (x, L) = R_w (x, L)) := by
  obtain ⟨U, hU_jet, hU_pde⟩ := transportStep_global_pde hc₀ hMb hMc hMR hc_lo h_small hb hc hR
  refine ⟨U, hU_jet, ?_, hU_pde, ?_⟩
  · apply literal_mixed_bounds (n := 4) (p := 3) (q := 1) (by decide)
      (collar_uniqueDiff valid w) (uniqueDiffOn_Icc valid.2.1) (fun _ _ => rfl) hU_jet
  · intro x hx L hL
    have hdrv : derivWithin (fun u => U (u, L)) (collar U_geom.δ w) x = fderiv ℝ U (x, L) (1, 0) := by
      have h1 : HasDerivAt (fun u => U (u, L)) (fderiv ℝ U (x, L) (1, 0)) x :=
        (hU_jet.1.differentiable (by decide) (x, L)).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x L))
      exact h1.hasDerivWithinAt.derivWithin (collar_uniqueDiff valid w x hx)
    rw [hdrv, ← hb_eq x hx L hL, ← hc_eq x hx L hL, ← hR_eq x hx L hL]
    exact hU_pde (x, L)

end GlobalTransportResolvent

end
end RKPilot.SmallStep.CompactFold.MatchedCollar
