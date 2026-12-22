module
public import RKPilot.GeneralTableau.MatchedCollarCoefficient
public import RKPilot.GeneralTableau.AdmissionMapStages
public import RKPilot.GeneralTableau.BridgeGlueMesh
import all RKPilot.GeneralTableau.Collar

/-! Universal physical collar contraction and first-entry propagation for ANY
`mapOK` selection `m` on the literal R03 `(U, φ, flow, collarJet)` geometry.

Proves:
1. `collar_mapOK_oriented_drift`: forward/backward oriented drift and invariance
   for any `mapOK` selection on `collar U.δ w ×ˢ Icc U.Llo U.Lhi`;
2. `collar_mapOK_one_step_contraction`: contraction with rate `1 - (U.δ / 4) * h`
   and `O(h^4 r^4)` forcing relative to `(flow.m + h^2 * r^4 * collarJet)`;
3. `collar_mapOK_first_entry_chain` & `collar_mapOK_first_entry_propagation`:
   finite backward physical orbit to `collarFirstEntry U w r h` (width
   `2 * U.driftHi * h * r^2`), yielding both first-entry compatibility `⇒ O(h^3 r^4)`
   and unconditional interior exponential decay + `O(h^3 r^4)`. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar

open Set Filter Metric Physical ReferenceJets AdmissionJets BridgeDetuning
open scoped ContDiff Topology BigOperators
noncomputable section

section Definitions

/-- The outer boundary endpoint of `collar δ w`. -/
def outerCollarEnd (δ : ℝ) (w : Wing) : ℝ :=
  match w with
  | .attracting => -2 * δ
  | .repelling => 2 * δ

/-- Oriented distance inside `collar δ w` measured inward from the outer boundary `±2δ`. -/
def collarOuterDist (δ : ℝ) (w : Wing) (x : ℝ) : ℝ :=
  w.sign * (x - outerCollarEnd δ w)

/-- First-entry collar strip whose single outward preimage exits `collar U.δ w`. -/
def collarFirstEntry (U : Uniform) (w : Wing) (r h : ℝ) : Set ℝ :=
  {x ∈ collar U.δ w | collarOuterDist U.δ w x ≤ 2 * U.driftHi * h * r^2}

/-- Difference between an arbitrary map selection `m` and the `h^2 r^4`-corrected flow graph. -/
def collarError (flow m : Selection) (collarJet : Wing → Graph) (r h : ℝ)
    (w : Wing) (x L : ℝ) : ℝ :=
  m.m w x L - flow.m w x L - h^2 * r^4 * collarJet w x L

theorem collarOuterDist_nonneg {δ : ℝ} (_hδ : 0 < δ) {w : Wing} {x : ℝ}
    (hx : x ∈ collar δ w) : 0 ≤ collarOuterDist δ w x ∧ collarOuterDist δ w x ≤ 3 * δ / 2 := by
  cases w <;> obtain ⟨hx1, hx2⟩ := hx <;>
    simp only [collarOuterDist, outerCollarEnd, Wing.sign] <;>
    constructor <;> linarith

theorem mem_collar_of_outerDist_le {δ : ℝ} {w : Wing} {x : ℝ}
    (h0 : 0 ≤ collarOuterDist δ w x) (h1 : collarOuterDist δ w x ≤ 3 * δ / 2) :
    x ∈ collar δ w := by
  cases w <;> simp only [collarOuterDist, outerCollarEnd, Wing.sign] at h0 h1 <;>
    exact ⟨by linarith, by linarith⟩

theorem outerDist_step_of_drift {δ : ℝ} {w : Wing} {x y d_step : ℝ}
    (hx : x ∈ collar δ w) (hd_pos : 0 < d_step) (h_step : d_step ≤ w.sign * (x - y)) :
    collarOuterDist δ w y ≤ collarOuterDist δ w x - d_step ∧
      (y ∉ collar δ w → collarOuterDist δ w y < 0) := by
  have hdiff : collarOuterDist δ w y = collarOuterDist δ w x - w.sign * (x - y) := by
    cases w <;> simp only [collarOuterDist, outerCollarEnd, Wing.sign] <;> ring
  refine ⟨by linarith, fun hy_not => ?_⟩
  by_contra h_ge
  push Not at h_ge
  apply hy_not
  apply mem_collar_of_outerDist_le h_ge
  cases w with
  | attracting =>
    obtain ⟨_, hx2⟩ := hx
    simp only [collarOuterDist, outerCollarEnd, Wing.sign] at h_ge ⊢
    simp only [Wing.sign, one_mul] at h_step
    linarith
  | repelling =>
    obtain ⟨hx1, _⟩ := hx
    simp only [collarOuterDist, outerCollarEnd, Wing.sign] at h_ge ⊢
    simp only [Wing.sign, neg_one_mul] at h_step
    linarith

end Definitions

section OrientedDrift

private theorem twice_inverse_eq {n : ℕ} (T : Table n) : inverseTable (inverseTable T) = T := by
  ext <;> simp [inverseTable]

theorem mapOK_graph_diff_le {U : Uniform} {φ : ℝ → ℝ} {r : ℝ} {flow m : Selection}
    (hadm_fl : admittedGraphs U φ r flow 4 U.graphBound)
    (hadm_m : admittedGraphs U φ r m 4 U.graphBound)
    {w : Wing} {x L : ℝ} (hx : x ∈ collar U.δ w) (hL : L ∈ Icc U.Llo U.Lhi) :
    |m.m w x L - flow.m w x L| ≤ 2 * U.graphBound * r^2 := by
  have hm_bd := ((hadm_m w).2.2.1 0 (by decide) 0 (by decide)).2 x hx L hL
  have hfl_bd := ((hadm_fl w).2.2.1 0 (by decide) 0 (by decide)).2 x hx L hL
  have hm0 : |m.m w x L - φ x| ≤ U.graphBound * r^2 := by
    simpa [mixed, dx, dL] using hm_bd.1
  have hfl0 : |flow.m w x L - φ x| ≤ U.graphBound * r^2 := by
    simpa [mixed, dx, dL] using hfl_bd.1
  have heq : m.m w x L - flow.m w x L = (m.m w x L - φ x) - (flow.m w x L - φ x) := by ring
  rw [heq]
  exact (abs_sub _ _).trans (by linarith)

theorem vector_norm_on_mapOK {ρ : Radii} {J : Data ρ} {U : Uniform} {φ : ℝ → ℝ}
    {r d K_vec M_v : ℝ} {flow m : Selection}
    (hK : 0 ≤ K_vec)
    (hadm_fl : admittedGraphs U φ r flow 4 U.graphBound)
    (hadm_m : admittedGraphs U φ r m 4 U.graphBound)
    (hgraph : U.graphRegion = ball 0 (d / 2))
    {w : Wing} {x L : ℝ} (hx : x ∈ collar U.δ w) (hL : L ∈ Icc U.Llo U.Lhi)
    (hV_fl : ‖vector J (r^2) (r^2 * L) (x, flow.m w x L)‖ ≤ M_v * r^2)
    (hV_lip : ∀ u v : Plane, ‖u‖ ≤ d → ‖v‖ ≤ d →
      ‖vector J (r^2) (r^2 * L) u - vector J (r^2) (r^2 * L) v‖ ≤ K_vec * ‖u - v‖) :
    ‖vector J (r^2) (r^2 * L) (x, m.m w x L)‖ ≤ (M_v + 2 * K_vec * U.graphBound) * r^2 := by
  let V := vector J (r^2) (r^2 * L)
  let q_f : Plane := (x, flow.m w x L)
  let q_m : Plane := (x, m.m w x L)
  have hp_f : flow.paste U.δ w x L = flow.m w x L := by dsimp [Selection.paste]; split_ifs; rfl
  have hp_m : m.paste U.δ w x L = m.m w x L := by dsimp [Selection.paste]; split_ifs; rfl
  have hqf_d2 : ‖q_f‖ ≤ d / 2 := by
    have hmem := (hadm_fl w).2.1 x (Or.inl hx) L hL
    rw [hgraph, mem_ball_zero_iff] at hmem
    simpa [q_f, hp_f] using hmem.le
  have hqm_d2 : ‖q_m‖ ≤ d / 2 := by
    have hmem := (hadm_m w).2.1 x (Or.inl hx) L hL
    rw [hgraph, mem_ball_zero_iff] at hmem
    simpa [q_m, hp_m] using hmem.le
  have hd0 : 0 ≤ d := by linarith [norm_nonneg q_f, hqf_d2]
  have hdiff : ‖q_m - q_f‖ ≤ 2 * U.graphBound * r^2 := by
    have heq : q_m - q_f = (0, m.m w x L - flow.m w x L) := by ext <;> simp [q_m, q_f]
    rw [heq, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs]
    exact mapOK_graph_diff_le hadm_fl hadm_m hx hL
  have hlip := hV_lip q_m q_f (hqm_d2.trans (by linarith)) (hqf_d2.trans (by linarith))
  calc ‖V q_m‖ ≤ ‖V q_m - V q_f‖ + ‖V q_f‖ := norm_le_norm_sub_add (V q_m) (V q_f)
    _ ≤ K_vec * ‖q_m - q_f‖ + M_v * r^2 := add_le_add hlip hV_fl
    _ ≤ K_vec * (2 * U.graphBound * r^2) + M_v * r^2 :=
        add_le_add (mul_le_mul_of_nonneg_left hdiff hK) le_rfl
    _ = (M_v + 2 * K_vec * U.graphBound) * r^2 := by ring

/-- Oriented drift, branch containment, and inverse-branch return for ANY `mapOK` selection `m`
on `collar U.δ w ×ˢ Icc U.Llo U.Lhi`. Works uniformly on both attracting and repelling wings. -/
theorem collar_mapOK_oriented_drift {ρ : Radii} {n : ℕ} {J : Data ρ} {T : Table n}
    {U : Uniform} {φ : ℝ → ℝ} {m : Selection} {w : Wing}
    {d r h B_tab K_vec M_m L : ℝ}
    (valid : U.valid) (hstage : U.stageRegion = ball 0 d) (hgraph : U.graphRegion = ball 0 (d / 2))
    (_hr : 0 < r) (hh : 0 < h)
    (hT_ord : orderTwo T) (hB0 : 1 ≤ B_tab) (hK0 : 1 ≤ K_vec)
    (hrow : A06.RowBound T.1 B_tab) (hinv : A06.RowBound (inverseTable T).1 B_tab)
    (hwt : ∑ i, |T.2.1 i| ≤ B_tab)
    (hmap : mapOK U φ J T r h m)
    (hV_bd : ∀ u : Plane, ‖u‖ ≤ d → ‖vector J (r^2) (r^2 * L) u‖ ≤ K_vec)
    (hV_lip : ∀ u v : Plane, ‖u‖ ≤ d → ‖v‖ ≤ d →
      ‖vector J (r^2) (r^2 * L) u - vector J (r^2) (r^2 * L) v‖ ≤ K_vec * ‖u - v‖)
    (small_st : h * B_tab * K_vec ≤ 1 / 2) (stay_st : h * B_tab * K_vec ≤ d / 4)
    (h_drift_small : 2 * B_tab^2 * K_vec * h * M_m ≤ U.driftLo / 4)
    (_hMm0 : 0 ≤ M_m) (hlo_hi : U.driftLo ≤ U.driftHi)
    {x : ℝ} (hx : x ∈ collar U.δ w) (hL : L ∈ Icc U.Llo U.Lhi)
    (hVm : ‖vector J (r^2) (r^2 * L) (x, m.m w x L)‖ ≤ M_m * r^2) :
    let T_w := oriented T w
    let V := vector J (r^2) (r^2 * L)
    let q := (x, m.m w x L)
    (∃! out, branch T_w V U.stageRegion w.sign h q out) ∧
    (∃! pre, branch (inverseTable T_w) V U.stageRegion (-w.sign) h q pre) ∧
    (∀ out, branch T_w V U.stageRegion w.sign h q out →
      (U.driftLo / 2) * h * r^2 ≤ w.sign * (out.1 - x) ∧
      w.sign * (out.1 - x) ≤ 2 * U.driftHi * h * r^2 ∧
      (out.1 ∈ collar U.δ w → out = (out.1, m.m w out.1 L))) ∧
    (∀ pre, branch (inverseTable T_w) V U.stageRegion (-w.sign) h q pre →
      (U.driftLo / 2) * h * r^2 ≤ w.sign * (x - pre.1) ∧
      w.sign * (x - pre.1) ≤ 2 * U.driftHi * h * r^2 ∧
      (pre.1 ∈ collar U.δ w →
        pre = (pre.1, m.m w pre.1 L) ∧
        branch T_w V U.stageRegion w.sign h pre q)) := by
  dsimp only
  let V := vector J (r^2) (r^2 * L)
  let q : Plane := (x, m.m w x L)
  have hm_paste : m.paste U.δ w x L = m.m w x L := by dsimp [Selection.paste]; split_ifs; rfl
  have hm_paste_any (u : ℝ) (hu : u ∈ collar U.δ w) : m.paste U.δ w u L = m.m w u L := by
    dsimp [Selection.paste]; split_ifs; rfl
  have hq_d2 : ‖q‖ ≤ d / 2 := by
    have hmem := (hmap.1 w).2.1 x (Or.inl hx) L hL
    rw [hgraph, mem_ball_zero_iff] at hmem
    simpa [q, hm_paste] using hmem.le
  have hd : 0 < d := by
    have hmem := (hmap.1 w).2.1 x (Or.inl hx) L hL
    rw [hgraph, mem_ball_zero_iff] at hmem
    linarith [norm_nonneg (x, m.paste U.δ w x L), hmem]
  have hbox : AdmissionStageBox T V d h B_tab K_vec :=
    ⟨hd, hh.le, hB0, hK0, hrow, hinv, hwt, small_st, stay_st, hV_bd, hV_lip⟩
  have hmap_w := hmap.2 w x (Or.inl hx) L hL
  dsimp only at hmap_w
  rw [hm_paste] at hmap_w
  rcases hmap_w with ⟨hfwd_u, hbwd_u, hfwd_law, hbwd_law⟩
  obtain ⟨fwd, hfwd_br, hfwd_uniq⟩ := hfwd_u
  obtain ⟨bwd, hbwd_br, hbwd_uniq⟩ := hbwd_u
  have hfwd_dr := hfwd_law fwd hfwd_br
  have hK_nn : 0 ≤ K_vec := by linarith
  have hinv_wt : ∑ i, |(inverseTable T).2.1 i| ≤ B_tab := by
    have h_eq : (inverseTable T).2.1 = T.2.1 := rfl
    rw [h_eq]; exact hwt
  have h_fwd_err : ‖fwd - q - (1 * h) • V q‖ ≤ 2 * B_tab^2 * K_vec * (1 * h)^2 * ‖V q‖ :=
    continued_endpoint_error (hstage ▸ hfwd_br) hh.le hrow hwt hT_ord.2.1 hK_nn
      (by simpa [abs_of_pos hh] using small_st) hV_lip
  have h_bwd_err : ‖bwd - q - ((-1) * h) • V q‖ ≤ 2 * B_tab^2 * K_vec * ((-1) * h)^2 * ‖V q‖ :=
    continued_endpoint_error (hstage ▸ hbwd_br) hh.le hinv hinv_wt
      (by simpa [inverseTable] using hT_ord.2.1) hK_nn
      (by simpa [abs_of_pos hh] using small_st) hV_lip
  have h_err_bd : 2 * B_tab^2 * K_vec * h^2 * ‖V q‖ ≤ (U.driftLo / 4) * h * r^2 := by
    calc 2 * B_tab^2 * K_vec * h^2 * ‖V q‖
        ≤ 2 * B_tab^2 * K_vec * h^2 * (M_m * r^2) :=
          mul_le_mul_of_nonneg_left hVm (by positivity)
      _ = (2 * B_tab^2 * K_vec * h * M_m) * h * r^2 := by ring
      _ ≤ (U.driftLo / 4) * h * r^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_drift_small hh.le) (sq_nonneg r)
  have hfwd_1 : |fwd.1 - x - h * (V q).1| ≤ (U.driftLo / 4) * h * r^2 := by
    have h1 := (norm_fst_le _).trans h_fwd_err
    simpa [q, smul_eq_mul, one_mul] using h1.trans (by simpa [one_mul] using h_err_bd)
  have hbwd_1 : |(x - bwd.1) - h * (V q).1| ≤ (U.driftLo / 4) * h * r^2 := by
    have h1 := (norm_fst_le _).trans h_bwd_err
    have h1' : |bwd.1 - x - (-h * (V q).1)| ≤ (U.driftLo / 4) * h * r^2 := by
      simpa [q, smul_eq_mul] using h1.trans (by simpa using h_err_bd)
    rwa [show bwd.1 - x - (-h * (V q).1) = -((x - bwd.1) - h * (V q).1) by ring, abs_neg] at h1'
  have hVq_lo : (3 * U.driftLo / 4) * h * r^2 ≤ h * (V q).1 := by
    have h1 := (abs_le.mp hfwd_1).2
    linarith [hfwd_dr.1]
  have hVq_hi : h * (V q).1 ≤ (U.driftHi + U.driftLo / 4) * h * r^2 := by
    have h1 := (abs_le.mp hfwd_1).1
    linarith [hfwd_dr.2.1]
  have hbwd_lo : (U.driftLo / 2) * h * r^2 ≤ x - bwd.1 := by
    have h1 := (abs_le.mp hbwd_1).1
    linarith
  have hbwd_hi : x - bwd.1 ≤ 2 * U.driftHi * h * r^2 := by
    have h1 := (abs_le.mp hbwd_1).2
    have hr2 : 0 ≤ h * r^2 := mul_nonneg hh.le (sq_nonneg r)
    have hcoeff : U.driftHi + U.driftLo / 2 ≤ 2 * U.driftHi := by linarith [hlo_hi, valid.2.2.2.1]
    have hmul : (U.driftHi + U.driftLo / 2) * (h * r^2) ≤ (2 * U.driftHi) * (h * r^2) :=
      mul_le_mul_of_nonneg_right hcoeff hr2
    linarith [h1, hVq_hi, hmul]
  have hr2_nn : 0 ≤ h * r^2 := mul_nonneg hh.le (sq_nonneg r)
  have hlo_half : (U.driftLo / 2) * h * r^2 ≤ U.driftLo * h * r^2 := by
    nlinarith [valid.2.2.2.1, hr2_nn]
  have hhi_dbl : U.driftHi * h * r^2 ≤ 2 * U.driftHi * h * r^2 := by
    nlinarith [valid.2.2.2.2.1, hr2_nn]
  cases w with
  | attracting =>
    simp only [oriented, Wing.sign, one_mul]
    refine ⟨⟨fwd, hfwd_br, fun y hy => hfwd_uniq y hy⟩,
      ⟨bwd, hbwd_br, fun y hy => hbwd_uniq y hy⟩, ?_, ?_⟩
    · intro out hout
      have heq := hfwd_uniq out hout
      subst heq
      refine ⟨hlo_half.trans hfwd_dr.1, hfwd_dr.2.1.trans hhi_dbl, fun ho => ?_⟩
      simpa [hm_paste_any out.1 ho] using hfwd_dr.2.2 (Or.inl ho)
    · intro pre hpre
      have heq := hbwd_uniq pre hpre
      subst heq
      refine ⟨hbwd_lo, hbwd_hi, fun hp => ?_⟩
      have hpeq : pre = (pre.1, m.m .attracting pre.1 L) := by
        simpa [hm_paste_any pre.1 hp] using hbwd_law pre hpre (Or.inl hp)
      have hpre_d2 : ‖pre‖ ≤ d / 2 := by
        rw [hpeq]
        have hmem := (hmap.1 .attracting).2.1 pre.1 (Or.inl hp) L hL
        rw [hgraph, mem_ball_zero_iff] at hmem
        simpa [hm_paste_any pre.1 hp] using hmem.le
      have hrev := hbox.inverse.reverse hq_d2 hpre_d2 (by norm_num : |(-1 : ℝ)| = 1) (hstage ▸ hpre)
      rw [twice_inverse_eq, neg_neg, ← hstage] at hrev
      exact ⟨hpeq, hrev⟩
  | repelling =>
    simp only [oriented, Wing.sign, neg_one_mul, neg_neg]
    refine ⟨⟨bwd, hbwd_br, fun y hy => hbwd_uniq y hy⟩,
      ⟨fwd, ?_, fun y hy => ?_⟩, ?_, ?_⟩
    · rw [twice_inverse_eq]; exact hfwd_br
    · rw [twice_inverse_eq] at hy; exact hfwd_uniq y hy
    · intro out hout
      have heq := hbwd_uniq out hout
      subst heq
      refine ⟨by linarith [hbwd_lo], by linarith [hbwd_hi], fun ho => ?_⟩
      simpa [hm_paste_any out.1 ho] using hbwd_law out hout (Or.inl ho)
    · intro pre hpre
      rw [twice_inverse_eq] at hpre
      have heq := hfwd_uniq pre hpre
      subst heq
      refine ⟨by linarith [hlo_half, hfwd_dr.1], by linarith [hhi_dbl, hfwd_dr.2.1], fun hp => ?_⟩
      have hpeq : pre = (pre.1, m.m .repelling pre.1 L) := by
        simpa [hm_paste_any pre.1 hp] using hfwd_dr.2.2 (Or.inl hp)
      have hpre_d2 : ‖pre‖ ≤ d / 2 := by
        rw [hpeq]
        have hmem := (hmap.1 .repelling).2.1 pre.1 (Or.inl hp) L hL
        rw [hgraph, mem_ball_zero_iff] at hmem
        simpa [hm_paste_any pre.1 hp] using hmem.le
      have hrev := hbox.reverse hq_d2 hpre_d2 (by norm_num : |(1 : ℝ)| = 1) (hstage ▸ hpre)
      rw [← hstage] at hrev
      exact ⟨hpeq, hrev⟩

end OrientedDrift

section OneStepContraction

/-- Explicit auxiliary contraction budget threshold for `(r, h)`. -/
def collarContractCheck (δ K B_tab H P_φ B_gr B_res U_driftHi r : ℝ) : Prop :=
  let P_c := P_φ + B_gr + H^2 * B_res
  let C_init := 2 * B_gr + H^2 * B_res
  let D_dx := 2 * K + 6 * B_tab^2 * K^2 * H + 4 * B_tab * K * C_init
  let C_damp := (1 + P_φ + B_gr) * K
  let C_0 := 6 * B_tab^2 * K^2 * (1 + P_c) + K * H * B_res * (2 + P_c)
  let _C_1 := (1 + P_c) * (4 * B_tab * K) + P_c * D_dx^2 * H +
    (P_φ + B_gr) * (2 * U_driftHi) * K / max 1 C_init
  H * C_damp ≤ 1 / 2 ∧
  H * C_0 + C_init * r^2 * ((1 + P_c) * (4 * B_tab * K) + P_c * D_dx^2 * H) +
    (P_φ + B_gr) * (2 * U_driftHi) * K * r^2 ≤ δ / 4

private theorem collarDampingCoeff_le_bound {ρ : Radii} {J : Data ρ} {U : Uniform}
    {φ : ℝ → ℝ} {Sf : Wing → Plane → ℝ} {flow : Selection} {w : Wing}
    {d K P_φ r L x : ℝ}
    (valid : U.valid) (hd : 0 < d) (hK : 1 ≤ K) (hr0 : 0 < r) (hr1 : r ≤ 1) (hP0 : 0 ≤ P_φ)
    (hflow : flowOK U φ J r flow)
    (hSm_eq : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi, flow.m w u μ = φ u + r^2 * Sf w (u, μ))
    (hφ_reg : ∀ u ∈ collar U.δ w, ContDiffAt ℝ 4 φ u ∧ |deriv φ u| ≤ P_φ ∧ |iteratedDeriv 2 φ u| ≤ P_φ)
    (hSf_reg : ContDiffAt ℝ 1 (Sf w) (x, L))
    (hVamb_reg : ContDiffAt ℝ 2 (Vamb J r) ((x, φ x + r^2 * Sf w (x, L)), r^2 * L))
    (hjet_V : ∀ u : Plane, ‖u‖ ≤ d → JetBound (𝕜 := ℝ) 4 K (vector J (r^2) (r^2 * L)) u)
    (hq0_room : ‖(x, flow.m w x L)‖ ≤ 3 * d / 8)
    (hx : x ∈ collar U.δ w) (hL : L ∈ Icc U.Llo U.Lhi) :
    collarDampingCoeff J φ (Sf w) w r (x, L) ≤ (1 + P_φ + U.graphBound) * K := by
  let V := vector J (r^2) (r^2 * L)
  let I_w := collar U.δ w ∪ bridge U.δ w
  let m0 := fun u => flow.paste U.δ w u L
  let q₀' : Plane := (x, flow.m w x L)
  have hm0x : m0 x = flow.m w x L := by dsimp [m0, Selection.paste]; split_ifs; rfl
  have hPB0 : 0 ≤ P_φ + U.graphBound := by linarith [valid.2.2.1]
  have hK0 : 0 ≤ K := by linarith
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
  obtain ⟨hg_reg, hg_d1, _⟩ := paste_first_deriv_lip_of_admittedGraphs valid (by decide : 2 ≤ 4)
    hr0 hr1 valid.2.2.1.le hP0 hflow.1 hφ_on hφ1 hφ2 hL
  have h_slope_x : derivWithin m0 I_w x = collarGraphSlope φ (Sf w) r (x, L) := by
    have hIc_uni := collar_uniqueDiff valid w
    have hgm_eq : ∀ u ∈ collar U.δ w, m0 u = φ u + r^2 * Sf w (u, L) := fun u hu => by
      dsimp [m0, Selection.paste]; split_ifs; exact hSm_eq u hu L hL
    have hd_sub : derivWithin m0 I_w x = derivWithin m0 (collar U.δ w) x :=
      (((hg_reg.differentiableOn (by decide) x (Or.inl hx)).hasDerivWithinAt.mono
        subset_union_left).derivWithin (hIc_uni x hx)).symm
    rw [hd_sub, derivWithin_congr hgm_eq (hgm_eq x hx)]
    have hSf1 : HasDerivAt (fun u => Sf w (u, L)) (fderiv ℝ (Sf w) (x, L) (1, 0)) x :=
      (hSf_reg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x L))
    have hφ1' : HasDerivAt φ (deriv φ x) x := ((hφ_reg x hx).1.differentiableAt (by decide)).hasDerivAt
    exact (hφ1'.add (hSf1.const_mul (r^2))).hasDerivWithinAt.derivWithin (hIc_uni x hx)
  have hvd_eq : collarVerticalDeriv J φ (Sf w) r (x, L) = fderiv ℝ V q₀' (0, 1) := by
    have df := (hVamb_reg.differentiableAt (by decide)).hasFDerivAt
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
  have hDf_bd_q0 : ‖fderiv ℝ V q₀' (0, 1)‖ ≤ K := by
    have h01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have hfd : ‖fderiv ℝ V q₀'‖ ≤ K := by
      rw [← norm_iteratedFDeriv_one]
      exact (hjet_V q₀' (hq0_room.trans (by linarith [hd]))).2 1 (by decide)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by
      calc ‖fderiv ℝ V q₀'‖ * ‖((0 : ℝ), (1 : ℝ))‖ ≤ K * 1 := mul_le_mul hfd h01 (norm_nonneg _) hK0
        _ = K := mul_one _)
  have hsign1 : |w.sign| = 1 := by cases w <;> simp [Wing.sign]
  dsimp [collarDampingCoeff]
  rw [← h_slope_x, hvd_eq]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, hsign1, one_mul]
  calc |derivWithin m0 I_w x * (fderiv ℝ V q₀' (0, 1)).1 - (fderiv ℝ V q₀' (0, 1)).2|
      ≤ |derivWithin m0 I_w x| * |(fderiv ℝ V q₀' (0, 1)).1| + |(fderiv ℝ V q₀' (0, 1)).2| := by
        simpa [abs_mul] using abs_sub (derivWithin m0 I_w x * (fderiv ℝ V q₀' (0, 1)).1) (fderiv ℝ V q₀' (0, 1)).2
    _ ≤ (P_φ + U.graphBound) * K + K :=
        add_le_add (mul_le_mul (hg_d1 x (Or.inl hx)) ((norm_fst_le _).trans hDf_bd_q0) (abs_nonneg _) hPB0)
          ((norm_snd_le _).trans hDf_bd_q0)
    _ = (1 + P_φ + U.graphBound) * K := by ring

set_option maxHeartbeats 800000 in
/-- One-step contraction along the physical RK collar branch for ANY `mapOK` selection `m`,
measured against the `h^2 r^4 collarJet`-corrected flow graph. -/
theorem collar_mapOK_one_step_contraction {ρ : Radii} {n₀ n : ℕ} {J : Data ρ}
    {T₀ : Table n₀} {T : Table n} {U : Uniform} {φ : ℝ → ℝ}
    {Sf : Wing → Plane → ℝ} {flow m : Selection} {collarJet : Wing → Graph}
    {w : Wing} {d K B_tab H M_v M_vv P_φ A_cub B_res r h L : ℝ}
    (valid : U.valid) (hstage : U.stageRegion = ball 0 d) (hgraph : U.graphRegion = ball 0 (d / 2))
    (hd : 0 < d) (hK : 1 ≤ K) (hBt1 : 1 ≤ B_tab) (hH : 0 < H) (hH1 : H ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hh : h ∈ Ioc 0 H)
    (hMv0 : 0 ≤ M_v) (hMvv0 : 0 ≤ M_vv) (hP0 : 0 ≤ P_φ) (hAc0 : 0 ≤ A_cub) (hBr0 : 0 ≤ B_res)
    (_hT₀_ord : orderTwo T₀) (hT_ord : orderTwo T)
    (hrow : A06.RowBound T.1 B_tab) (hinv : A06.RowBound (inverseTable T).1 B_tab)
    (hwt : ∑ i, |T.2.1 i| ≤ B_tab)
    (halpha : Cubic.alpha (oriented T w) = Cubic.alpha T₀)
    (hbeta : Cubic.beta (oriented T w) = Cubic.beta T₀)
    (hflow : flowOK U φ J r flow) (hmap : mapOK U φ J T r h m)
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
    (hU_eq : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi, collarJet w u μ = U_corr (u, μ))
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
    {out_m : Plane} (hout_m : branch (oriented T w) (vector J (r^2) (r^2 * L)) U.stageRegion w.sign h (x, m.m w x L) out_m)
    (hout_in : out_m.1 ∈ collar U.δ w) :
    |collarError flow m collarJet r h w out_m.1 L| ≤
      (1 - (U.δ / 4) * h) * |collarError flow m collarJet r h w x L| +
      collarCorrDefectBound K B_tab H M_v M_vv P_φ U.graphBound U.driftHi A_cub B_res * h^4 * r^4 := by
  let V := vector J (r^2) (r^2 * L)
  let T_w := oriented T w
  let I_w := collar U.δ w ∪ bridge U.δ w
  let m0 := fun u => flow.paste U.δ w u L
  let m_corr := fun u => m0 u + h^2 * r^4 * U_corr (u, L)
  let q₀' : Plane := (x, flow.m w x L)
  let q₁ : Plane := (x, m_corr x)
  let q_m : Plane := (x, m.m w x L)
  have hm0x : m0 x = flow.m w x L := by dsimp [m0, Selection.paste]; split_ifs; rfl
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
  have hr2_le1 : r^2 ≤ 1 := pow_le_one₀ hr0.le hr1
  have hr4_le1 : r^4 ≤ 1 := pow_le_one₀ hr0.le hr1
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
  have hqm_norm : ‖q_m‖ ≤ d / 2 := by
    have hmem := (hmap.1 w).2.1 x (Or.inl hx) L hL
    have hm_paste : m.paste U.δ w x L = m.m w x L := by dsimp [Selection.paste]; split_ifs; rfl
    rw [hgraph, mem_ball_zero_iff] at hmem
    simpa [q_m, hm_paste] using hmem.le
  have hout_m_eq : out_m = (out_m.1, m.m w out_m.1 L) := by
    have hm_w := hmap.2 w x (Or.inl hx) L hL
    have hm_paste : m.paste U.δ w x L = m.m w x L := by dsimp [Selection.paste]; split_ifs; rfl
    have hm_out : m.paste U.δ w out_m.1 L = m.m w out_m.1 L := by dsimp [Selection.paste]; split_ifs; rfl
    dsimp only at hm_w
    rw [hm_paste] at hm_w
    cases w with
    | attracting =>
      have hout_law := hm_w.2.2.1 out_m hout_m
      simpa [hm_out] using hout_law.2.2 (Or.inl hout_in)
    | repelling =>
      have hout_law := hm_w.2.2.2 out_m hout_m
      simpa [hm_out] using hout_law (Or.inl hout_in)
  have hout_m_snd : out_m.2 = m.m w out_m.1 L := congrArg Prod.snd hout_m_eq
  let err_x : ℝ := collarError flow m collarJet r h w x L
  let err_out : ℝ := collarError flow m collarJet r h w out_m.1 L
  have herr_x_eq : err_x = m.m w x L - m_corr x := by
    dsimp [err_x, collarError, m_corr]
    rw [hm0x, hU_eq x hx L hL]
    ring
  have herr_out_eq : err_out = out_m.2 - m_corr out_m.1 := by
    dsimp [err_out, collarError, m_corr]
    have hm0_out : m0 out_m.1 = flow.m w out_m.1 L := by
      dsimp [m0, Selection.paste]; split_ifs; rfl
    rw [hout_m_snd, hm0_out, hU_eq out_m.1 hout_in L hL]
    ring
  let C_init : ℝ := 2 * U.graphBound + H^2 * B_res
  have hCinit0 : 0 ≤ C_init := by dsimp [C_init]; positivity [valid.2.2.1]
  have herr_x_init : |err_x| ≤ C_init * r^2 := by
    have hdiff_m : |m.m w x L - flow.m w x L| ≤ 2 * U.graphBound * r^2 :=
      mapOK_graph_diff_le hflow.1 hmap.1 hx hL
    have hU_t : |h^2 * r^4 * collarJet w x L| ≤ H^2 * B_res * r^2 := by
      rw [hU_eq x hx L hL, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^2 * r^4)]
      have hr42 : r^4 ≤ r^2 := by
        calc r^4 = r^2 * r^2 := by ring
          _ ≤ 1 * r^2 := mul_le_mul_of_nonneg_right hr2_le1 (sq_nonneg r)
          _ = r^2 := one_mul _
      calc h^2 * r^4 * |U_corr (x, L)| ≤ H^2 * r^2 * B_res :=
            mul_le_mul (mul_le_mul hh2_H2 hr42 (by positivity) (by positivity)) hU_bd_x (abs_nonneg _) (by positivity)
        _ = H^2 * B_res * r^2 := by ring
    have heq : err_x = (m.m w x L - flow.m w x L) - h^2 * r^4 * collarJet w x L := rfl
    rw [heq]
    exact (abs_sub _ _).trans (by dsimp [C_init]; linarith)
  have hK0 : 0 ≤ K := by linarith
  have hBt0 : 0 ≤ B_tab := by linarith
  obtain ⟨s₁⟩ := stage_path T_w V hd (by linarith : 0 ≤ 2 * H) hBt1 hK hT_w_row
    small_st stay hV_bd hV_lip q₁ hq1_norm
  obtain ⟨s_m⟩ := stage_path T_w V hd (by linarith : 0 ≤ 2 * H) hBt1 hK hT_w_row
    small_st stay hV_bd hV_lip q_m hqm_norm
  have hsign1 : |w.sign| = 1 := by cases w <;> simp [Wing.sign]
  have h_2H : h ≤ 2 * H := hh.2.trans (by linarith [hH])
  have hout₁_eq : out₁ = s₁.out (w.sign * h) := (s₁.branch_iff hsign1 hh.1.le h_2H out₁).mp (hstage ▸ hout₁_br)
  have houtm_eq : out_m = s_m.out (w.sign * h) := (s_m.branch_iff hsign1 hh.1.le h_2H out_m).mp (hstage ▸ hout_m)
  let τ : ℝ := w.sign * h
  have hτ_abs : |τ| = h := by cases w <;> simp [τ, Wing.sign, abs_of_pos hh.1]
  have hτ_mem : τ ∈ Icc (-H) H := abs_le.mp (by rw [hτ_abs]; exact hh.2)
  -- bound `|out₁.1 - x| ≤ 2 * U.driftHi * h * r^2`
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
      have h01 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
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
  -- Perturbation comparison between `s₁` and `s_m`
  have hpert := real_stage_vertical_perturbation hT_w_ord hd hK hBt1 hH hT_w_row hT_w_wt
    (hreg_V L hL) (hjet_V L hL) small_st hq1_norm s₁ s_m hτ_mem
  have hpert_out := hpert.2.2
  rw [← hout₁_eq, ← houtm_eq, hτ_abs] at hpert_out
  have hqm1 : q_m - q₁ = err_x • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [q_m, q₁, herr_x_eq]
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
  -- Regularity & derivative/Lipschitz bounds on `m0` and `m_corr` over `I_w`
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
  -- Algebraic identity for `err_out`
  have hsign2 : w.sign * w.sign = 1 := by cases w <;> simp [Wing.sign]
  have herr_decomp : err_out =
      (1 - h * collarDampingCoeff J φ (Sf w) w r (x, L)) * err_x +
      (out₁.2 - m_corr out₁.1) +
      ((out_m.2 - out₁.2 - err_x) - τ * (err_x * (fderiv ℝ V q₁ (0, 1)).2)) +
      τ * err_x * (fderiv ℝ V q₁ (0, 1) - fderiv ℝ V q₀' (0, 1)).2 -
      derivWithin m_corr I_w out₁.1 * ((out_m.1 - out₁.1) - τ * (err_x * (fderiv ℝ V q₁ (0, 1)).1)) -
      derivWithin m_corr I_w out₁.1 * (τ * err_x * (fderiv ℝ V q₁ (0, 1) - fderiv ℝ V q₀' (0, 1)).1) -
      (derivWithin m_corr I_w out₁.1 - derivWithin m0 I_w x) * (τ * err_x * (fderiv ℝ V q₀' (0, 1)).1) -
      (m_corr out_m.1 - m_corr out₁.1 - derivWithin m_corr I_w out₁.1 * (out_m.1 - out₁.1)) := by
    rw [herr_out_eq, hdamp_eq]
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
  -- Individual bounds on all remainder terms
  have ht0 : |1 - h * collarDampingCoeff J φ (Sf w) w r (x, L)| * |err_x| ≤
      (1 - (U.δ / 2) * h) * |err_x| := by
    rw [abs_of_nonneg hcontract_factor_pos]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_left hdamp_x hh.1.le) 1 |>.trans_eq (by ring)) (abs_nonneg _)
  have ht1 : |out₁.2 - m_corr out₁.1| ≤
      collarCorrDefectBound K B_tab H M_v M_vv P_φ U.graphBound U.driftHi A_cub B_res * h^4 * r^4 := hdef1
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
          add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh2_le (by positivity [hBt0, hK0])) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hsq_le (by positivity [hBt0, hK0, hh.1.le]))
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
    have h6c0 : 0 ≤ 6 * B_tab^2 * K^2 := by positivity [hBt0, hK0]
    have h4c0 : 0 ≤ 4 * B_tab * K * h := by positivity [hBt0, hK0, hh.1.le]
    have hsub : |(out_m.1 - out₁.1) - τ * (err_x * (fderiv ℝ V q₁ (0, 1)).1)| ≤
        (6 * B_tab^2 * K^2 * H + 4 * B_tab * K * C_init * r^2) * h * |err_x| := by
      calc |(out_m.1 - out₁.1) - τ * (err_x * (fderiv ℝ V q₁ (0, 1)).1)|
          ≤ 6 * B_tab^2 * K^2 * h^2 * |err_x| + 4 * B_tab * K * h * |err_x|^2 := h1
        _ ≤ 6 * B_tab^2 * K^2 * (H * h) * |err_x| + 4 * B_tab * K * h * (C_init * r^2 * |err_x|) :=
            add_le_add
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh2_le h6c0) (abs_nonneg _))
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
  -- Combine all remainder terms using `collarContractCheck`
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
  change |err_out| ≤ _
  linarith [htri_all, ht1, hcomb]

end OneStepContraction

section FirstEntryChain

/-- Existence of a finite physical backward orbit from any point `x ∈ collar U.δ w` back to
the first-entry strip `collarFirstEntry U w r h` (whose single outward preimage exits `collar U.δ w`). -/
theorem collar_mapOK_first_entry_chain {ρ : Radii} {n : ℕ} {J : Data ρ} {T : Table n}
    {U : Uniform} {φ : ℝ → ℝ} {m : Selection} {w : Wing}
    {d r h B_tab K_vec M_m L : ℝ}
    (valid : U.valid) (hstage : U.stageRegion = ball 0 d) (hgraph : U.graphRegion = ball 0 (d / 2))
    (hr : 0 < r) (hh : 0 < h)
    (hT_ord : orderTwo T) (hB0 : 1 ≤ B_tab) (hK0 : 1 ≤ K_vec)
    (hrow : A06.RowBound T.1 B_tab) (hinv : A06.RowBound (inverseTable T).1 B_tab)
    (hwt : ∑ i, |T.2.1 i| ≤ B_tab)
    (hmap : mapOK U φ J T r h m)
    (hV_bd : ∀ u : Plane, ‖u‖ ≤ d → ‖vector J (r^2) (r^2 * L) u‖ ≤ K_vec)
    (hV_lip : ∀ u v : Plane, ‖u‖ ≤ d → ‖v‖ ≤ d →
      ‖vector J (r^2) (r^2 * L) u - vector J (r^2) (r^2 * L) v‖ ≤ K_vec * ‖u - v‖)
    (small_st : h * B_tab * K_vec ≤ 1 / 2) (stay_st : h * B_tab * K_vec ≤ d / 4)
    (h_drift_small : 2 * B_tab^2 * K_vec * h * M_m ≤ U.driftLo / 4)
    (hMm0 : 0 ≤ M_m) (hlo_hi : U.driftLo ≤ U.driftHi)
    (hL : L ∈ Icc U.Llo U.Lhi)
    (hVm : ∀ u ∈ collar U.δ w, ‖vector J (r^2) (r^2 * L) (u, m.m w u L)‖ ≤ M_m * r^2)
    {x : ℝ} (hx : x ∈ collar U.δ w) :
    ∃ (k : ℕ) (orb : Fin (k + 1) → ℝ),
      orb 0 ∈ collarFirstEntry U w r h ∧
      orb ⟨k, Nat.lt_succ_self k⟩ = x ∧
      (∀ i : Fin (k + 1), orb i ∈ collar U.δ w) ∧
      (∀ i : Fin k,
        branch (oriented T w) (vector J (r^2) (r^2 * L)) U.stageRegion w.sign h
          (orb i.castSucc, m.m w (orb i.castSucc) L) (orb i.succ, m.m w (orb i.succ) L)) ∧
      collarOuterDist U.δ w x - 2 * U.driftHi * h * r^2 ≤ (k : ℝ) * (2 * U.driftHi * h * r^2) := by
  let d_step : ℝ := (U.driftLo / 2) * h * r^2
  have hd_pos : 0 < d_step := mul_pos (mul_pos (half_pos valid.2.2.2.1) hh) (sq_pos_of_pos hr)
  suffices hmain : ∀ N : ℕ, ∀ u ∈ collar U.δ w,
      collarOuterDist U.δ w u < ((N : ℝ) + 1) * d_step →
      ∃ (k : ℕ) (orb : Fin (k + 1) → ℝ),
        orb 0 ∈ collarFirstEntry U w r h ∧
        orb ⟨k, Nat.lt_succ_self k⟩ = u ∧
        (∀ i : Fin (k + 1), orb i ∈ collar U.δ w) ∧
        (∀ i : Fin k,
          branch (oriented T w) (vector J (r^2) (r^2 * L)) U.stageRegion w.sign h
            (orb i.castSucc, m.m w (orb i.castSucc) L) (orb i.succ, m.m w (orb i.succ) L)) ∧
        collarOuterDist U.δ w u - 2 * U.driftHi * h * r^2 ≤ (k : ℝ) * (2 * U.driftHi * h * r^2) by
    obtain ⟨N, hN⟩ := exists_nat_gt (collarOuterDist U.δ w x / d_step)
    have hN' : collarOuterDist U.δ w x < ((N : ℝ) + 1) * d_step := by
      have h1 : collarOuterDist U.δ w x < (N : ℝ) * d_step := (div_lt_iff₀ hd_pos).mp hN
      linarith [hd_pos]
    exact hmain N x hx hN'
  intro N
  induction N with
  | zero =>
    intro u hu hu_le
    obtain ⟨_, hpre_u, _, hpre_law⟩ := collar_mapOK_oriented_drift valid hstage hgraph
      hr hh hT_ord hB0 hK0 hrow hinv hwt hmap hV_bd hV_lip small_st stay_st h_drift_small
      hMm0 hlo_hi hu hL (hVm u hu)
    obtain ⟨pre, hpre_br, _⟩ := hpre_u
    have hpre_dr := hpre_law pre hpre_br
    by_cases hpre_in : pre.1 ∈ collar U.δ w
    · exfalso
      have hdec := (outerDist_step_of_drift hu hd_pos hpre_dr.1).1
      have hnn := (collarOuterDist_nonneg valid.1 hpre_in).1
      have hu_lt : collarOuterDist U.δ w u < d_step := by simpa using hu_le
      linarith
    · have hlt := (outerDist_step_of_drift hu hd_pos hpre_dr.1).2 hpre_in
      have hdiff : collarOuterDist U.δ w pre.1 = collarOuterDist U.δ w u - w.sign * (u - pre.1) := by
        cases w <;> simp only [collarOuterDist, outerCollarEnd, Wing.sign] <;> ring
      have hfirst : u ∈ collarFirstEntry U w r h :=
        ⟨hu, by linarith [hpre_dr.2.1]⟩
      refine ⟨0, fun _ => u, hfirst, rfl, fun _ => hu, fun i => Fin.elim0 i, ?_⟩
      simp [hfirst.2]
  | succ N ih =>
    intro u hu hu_le
    obtain ⟨_, hpre_u, _, hpre_law⟩ := collar_mapOK_oriented_drift valid hstage hgraph
      hr hh hT_ord hB0 hK0 hrow hinv hwt hmap hV_bd hV_lip small_st stay_st h_drift_small
      hMm0 hlo_hi hu hL (hVm u hu)
    obtain ⟨pre, hpre_br, _⟩ := hpre_u
    have hpre_dr := hpre_law pre hpre_br
    by_cases hpre_in : pre.1 ∈ collar U.δ w
    · have hdec := (outerDist_step_of_drift hu hd_pos hpre_dr.1).1
      have hpre_le : collarOuterDist U.δ w pre.1 < ((N : ℝ) + 1) * d_step := by
        have hcast : ((N.succ : ℕ) : ℝ) + 1 = (N : ℝ) + 1 + 1 := by push_cast; ring
        rw [hcast] at hu_le
        linarith
      obtain ⟨k, orb, h0, hlast, hin, hbr, hdist⟩ := ih pre.1 hpre_in hpre_le
      obtain ⟨hpre_eq, hrev⟩ := hpre_dr.2.2 hpre_in
      let orb' : Fin (k + 1 + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) orb u
      refine ⟨k + 1, orb', ?_, ?_, ?_, ?_, ?_⟩
      · simpa [orb', Fin.snoc_castSucc] using h0
      · have hidx : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 1 + 1)) = Fin.last (k + 1) := rfl
        rw [hidx]
        dsimp [orb']
        exact Fin.snoc_last (α := fun _ => ℝ) u orb
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · dsimp [orb']
          rw [Fin.snoc_last (α := fun _ => ℝ) u orb]
          exact hu
        · dsimp [orb']
          rw [Fin.snoc_castSucc (α := fun _ => ℝ) u orb j]
          exact hin j
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have h1 : orb' (Fin.last k).castSucc = orb ⟨k, Nat.lt_succ_self k⟩ := by
            dsimp [orb']
            rw [Fin.snoc_castSucc (α := fun _ => ℝ) u orb (Fin.last k)]
            rfl
          have h2 : orb' (Fin.last k).succ = u := by
            change orb' (Fin.last (k + 1)) = u
            dsimp [orb']
            exact Fin.snoc_last (α := fun _ => ℝ) u orb
          rw [h1, h2, hlast, ← hpre_eq]
          exact hrev
        · have h1 : orb' j.castSucc.castSucc = orb j.castSucc := by
            dsimp [orb']
            exact Fin.snoc_castSucc (α := fun _ => ℝ) u orb j.castSucc
          have h2 : orb' j.castSucc.succ = orb j.succ := by
            have hidx : j.castSucc.succ = j.succ.castSucc := by ext; simp
            rw [hidx]
            dsimp [orb']
            exact Fin.snoc_castSucc (α := fun _ => ℝ) u orb j.succ
          rw [h1, h2]
          exact hbr j
      · have hdiff : collarOuterDist U.δ w u = collarOuterDist U.δ w pre.1 + w.sign * (u - pre.1) := by
          cases w <;> simp only [collarOuterDist, outerCollarEnd, Wing.sign] <;> ring
        have hstep_le : w.sign * (u - pre.1) ≤ 2 * U.driftHi * h * r^2 := hpre_dr.2.1
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith
    · have hlt := (outerDist_step_of_drift hu hd_pos hpre_dr.1).2 hpre_in
      have hdiff : collarOuterDist U.δ w pre.1 = collarOuterDist U.δ w u - w.sign * (u - pre.1) := by
        cases w <;> simp only [collarOuterDist, outerCollarEnd, Wing.sign] <;> ring
      have hfirst : u ∈ collarFirstEntry U w r h :=
        ⟨hu, by linarith [hpre_dr.2.1]⟩
      refine ⟨0, fun _ => u, hfirst, rfl, fun _ => hu, fun i => Fin.elim0 i, ?_⟩
      simp [hfirst.2]

end FirstEntryChain

section FirstEntryPropagation

private theorem linear_contraction_unroll {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b)
    {k : ℕ} {e : Fin (k + 1) → ℝ} (_he0 : ∀ i, 0 ≤ e i)
    (hstep : ∀ i : Fin k, e i.succ ≤ a * e i.castSucc + b) :
    e ⟨k, Nat.lt_succ_self k⟩ ≤ a^k * e 0 + b / (1 - a) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hind : ∀ j : ℕ, (hj : j ≤ k) →
      e ⟨j, Nat.lt_succ_of_le hj⟩ ≤ a^j * e 0 + b * (∑ m ∈ Finset.range j, a^m) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_le : j ≤ k := Nat.le_of_succ_le hj
      have h_prev := ih hj_le
      have h_i := hstep ⟨j, hj⟩
      have h_step' : e ⟨j + 1, Nat.lt_succ_of_le hj⟩ ≤ a * e ⟨j, Nat.lt_succ_of_le hj_le⟩ + b := h_i
      calc e ⟨j + 1, Nat.lt_succ_of_le hj⟩
          ≤ a * e ⟨j, Nat.lt_succ_of_le hj_le⟩ + b := h_step'
        _ ≤ a * (a^j * e 0 + b * (∑ m ∈ Finset.range j, a^m)) + b :=
            add_le_add (mul_le_mul_of_nonneg_left h_prev ha0) le_rfl
        _ = a^(j + 1) * e 0 + b * (1 + a * ∑ m ∈ Finset.range j, a^m) := by ring
        _ = a^(j + 1) * e 0 + b * (∑ m ∈ Finset.range (j + 1), a^m) := by
            rw [Finset.sum_range_succ']
            simp only [pow_zero]
            have hsum : ∑ i ∈ Finset.range j, a^(i + 1) = a * ∑ m ∈ Finset.range j, a^m := by
              simp_rw [pow_succ', ← Finset.mul_sum]
            rw [hsum]
            ring
  have h_top := hind k le_rfl
  have h_geom : ∑ m ∈ Finset.range k, a^m ≤ 1 / (1 - a) := by
    have hmul : (∑ m ∈ Finset.range k, a^m) * (1 - a) = 1 - a^k := by
      rw [← neg_sub a 1, mul_neg, geom_sum_mul, neg_sub]
    have hpow0 : 0 ≤ a^k := pow_nonneg ha0 k
    rw [le_div_iff₀ h1a, hmul]
    linarith
  have hb_geom : b * (∑ m ∈ Finset.range k, a^m) ≤ b / (1 - a) := by
    calc b * (∑ m ∈ Finset.range k, a^m) ≤ b * (1 / (1 - a)) := mul_le_mul_of_nonneg_left h_geom hb0
      _ = b / (1 - a) := by ring
  linarith [h_top]

/-- Both consequences of physical first-entry propagation for ANY `mapOK` selection `m`:
1. Geometric discrete bound `|collarError ... x L| ≤ (1 - γ * h)^k * |collarError ... (orb 0) L| + (C_corr / γ) * h^3 * r^4`
2. First-entry compatibility `⇒ O(h^3 r^4)` uniformly on `collar U.δ w`
3. Unconditional interior exponential decay `C_init * r^2 * exp(-c_dec * max 0 (dist - 2*driftHi*h*r^2) / r^2) + (C_corr / γ) * h^3 * r^4`. -/
theorem collar_mapOK_first_entry_propagation {ρ : Radii} {n₀ n : ℕ} {J : Data ρ}
    {T₀ : Table n₀} {T : Table n} {U : Uniform} {φ : ℝ → ℝ}
    {Sf : Wing → Plane → ℝ} {flow m : Selection} {collarJet : Wing → Graph}
    {w : Wing} {d K B_tab H M_v M_vv P_φ A_cub B_res r h L : ℝ}
    (valid : U.valid) (hstage : U.stageRegion = ball 0 d) (hgraph : U.graphRegion = ball 0 (d / 2))
    (hd : 0 < d) (hK : 1 ≤ K) (hBt1 : 1 ≤ B_tab) (hH : 0 < H) (hH1 : H ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hh : h ∈ Ioc 0 H)
    (hMv0 : 0 ≤ M_v) (hMvv0 : 0 ≤ M_vv) (hP0 : 0 ≤ P_φ) (hAc0 : 0 ≤ A_cub) (hBr0 : 0 ≤ B_res)
    (_hT₀_ord : orderTwo T₀) (hT_ord : orderTwo T)
    (hrow : A06.RowBound T.1 B_tab) (hinv : A06.RowBound (inverseTable T).1 B_tab)
    (hwt : ∑ i, |T.2.1 i| ≤ B_tab)
    (halpha : Cubic.alpha (oriented T w) = Cubic.alpha T₀)
    (hbeta : Cubic.beta (oriented T w) = Cubic.beta T₀)
    (hflow : flowOK U φ J r flow) (hmap : mapOK U φ J T r h m)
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
    (hU_eq : ∀ u ∈ collar U.δ w, ∀ μ ∈ Icc U.Llo U.Lhi, collarJet w u μ = U_corr (u, μ))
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
    (h_drift_small : 2 * B_tab^2 * K * H * (M_v + 2 * K * U.graphBound) ≤ U.driftLo / 4)
    (hcontract_small : collarContractCheck U.δ K B_tab H P_φ U.graphBound B_res U.driftHi r)
    (hL : L ∈ Icc U.Llo U.Lhi) {x : ℝ} (hx : x ∈ collar U.δ w) :
    let γ := U.δ / 4
    let C_corr := collarCorrDefectBound K B_tab H M_v M_vv P_φ U.graphBound U.driftHi A_cub B_res
    let C_init := 2 * U.graphBound + H^2 * B_res
    let c_dec := γ / (2 * U.driftHi)
    (∃ k : ℕ, ∃ x₀ ∈ collarFirstEntry U w r h,
      collarOuterDist U.δ w x - 2 * U.driftHi * h * r^2 ≤ (k : ℝ) * (2 * U.driftHi * h * r^2) ∧
      |collarError flow m collarJet r h w x L| ≤
        (1 - γ * h)^k * |collarError flow m collarJet r h w x₀ L| + (C_corr / γ) * h^3 * r^4) ∧
    (∀ B_entry : ℝ, 0 ≤ B_entry →
      (∀ x₀ ∈ collarFirstEntry U w r h, |collarError flow m collarJet r h w x₀ L| ≤ B_entry * h^3 * r^4) →
      |collarError flow m collarJet r h w x L| ≤ (B_entry + C_corr / γ) * h^3 * r^4) ∧
    |collarError flow m collarJet r h w x L| ≤
      C_init * r^2 * Real.exp (-c_dec * max 0 (collarOuterDist U.δ w x - 2 * U.driftHi * h * r^2) / r^2) +
        (C_corr / γ) * h^3 * r^4 := by
  let γ := U.δ / 4
  let C_corr := collarCorrDefectBound K B_tab H M_v M_vv P_φ U.graphBound U.driftHi A_cub B_res
  let C_init := 2 * U.graphBound + H^2 * B_res
  let c_dec := γ / (2 * U.driftHi)
  let M_m := M_v + 2 * K * U.graphBound
  have hK0 : 0 ≤ K := by linarith
  have hMm0 : 0 ≤ M_m := by dsimp [M_m]; positivity [valid.2.2.1]
  have hV_bd : ∀ u : Plane, ‖u‖ ≤ d → ‖vector J (r^2) (r^2 * L) u‖ ≤ K := fun u hu => by
    simpa only [norm_iteratedFDeriv_zero] using (hjet_V L hL u hu).2 0 (by decide)
  have hV_lip : ∀ u v : Plane, ‖u‖ ≤ d → ‖v‖ ≤ d →
      ‖vector J (r^2) (r^2 * L) u - vector J (r^2) (r^2 * L) v‖ ≤ K * ‖u - v‖ := fun u v hu hv => by
    have hconv : Convex ℝ (closedBall (0 : Plane) d) := convex_closedBall 0 d
    exact hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hreg_V L hL z (mem_closedBall_zero_iff.mp hz)).differentiableAt (by decide))
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact (hjet_V L hL z (mem_closedBall_zero_iff.mp hz)).2 1 (by decide))
      (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
  have hVm : ∀ u ∈ collar U.δ w, ‖vector J (r^2) (r^2 * L) (u, m.m w u L)‖ ≤ M_m * r^2 := fun u hu =>
    vector_norm_on_mapOK hK0 hflow.1 hmap.1 hgraph hu hL (hV_fl_bd u hu L hL).1 hV_lip
  have hlo_hi : U.driftLo ≤ U.driftHi := by
    have hfl := (hflow.2 w x (Or.inl hx) L hL).2
    have h_fl_lo : U.driftLo * r^2 ≤ (vector J (r^2) (r^2 * L) (x, flow.paste U.δ w x L)).1 := hfl.1
    have h_fl_hi : (vector J (r^2) (r^2 * L) (x, flow.paste U.δ w x L)).1 ≤ U.driftHi * r^2 := hfl.2
    exact (mul_le_mul_iff_left₀ (pow_pos hr0 2)).mp (h_fl_lo.trans h_fl_hi)
  have hsmall1 : h * B_tab * K ≤ 1 / 2 := by
    have hBK0 : 0 ≤ B_tab * K := mul_nonneg (zero_le_one.trans hBt1) hK0
    calc h * B_tab * K = h * (B_tab * K) := mul_assoc ..
      _ ≤ H * (B_tab * K) := mul_le_mul_of_nonneg_right hh.2 hBK0
      _ ≤ 2 * H * B_tab * K := by nlinarith [hH, hBK0]
      _ ≤ 1 / 2 := small_st
  have hstay1 : h * B_tab * K ≤ d / 4 := by
    have hBK0 : 0 ≤ B_tab * K := mul_nonneg (zero_le_one.trans hBt1) hK0
    calc h * B_tab * K = h * (B_tab * K) := mul_assoc ..
      _ ≤ H * (B_tab * K) := mul_le_mul_of_nonneg_right hh.2 hBK0
      _ ≤ 2 * H * B_tab * K := by nlinarith [hH, hBK0]
      _ ≤ d / 4 := stay
  have hdr_sm : 2 * B_tab^2 * K * h * M_m ≤ U.driftLo / 4 := by
    calc 2 * B_tab^2 * K * h * M_m ≤ 2 * B_tab^2 * K * H * M_m := by gcongr; exact hh.2
      _ ≤ U.driftLo / 4 := h_drift_small
  obtain ⟨k, orb, h0, hlast, hin, hbr, hdist⟩ :=
    collar_mapOK_first_entry_chain valid hstage hgraph hr0 hh.1 hT_ord hBt1 hK hrow hinv hwt
      hmap hV_bd hV_lip hsmall1 hstay1 hdr_sm hMm0 hlo_hi hL hVm hx
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith [valid.1]
  have hγh_pos : 0 < γ * h := mul_pos hγ_pos hh.1
  have hγh_le : γ * h ≤ 1 / 2 := by
    have hc1 := hcontract_small.1
    have hdamp_hi := collarDampingCoeff_le_bound valid hd hK hr0 hr1 hP0 hflow hSm_eq hφ_reg
      (hSf_reg x hx L hL) (hVamb_reg x hx L hL) (hjet_V L hL) (hq0_room x hx L hL) hx hL
    have hγ_le : γ ≤ (1 + P_φ + U.graphBound) * K := by
      have h1 := hdamp x hx
      dsimp [γ]; linarith [h1, hdamp_hi, valid.1]
    calc γ * h ≤ ((1 + P_φ + U.graphBound) * K) * H :=
          mul_le_mul hγ_le hh.2 hh.1.le (by positivity [hP0, valid.2.2.1.le, hK0])
      _ = H * ((1 + P_φ + U.graphBound) * K) := by ring
      _ ≤ 1 / 2 := hc1
  have ha0 : 0 ≤ 1 - γ * h := sub_nonneg.mpr (hγh_le.trans (by norm_num))
  have ha1 : 1 - γ * h < 1 := sub_lt_self 1 hγh_pos
  have hCc0 : 0 ≤ C_corr := by
    exact collarCorrDefectBound_nonneg hK0 (zero_le_one.trans hBt1) hH.le hMv0 hMvv0 hP0
      valid.2.2.1.le valid.2.2.2.2.1.le hAc0 hBr0
  have hb0 : 0 ≤ C_corr * h^4 * r^4 := by positivity
  let errs : Fin (k + 1) → ℝ := fun i => |collarError flow m collarJet r h w (orb i) L|
  have hstep : ∀ i : Fin k, errs i.succ ≤ (1 - γ * h) * errs i.castSucc + C_corr * h^4 * r^4 := by
    intro i
    exact collar_mapOK_one_step_contraction valid hstage hgraph hd hK hBt1 hH hH1 hr0 hr1 hh
      hMv0 hMvv0 hP0 hAc0 hBr0 _hT₀_ord hT_ord hrow hinv hwt halpha hbeta hflow hmap hSm_eq hφ_reg hSf_reg
      hcrit hphys_reg hVamb_reg hVhat_reg hreg_V hjet_V hq0_room hV_fl_bd hD_bd hU_eq hU_jet hU_pde
      hdamp small_st stay small_fl hstay_ode hstay_drift hcub_stay hcorr_room hcorr_stay
      hcontract_small (hin i.castSucc) hL (hbr i) (hin i.succ)
  have hunroll := linear_contraction_unroll (e := errs) ha0 ha1 hb0 (fun i => abs_nonneg _) hstep
  have herr_k : errs ⟨k, Nat.lt_succ_self k⟩ = |collarError flow m collarJet r h w x L| := by
    simp [errs, hlast]
  have hdiv_eq : (C_corr * h^4 * r^4) / (1 - (1 - γ * h)) = (C_corr / γ) * h^3 * r^4 := by
    have h1 : 1 - (1 - γ * h) = γ * h := by ring
    rw [h1]
    field_simp [hγ_pos.ne', hh.1.ne']
  rw [herr_k, hdiv_eq] at hunroll
  refine ⟨⟨k, orb 0, h0, hdist, hunroll⟩, ?_, ?_⟩
  · intro B_entry hBe0 h_entry
    have h0b := h_entry (orb 0) h0
    have ha_le1 : (1 - γ * h)^k ≤ 1 := pow_le_one₀ ha0 ha1.le
    calc |collarError flow m collarJet r h w x L|
        ≤ (1 - γ * h)^k * |collarError flow m collarJet r h w (orb 0) L| + (C_corr / γ) * h^3 * r^4 := hunroll
      _ ≤ 1 * (B_entry * h^3 * r^4) + (C_corr / γ) * h^3 * r^4 :=
          add_le_add (mul_le_mul ha_le1 h0b (abs_nonneg _) zero_le_one) le_rfl
      _ = (B_entry + C_corr / γ) * h^3 * r^4 := by ring
  · have hinit0 : |collarError flow m collarJet r h w (orb 0) L| ≤ C_init * r^2 := by
      have hdiff_m := mapOK_graph_diff_le hflow.1 hmap.1 h0.1 hL
      have hU_t : |h^2 * r^4 * collarJet w (orb 0) L| ≤ H^2 * B_res * r^2 := by
        rw [hU_eq (orb 0) h0.1 L hL, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h^2 * r^4)]
        have hUb : |U_corr (orb 0, L)| ≤ B_res := by
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hU_jet.2 (orb 0, L) 0 (by decide)
        have hh2_H2 : h^2 ≤ H^2 := pow_le_pow_left₀ hh.1.le hh.2 2
        have hr2_le1 : r^2 ≤ 1 := pow_le_one₀ hr0.le hr1
        have hr42 : r^4 ≤ r^2 := by
          calc r^4 = r^2 * r^2 := by ring
            _ ≤ 1 * r^2 := mul_le_mul_of_nonneg_right hr2_le1 (sq_nonneg r)
            _ = r^2 := one_mul _
        calc h^2 * r^4 * |U_corr (orb 0, L)| ≤ H^2 * r^2 * B_res :=
              mul_le_mul (mul_le_mul hh2_H2 hr42 (by positivity) (by positivity)) hUb (abs_nonneg _) (by positivity)
          _ = H^2 * B_res * r^2 := by ring
      have heq : collarError flow m collarJet r h w (orb 0) L =
          (m.m w (orb 0) L - flow.m w (orb 0) L) - h^2 * r^4 * collarJet w (orb 0) L := rfl
      rw [heq]
      exact (abs_sub _ _).trans (by dsimp [C_init]; linarith)
    have hexp_k : (1 - γ * h)^k ≤ Real.exp (-(γ * h * (k : ℝ))) := by
      have h1 : 1 - γ * h ≤ Real.exp (-(γ * h)) := by
        linarith [Real.add_one_le_exp (-(γ * h))]
      calc (1 - γ * h)^k ≤ (Real.exp (-(γ * h)))^k := pow_le_pow_left₀ ha0 h1 k
        _ = Real.exp ((k : ℝ) * (-(γ * h))) := (Real.exp_nat_mul (-(γ * h)) k).symm
        _ = Real.exp (-(γ * h * (k : ℝ))) := by ring_nf
    have harg_le : c_dec * max 0 (collarOuterDist U.δ w x - 2 * U.driftHi * h * r^2) / r^2 ≤ γ * h * (k : ℝ) := by
      have h_dr_pos : 0 < 2 * U.driftHi * h * r^2 := by
        linarith [mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) valid.2.2.2.2.1) hh.1) (sq_pos_of_pos hr0)]
      have hm_le : max 0 (collarOuterDist U.δ w x - 2 * U.driftHi * h * r^2) ≤
          (k : ℝ) * (2 * U.driftHi * h * r^2) :=
        max_le (mul_nonneg (Nat.cast_nonneg k) h_dr_pos.le) hdist
      calc c_dec * max 0 (collarOuterDist U.δ w x - 2 * U.driftHi * h * r^2) / r^2
          ≤ c_dec * ((k : ℝ) * (2 * U.driftHi * h * r^2)) / r^2 := by
            gcongr; exact div_nonneg hγ_pos.le (by linarith [valid.2.2.2.2.1])
        _ = γ * h * (k : ℝ) := by
            dsimp [c_dec]
            field_simp [valid.2.2.2.2.1.ne', hr0.ne']
    have hexp_mon : Real.exp (-(γ * h * (k : ℝ))) ≤
        Real.exp (-c_dec * max 0 (collarOuterDist U.δ w x - 2 * U.driftHi * h * r^2) / r^2) := by
      apply Real.exp_le_exp.mpr
      have heq : -c_dec * max 0 (collarOuterDist U.δ w x - 2 * U.driftHi * h * r^2) / r^2 =
          -(c_dec * max 0 (collarOuterDist U.δ w x - 2 * U.driftHi * h * r^2) / r^2) := by ring
      rw [heq]
      exact neg_le_neg harg_le
    have hCinit0 : 0 ≤ C_init := by dsimp [C_init]; positivity [valid.2.2.1]
    calc |collarError flow m collarJet r h w x L|
        ≤ (1 - γ * h)^k * |collarError flow m collarJet r h w (orb 0) L| + (C_corr / γ) * h^3 * r^4 := hunroll
      _ ≤ Real.exp (-(γ * h * (k : ℝ))) * (C_init * r^2) + (C_corr / γ) * h^3 * r^4 :=
          add_le_add (mul_le_mul hexp_k hinit0 (abs_nonneg _) (Real.exp_pos _).le) le_rfl
      _ ≤ Real.exp (-c_dec * max 0 (collarOuterDist U.δ w x - 2 * U.driftHi * h * r^2) / r^2) *
            (C_init * r^2) + (C_corr / γ) * h^3 * r^4 :=
          add_le_add (mul_le_mul_of_nonneg_right hexp_mon (mul_nonneg hCinit0 (sq_nonneg r))) le_rfl
      _ = C_init * r^2 * Real.exp (-c_dec * max 0 (collarOuterDist U.δ w x - 2 * U.driftHi * h * r^2) / r^2) +
            (C_corr / γ) * h^3 * r^4 := by ring

end FirstEntryPropagation

end
end RKPilot.SmallStep.CompactFold.MatchedCollar
