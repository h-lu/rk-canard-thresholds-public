module
public import RKPilot.GeneralTableau.EnhancedFlowCentralExtension
public import RKPilot.GeneralTableau.CommonGeometryTheoremA
public import RKPilot.GeneralTableau.AdmissionBridgeSelection
public import RKPilot.GeneralTableau.AdmissionMapWing
import all RKPilot.GeneralTableau.Collar

/-! Common-geometry enhanced continuous selection for Theorem A(ii).
Combines the order-5 collar/bridge jet upgrade and central cross-section
extension (`x = 0` crossed uniformly by scaled length `ℓ_enh * r` on both
wings) with the accepted Theorem A(i) independent-rectangle selection and
displacement machinery on `U' = bridgeAdmissionGeometry U (P_crit + max B D)`. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.EnhancedFlow
open Set Filter Metric Physical ReferenceJets FlowLimit NumericRoot NumericRoot.Sharp OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning CoupledTransport.SelectedWing
  ActualGluedWingReadback IndependentWings AdmissionJets CommonGeometry
open scoped ContDiff Topology
noncomputable section

/-- Restrict `jetBounds` to any smaller `x`-order `p' ≤ p`. -/
theorem jetBounds_le_order {g : Graph} {I Λ : Set ℝ} {p p' q : ℕ} {bound : ℕ → ℝ}
    (hp : p' ≤ p) (h : jetBounds g I Λ p q bound) :
    jetBounds g I Λ p' q bound := by
  intro i hi j hj
  obtain ⟨hcont, hpt⟩ := h i (hi.trans hp) j hj
  exact ⟨hcont, fun x hx L hL =>
    ⟨(hpt x hx L hL).1,
     fun hi' => (hpt x hx L hL).2.1 (lt_of_lt_of_le hi' hp),
     fun hi0 hj' => (hpt x hx L hL).2.2 hi0 hj'⟩⟩

variable {ρ Ω : Radii} {G : Set (Data ρ)}

/-- Paired actual high-jet numerical selection together with an order-5 continuous
flow selection satisfying both `flowOK` and literal `StatementA.enhanced` on
the same common geometry `bridgeAdmissionGeometry U (P + max B D)`. -/
theorem uniform_enhanced_high_glued_pair (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (F : Family) (CW : ℝ) :
    ∃ R > 0, ∃ H > 0, ∃ A ≥ (1 : ℝ), ∃ E ≥ (1 : ℝ), ∃ M > 0, ∃ W ≥ (1 : ℝ),
      ∃ C > 0, ∃ K > 0, ∃ Q ≥ (1 : ℝ), ∃ ℓ > 0, ∃ B > 0, ∃ D ≥ (1 : ℝ),
      ∃ B_enh > (0 : ℝ), ∃ ℓ_enh > (0 : ℝ),
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > 0, ∃ P ≥ (1 : ℝ),
      let U' := bridgeAdmissionGeometry U (P + max B D)
      U.valid ∧ U'.valid ∧ U.stageRegion = ball 0 d ∧ U.graphRegion = ball 0 (d / 2) ∧
      U.driftLo = 1 / 16 ∧ U.driftHi = 1 ∧
      (∀ J ∈ G, critical J U' (φ J)) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U'.Llo U'.Lhi, ∀ p ∈ U'.stageRegion, coords p (r^2) (r^2 * L) ∈ disc Ω) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L - center J| ≤ CW * r → L ∈ Icc U'.Llo U'.Lhi) ∧
      ∀ J ∈ G, ∀ r ∈ Ioc 0 R,
        (∃ (Sf : Wing → Plane → ℝ) (Zf : Selection), flowOK U' (φ J) J r Zf ∧
          enhanced U' (φ J) J r B_enh ℓ_enh Zf ∧
          ∀ w, FlowCollarData J U (φ J) w d r B (Sf w) ∧
            Zf.m w = (fun x L => φ J x + r^2 * Sf w (x, L))) ∧
        ∀ θ : F.Param, ∀ h ∈ Ioc 0 H,
          ∃ (S : Wing → Plane → ℝ) (e : Wing → Plane ≃ₜ Plane) (a : Wing → ℝ → ℝ)
            (N : Wing → ℝ → ℕ) (y : Wing → ℝ → ℝ),
            let T := F.atParam θ
            let Z := gluedSelection T J (φ J) U d r h S a N
            admittedGraphs U' (φ J) r Z 4 U'.graphBound ∧
            ∀ w, HighBridgeSeed T J (φ J) U w d r h A E M W C K Q ℓ B (S w) (e w) (a w) (N w) (y w) ∧
              (∀ L ∈ Icc U.Llo U.Lhi, ∀ i ≤ N w L + 1, ∀ t ∈ Icc (3 * U.δ / 4) (a w L),
                let p := point T J (φ J) w d r h (S w) i (t, L)
                p = (p.1, Z.paste U.δ w p.1 L)) ∧
              (∀ L ∈ Icc U.Llo U.Lhi, Z.u w 0 L = y w L) ∧
              ∀ L ∈ Icc U.Llo U.Lhi, ∀ t ∈ Icc (3 * U.δ / 4) (a w L), ∀ i ≤ N w L + 1,
                let q := scaledPhase T J (φ J) w d r h (S w) i
                ∃ c : TargetChart q (t, L), ContDiffAt ℝ 7 c.phase (target q (t, L)) ∧
                  ContDiffAt ℝ 7 c.height (target q (t, L)) ∧
                  ∀ k ≤ 7, ‖iteratedFDeriv ℝ k c.height (target q (t, L))‖ ≤ D := by
  classical
  obtain ⟨b, Kf, box⟩ := field_box hΩ hn (show (0 : ℝ) < 1 / 128 by norm_num)
  let Ω' : Radii := fun j => min (Ω j) (b / 4)
  have hΩ' (j : Fin 4) : 0 < Ω' j ∧ Ω' j < ρ j :=
    ⟨lt_min (hΩ j).1 (by have := box.radius_pos; positivity), (min_le_left ..).trans_lt (hΩ j).2⟩
  obtain ⟨R, Rp, H, Hp, A, a1, E, e1, M, mp, W, w1, C, cp, K, kp, Q, q1, ℓ, lp, B, bp, D, d1,
    U, φ, d, dp, P, p1, valid, region, graphRegion, lo, hi, rhalf, h6, crit, curve, dom, win, select⟩ :=
    uniform_actual_high_glued_selection hΩ' hn F CW
  let P_max := max 1 (max (max B D + 1) (max |U.Llo| |U.Lhi|))
  have hP_max1 : 1 ≤ P_max := le_max_left ..
  obtain ⟨R_field, Rfp, M_F, MF1, M_Ψ, MΨ1, M_Φ, MΦ1, _Rf1, rjets⟩ :=
    uniform_floored_slope_jets hΩ hn hP_max1
  let R_enh := min R R_field
  have Renh_p : 0 < R_enh := lt_min Rp Rfp
  have inR {r : ℝ} (hr : r ∈ Ioc 0 R_enh) : r ∈ Ioc 0 R := ⟨hr.1, hr.2.trans (min_le_left ..)⟩
  have inRf {r : ℝ} (hr : r ∈ Ioc 0 R_enh) : r ∈ Ioc 0 R_field := ⟨hr.1, hr.2.trans (min_le_right ..)⟩
  let H' := min H (U.δ / 24)
  have H'p : 0 < H' := lt_min Hp (by have := valid.1; positivity)
  let U' := bridgeAdmissionGeometry U (P + max B D)
  have boundPos : 0 < P + max B D := by linarith only [p1, bp, le_max_left B D]
  have valid' : U'.valid := bridgeAdmissionGeometry_valid valid boundPos
  let B_ext := eulerJetBudget (max B D) M_Φ 7
  have hD1 : 1 ≤ max B D := d1.trans (le_max_right B D)
  have hB_ext1 : 1 ≤ B_ext := eulerJetBudget_one hD1 7
  let B_enh := max (P + max B D) B_ext
  have B_enh_p : 0 < B_enh := by linarith only [boundPos, le_max_left (P + max B D) B_ext]
  let ℓ_enh := min (1 / (256 * M_Ψ)) (min (1 / (32 * M_F * (1 + M_Ψ))) (U.δ / 2))
  have hMFp : 0 < M_F := zero_lt_one.trans_le MF1
  have hMΨp : 0 < M_Ψ := zero_lt_one.trans_le MΨ1
  have ℓ_enh_p : 0 < ℓ_enh := by
    have := valid.1
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hℓ_step : ℓ_enh * M_Ψ ≤ 1 / 256 := by
    calc ℓ_enh * M_Ψ ≤ (1 / (256 * M_Ψ)) * M_Ψ :=
          mul_le_mul_of_nonneg_right (min_le_left ..) hMΨp.le
      _ = 1 / 256 := by field_simp [hMΨp.ne']
  have hℓ_den : M_F * (1 + M_Ψ) * ℓ_enh ≤ 1 / 32 := by
    calc M_F * (1 + M_Ψ) * ℓ_enh
        ≤ M_F * (1 + M_Ψ) * (1 / (32 * M_F * (1 + M_Ψ))) :=
          mul_le_mul_of_nonneg_left ((min_le_right ..).trans (min_le_left ..)) (by positivity)
      _ = 1 / 32 := by field_simp [hMFp.ne', (by positivity : (1 + M_Ψ) ≠ 0)]
  let i₀ : Fin F.pieces := ⟨0, F.inhabitedPieces⟩
  let θ₀ : F.Param := ⟨i₀, Classical.choice (F.nonempty i₀)⟩
  obtain ⟨Bt, _, tables⟩ := A06.family_bounds F
  obtain ⟨rows, inv, weights⟩ := tables θ₀
  have probe : ((d / 2, 0) : Plane) ∈ U.stageRegion := by
    rw [region, mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨by change |d / 2| < d; rw [abs_of_pos (half_pos dp)]; linarith only [dp], by simpa using dp⟩
  have da : d ≤ b := by
    have p := ((dom R ⟨Rp, le_rfl⟩ U.Llo ⟨le_rfl, valid.2.1.le⟩ _ probe) 0).trans_le (min_le_right ..)
    have q : d / 2 < b / 4 := by simpa [coords, Complex.norm_real, Real.norm_eq_abs, abs_of_pos dp] using p
    linarith only [q, box.radius_pos]
  refine ⟨R_enh, Renh_p, H', H'p, A, a1, E, e1, M, mp, W, w1, C, cp, K, kp, Q, q1,
    ℓ, lp, B, bp, D, d1, B_enh, B_enh_p, ℓ_enh, ℓ_enh_p, U, φ, d, dp, P, p1,
    valid, valid', region, graphRegion, lo, hi, crit,
    (fun r hr L hl p hp j => (dom r (inR hr) L hl p hp j).trans_le (min_le_left ..)),
    fun J hj r hr => win J hj r (inR hr), ?_⟩
  intro J hj r hr
  have r1 : r ≤ 1 := (inR hr).2.trans (rhalf.trans (by norm_num))
  have ν : r^2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg r, pow_le_one₀ hr.1.le r1⟩
  have hℓ_rad : ℓ_enh * r ≤ U.δ / 2 :=
    (mul_le_mul_of_nonneg_left r1 ℓ_enh_p.le).trans
      (by rw [mul_one]; exact (min_le_right ..).trans (min_le_right ..))
  have fields (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) : r^2 ≤ b ∧ |r^2 * L| ≤ b := by
    have co := dom r (inR hr) L hl _ probe
    have p : r^2 < b / 4 := by
      simpa [coords, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
        using (co 2).trans_le (min_le_right (Ω 2) (b / 4))
    have q : |r^2 * L| < b / 4 := by
      simpa [coords, Complex.norm_real, Real.norm_eq_abs]
        using (co 3).trans_le (min_le_right (Ω 3) (b / 4))
    exact ⟨by linarith only [p, box.radius_pos], by linarith only [q, box.radius_pos]⟩
  have rate (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) :=
    field_slice hΩ hn box (by norm_num) hj ν (fields L hl).1 (fields L hl).2
  let h := positiveSteps H'
  have hp (i : ℕ) : 0 < h i := (positiveSteps_mem H'p i).1
  have hH (i : ℕ) : h i ∈ Ioc 0 H := ⟨hp i, (positiveSteps_mem H'p i).2.trans (min_le_left ..)⟩
  have hsmall (i : ℕ) : U.driftHi * h i * r^2 < U.δ / 8 := by
    rw [hi, one_mul]
    linarith only [mul_le_of_le_one_right (hp i).le ν.2, (positiveSteps_mem H'p i).2.trans (min_le_right ..), valid.1]
  choose S e a N y cert using fun i => select J hj θ₀ r (inR hr) (h i) (hH i)
  obtain ⟨u, ul⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hlim : Tendsto h (u : Filter ℕ) (𝓝 0) := (positiveSteps_limit H').mono_left ul
  have physReg (w : Wing) (x : ℝ) (_ : x ∈ collar U.δ w ∪ bridge U.δ w) (L : ℝ)
      (hl : L ∈ Icc U.Llo U.Lhi) (qy : ℝ) (hnorm : ‖(x, qy)‖ ≤ 3 * d / 8) :
      ContDiffAt ℝ ω (physicalRates J) ((x, qy), (r^2, r^2 * L)) := by
    apply physical_rates_regular hn hj
    have hst : ((x, qy) : Plane) ∈ U.stageRegion := by
      rw [region, mem_ball_zero_iff]
      exact hnorm.trans_lt (by linarith only [dp])
    have hdom := dom r (inR hr) L hl (x, qy) hst
    intro j
    exact lt_of_lt_of_le (hdom j) ((min_le_left (Ω j) (b / 4)).trans (hΩ j).2.le)
  have flow (w : Wing) :=
    flow_bridge_of_actual_steps_five (T := F.atParam θ₀) (J := J) (φ := φ J) (w := w)
      (S := fun i => S i w) (e := fun i => e i w) (a := fun i => a i w)
      (N := fun i => N i w) (y := fun i => y i w)
      u valid region graphRegion lo hi dp hr.1 r1 bp.le (zero_le_one.trans d1) (zero_le_one.trans p1)
      (zero_le_one.trans box.bound_one) rows inv weights (F.order θ₀.1 θ₀.2)
      (fun L hl p hp => (rate L hl).bounded p (hp.trans da))
      (fun L hl p q hp hq => (rate L hl).lip p q (hp.trans da) (hq.trans da))
      (physReg w) (curve J hj) hp hlim hsmall (fun i => ((cert i).2 w).1)
      (fun i => ((cert i).2 w).2.2.2.2)
      (fun i x hx L hl => by
        have b := ((cert i).2 w).2.1 x hx L hl
        rw [gluedSelection_paste] at b
        exact b)
  choose Sf g data using flow
  let Zf : Selection := ⟨fun w x L => φ J x + r^2 * Sf w (x, L), fun w x L => g w (x, L)⟩
  have eq (w : Wing) (x L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) : Zf.paste U.δ w x L = g w (x, L) := by
    unfold Selection.paste
    split_ifs with hx
    · exact ((data w).2.2.1 (x, L) ⟨hx, hl⟩).symm
    · rfl
  have hflow_ext (w : Wing) :=
    enhanced_bridge_extension (T := F.atParam θ₀) (J := J) (φ := φ J) (U := U) (w := w)
      (d := d) (r := r) (P := P) (P_max := P_max) (M_F := M_F) (M_Ψ := M_Ψ) (M_Φ := M_Φ)
      u ul valid hr.1 r1 bp.le d1 (zero_le_one.trans p1) hD1 MΨ1 MΦ1 MF1 le_rfl
      (fun p hp => rjets J hj w r (inRf hr) p hp) (crit J hj).1 hsmall (curve J hj)
      (fun i => ((cert i).2 w).1) (fun i => ((cert i).2 w).2.2.2.2)
      (data w).2.2.2.2.2.2 (data w).2.2.2.1 (data w).2.2.2.2.1
      ℓ_enh ℓ_enh_p hℓ_step hℓ_den hℓ_rad
  refine ⟨⟨Sf, Zf, ?_, ?_, fun w => ⟨(data w).1, rfl⟩⟩, ?_⟩
  · constructor
    · intro w
      refine ⟨?_, ?_, ?_, jetBounds_le_order (by decide : 4 ≤ 5) (data w).2.2.2.1⟩
      · intro x hx L hl
        exact ((data w).2.2.1 (x, L) ⟨hx.1, hl⟩).symm
      · intro x hx L hl
        change (x, Zf.paste U.δ w x L) ∈ U.graphRegion
        rw [eq w x L hl, graphRegion, mem_ball_zero_iff]
        exact ((data w).2.2.2.2.1 x hx L hl).1.trans_lt (by linarith only [dp])
      · exact jetBounds_mono (data w).1.mixed (fun _ _ =>
          mul_le_mul_of_nonneg_right (by change B ≤ P + max B D; linarith only [p1, le_max_left B D])
            (sq_nonneg r))
    · intro w
      dsimp only
      intro x hx L hl
      have law := (data w).2.2.2.2.1 x hx L hl
      have der : derivWithin (Zf.paste U.δ w · L) (collar U.δ w ∪ bridge U.δ w) x =
          derivWithin (fun v => g w (v, L)) (collar U.δ w ∪ bridge U.δ w) x :=
        derivWithin_congr (fun v _ => eq w v L hl) (eq w x L hl)
      change let v := parts J (r^2) (r^2 * L) (x, Zf.paste U.δ w x L)
             r^2 * v.2 = derivWithin (Zf.paste U.δ w · L) (collar U.δ w ∪ bridge U.δ w) x * v.1 ∧
               U.driftLo * r^2 ≤ v.1 ∧ v.1 ≤ 3 * r^2
      dsimp only
      rw [der, eq w x L hl, lo]
      rw [show (1 : ℝ) / 16 * r^2 = r^2 / 16 by ring]
      exact ⟨law.2.1, law.2.2.1, law.2.2.2⟩
  · constructor
    · intro w
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx L hl
        exact ((data w).2.2.1 (x, L) ⟨hx.1, hl⟩).symm
      · intro x hx L hl
        change (x, Zf.paste U.δ w x L) ∈ U.graphRegion
        rw [eq w x L hl, graphRegion, mem_ball_zero_iff]
        exact ((data w).2.2.2.2.1 x hx L hl).1.trans_lt (by linarith only [dp])
      · exact jetBounds_mono (data w).2.1 fun _ _ =>
          mul_le_mul_of_nonneg_right
            ((le_max_left B D).trans (by
              have hle : max B D ≤ P + max B D := by linarith only [p1]
              exact hle.trans (le_max_left (P + max B D) B_ext)))
            (sq_nonneg r)
      · exact jetBounds_mono (data w).2.2.2.1 fun i _ =>
          div_le_div_of_nonneg_right (le_max_left (P + max B D) B_ext) (pow_nonneg hr.1.le _)
    · intro w
      obtain ⟨v, hv_eq, hv_jet, hv_tang⟩ := hflow_ext w
      exact ⟨v, hv_eq, hv_jet, hv_tang⟩
  · intro θ h hh
    obtain ⟨S, e, a, N, y, ad, read⟩ := select J hj θ r (inR hr) h ⟨hh.1, hh.2.trans (min_le_left ..)⟩
    exact ⟨S, e, a, N, y, ad, fun w => ⟨(read w).1, (read w).2.2⟩⟩

set_option maxHeartbeats 2500000 in
/-- Upgraded high-jet flow and numerical map admission on the unchanged
common geometry `bridgeAdmissionGeometry U (P + max B D)`, preserving `mapOK`
together with `flowOK ∧ enhanced` on the same flow selection. -/
theorem uniform_enhanced_high_map_pair (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (F : Family) (CW : ℝ) :
    ∃ R > 0, ∃ H > 0, ∃ A ≥ (1 : ℝ), ∃ E ≥ (1 : ℝ), ∃ M > 0, ∃ W ≥ (1 : ℝ),
      ∃ C > 0, ∃ K > 0, ∃ Q ≥ (1 : ℝ), ∃ ℓ > 0, ∃ B > 0, ∃ D ≥ (1 : ℝ),
      ∃ B_enh > (0 : ℝ), ∃ ℓ_enh > (0 : ℝ),
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > 0, ∃ P ≥ (1 : ℝ),
      let U' := bridgeAdmissionGeometry U (P + max B D)
      U.valid ∧ U'.valid ∧ U.stageRegion = ball 0 d ∧ U.graphRegion = ball 0 (d / 2) ∧
      U.driftLo = 1 / 16 ∧ U.driftHi = 1 ∧
      (∀ J ∈ G, critical J U' (φ J)) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U'.Llo U'.Lhi, ∀ p ∈ U'.stageRegion, coords p (r^2) (r^2 * L) ∈ disc Ω) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L - center J| ≤ CW * r → L ∈ Icc U'.Llo U'.Lhi) ∧
      ∀ J ∈ G, ∀ r ∈ Ioc 0 R,
        (∃ (Sf : Wing → Plane → ℝ) (Zf : Selection), flowOK U' (φ J) J r Zf ∧
          enhanced U' (φ J) J r B_enh ℓ_enh Zf ∧
          ∀ w, FlowCollarData J U (φ J) w d r B (Sf w) ∧
            Zf.m w = (fun x L => φ J x + r^2 * Sf w (x, L))) ∧
        ∀ θ : F.Param, ∀ h ∈ Ioc 0 H,
          ∃ (S : Wing → Plane → ℝ) (e : Wing → Plane ≃ₜ Plane) (a : Wing → ℝ → ℝ)
            (N : Wing → ℝ → ℕ) (y : Wing → ℝ → ℝ),
            let T := F.atParam θ
            let Z := gluedSelection T J (φ J) U d r h S a N
            mapOK U' (φ J) J T r h Z ∧
            ∀ w, HighBridgeSeed T J (φ J) U w d r h A E M W C K Q ℓ B (S w) (e w) (a w) (N w) (y w) ∧
              (∀ L ∈ Icc U.Llo U.Lhi, ∀ i ≤ N w L + 1, ∀ t ∈ Icc (3 * U.δ / 4) (a w L),
                let p := point T J (φ J) w d r h (S w) i (t, L)
                p = (p.1, Z.paste U.δ w p.1 L)) ∧
              (∀ L ∈ Icc U.Llo U.Lhi, Z.u w 0 L = y w L) ∧
              ∀ L ∈ Icc U.Llo U.Lhi, ∀ t ∈ Icc (3 * U.δ / 4) (a w L), ∀ i ≤ N w L + 1,
                let q := scaledPhase T J (φ J) w d r h (S w) i
                ∃ c : TargetChart q (t, L), ContDiffAt ℝ 7 c.phase (target q (t, L)) ∧
                  ContDiffAt ℝ 7 c.height (target q (t, L)) ∧
                  ∀ k ≤ 7, ‖iteratedFDeriv ℝ k c.height (target q (t, L))‖ ≤ D := by
  classical
  obtain ⟨b, Kf, field⟩ := field_box hΩ hn (show (0 : ℝ) < 1 / 128 by norm_num)
  obtain ⟨Df, df1, rates⟩ := uniform_rate_derivative hΩ hn field
  let Ω' : Radii := fun j => min (Ω j) (b / 4)
  have hΩ' (j : Fin 4) : 0 < Ω' j ∧ Ω' j < ρ j :=
    ⟨lt_min (hΩ j).1 (by have := field.radius_pos; positivity), (min_le_left ..).trans_lt (hΩ j).2⟩
  obtain ⟨R, Rp, H, Hp, A, a1, E, e1, M, mp, W, w1, C, cp, K, kp, Q, q1, ℓ, lp, B, bp, D, d1,
    B_enh, Bp_enh, ℓ_enh, lp_enh, U, φ, d, dp, P, p1,
    valid, valid', region, graph, lo, hi, crit, dom, win, select⟩ :=
    uniform_enhanced_high_glued_pair hΩ' hn F CW
  obtain ⟨Bt, bt1, tables⟩ := A06.family_bounds F
  let cap := P + max B D
  let U' := bridgeAdmissionGeometry U cap
  let width := |U.Llo| + |U.Lhi|
  let strip := admissionMapStrip U M
  have cap1 : 1 ≤ cap := by dsimp [cap]; linarith only [p1, d1, le_max_right B D]
  have width0 : 0 ≤ width := by dsimp [width]; positivity
  have stripEq : strip = 1 + M * (1 + width) + width := rfl
  have strip1 : 1 ≤ strip := by rw [stripEq]; nlinarith only [width0, mp, mul_nonneg mp.le width0]
  have htBound : M * (1 + width) + 1 / 64 ≤ strip := by rw [stripEq]; linarith only [width0]
  have detBound : width ≤ strip := by rw [stripEq]; nlinarith only [mp, mul_nonneg mp.le width0]
  have lbound {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) : |L| ≤ width := by
    apply abs_le.mpr
    dsimp [width]
    constructor
    · linarith only [hl.1, neg_abs_le U.Llo, abs_nonneg U.Lhi]
    · linarith only [hl.2, le_abs_self U.Lhi, abs_nonneg U.Llo]
  have kp' := zero_lt_one.trans_le field.bound_one
  have btp := zero_lt_one.trans_le bt1
  have stripp := zero_lt_one.trans_le strip1
  have capp := zero_lt_one.trans_le cap1
  have dfp := zero_lt_one.trans_le df1
  let R' := admissionMapRadius R Df strip
  let H' := admissionMapStep H U.δ d Bt Kf cap strip
  have Rp' : 0 < R' := by dsimp [R', admissionMapRadius]; positivity
  have Hp' : 0 < H' := by dsimp [H', admissionMapStep]; have := valid.1; positivity
  have rfaces : R' ≤ R ∧ R' ≤ 1 ∧ R' ≤ 1 / (32 * Df * strip^2) := by
    have t : R' ≤ R' := le_rfl
    simpa only [R', admissionMapRadius, le_min_iff] using t
  have hfaces : H' ≤ H ∧ H' ≤ U.δ / (8 * Bt * Kf) ∧ H' ≤ d / (4 * Bt * Kf) ∧ H' ≤ 1 / (2 * Bt * Kf) ∧
      H' ≤ 1 / (96 * Bt * Kf * cap) ∧ H' ≤ 1 / (64 * Bt^2 * Kf * (Kf * strip)) := by
    have t : H' ≤ H' := le_rfl
    simpa only [H', admissionMapStep, le_min_iff] using t
  obtain ⟨rR, r1, rSmall⟩ := rfaces
  obtain ⟨hH, hBuffer, hMargin, hSmall, hSecant, hRate⟩ := hfaces
  have oldR {r : ℝ} (hr : r ∈ Ioc 0 R') : r ∈ Ioc 0 R := ⟨hr.1, hr.2.trans rR⟩
  have oldH {h : ℝ} (hh : h ∈ Ioc 0 H') : h ∈ Ioc 0 H := ⟨hh.1, hh.2.trans hH⟩
  have probe : ((d / 2, 0) : Plane) ∈ U'.stageRegion := by
    change ((d / 2, 0) : Plane) ∈ U.stageRegion
    rw [region, mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨by change |d / 2| < d; rw [abs_of_pos (half_pos dp)]; linarith only [dp], by simpa using dp⟩
  have boxRoom : d / 2 ≤ b / 4 := by
    have t := (dom R ⟨Rp, le_rfl⟩ U.Llo ⟨le_rfl, valid.2.1.le⟩ _ probe) 0
    have t' : d / 2 < b / 4 := by
      simpa [coords, Complex.norm_real, Real.norm_eq_abs, abs_of_pos dp]
        using (t.trans_le (min_le_right (Ω 0) (b / 4)))
    exact t'.le
  have da : d ≤ b := by linarith only [boxRoom, field.radius_pos]
  refine ⟨R', Rp', H', Hp', A, a1, E, e1, M, mp, W, w1, C, cp, K, kp, Q, q1, ℓ, lp, B, bp, D, d1,
    B_enh, Bp_enh, ℓ_enh, lp_enh, U, φ, d, dp, P, p1,
    valid, valid', region, graph, lo, hi, crit,
    (fun r hr L hl p hp j => (dom r (oldR hr) L hl p hp j).trans_le (min_le_left ..)),
    (fun J hj r hr => win J hj r (oldR hr)), ?_⟩
  intro J hj r hr
  obtain ⟨flow, chooseMap⟩ := select J hj r (oldR hr)
  refine ⟨flow, ?_⟩
  intro θ h hh
  obtain ⟨S, e, a, N, y, ad, data⟩ := chooseMap θ h (oldH hh)
  let T := F.atParam θ
  let Z := gluedSelection T J (φ J) U d r h S a N
  have rOne : r ≤ 1 := hr.2.trans r1
  have rSq : r^2 ≤ r := by nlinarith only [mul_le_mul_of_nonneg_right rOne hr.1.le]
  have νpos : r^2 ∈ Ioc (0 : ℝ) 1 := ⟨sq_pos_of_pos hr.1, rSq.trans rOne⟩
  have remSmall : Df * strip^2 * r^2 ≤ 1 / 32 := by
    have capR := (le_div_iff₀ (by positivity : 0 < 32 * Df * strip^2)).mp (hr.2.trans rSmall)
    nlinarith only [capR, mul_le_mul_of_nonneg_left rSq (by positivity : 0 ≤ Df * strip^2)]
  have buffer : h * Bt * Kf ≤ U.δ / 8 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0 < 8 * Bt * Kf)).mp (hh.2.trans hBuffer)]
  have margin : h * Bt * Kf ≤ d / 4 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0 < 4 * Bt * Kf)).mp (hh.2.trans hMargin)]
  have contraction : h * Bt * Kf ≤ 1 / 2 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0 < 2 * Bt * Kf)).mp (hh.2.trans hSmall)]
  have secantSmall : 2 * h * Bt * Kf * cap ≤ 1 / 48 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0 < 96 * Bt * Kf * cap)).mp (hh.2.trans hSecant)]
  have rateSmall : 2 * Bt^2 * Kf * h * (Kf * strip) ≤ 1 / 32 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0 < 64 * Bt^2 * Kf * (Kf * strip))).mp (hh.2.trans hRate)]
  obtain ⟨row, inv, wt⟩ := tables θ
  obtain ⟨reg, _, rateLip⟩ := rates J hj
  refine ⟨S, e, a, N, y, ?_, data⟩
  refine ⟨ad, ?_⟩
  intro w
  dsimp only
  intro x hx L hl
  have param : r^2 ≤ b / 4 ∧ |r^2 * L| ≤ b / 4 := by
    have co := dom r (oldR hr) L hl _ probe
    have l₂ : r^2 < b / 4 := by
      simpa [coords, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
        using (co 2).trans_le (min_le_right (Ω 2) (b / 4))
    have l₃ : |r^2 * L| < b / 4 := by
      simpa [coords, Complex.norm_real, Real.norm_eq_abs]
        using (co 3).trans_le (min_le_right (Ω 3) (b / 4))
    exact ⟨l₂.le, l₃.le⟩
  let V := vector J (r^2) (r^2 * L)
  have slice := field_slice hΩ hn field (by norm_num) hj ⟨νpos.1.le, νpos.2⟩
    (param.1.trans (by linarith only [field.radius_pos])) (param.2.trans (by linarith only [field.radius_pos]))
  have box : AdmissionStageBox T V d h Bt Kf :=
    ⟨dp, hh.1.le, bt1, field.bound_one, row, inv, wt, contraction, margin,
      fun p hp => slice.bounded p (hp.trans da),
      fun p q hp hq => slice.lip p q (hp.trans da) (hq.trans da)⟩
  have g := (data w).1
  let top := point T J (φ J) w d r h (S w) (N w L) (3 * U.δ / 4, L)
  let bottom := point T J (φ J) w d r h (S w) (N w L + 1) (3 * U.δ / 4, L)
  have low : 3 * U.δ / 4 ∈ Icc (3 * U.δ / 4) (a w L) := ⟨le_rfl, (g.family.length_pos L hl).le⟩
  have domTop := g.domain L hl (N w L) le_rfl _ low
  have topB : top.1 ∈ bridge U.δ w := (bridge_radius_iff w).mpr ⟨domTop.source.1.le, domTop.source.2⟩
  have topRead : top = (top.1, Z.paste U.δ w top.1 L) := (data w).2.1 L hl (N w L) (by omega) _ low
  have topRoom : ‖top‖ ≤ d / 2 := topRead ▸ admitted_graph_half_room ad graph w (Or.inr topB) hl
  have absTop : |top.1| ≤ U.δ := bridge_coordinate_bound valid w topB
  have nonzero : top.1 ≠ 0 := by
    intro z
    have pos := domTop.source.1
    change 0 < outward w * top.1 at pos
    rw [z, mul_zero] at pos
    exact lt_irrefl _ pos
  have critDom : top.1 ∈ Icc (-2 * U.δ) (2 * U.δ) := by
    obtain ⟨al, ar⟩ := abs_le.mp absTop
    exact ⟨by linarith only [al, valid.1], by linarith only [ar, valid.1]⟩
  have criticalLaw := (crit J hj).2.2 top.1 critDom
  have criticalRoom : ‖criticalPoint (φ J) top.1‖ ≤ b / 4 := by
    have room := criticalLaw.2
    change ((top.1, φ J top.1) : Plane) ∈ U.graphRegion at room
    rw [graph, mem_ball_zero_iff] at room
    change ‖(((top.1, φ J top.1), 0) : Plane × Plane)‖ ≤ b / 4
    exact norm_prod_le_iff.mpr ⟨room.le.trans boxRoom, by rw [norm_zero]; linarith only [field.radius_pos]⟩
  have rate := positive_tube_rate field hj dfp.le strip1 mp.le reg rateLip g.reference νpos
    param.1 param.2 (topRoom.trans boxRoom) criticalRoom criticalLaw.1 absTop nonzero
    (lbound hl) htBound detBound domTop.tube remSmall
  have edge : branch (oriented T w) V (ball 0 d) w.sign h top bottom := by
    rw [← region]
    exact ((g.family.arc L hl).edge (N w L) le_rfl _ low _).mpr rfl
  have topDrift := positive_tube_branch_drift (box.orient w) hh.1 νpos.1
    (by cases w <;> norm_num [Wing.sign])
    (oriented_bounds T w (F.order θ.1 θ.2) row inv wt).2.2.2.2.1
    rate rateSmall edge
  rw [← radius_sub_sign w top bottom] at topDrift
  have law := g.wing_map_branches valid (crit J hj) region graph lo hi hr.1 hh.1 cap1 ad hl box
    buffer secantSmall ((data w).2.1 L hl) topDrift hx
  change (∃! out, branch T V U.stageRegion 1 h (x, Z.paste U.δ w x L) out) ∧
    (∃! pre, branch (inverseTable T) V U.stageRegion (-1) h (x, Z.paste U.δ w x L) pre) ∧
    (∀ out, branch T V U.stageRegion 1 h (x, Z.paste U.δ w x L) out →
      U.driftLo * h * r^2 ≤ out.1 - x ∧ out.1 - x ≤ 3 * h * r^2 ∧
        (out.1 ∈ collar U.δ w ∪ bridge U.δ w → out = (out.1, Z.paste U.δ w out.1 L))) ∧
    (∀ pre, branch (inverseTable T) V U.stageRegion (-1) h (x, Z.paste U.δ w x L) pre →
      pre.1 ∈ collar U.δ w ∪ bridge U.δ w → pre = (pre.1, Z.paste U.δ w pre.1 L))
  rw [lo]
  exact law

set_option maxHeartbeats 4000000 in
/-- Combined enhanced continuous flow selection (`flowOK ∧ enhanced`), actual
high-jet `mapOK` selection, and universal sharp root/displacement comparison
on ONE common physical geometry `U' = bridgeAdmissionGeometry U (P_crit + max B D)`
and independent positive rectangle `(0, R] × (0, H]`. -/
theorem uniform_enhanced_flow_on_common_geometry {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) :
    ∃ R > (0 : ℝ), ∃ H > (0 : ℝ), ∃ P > (0 : ℝ), ∃ Q > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ CW > (0 : ℝ),
      ∃ A ≥ (1 : ℝ), ∃ E ≥ (1 : ℝ), ∃ M > (0 : ℝ), ∃ W ≥ (1 : ℝ),
      ∃ C > (0 : ℝ), ∃ K > (0 : ℝ), ∃ Q_seed ≥ (1 : ℝ), ∃ ℓ > (0 : ℝ), ∃ B > (0 : ℝ), ∃ D ≥ (1 : ℝ),
      ∃ B_enh > (0 : ℝ), ∃ ℓ_enh > (0 : ℝ),
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0 : ℝ), ∃ P_crit ≥ (1 : ℝ),
      let U' := bridgeAdmissionGeometry U (P_crit + max B D)
      U.valid ∧ U'.valid ∧ U'.stageRegion = ball 0 d ∧ U'.graphRegion = ball 0 (d / 2) ∧
      U'.driftLo = 1 / 16 ∧ U'.driftHi = 3 ∧
      (∀ J ∈ G, critical J U' (φ J)) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U'.Llo U'.Lhi, ∀ p ∈ U'.stageRegion, coords p (r^2) (r^2 * L) ∈ disc Ω) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L - center J| ≤ CW * r → L ∈ Ioo U'.Llo U'.Lhi) ∧
      ∀ J ∈ G, ∀ r ∈ Ioc 0 R,
        (∃ (Sf : Wing → Plane → ℝ) (Zf : Selection), flowOK U' (φ J) J r Zf ∧
          enhanced U' (φ J) J r B_enh ℓ_enh Zf ∧
          ∀ w, FlowCollarData J U (φ J) w d r B (Sf w) ∧
            Zf.m w = (fun x L => φ J x + r^2 * Sf w (x, L))) ∧
        (∀ θ : F.Param, ∀ h ∈ Ioc 0 H,
          ∃ (S : Wing → Plane → ℝ) (e : Wing → Plane ≃ₜ Plane) (a : Wing → ℝ → ℝ)
            (N : Wing → ℝ → ℕ) (y : Wing → ℝ → ℝ),
            let T := F.atParam θ
            let Z := gluedSelection T J (φ J) U d r h S a N
            mapOK U' (φ J) J T r h Z ∧
            ∀ w, HighBridgeSeed T J (φ J) U w d r h A E M W C K Q_seed ℓ B (S w) (e w) (a w) (N w) (y w) ∧
              (∀ L ∈ Icc U.Llo U.Lhi, ∀ i ≤ N w L + 1, ∀ t ∈ Icc (3 * U.δ / 4) (a w L),
                let p := point T J (φ J) w d r h (S w) i (t, L)
                p = (p.1, Z.paste U.δ w p.1 L)) ∧
              (∀ L ∈ Icc U.Llo U.Lhi, Z.u w 0 L = y w L) ∧
              ∀ L ∈ Icc U.Llo U.Lhi, ∀ t ∈ Icc (3 * U.δ / 4) (a w L), ∀ i ≤ N w L + 1,
                let q := scaledPhase T J (φ J) w d r h (S w) i
                ∃ ch : TargetChart q (t, L), ContDiffAt ℝ 7 ch.phase (target q (t, L)) ∧
                  ContDiffAt ℝ 7 ch.height (target q (t, L)) ∧
                  ∀ k ≤ 7, ‖iteratedFDeriv ℝ k ch.height (target q (t, L))‖ ≤ D) ∧
        (∀ f, flowOK U' (φ J) J r f →
          ∃ lamf, simple J f r CW c lamf ∧
            ∀ θ : F.Param, ∀ h ∈ Ioc 0 H, ∀ m, mapOK U' (φ J) J (F.atParam θ) r h m →
              ∃ lamm, simple J m r CW c lamm ∧
                |lamm - lamf - coefficient J (F.atParam θ) * h^2 * r^4| ≤
                  P * h^2 * r^5 + (Q / r) * Real.exp (-κ / r^2)) ∧
        (∀ θ : F.Param, ∀ h ∈ Ioc 0 H, ∀ m, mapOK U' (φ J) J (F.atParam θ) r h m →
          ∃ lamm, simple J m r CW c lamm) := by
  obtain ⟨Bt, Bt1, tables⟩ := A06.family_bounds F
  have Bt0 := zero_le_one.trans Bt1
  let η := 1 / (128 * Bt)
  have ep : 0 < η := by have := zero_lt_one.trans_le Bt1; positivity
  have tiny : Bt * η ≤ 1 / 128 := by
    have nz := (zero_lt_one.trans_le Bt1).ne'
    dsimp [η]; field_simp [nz]; ring_nf; exact le_rfl
  have ηweak : η ≤ 1 / 128 := by
    have e := mul_le_mul_of_nonneg_right Bt1 ep.le
    linarith only [e, tiny]
  obtain ⟨b, Kb, tight⟩ := field_box hΩ hn ep
  let box := weaken_field_tolerance tight ηweak
  obtain ⟨Dr, _, rates⟩ := uniform_rate_derivative hΩ hn box
  let Ω' : Radii := fun i => min (Ω i) (b / 8)
  have bp := tight.radius_pos
  have smaller (i : Fin 4) : 0 < Ω' i ∧ Ω' i < ρ i :=
    ⟨lt_min (hΩ i).1 (by positivity), (min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨Rc, Rcp, hf, hfp, hc, hhc, Bc, Bcp, Bll, Bllp, Bm, Bmp, Bv, Bvp, KΓ, kg, Cc, Ccp, ℓc, ℓcp,
    Kf, Kf1, Df, Df1, ac, acp, Kc, Kc1, Ec, Ecp, c, cp, Vc, Vcp, CWc, CWcp, Bt', Bt'1, Kb', Kb'1, Db', Db'1,
    Bs, Bs1, Ks, Ks1, Ds, Ds1, Uc, φc, dc, dcp, θ₀, b', b'p, Asigned, Asigned0, psigned, P_root, Prp, Q_root, Qrp,
    box', da', tables', params', validc, regionc, critc, marginc, winc, domc, coefc, selectedc⟩ :=
    uniform_actual_sharp_local_displacement smaller hn F 0 0
  obtain ⟨Rm, Rmp, Hm, Hmp, A, A1, E, E1, M, Mp, W, W1, C, Cp, K, Kp, Q_seed, Q_seed1, ℓ, ℓp, B, Bp, D, D1,
    B_enh, Bp_enh, ℓ_enh, lp_enh, U, φ, d, dp, P_crit, P_crit1, valid, valid', region, graph, lo, hi, crit, dom, win, select⟩ :=
    uniform_enhanced_high_map_pair smaller hn F (3 * CWc)
  let U' := bridgeAdmissionGeometry U (P_crit + max B D)
  have region' : U'.stageRegion = ball 0 d := region
  let k := c / 2
  have kp : 0 < k := half_pos cp
  have Kf0 := zero_le_one.trans Kf1
  have Kb0 := zero_le_one.trans tight.bound_one
  have probec : ((dc / 2, 0) : Plane) ∈ Uc.stageRegion := by
    rw [regionc, mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨by change |dc / 2| < dc; rw [abs_of_pos (half_pos dcp)]; linarith only [dcp], by simpa using dcp⟩
  have dca : dc ≤ b / 2 := by
    have p := domc Rc ⟨Rcp, le_rfl⟩ Uc.Llo ⟨le_rfl, validc.2.1.le⟩ _ probec 0
    have e : dc / 2 < b / 8 := by
      simpa [coords, Complex.norm_real, Real.norm_eq_abs, abs_of_pos dcp] using
        (p.trans_le (min_le_right (Ω 0) (b / 8)) : ‖coords (dc / 2, 0) (Rc^2) (Rc^2 * Uc.Llo) 0‖ < b / 8)
    linarith only [e, bp]
  have paramsc (r : ℝ) (hr : r ∈ Ioc 0 Rc) (L : ℝ) (hl : L ∈ Icc Uc.Llo Uc.Lhi) :
      r^2 ≤ b / 2 ∧ |r^2 * L| ≤ b / 2 := by
    have p := domc r hr L hl _ probec
    have e : r^2 < b / 8 := by
      simpa [coords, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)] using
        ((p 2).trans_le (min_le_right (Ω 2) (b / 8)))
    have f : |r^2 * L| < b / 8 := by
      simpa [coords, Complex.norm_real, Real.norm_eq_abs] using
        ((p 3).trans_le (min_le_right (Ω 3) (b / 8)))
    exact ⟨by linarith only [e, bp], by linarith only [f, bp]⟩
  have probe : ((d / 2, 0) : Plane) ∈ U'.stageRegion := by
    rw [region', mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨by change |d / 2| < d; rw [abs_of_pos (half_pos dp)]; linarith only [dp], by simpa using dp⟩
  have da : d ≤ b / 2 := by
    have p := dom Rm ⟨Rmp, le_rfl⟩ U'.Llo ⟨le_rfl, valid'.2.1.le⟩ _ probe 0
    have e : d / 2 < b / 8 := by
      simpa [coords, Complex.norm_real, Real.norm_eq_abs, abs_of_pos dp] using
        (p.trans_le (min_le_right (Ω 0) (b / 8)) : ‖coords (d / 2, 0) (Rm^2) (Rm^2 * U'.Llo) 0‖ < b / 8)
    linarith only [e, bp]
  have hlt : max U'.Llo Uc.Llo < min U'.Lhi Uc.Lhi := by
    obtain ⟨J₀, hJ₀⟩ := hn.1
    have h₁ := win J₀ hJ₀ Rm ⟨Rmp, le_rfl⟩ (center J₀) (by rw [sub_self, abs_zero]; positivity)
    have h₂ := winc J₀ hJ₀ Rc ⟨Rcp, le_rfl⟩ (center J₀) (by rw [sub_self, abs_zero]; positivity)
    exact max_lt (lt_min valid'.2.1 (h₁.1.trans_lt h₂.2)) (lt_min (h₂.1.trans_le h₁.2) validc.2.1)
  let Qf := flowShieldAmplitudeCross U' Uc d dc Kb Kf
  let Qm := mapShieldAmplitudeCross U' Uc Bt Kb Kf d dc
  let Qs := 2 * (Qf + Qm) + 1
  let κ := min (flowShieldDecayCross U' Uc) (shieldDecayCross U' Uc)
  have Qf0 : 0 ≤ Qf := flowShieldAmplitudeCross_nonneg dp.le dcp.le
  have Qm0 : 0 ≤ Qm := mapShieldAmplitudeCross_nonneg dp.le dcp.le
  have Qsp : 0 < Qs := by unfold Qs; positivity
  have dfp : 0 < flowShieldDecayCross U' Uc := flowShieldDecayCross_pos valid' validc
  have dmp : 0 < shieldDecayCross U' Uc := shieldDecayCross_pos valid' validc
  have κp : 0 < κ := lt_min dfp dmp
  let R₀ := min (2 * Rm) Rc
  have R₀p : 0 < R₀ := lt_min (by positivity) Rcp
  obtain ⟨R, hr, tests⟩ := admission_radius_rectangle_cross (U := U') (Uc := Uc) (R₀ := R₀)
    (Q := Qs) (κ := κ) (c := k) valid' validc hlt R₀p Qsp.le κp kp CWcp Bllp.le
  obtain ⟨H, hh, hTests⟩ := admission_step_rectangle_cross (U := U') (Uc := Uc) (H₀ := min Hm hc)
    valid' validc Bt1 tight.bound_one Kf0 (lt_min Hmp hhc.1)
  let Q_disp := Q_root + 2 * Qs / k
  have Qp : 0 < Q_disp := by unfold Q_disp; positivity
  have radm {r : ℝ} (h : r ∈ Ioc 0 R) : r ∈ Ioc 0 Rm :=
    ⟨h.1, by
      have b₁ := h.2.trans (hr.2.trans (div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)))
      linarith only [b₁]⟩
  have radc {r : ℝ} (h : r ∈ Ioc 0 R) : r ∈ Ioc 0 Rc :=
    ⟨h.1, by
      have b₁ := h.2.trans (hr.2.trans (div_le_div_of_nonneg_right (min_le_right ..) (by norm_num)))
      linarith only [b₁, Rcp]⟩
  have stepm {h : ℝ} (ht : h ∈ Ioc 0 H) : h ∈ Ioc 0 Hm :=
    ⟨ht.1, ht.2.trans (hh.2.trans (min_le_left ..))⟩
  have stepc {h : ℝ} (ht : h ∈ Ioc 0 H) : h ∈ Ioc 0 hc :=
    ⟨ht.1, ht.2.trans (hh.2.trans (min_le_right ..))⟩
  have newWin (J : Data ρ) (hj : J ∈ G) (r : ℝ) (h : r ∈ Ioc 0 R) (L : ℝ)
      (hl : |L - center J| ≤ (2 * CWc) * r) : L ∈ Ioo U'.Llo U'.Lhi := by
    have hrm := radm h
    have pos := mul_pos CWcp h.1
    have hleft := win J hj r hrm (L - CWc * r) (by
      have tr : |L - CWc * r - center J| ≤ |L - center J| + |-(CWc * r)| := by
        rw [show L - CWc * r - center J = (L - center J) + (-(CWc * r)) by ring]
        exact abs_add_le ..
      rw [abs_neg, abs_of_pos pos] at tr
      linarith only [hl, tr])
    have hright := win J hj r hrm (L + CWc * r) (by
      have tr : |L + CWc * r - center J| ≤ |L - center J| + |CWc * r| := by
        rw [show L + CWc * r - center J = (L - center J) + CWc * r by ring]
        exact abs_add_le ..
      rw [abs_of_pos pos] at tr
      linarith only [hl, tr])
    exact ⟨by linarith only [hleft.1, pos], by linarith only [hright.2, pos]⟩
  have newWinInter (J : Data ρ) (hj : J ∈ G) (r : ℝ) (h : r ∈ Ioc 0 R) (L : ℝ)
      (hl : |L - center J| ≤ (2 * CWc) * r) : L ∈ Ioo (max U'.Llo Uc.Llo) (min U'.Lhi Uc.Lhi) := by
    have hm := newWin J hj r h L hl
    have hc' : L ∈ Ioo Uc.Llo Uc.Lhi := by
      apply winc J hj Rc ⟨Rcp, le_rfl⟩
      have twoR : 2 * r ≤ Rc := by
        have hb := h.2.trans (hr.2.trans (div_le_div_of_nonneg_right (min_le_right ..) (by norm_num)))
        linarith only [hb]
      nlinarith only [hl, twoR, CWcp]
    exact ⟨max_lt hm.1 hc'.1, lt_min hm.2 hc'.2⟩
  refine ⟨R, hr.1, H, hh.1, P_root, Prp, Q_disp, Qp, κ, κp, k / 2, half_pos kp, 2 * CWc, by positivity,
    A, A1, E, E1, M, Mp, W, W1, C, Cp, K, Kp, Q_seed, Q_seed1, ℓ, ℓp, B, Bp, D, D1,
    B_enh, Bp_enh, ℓ_enh, lp_enh, U, φ, d, dp, P_crit, P_crit1, valid, valid', region', graph, lo, rfl, crit,
    (fun r hr' L hl p hp i => (dom r (radm hr') L hl p hp i).trans_le (min_le_left ..)),
    newWin, ?_⟩
  intro J hj r hR
  have rp := hR.1
  have ⟨r1, rd, rw, bracket, derSmall⟩ := tests r hR
  have wide : 2 * r ≤ commonCutoff U' Uc / 2 := by
    have hδp := commonCutoff_pos valid' validc
    linarith only [rd, hδp]
  have rq : r^2 ≤ r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have domF (L : ℝ) (hl : L ∈ Icc Uc.Llo Uc.Lhi) := paramsc r (radc hR) L hl
  obtain ⟨Y, lamf₀, pair, numeric⟩ := selectedc J hj r (radc hR)
  obtain ⟨flowWitness, mapWitness⟩ := select J hj r (radm hR)
  obtain ⟨reg, db, _⟩ := rates J hj
  have ref (w : Wing) (L : ℝ) (hl : L ∈ Icc Uc.Llo Uc.Lhi) :
      ReferenceSlice J Uc w b dc r L Kb Kf (Y w) :=
    selected_reference_slice box hΩ hn hj validc (critc J hj) regionc dcp dca rp r1 Kf0 hl
      (domF L hl).1 (domF L hl).2 (pair.transverse.actual.selected.wings w)
      (pair.transverse.actual.estimates w) reg db
  have ef : Real.exp (-flowShieldDecayCross U' Uc / r^2) ≤ Real.exp (-κ / r^2) := by
    apply Real.exp_le_exp.mpr
    have k_le : κ ≤ flowShieldDecayCross U' Uc := min_le_left ..
    exact div_le_div_of_nonneg_right (neg_le_neg k_le) (sq_nonneg r)
  have em : Real.exp (-shieldDecayCross U' Uc / r^2) ≤ Real.exp (-κ / r^2) := by
    apply Real.exp_le_exp.mpr
    have k_le : κ ≤ shieldDecayCross U' Uc := min_le_right ..
    exact div_le_div_of_nonneg_right (neg_le_neg k_le) (sq_nonneg r)
  have ec : Real.exp (-shieldDecay Uc / r^2) ≤ Real.exp (-κ / r^2) := by
    apply Real.exp_le_exp.mpr
    have hδ : commonCutoff U' Uc ≤ Uc.δ := min_le_right ..
    have hδp : 0 < commonCutoff U' Uc := commonCutoff_pos valid' validc
    have hsq : (commonCutoff U' Uc / 4)^2 ≤ (Uc.δ / 4)^2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hδ (by norm_num)) 2
    have hdec : shieldDecayCross U' Uc ≤ shieldDecay Uc :=
      mul_le_mul_of_nonneg_left hsq (by norm_num [comparisonExponent] : (0 : ℝ) ≤ comparisonExponent)
    have k_le : κ ≤ shieldDecay Uc := (min_le_right ..).trans hdec
    exact div_le_div_of_nonneg_right (neg_le_neg k_le) (sq_nonneg r)
  have flowCapture (f : Selection) (hf : flowOK U' (φ J) J r f) :
      ∃ lamf, simple J f r (2 * CWc) (k / 2) lamf ∧
        |lamf - lamf₀| ≤ (Qs / k) / r * Real.exp (-κ / r^2) := by
    apply root_from_wing_shields_cross valid' hlt rp CWcp kp Bllp.le (newWinInter J hj r hR)
      (reference_split_flow pair.transverse validc rp cp) pair.matching.simpleRoot.1 hf.1 ?_
      rw bracket derSmall
    intro L hl w
    have hL_U' : L ∈ Icc U'.Llo U'.Lhi := ⟨(le_max_left ..).trans hl.1, hl.2.trans (min_le_left ..)⟩
    have hL_Uc : L ∈ Icc Uc.Llo Uc.Lhi := ⟨(le_max_right ..).trans hl.1, hl.2.trans (min_le_right ..)⟩
    have e := admitted_flow_shield_cross (w := w) box hj valid' validc region' da rp r1 Kf0
      hL_U' (domF L hL_Uc).1 (domF L hL_Uc).2 hf (ref w L hL_Uc)
    have b_le : Qf ≤ Qs / 2 := by dsimp [Qs]; linarith only [Qm0]
    have err := e.trans ((mul_le_mul_of_nonneg_left ef Qf0).trans
      (mul_le_mul_of_nonneg_right b_le (Real.exp_pos _).le))
    simpa [innerFlowReading] using err
  have numericCapture (θ : F.Param) (h : ℝ) (ht : h ∈ Ioc 0 H) :
      ∃ lamm₀, |lamm₀ - lamf₀ - coefficient J (F.atParam θ) * h^2 * r^4| ≤
        P_root * h^2 * r^5 + (Q_root / r) * Real.exp (-κ / r^2) ∧
        ∀ m, mapOK U' (φ J) J (F.atParam θ) r h m →
          ∃ lamm, simple J m r (2 * CWc) (k / 2) lamm ∧
            |lamm - lamm₀| ≤ (Qs / k) / r * Real.exp (-κ / r^2) := by
    obtain ⟨small, travelCut, loss, space⟩ := hTests h ht
    have cap : 3 * (h * r) ≤ commonCutoff U' Uc / (4 * r) := by
      apply (le_div_iff₀ (by positivity : 0 < 4 * r)).mpr
      have a := mul_le_of_le_one_left (sq_nonneg r) small.upper
      nlinarith only [a, rq, rd]
    obtain ⟨S, e, asₕ, N, y, lamm₀, _, actual, compared, root, moments, loc, sharp⟩ :=
      numeric θ h (stepc ht)
    let T := F.atParam θ
    let M₀ := gluedSelection T J (φc J) Uc dc r h S asₕ N
    have rInv : r ≤ 1 / r := (le_div_iff₀ rp).mpr (by nlinarith only [rq, r1])
    have error : |lamm₀ - lamf₀ - coefficient J T * h^2 * r^4| ≤
        P_root * h^2 * r^5 + (Q_root / r) * Real.exp (-κ / r^2) := by
      refine sharp.trans (add_le_add (le_refl _) ?_)
      have b_le := mul_le_mul (mul_le_mul_of_nonneg_left rInv Qrp.le) ec (Real.exp_pos _).le
        (by positivity : 0 ≤ Q_root * (1 / r))
      simpa only [mul_one_div] using b_le
    refine ⟨lamm₀, error, ?_⟩
    intro m hm
    have ms := reference_split_map (fun w => (actual w).1) root validc rp
    apply root_from_wing_shields_cross valid' hlt rp CWcp kp Bllp.le (newWinInter J hj r hR)
      ms root.simpleRoot.1 hm.1 ?_ rw bracket derSmall
    intro L hl w
    have hL_U' : L ∈ Icc U'.Llo U'.Lhi := ⟨(le_max_left ..).trans hl.1, hl.2.trans (min_le_left ..)⟩
    have hL_Uc : L ∈ Icc Uc.Llo Uc.Lhi := ⟨(le_max_right ..).trans hl.1, hl.2.trans (min_le_right ..)⟩
    have b_le : Qm ≤ Qs / 2 := by dsimp [Qs]; linarith only [Qf0]
    obtain ⟨row, inv, wt⟩ := tables θ
    have E_bd := admitted_map_shield_cross (M₀ := M₀) (w := w) tight hΩ hn hj ep.le
      (ηweak.trans (by norm_num)) Bt0 tiny valid' validc region' regionc dp
      (da.trans (by linarith only [bp])) (dca.trans (by linarith only [bp]))
      rp r1 wide Kf0 ((domF L hL_Uc).1.trans (by linarith only [bp]))
      ((domF L hL_Uc).2.trans (by linarith only [bp]))
      small row inv wt (F.order θ.1 θ.2) travelCut loss space cap hm hL_U' (ref w L hL_Uc)
      (by
        obtain ⟨k_ch, z_ch, ch, _⟩ := (actual w).2 L hL_Uc 0 ⟨le_rfl, (half_pos validc.1).le⟩
        exact ⟨k_ch, z_ch, ch⟩)
    exact E_bd.trans ((mul_le_mul_of_nonneg_left em Qm0).trans
      (mul_le_mul_of_nonneg_right b_le (Real.exp_pos _).le))
  refine ⟨flowWitness, (fun θ h ht => mapWitness θ h (stepm ht)), ?_, ?_⟩
  · intro f hf
    obtain ⟨lamf, froot, ferr⟩ := flowCapture f hf
    refine ⟨lamf, froot, ?_⟩
    intro θ h ht m hm
    obtain ⟨lamm₀, referr, mtransfer⟩ := numericCapture θ h ht
    obtain ⟨lamm, mroot, merr⟩ := mtransfer m hm
    refine ⟨lamm, mroot, ?_⟩
    have e := abs_add_le (lamm₀ - lamf₀ - coefficient J (F.atParam θ) * h^2 * r^4) ((lamm - lamm₀) - (lamf - lamf₀))
    rw [show lamm₀ - lamf₀ - coefficient J (F.atParam θ) * h^2 * r^4 + ((lamm - lamm₀) - (lamf - lamf₀)) =
      lamm - lamf - coefficient J (F.atParam θ) * h^2 * r^4 by ring] at e
    exact e.trans (by
      have b_le := (abs_sub (lamm - lamm₀) (lamf - lamf₀)).trans (add_le_add merr ferr)
      unfold Q_disp
      linarith only [b_le, referr, show (Q_root + 2 * Qs / k) / r * Real.exp (-κ / r^2) =
        Q_root / r * Real.exp (-κ / r^2) + 2 * ((Qs / k) / r * Real.exp (-κ / r^2)) by ring])
  · intro θ h ht m hm
    obtain ⟨_, _, tr⟩ := numericCapture θ h ht
    obtain ⟨lam, root, _⟩ := tr m hm
    exact ⟨lam, root⟩

/-- Literal Theorem A(ii) enhanced continuous flow selection on ONE common
physical geometry `U'`, critical curve `φ`, and independent positive rectangle
`(0, r₀] × (0, h₀]`: chooses ONE `flow J r` (before tableau `θ` and step `h`)
satisfying BOTH `flowOK` and literal `StatementA.enhanced` on both wings, while
preserving all literal frozen Theorem A(i) assertions. -/
theorem theorem_a_ii_enhanced_flow_selection {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) :
    ∃ r₀ > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ CW > (0 : ℝ), ∃ M : ℤ,
    ∃ B_enh > (0 : ℝ), ∃ ℓ_enh > (0 : ℝ),
    ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ flow : Data ρ → ℝ → Selection,
      U.valid ∧
      (∀ r ∈ Ioc 0 r₀, ∀ L ∈ Icc U.Llo U.Lhi, ∀ X ∈ U.stageRegion,
        ![(X.1 : ℂ), (X.2 : ℂ), ((r^2 : ℝ) : ℂ), ((r^2 * L : ℝ) : ℂ)] ∈ disc Ω) ∧
      (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 r₀, ∀ L, |L - center J| ≤ CW * r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 r₀,
        flowOK U (φ J) J r (flow J r) ∧ enhanced U (φ J) J r B_enh ℓ_enh (flow J r)) ∧
      (∀ J ∈ G, ∀ θ r h, rect r₀ h₀ r h →
        (∃ f, flowOK U (φ J) J r f) ∧ (∃ m, mapOK U (φ J) J (F.atParam θ) r h m) ∧
        ∀ f, flowOK U (φ J) J r f → ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
          ∃ lamf lamm, simple J f r CW c lamf ∧ simple J m r CW c lamm ∧
            |lamm - lamf - coefficient J (F.atParam θ) * h^2 * r^4| ≤
              C * (h^2 * r^5 + h^3 * r^5 + tail M c r)) := by
  classical
  obtain ⟨R, Rp, H, Hp, P, Pp, Q, Qp, κ, κp, c, cp, CW, CWp,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, B, _, D, _,
    B_enh, Bp_enh, ℓ_enh, lp_enh, U, φ, d, _, P_crit, _,
    _, valid, _, _, _, _, crit, dom, win, body⟩ :=
    uniform_enhanced_flow_on_common_geometry hΩ hn F
  let U' := bridgeAdmissionGeometry U (P_crit + max B D)
  have hflow_ex : ∀ J : Data ρ, ∀ r : ℝ, ∃ Zf : Selection,
      (J ∈ G → r ∈ Ioc 0 R →
        flowOK U' (φ J) J r Zf ∧ enhanced U' (φ J) J r B_enh ℓ_enh Zf) := by
    intro J r
    by_cases hJ : J ∈ G
    · by_cases hr : r ∈ Ioc 0 R
      · obtain ⟨_, Zf, hfl, henh, _⟩ := (body J hJ r hr).1
        exact ⟨Zf, fun _ _ => ⟨hfl, henh⟩⟩
      · exact ⟨⟨fun _ _ _ => 0, fun _ _ _ => 0⟩, fun _ hbad => absurd hbad hr⟩
    · exact ⟨⟨fun _ _ _ => 0, fun _ _ _ => 0⟩, fun hbad _ => absurd hbad hJ⟩
  choose flow hflow using hflow_ex
  let C_A := max P Q
  let c_A := min c κ
  have Cp_A : 0 < C_A := lt_max_iff.mpr (Or.inl Pp)
  have cp_A : 0 < c_A := lt_min cp κp
  refine ⟨R, Rp, H, Hp, C_A, Cp_A, c_A, cp_A, CW, CWp, (1 : ℤ),
    B_enh, Bp_enh, ℓ_enh, lp_enh, U', φ, flow,
    valid, dom, crit, (fun J hj r hr L hl => Ioo_subset_Icc_self (win J hj r hr L hl)),
    (fun J hj r hr => hflow J r hj hr), ?_⟩
  intro J hj θ r h hrect
  refine ⟨⟨flow J r, (hflow J r hj hrect.1).1⟩, ?_, ?_⟩
  · obtain ⟨S, _, a, N, _, hm, _⟩ := (body J hj r hrect.1).2.1 θ h hrect.2
    exact ⟨gluedSelection (F.atParam θ) J (φ J) U d r h S a N, hm⟩
  · intro f hf m hm
    obtain ⟨lamf, hf_simple, h_cont⟩ := (body J hj r hrect.1).2.2.1 f hf
    obtain ⟨lamm, hm_simple, h_disp⟩ := h_cont θ h hrect.2 m hm
    have rp := hrect.1.1
    have hp := hrect.2.1
    refine ⟨lamf, lamm, simple_mono_slope hf_simple rp (min_le_left ..),
      simple_mono_slope hm_simple rp (min_le_left ..), ?_⟩
    have hP : P * h^2 * r^5 ≤ C_A * (h^2 * r^5) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left P Q) (by positivity)
    have hExp : Real.exp (-κ / r^2) ≤ Real.exp (-c_A / r^2) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (min_le_right ..)) (sq_nonneg r))
    have hQ : (Q / r) * Real.exp (-κ / r^2) ≤ C_A * tail (1 : ℤ) c_A r := by
      have htail : tail (1 : ℤ) c_A r = (1 / r) * Real.exp (-c_A / r^2) := by
        unfold tail
        rw [zpow_neg_one, one_div]
      rw [htail]
      have h₁ : Q / r ≤ C_A * (1 / r) := by
        rw [div_eq_mul_inv, mul_one_div, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (le_max_right ..) (inv_nonneg.mpr rp.le)
      calc
        (Q / r) * Real.exp (-κ / r^2)
          ≤ (C_A * (1 / r)) * Real.exp (-κ / r^2) :=
            mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
        _ ≤ (C_A * (1 / r)) * Real.exp (-c_A / r^2) :=
            mul_le_mul_of_nonneg_left hExp (by positivity)
        _ = C_A * ((1 / r) * Real.exp (-c_A / r^2)) := by ring
    have hCubic : 0 ≤ C_A * (h^3 * r^5) := by positivity
    calc
      |lamm - lamf - coefficient J (F.atParam θ) * h^2 * r^4|
        ≤ P * h^2 * r^5 + (Q / r) * Real.exp (-κ / r^2) := h_disp
      _ ≤ C_A * (h^2 * r^5) + C_A * tail (1 : ℤ) c_A r := add_le_add hP hQ
      _ ≤ C_A * (h^2 * r^5) + C_A * (h^3 * r^5) + C_A * tail (1 : ℤ) c_A r := by linarith only [hCubic]
      _ = C_A * (h^2 * r^5 + h^3 * r^5 + tail (1 : ℤ) c_A r) := by ring

end
end RKPilot.SmallStep.CompactFold.EnhancedFlow
