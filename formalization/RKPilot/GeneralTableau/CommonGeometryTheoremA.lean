module
public import RKPilot.GeneralTableau.CommonGeometryRoots

/-! Constructive synthesis of the actual high-jet flow/map admissions
and the universal sharp displacement theorem on ONE common physical
geometry `U' = bridgeAdmissionGeometry U (P_crit + max B D)`.

Proves:
1. `uniform_actual_high_map_pair_displacement`: retains all actual
   `flowOK`, `mapOK`, `FlowCollarData`, `HighBridgeSeed`, phase-point,
   section, and order-7 target-jet certificates from
   `AdmissionJets.uniform_actual_high_map_pair`, together with the
   universal simple-root and exponential-tail displacement comparison
   for ANY `flowOK` and `mapOK` selections on the same `U'`, on an
   explicit independently positive rectangle `(0, R] × (0, H]`.
2. `uniform_common_geometry_independent_displacement`: clean combined
   export of `FullAdmissionNonempty G F U' φ R H` and the universal
   displacement theorem on `U'`.
3. `uniform_theorem_A_part_i`: literal frozen Theorem A(i) specification
   from `RKPilot.SmallStep.Statement`. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp OverlapOrbit BridgeDetuning
open CoupledTransport.SelectedWing ActualGluedWingReadback IndependentWings AdmissionJets
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 4000000 in
/-- Combined actual high-jet `flowOK`/`mapOK` selection and universal
root/displacement comparison on the single actual admitted geometry `U'`.
All constants, `U'`, `φ`, and the independent positive faces `R > 0`,
`H > 0` are chosen before `J ∈ G`, `r ∈ (0, R]`, `θ ∈ F.Param`, and
`h ∈ (0, H]`. -/
theorem uniform_actual_high_map_pair_displacement {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ P > (0:ℝ), ∃ Q > (0:ℝ), ∃ κ > (0:ℝ), ∃ c > (0:ℝ), ∃ CW > (0:ℝ),
      ∃ A ≥ (1:ℝ), ∃ E ≥ (1:ℝ), ∃ M > (0:ℝ), ∃ W ≥ (1:ℝ),
      ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∃ Q_seed ≥ (1:ℝ), ∃ ℓ > (0:ℝ), ∃ B > (0:ℝ), ∃ D ≥ (1:ℝ),
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ), ∃ P_crit ≥ (1:ℝ),
      let U' := bridgeAdmissionGeometry U (P_crit + max B D)
      U.valid ∧ U'.valid ∧ U'.stageRegion = ball 0 d ∧ U'.graphRegion = ball 0 (d / 2) ∧
      U'.driftLo = 1 / 16 ∧ U'.driftHi = 3 ∧
      (∀ J ∈ G, critical J U' (φ J)) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U'.Llo U'.Lhi, ∀ p ∈ U'.stageRegion, coords p (r^2) (r^2 * L) ∈ disc Ω) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L - center J| ≤ CW * r → L ∈ Ioo U'.Llo U'.Lhi) ∧
      ∀ J ∈ G, ∀ r ∈ Ioc 0 R,
        (∃ (Sf : Wing → Plane → ℝ) (Zf : Selection), flowOK U' (φ J) J r Zf ∧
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
    U, φ, d, dp, P_crit, P_crit1, valid, valid', region, graph, lo, hi, crit, dom, win, select⟩ :=
    uniform_actual_high_map_pair smaller hn F (3 * CWc)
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
    U, φ, d, dp, P_crit, P_crit1, valid, valid', region', graph, lo, rfl, crit,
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

/-- Common-geometry synthesis of `FullAdmissionNonempty` and the
universal independent-admission root/displacement comparison on the
single actual geometry `U'`. -/
theorem uniform_common_geometry_independent_displacement {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ P > (0:ℝ), ∃ Q > (0:ℝ), ∃ κ > (0:ℝ), ∃ c > (0:ℝ), ∃ CW > (0:ℝ),
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ U.graphRegion = ball 0 (d / 2) ∧
      U.driftLo = 1 / 16 ∧ U.driftHi = 3 ∧
      (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2 * L) ∈ disc Ω) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L - center J| ≤ CW * r → L ∈ Ioo U.Llo U.Lhi) ∧
      FullAdmissionNonempty G F U φ R H ∧
      ∀ J ∈ G, ∀ r ∈ Ioc 0 R,
        (∀ f, flowOK U (φ J) J r f →
          ∃ lamf, simple J f r CW c lamf ∧
            ∀ θ : F.Param, ∀ h ∈ Ioc 0 H, ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
              ∃ lamm, simple J m r CW c lamm ∧
                |lamm - lamf - coefficient J (F.atParam θ) * h^2 * r^4| ≤
                  P * h^2 * r^5 + (Q / r) * Real.exp (-κ / r^2)) ∧
        (∀ θ : F.Param, ∀ h ∈ Ioc 0 H, ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
          ∃ lamm, simple J m r CW c lamm) := by
  obtain ⟨R, Rp, H, Hp, P, Pp, Q, Qp, κ, κp, c, cp, CW, CWp,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, B, _, D, _,
    U, φ, d, dp, P_crit, _, _, valid', region', graph', lo', hi', crit, dom, win, body⟩ :=
    uniform_actual_high_map_pair_displacement hΩ hn F
  let U' := bridgeAdmissionGeometry U (P_crit + max B D)
  refine ⟨R, Rp, H, Hp, P, Pp, Q, Qp, κ, κp, c, cp, CW, CWp, U', φ, d, dp,
    valid', region', graph', lo', hi', crit, dom, win, ⟨?_, ?_⟩, ?_⟩
  · intro J hj r hr
    obtain ⟨_, Zf, hZf, _⟩ := (body J hj r hr).1
    exact ⟨Zf, hZf⟩
  · intro J hj θ r hr h hh
    obtain ⟨S, _, a, N, _, hZ, _⟩ := (body J hj r hr).2.1 θ h hh
    exact ⟨gluedSelection (F.atParam θ) J (φ J) U d r h S a N, hZ⟩
  · intro J hj r hr
    exact (body J hj r hr).2.2

/-- Unconditional proof of the literal frozen Theorem A(i) conjunction
from `RKPilot.SmallStep.Statement` (lines 195–207 of `RKPilot/StatementA.lean`). -/
theorem uniform_theorem_A_part_i {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) :
    ∃ r₀ > (0:ℝ), ∃ h₀ > (0:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∃ CW > (0:ℝ), ∃ M : ℤ,
    ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ,
      U.valid ∧
      (∀ r ∈ Ioc 0 r₀, ∀ L ∈ Icc U.Llo U.Lhi, ∀ X ∈ U.stageRegion,
        ![(X.1:ℂ),(X.2:ℂ),((r^2:ℝ):ℂ),((r^2*L:ℝ):ℂ)] ∈ disc Ω) ∧
      (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 r₀, ∀ L, |L - center J| ≤ CW * r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ J ∈ G, ∀ θ r h, rect r₀ h₀ r h →
        (∃ f, flowOK U (φ J) J r f) ∧ (∃ m, mapOK U (φ J) J (F.atParam θ) r h m) ∧
        ∀ f, flowOK U (φ J) J r f → ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
          ∃ lamf lamm, simple J f r CW c lamf ∧ simple J m r CW c lamm ∧
            |lamm - lamf - coefficient J (F.atParam θ) * h^2 * r^4| ≤
              C * (h^2 * r^5 + h^3 * r^5 + tail M c r)) := by
  obtain ⟨R, Rp, H, Hp, P, Pp, Q, Qp, κ, κp, c, cp, CW, CWp, U, φ, _, _,
    valid, _, _, _, _, crit, dom, win, nonemp, disp⟩ :=
    uniform_common_geometry_independent_displacement hΩ hn F
  let C_A := max P Q
  let c_A := min c κ
  have Cp_A : 0 < C_A := lt_max_iff.mpr (Or.inl Pp)
  have cp_A : 0 < c_A := lt_min cp κp
  refine ⟨R, Rp, H, Hp, C_A, Cp_A, c_A, cp_A, CW, CWp, (1 : ℤ), U, φ,
    valid, dom, crit, (fun J hj r hr L hl => Ioo_subset_Icc_self (win J hj r hr L hl)), ?_⟩
  intro J hj θ r h hrect
  refine ⟨nonemp.1 J hj r hrect.1, nonemp.2 J hj θ r hrect.1 h hrect.2, ?_⟩
  intro f hf m hm
  obtain ⟨lamf, hf_simple, h_cont⟩ := (disp J hj r hrect.1).1 f hf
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
end RKPilot.SmallStep.CompactFold.CommonGeometry
