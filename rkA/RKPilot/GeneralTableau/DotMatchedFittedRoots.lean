module
public import RKPilot.GeneralTableau.DotMatchedFittedFamily
import all RKPilot.GeneralTableau.DotGeneralSectionReference
import all RKPilot.GeneralTableau.Collar

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings AdmissionJets
open CommonCompletion ActualDetuningReadback ActualGluedWingReadback
open FlowLimit EnhancedFlow NumericRoot NumericRoot.Sharp MatchedCollar
open scoped ContDiff Topology
noncomputable section


/-! Apply the cross-domain estimates of EnhancedFlowSelection to the
new physical pair. The stopped comparison family only supplies a root
bracket and a slope bound. No numerical witnesses are identified. -/

set_option maxHeartbeats 3500000 in
theorem uniform_fitted_roots {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ c > (0:ℝ), ∃ CW > (0:ℝ),
    ∃ Be > (0:ℝ), ∃ ℓe > (0:ℝ), ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ,
    ∃ d > (0:ℝ), ∃ X : FittedData ρ, FittedFamily G F U φ R H Be ℓe X ∧
      U.valid ∧ U.stageRegion = ball 0 d ∧ U.graphRegion = ball 0 (d/2) ∧ U.driftHi = 3 ∧
      (∀ J∈G, critical J U (φ J)) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      (∀ J∈G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Ioo U.Llo U.Lhi) ∧
      ∀ J∈G, ∀ r∈Ioc 0 R,
        (∀ f, flowOK U (φ J) J r f → ∃ lamf, simple J f r CW c lamf) ∧
        (∀ θ : F.Param, ∀ h ∈ Ioc 0 H, ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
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
  obtain ⟨Rm,Rmp,Hm,Hmp,Be,Bep,ℓe,ℓep,U',φ,d,dp,X,valid',region',graph,_,hi,crit,win,dom,fit⟩ :=
    uniform_fitted_pair smaller hn F (3 * CWc)
  let k := c / 2
  have kp : 0 < k := half_pos cp
  have Kf0 := zero_le_one.trans Kf1
  obtain ⟨dca,paramsc⟩ := field_box_margins (Ω := Ω) bp dcp Rcp validc regionc domc
  obtain ⟨da,_⟩ := field_box_margins (Ω := Ω) bp dp Rmp valid' region' dom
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
  refine ⟨R,hr.1,H,hh.1,k / 2,half_pos kp,2 * CWc,by positivity,Be,Bep,ℓe,ℓep,U',φ,d,dp,X,
    fit.restrict (radm ⟨hr.1,le_rfl⟩).2 (stepm ⟨hh.1,le_rfl⟩),valid',region',graph,hi,crit,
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
  constructor
  · intro f hf
    obtain ⟨l,sm,_⟩ := flowCapture f hf
    exact ⟨l,sm⟩
  intro θ h ht m hm
  obtain ⟨small, travelCut, loss, space⟩ := hTests h ht
  have cap : 3 * (h * r) ≤ commonCutoff U' Uc / (4 * r) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * r)).mpr
    have a := mul_le_of_le_one_left (sq_nonneg r) small.upper
    nlinarith only [a, rq, rd]
  obtain ⟨S, e, asₕ, N, y, lamm₀, _, actual, compared, root, moments, loc, sharp⟩ :=
    numeric θ h (stepc ht)
  let T := F.atParam θ
  let M₀ := gluedSelection T J (φc J) Uc dc r h S asₕ N
  suffices ∃ lamm, simple J m r (2 * CWc) (k / 2) lamm ∧
      |lamm - lamm₀| ≤ (Qs / k) / r * Real.exp (-κ / r^2) by
    obtain ⟨l,sm,_⟩ := this
    exact ⟨l,sm⟩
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

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
