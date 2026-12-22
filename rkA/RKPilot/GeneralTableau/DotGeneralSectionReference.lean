module
public import RKPilot.GeneralTableau.DotGeneralAdmittedExit
public import RKPilot.GeneralTableau.DotGeneralSignedSection
public import RKPilot.GeneralTableau.DotGeneralSectionSlope
public import RKPilot.GeneralTableau.EnhancedFlowSelection

/-! The reference stopped graphs and the admitted graphs need not agree.
Compare each wing on the common interval of the two physical geometries. -/

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp OverlapOrbit BridgeDetuning
open CoupledTransport.SelectedWing ActualGluedWingReadback IndependentWings AdmissionJets EnhancedFlow
open scoped ContDiff Topology
noncomputable section

private theorem field_box_margins {Ω : Radii} {b d R : ℝ} {U : Uniform}
    (bp : 0 < b) (dp : 0 < d) (Rp : 0 < R) (valid : U.valid) (region : U.stageRegion = ball 0 d)
    (dom : ∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion,
      coords p (r^2) (r^2*L) ∈ disc (fun i => min (Ω i) (b/8))) :
    d ≤ b/2 ∧ ∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, r^2 ≤ b/2 ∧ |r^2*L| ≤ b/2 := by
  have probe : ((d / 2, 0) : Plane) ∈ U.stageRegion := by
    rw [region, mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨by change |d / 2| < d; rw [abs_of_pos (half_pos dp)]; linarith only [dp], by simpa using dp⟩
  constructor
  · have p := dom R ⟨Rp, le_rfl⟩ U.Llo ⟨le_rfl, valid.2.1.le⟩ _ probe 0
    have e : d / 2 < b / 8 := by
      simpa [coords, Complex.norm_real, Real.norm_eq_abs, abs_of_pos dp] using
        (p.trans_le (min_le_right (Ω 0) (b / 8)) : ‖coords (d / 2, 0) (R^2) (R^2 * U.Llo) 0‖ < b / 8)
    linarith only [e, bp]

  intro r hr L hl
  have p := dom r hr L hl _ probe
  have e : r^2 < b / 8 := by
    simpa [coords, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)] using
      ((p 2).trans_le (min_le_right (Ω 2) (b / 8)))
  have f : |r^2 * L| < b / 8 := by
    simpa [coords, Complex.norm_real, Real.norm_eq_abs] using
      ((p 3).trans_le (min_le_right (Ω 3) (b / 8)))
  exact ⟨by linarith only [e, bp], by linarith only [f, bp]⟩

private theorem transfer_stopped_section {ρ : Radii} {n : ℕ} {J : Data ρ} {T : Table n}
    {U : Uniform} {d r h L Bs Ks Ds Kf K C a P Q κ Qs : ℝ} {M f m : Selection}
    {Y : Wing → Plane → ℝ} {bulk term : Wing → ℝ}
    (read : StoppedSection J T U d r h L Bs Ks Ds Kf K C a P Q M Y bulk term)
    (r2 : r^2 ≤ 1) (Q0 : 0 ≤ Q) (ec : Real.exp (-shieldDecay U/r^2) ≤ Real.exp (-κ/r^2))
    (flow : |detuningSplit f r L-detuningSplit (innerFlowReading r Y) r L| ≤ Qs*Real.exp (-κ/r^2))
    (rk : |detuningSplit m r L-detuningSplit M r L| ≤ Qs*Real.exp (-κ/r^2)) :
    |detuningSplit m r L-detuningSplit f r L+sectionResponseCoefficient J T*r^3*(h*r)^2| ≤
      2*P*h^2*r^6+(2*Q+2*Qs)*Real.exp (-κ/r^2) := by
  have t (w : Wing) := (read.terminal w).trans (mul_le_mul_of_nonneg_left ec Q0)
  have u : |r^2*(term .repelling-term .attracting)| ≤ 2*Q*Real.exp (-κ/r^2) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact ((mul_le_of_le_one_left (abs_nonneg _) r2).trans
      ((abs_sub ..).trans (add_le_add (t .repelling) (t .attracting)))).trans_eq (by ring)
  rw [show detuningSplit m r L-detuningSplit f r L+sectionResponseCoefficient J T*r^3*(h*r)^2 =
    (detuningSplit M r L-detuningSplit (innerFlowReading r Y) r L+
      sectionResponseCoefficient J T*r^3*(h*r)^2-r^2*(term .repelling-term .attracting))+
      r^2*(term .repelling-term .attracting)+
    ((detuningSplit m r L-detuningSplit M r L)-
      (detuningSplit f r L-detuningSplit (innerFlowReading r Y) r L)) by ring]
  exact ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add read.sectionDiff u)) ((abs_sub ..).trans (add_le_add rk flow)))).trans_eq (by ring)

set_option maxHeartbeats 3600000 in
/-- All admitted selections on a single geometry, compared with one stopped
pair over the whole prescribed window. The comparison at the two outer
boundaries is independent of the step size. -/
theorem uniform_admitted_section_response {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ W > (0:ℝ), ∃ c > (0:ℝ), ∃ κ > (0:ℝ),
    ∃ B > (0:ℝ), ∃ ℓ > (0:ℝ), ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ,
    ∃ A > (0:ℝ), ∃ P > (0:ℝ), ∃ Q > (0:ℝ),
      U.valid ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion,
        coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ W*r → L ∈ Ioo U.Llo U.Lhi) ∧
      R ≤ 1 ∧ 2*R ≤ W ∧ H ≤ 1 ∧
      ∀ J ∈ G, ∀ r ∈ Ioc 0 R,
        (∃ f, flowOK U (φ J) J r f ∧ enhanced U (φ J) J r B ℓ f) ∧
        (∀ θ : F.Param, ∀ h ∈ Ioc 0 H, ∃ m, mapOK U (φ J) J (F.atParam θ) r h m) ∧
        (∀ θ : F.Param, ∀ h ∈ Ioc 0 H, ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
          ∀ w, ∀ L ∈ Icc U.Llo U.Lhi, ∃ k u, AdmittedExit J (F.atParam θ) U w r h L m k u) ∧
        ∀ f, flowOK U (φ J) J r f →
          ∃ lamf, simple J f r W c lamf ∧
          (∀ L, |L-center J| ≤ W*r →
            HasDerivAt (detuningSplit f r) (deriv (detuningSplit f r) L) L ∧
            |deriv (detuningSplit f r) L-r^3*slopeCoefficient J| ≤ A*r^4) ∧
          ∀ θ : F.Param, ∀ h ∈ Ioc 0 H, ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
            (∃ lamm, simple J m r W c lamm) ∧
            ∀ L, |L-center J| ≤ W*r →
              |detuningSplit m r L-detuningSplit f r L+
                sectionResponseCoefficient J (F.atParam θ)*r^3*(h*r)^2| ≤
                  P*h^2*r^6+Q*Real.exp (-κ/r^2) := by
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
  obtain ⟨Rm, Rmp, Hm, Hmp, Pm, Pmp, Qm', Qmp, κm, κmp, cm, cmp, CW, CWp,
    A, A1, E, E1, M, Mp, W, W1, C, Cp, K, Kp, Q_seed, Q_seed1, ℓ, ℓp, B, Bp, D, D1,
    Be, Bep, ℓe, ℓep, U, φ, d, dp, P_crit, P_crit1, valid, valid', region, graph, lo, hi,
    crit, dom, win, select⟩ := uniform_enhanced_flow_on_common_geometry smaller hn F
  obtain ⟨Rc, Rcp, hf, hfp, hc, hhc, Bc, Bcp, Bll, Bllp, Bm, Bmp, Bv, Bvp, KΓ, kg, Cc, Ccp, ℓc, ℓcp,
    Kf, Kf1, Df, Df1, ac, acp, Kc, Kc1, Ec, Ecp, c, cp, Vc, Vcp, CWc, CWcp,
    Bs, Bs1, Ks, Ks1, Ds, Ds1, Uc, φc, dc, dcp, θ₀, Pt, Ptp, Qt, Qtp,
    validc, regionc, critc, winc, domc, selectedc⟩ := uniform_actual_signed_sections smaller hn F CW CWp
  let U' := bridgeAdmissionGeometry U (P_crit + max B D)
  have region' : U'.stageRegion = ball 0 d := region
  have Kf0 := zero_le_one.trans Kf1
  obtain ⟨dca,paramsc⟩ := field_box_margins (Ω := Ω) bp dcp Rcp validc regionc domc
  obtain ⟨da,params⟩ := field_box_margins (Ω := Ω) bp dp Rmp valid' region' dom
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
  let R := min (min Rm Rc) (min (min 1 (commonCutoff U' Uc/24)) (min (CW/2) (CWc*Rc/CW)))
  have cut := commonCutoff_pos valid' validc
  have Rp : 0 < R := by unfold R; positivity
  have rad : R ≤ min Rm Rc := min_le_left ..
  have radm {r : ℝ} (h : r ∈ Ioc 0 R) : r ∈ Ioc 0 Rm :=
    ⟨h.1, h.2.trans (rad.trans (min_le_left ..))⟩
  have radc {r : ℝ} (h : r ∈ Ioc 0 R) : r ∈ Ioc 0 Rc :=
    ⟨h.1, h.2.trans (rad.trans (min_le_right ..))⟩
  have rr : R ≤ min 1 (commonCutoff U' Uc/24) := (min_le_right ..).trans (min_le_left ..)
  have wr : R ≤ min (CW/2) (CWc*Rc/CW) := (min_le_right ..).trans (min_le_right ..)
  have room : 2*R ≤ CW := by linarith only [wr.trans (min_le_left ..)]
  obtain ⟨H, hh, hTests⟩ := admission_step_rectangle_cross (U := U') (Uc := Uc) (H₀ := min Hm hc)
    valid' validc Bt1 tight.bound_one Kf0 (lt_min Hmp hhc.1)
  have stepm {h : ℝ} (ht : h ∈ Ioc 0 H) : h ∈ Ioc 0 Hm :=
    ⟨ht.1, ht.2.trans (hh.2.trans (min_le_left ..))⟩
  have stepc {h : ℝ} (ht : h ∈ Ioc 0 H) : h ∈ Ioc 0 hc :=
    ⟨ht.1, ht.2.trans (hh.2.trans (min_le_right ..))⟩
  let Af := 2*(Qs*24/κ^4)+2*U'.graphBound+2*Bll+Ec
  have Afp : 0 < Af := by
    have bound : 0 < U'.graphBound := valid'.2.2.1
    unfold Af
    positivity
  refine ⟨R,Rp,H,hh.1,CW,CWp,cm,cmp,κ,κp,Be,Bep,ℓe,ℓep,U',φ,Af,Afp,2*Pt,by positivity,
    2*Qt+2*Qs,by positivity,valid',crit,
    fun r hr L hl p hp i => (dom r (radm hr) L hl p hp i).trans_le (min_le_left ..),
    fun J hj r hr => win J hj r (radm hr),rr.trans (min_le_left ..),room,
    (stepc ⟨hh.1,le_rfl⟩).2.trans (hhc.2.trans (min_le_right ..)),?_⟩
  intro J hj r hR
  have rp := hR.1
  have r1 : r ≤ 1 := hR.2.trans (rr.trans (min_le_left ..))
  have rd : r ≤ commonCutoff U' Uc/24 := hR.2.trans (rr.trans (min_le_right ..))
  have room' : 2*r ≤ CW := by linarith only [hR.2,room]
  have window := win J hj r (radm hR)
  have windowc (L : ℝ) (hL : |L-center J| ≤ CW*r) : L ∈ Ioo Uc.Llo Uc.Lhi := by
    apply winc J hj Rc ⟨Rcp,le_rfl⟩ L
    exact hL.trans ((mul_comm CW r).le.trans
      ((le_div_iff₀ CWp).mp (hR.2.trans (wr.trans (min_le_right ..)))))
  have wide : 2 * r ≤ commonCutoff U' Uc / 2 := by
    have hδp := commonCutoff_pos valid' validc
    linarith only [rd, hδp]
  have rq : r^2 ≤ r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have domF (L : ℝ) (hl : L ∈ Icc Uc.Llo Uc.Lhi) := paramsc r (radc hR) L hl
  obtain ⟨Y, lamf₀, pair, numeric⟩ := selectedc J hj r (radc hR)
  obtain ⟨flowWitness, mapWitness, roots, _⟩ := select J hj r (radm hR)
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
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨_,f,hf,enh,_⟩ := flowWitness
    exact ⟨f,hf,enh⟩
  · intro θ h ht
    obtain ⟨S,e,a,N,y,ok,_⟩ := mapWitness θ h (stepm ht)
    exact ⟨_,ok⟩
  · intro θ h ht m hm w L hl
    obtain ⟨small,_,_,_⟩ := hTests h ht
    obtain ⟨row,inv,wt⟩ := tables θ
    have smallR : r ≤ U'.δ/24 :=
      rd.trans (div_le_div_of_nonneg_right (min_le_left ..) (by norm_num))
    have cap : U'.driftHi*h*r^2 ≤ U'.δ/8 := by
      rw [show U'.driftHi = 3 from hi]
      nlinarith only [mul_le_of_le_one_left (sq_nonneg r) small.upper,rq,smallR]
    obtain ⟨eps,lam⟩ := params r (radm hR) L hl
    exact actual_admitted_exit tight hΩ hn hj ep.le Bt1 valid' region' graph dp
      (da.trans (by linarith only [bp])) (crit J hj) rp r1 (by linarith only [eps,bp])
      (by linarith only [lam,bp]) small row inv wt (F.order θ.1 θ.2) cap hm hl
  intro f hf
  obtain ⟨lamf,simplef,rootsm⟩ := roots f hf
  have flow (L : ℝ) (hl : |L-center J| ≤ CW*r) :
      |detuningSplit f r L-detuningSplit (innerFlowReading r Y) r L| ≤ Qs*Real.exp (-κ/r^2) := by
    rw [show Qs*Real.exp (-κ/r^2) = 2*(Qs/2*Real.exp (-κ/r^2)) by ring]
    apply split_value_from_wings rp
    intro w
    have hL_U' := Ioo_subset_Icc_self (window L hl)
    have hL_Uc := Ioo_subset_Icc_self (windowc L hl)
    have e := admitted_flow_shield_cross (w := w) box hj valid' validc region' da rp r1 Kf0
      hL_U' (domF L hL_Uc).1 (domF L hL_Uc).2 hf (ref w L hL_Uc)
    have b_le : Qf ≤ Qs / 2 := by dsimp [Qs]; linarith only [Qm0]
    have err := e.trans ((mul_le_mul_of_nonneg_left ef Qf0).trans
      (mul_le_mul_of_nonneg_right b_le (Real.exp_pos _).le))
    simpa [innerFlowReading] using err
  refine ⟨lamf,simplef,flow_section_slope pair.transverse valid' validc rp r1 room'
    Qsp.le κp Bllp.le window windowc hf flow,?_⟩
  intro θ h ht m hm
  obtain ⟨lamm,simplem,_⟩ := rootsm θ h (stepm ht) m hm
  refine ⟨⟨lamm,simplem⟩,?_⟩
  obtain ⟨M₀,chain,sections⟩ := numeric θ h (stepc ht)
  obtain ⟨small, travelCut, loss, space⟩ := hTests h ht
  have cap : 3 * (h * r) ≤ commonCutoff U' Uc / (4 * r) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * r)).mpr
    have a := mul_le_of_le_one_left (sq_nonneg r) small.upper
    nlinarith only [a, rq, rd]
  intro L hl
  have hL_U' := Ioo_subset_Icc_self (window L hl)
  have hL_Uc := Ioo_subset_Icc_self (windowc L hl)
  obtain ⟨bulk,term,read⟩ := sections L hL_Uc hl
  apply transfer_stopped_section read (rq.trans r1) Qtp.le ec (flow L hl)
  rw [show Qs*Real.exp (-κ/r^2) = 2*(Qs/2*Real.exp (-κ/r^2)) by ring]
  apply split_value_from_wings rp
  intro w
  have b_le : Qm ≤ Qs / 2 := by dsimp [Qs]; linarith only [Qf0]
  obtain ⟨row, inv, wt⟩ := tables θ
  have E_bd := admitted_map_shield_cross (M₀ := M₀) (w := w) tight hΩ hn hj ep.le
    (ηweak.trans (by norm_num)) Bt0 tiny valid' validc region' regionc dp
    (da.trans (by linarith only [bp])) (dca.trans (by linarith only [bp]))
    rp r1 wide Kf0 ((domF L hL_Uc).1.trans (by linarith only [bp]))
    ((domF L hL_Uc).2.trans (by linarith only [bp]))
    small row inv wt (F.order θ.1 θ.2) travelCut loss space cap hm hL_U' (ref w L hL_Uc)
    (chain w L hL_Uc)
  exact E_bd.trans ((mul_le_mul_of_nonneg_left em Qm0).trans
    (mul_le_mul_of_nonneg_right b_le (Real.exp_pos _).le))

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
