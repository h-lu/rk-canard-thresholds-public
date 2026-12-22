module
public import RKPilot.GeneralTableau.DotMatchedFittedStepBounds
import all RKPilot.GeneralTableau.MatchedCollarCoefficient
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings AdmissionJets
open CommonCompletion ActualDetuningReadback ActualGluedWingReadback
open FlowLimit EnhancedFlow NumericRoot NumericRoot.Sharp MatchedCollar
open scoped ContDiff Topology
noncomputable section


/-- One-step cancellation measured on the pasted reference graph, including
an inward output in the bridge. Uses the actual signed branch on each wing. -/
def pastedTrialBound {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) (U : Uniform)
    (X : FittedData ρ) (w : Wing) (r h C : ℝ) (V : Plane→ℝ) :=
  ∀ x∈collar U.δ w, ∀ L∈Icc U.Llo U.Lhi,
    let m := fun u => (X.f J r).paste U.δ w u L + h^2*r^4*V (u,L)
    let step := branch (oriented T w) (vector J (r^2) (r^2*L)) U.stageRegion w.sign h
    (∃! out, step (x,m x) out) ∧
      ∀ out, step (x,m x) out → out.1∈collar U.δ w ∪ bridge U.δ w ∧ |out.2-m out.1|≤C*h^4*r^4

set_option maxHeartbeats 2200000 in
/-- Apply the stage cancellation theorem to the particular coefficient
obtained on this section geometry. All thresholds are uniform in J and θ. -/
theorem FittedFamily.cancellation {ρ Ω : Radii} {G : Set (Data ρ)} {F : Family} {U' : Uniform}
    {φ_s : Data ρ → ℝ → ℝ} {R H Bf ℓf b₀ K₀ B_coeff : ℝ} {X : FittedData ρ}
    (fit : FittedFamily G F U' φ_s R H Bf ℓf X)
    (outer : PhysicalBox Ω G U' φ_s R b₀ K₀)
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (hHp : 0 < H) (hBcoeff_pos : 0 < B_coeff) :
    ∃ h₀ ∈ Ioc 0 H, ∃ C_corr > (0:ℝ), ∀ J∈G, ∀ θ : F.Param, ∀ r ∈ Ioc 0 R, r ≤ 1 →
      ∀ w V, FittedTransport J (F.atParam θ) (φ_s J) X w r B_coeff V →
      ∀ h ∈ Ioc 0 h₀, pastedTrialBound J (F.atParam θ) U' X w r h C_corr V := by
  let d := X.d
  let b := X.d
  let Sf := X.Sf
  let flow := X.f
  obtain ⟨Ω',hΩ',R₀,H₀,K,η,Bt₀,W,_,_,geo⟩ := fit.chart
  obtain ⟨Kχ,_,cut⟩ := fit.cut
  have valid' := fit.valid
  have hdp := fit.sizes.1
  have baseδ : U'.δ=X.base.δ := (congrArg Uniform.δ fit.same).trans rfl
  have baseL : U'.Llo=X.base.Llo := (congrArg Uniform.Llo fit.same).trans rfl
  have baseH : U'.Lhi=X.base.Lhi := (congrArg Uniform.Lhi fit.same).trans rfl
  have hstage_eq : U'.stageRegion=ball 0 d := (congrArg Uniform.stageRegion fit.same).trans geo.region
  have hgraph_eq : U'.graphRegion=ball 0 (d/2) := (congrArg Uniform.graphRegion fit.same).trans geo.physical.1
  have hgraph_bd : ∀ p ∈ U'.graphRegion, ‖p‖ ≤ d / 2 := fun p hp => by
    rw [hgraph_eq, mem_ball_zero_iff] at hp; exact hp.le
  have hUδ_le_8 : U'.δ≤1/8 := baseδ.le.trans fit.small
  have h3δ_lt_b2 : 3*U'.δ < b/2 := by rw [baseδ]; exact geo.room
  have h2δ_lt_3δs : 2*U'.δ < 3*X.base.δ := by rw [baseδ]; linarith only [fit.base.1]
  obtain ⟨P_7,hP1,D_phys,hD1,hφ_jet,hD_phys⟩ := uniform_critical_rate_jets hΩ' hn geo 7
  have hP_pos := zero_lt_one.trans_le hP1
  obtain ⟨K_vec,hKvec1,vec⟩ := outer.closed_stage_jets hΩ hn hdp hstage_eq
  obtain ⟨Bt, hBt1, htabs⟩ := family_cubic_bounds F
  let B_sf := max 1 X.B
  have hBsf1 : 1 ≤ B_sf := le_max_left ..
  let A_cub := Bt ^ 3 + 1
  have hAcub1 : 1 ≤ A_cub := by dsimp [A_cub]; exact le_add_of_nonneg_left (pow_nonneg (zero_le_one.trans hBt1) 3)
  obtain ⟨M_flow, hMflow1, hflow_uni⟩ :=
    dividedFlowRate_uniform_jet (ρ := ρ) valid' hUδ_le_8 hdp (by linarith [h3δ_lt_b2]) hP1 hBsf1 hD1
  obtain ⟨M_hat, hMhat1, hhat_uni⟩ :=
    collarCubicHat_uniform_jet (ρ := ρ) valid' hUδ_le_8 hdp (by linarith [h3δ_lt_b2]) hP1 hBsf1 hD1 hAcub1
  let M_v : ℝ := M_flow
  let M_vv : ℝ := M_flow ^ 2
  have hMv0 : 0 ≤ M_v := zero_le_one.trans hMflow1
  have hMvv0 : 0 ≤ M_vv := sq_nonneg M_flow
  have hMhat0 : 0 ≤ M_hat := zero_le_one.trans hMhat1
  obtain ⟨h₀,hh₀,small_st,stay,small_fl,hstay_ode,hstay_drift,hcub_stay,hcorr_room,hcorr_stay⟩ :=
    fitted_step_room valid' hdp hHp hKvec1 hBt1 hMv0 hMvv0 hMhat0 hBcoeff_pos
  have hh₀_pos := hh₀.1
  let C_corr := collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff + 1
  have hCcorr_pos : 0 < C_corr := by
    have h0 := collarCorrDefectBound_nonneg (zero_le_one.trans hKvec1) (zero_le_one.trans hBt1) hh₀_pos.le
      hMv0 hMvv0 (zero_le_one.trans hP1) valid'.2.2.1.le valid'.2.2.2.2.1.le hMhat0 hBcoeff_pos.le
    linarith
  refine ⟨h₀,hh₀,C_corr,hCcorr_pos,?_⟩
  intro J hJ θ r hr hr1 w V t h ht x hx L hL
  have hfl_J := (fit.flow J hJ r hr).1
  have ref := fit.ref J hJ r hr w
  have hSf_jet : boundedJointJet 6 B_sf (Sf J r w) :=
    smaller_joint ref.flow.joint le_rfl (le_max_right ..)
  have hSm_eq (x) (_ : x∈collar U'.δ w) (L) : (flow J r).m w x L = φ_s J x+r^2*Sf J r w (x,L) :=
    (fit.flow J hJ r hr).2.2 w x L
  have converted {u μ} (hu : u ∈ collar U'.δ w) (hμ : μ ∈ Icc U'.Llo U'.Lhi) :
      (u,μ) ∈ collar X.base.δ w ×ˢ Icc X.base.Llo X.base.Lhi := by
    rw [← baseδ,← baseL,← baseH]
    exact ⟨hu,hμ⟩
  have point (u) (hu : u∈collar U'.δ w) (μ) (hμ : μ ∈ Icc U'.Llo U'.Lhi) :=
    t.physical fit hn hJ hr (u,μ) ((cut w).collar_base (converted hu hμ))
  have hq0_rm (u) (hu : u∈collar U'.δ w) (μ) (hμ : μ ∈ Icc U'.Llo U'.Lhi) :
      ‖(u,(flow J r).m w u μ)‖≤3*d/8 := by
    rw [hSm_eq u hu μ]
    exact (ref.flow.room (u,μ) (converted hu hμ)).1
  have hU_jet := t.joint
  have hU_pde := fun u hu μ hμ => (point u hu μ hμ).divided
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
  have hcrit_all (u : ℝ) (hu : u ∈ collar U'.δ w) :
      ∀ᶠ x in 𝓝 u, (parts J 0 0 (x,φ_s J x)).1=0 := (point u hu L hL).critical_near
  have hphys_reg := fun u hu μ hμ => (point u hu μ hμ).path
  have hVamb_reg := fun u hu μ hμ => (point u hu μ hμ).reg
  have hVhat_reg (u) (hu : u ∈ collar U'.δ w) (μ) (hμ : μ ∈ Icc U'.Llo U'.Lhi) :
      ContDiffAt ℝ 1 (dividedFlowRate J (φ_s J) (Sf J r w) r) (u,μ) := by
    have zz := (cut w).collar_base (converted hu hμ)
    obtain ⟨hn',hh'⟩ := (cut w).support (u,μ) (by rw [(cut w).plateau _ zz]; exact one_ne_zero)
    exact t.reg _ ⟨abs_le.mp hn'.1,hh'⟩
  have h_tang_all := fun u hu μ hμ => (point u hu μ hμ).slope
  have hV_reg_jet := vec J hJ r hr hr1
  have hrB : r^2*(B_sf+1)≤d/8 := t.band
  have hrL : r^2*(max |U'.Llo-1| |U'.Lhi+1|+1) ≤ d/8 := by
    rw [baseL,baseH]
    exact t.param
  have hφ_box (J) (hj : J∈G) (u) (hu : |u|<3*U'.δ) :
      JetBound (𝕜:=ℝ) 7 P_7 (φ_s J) u ∧ |φ_s J u|≤d/4 := by
    rw [baseδ] at hu
    exact And.intro (hφ_jet J hj u hu) (geo.graph J hj u hu.le).1
  have hV_fl_bd : ∀ u ∈ collar U'.δ w, ∀ μ ∈ Icc U'.Llo U'.Lhi,
      ‖vector J (r^2) (r^2 * μ) (u, (flow J r).m w u μ)‖ ≤ M_v * r^2 ∧
      ‖fderiv ℝ (vector J (r^2) (r^2 * μ)) (u, (flow J r).m w u μ)
        (vector J (r^2) (r^2 * μ) (u, (flow J r).m w u μ))‖ ≤ M_vv * r^4 := by
    intro u hu μ hμ
    have hup := collar_coordinate_bound valid' w hu
    have hup5 := abs_le.mp (hup.trans (by linarith [valid'.1] : 2 * U'.δ ≤ 5 * U'.δ / 2))
    have hfl := hflow_uni hr.1 hr1 hrB hrL (hφ_box J hJ) hSf_jet (hD_phys J hJ) (u, μ)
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
    have hhat := (hhat_uni hr.1 hr1 hrB hrL (T := T_w)
      ⟨by rw [hT_alpha]; exact hT₀.2.2.2.2.2.2.2.2.1, by rw [hT_beta]; exact hT₀.2.2.2.2.2.2.2.2.2⟩
      (hφ_box J hJ) hSf_jet (hD_phys J hJ) (u, μ)
      ⟨⟨by linarith [hup5.1], by linarith [hup5.2]⟩, ⟨by linarith [hμ.1], by linarith [hμ.2]⟩⟩).bound 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at hhat
    have hid := collarCubicHat_eq_cubic_defect (T := T_w) (p := (u,μ)) (r:=r) (hcrit_all u hu)
      ((hφ_reg u hu).1.of_le (by decide)) (hSf_jet.1.contDiffAt.of_le (by decide))
      (hVamb_reg u hu μ hμ) (hphys_reg u hu μ hμ) (hVhat_reg u hu μ hμ) (h_tang_all u hu μ hμ)
    dsimp only at hid
    rw [hSm_eq u hu μ, ← hid, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ r^4), mul_comm]
    exact mul_le_mul_of_nonneg_right hhat (by positivity)
  have hstep := corrected_collar_one_step_defect (T₀ := F.atParam θ) (T_w := T_w) (S := flow J r)
    (U_corr := V) valid' hdp hKvec1 hBt1 hh₀_pos hr.1 hr1
    hMv0 hMvv0 hP_pos.le hMhat0 hBcoeff_pos.le hT_ord hT_row hT_wt hT_alpha hT_beta
    hfl_J (fun u hu μ _ => hSm_eq u hu μ) hφ_reg (fun u _ μ _ => hSf_jet.1.contDiffAt.of_le (by decide))
    hcrit_all hphys_reg hVamb_reg hVhat_reg
    (fun μ hμ u hu => (hV_reg_jet μ hμ u hu).1)
    (fun μ hμ u hu => (hV_reg_jet μ hμ u hu).2)
    hgraph_bd hq0_rm hV_fl_bd hD_bd hU_jet hU_pde
    small_st stay small_fl hstay_ode hstay_drift hcub_stay hcorr_room hcorr_stay
    hx hL ht
  obtain ⟨_,_,unique,err⟩ := hstep
  rw [← hstage_eq] at unique err
  refine ⟨unique,?_⟩
  intro out step
  obtain ⟨inside,bd⟩ := err out step
  refine ⟨inside,bd.trans ?_⟩
  have le : collarCorrDefectBound K_vec Bt h₀ M_v M_vv P_7 U'.graphBound U'.driftHi M_hat B_coeff ≤ C_corr :=
    le_add_of_nonneg_right zero_le_one
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (by positivity)) (by positivity)


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
