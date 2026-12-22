module
public import RKPilot.GeneralTableau.DotMatchedFittedDamping
public import RKPilot.GeneralTableau.DotMatchedHighSource
public import RKPilot.GeneralTableau.DotMatchedHighResolvent
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings AdmissionJets
open CommonCompletion ActualDetuningReadback ActualGluedWingReadback
open FlowLimit EnhancedFlow NumericRoot NumericRoot.Sharp MatchedCollar
open scoped ContDiff Topology
noncomputable section


/-- Coefficient selected by transport on the fitted reference itself.
The equation holds on the full open plateau of its own chart cutoff. -/
structure FittedTransport {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) (φ : ℝ→ℝ)
    (X : FittedData ρ) (w : Wing) (r B : ℝ) (V : Plane→ℝ) : Prop where
  high : boundedJointJet 10 B V
  joint : boundedJointJet 4 B V
  zero : ∀ z, X.χ w z=0 → V z=0
  band : r^2*(max 1 X.B+1) ≤ X.d/8
  param : r^2*(max |X.base.Llo-1| |X.base.Lhi+1|+1) ≤ X.d/8
  reg : ∀ z ∈ chartRectangle X.base, ContDiffAt ℝ 1 (dividedFlowRate J φ (X.Sf J r w) r) z
  damping : ∀ z, X.χ w z ≠ 0 → X.base.δ/2 ≤ collarDampingCoeff J φ (X.Sf J r w) w r z
  law : ∀ z ∈ normalBase X.base w,
    w.sign*r^2*dividedFastRate J φ (X.Sf J r w) r z*fderiv ℝ V z (1,0) +
    collarDampingCoeff J φ (X.Sf J r w) w r z * V z =
    collarDefectCoeff J T φ (X.Sf J r w) w r z.1 z.2

private theorem cutoff_wings {U : Uniform} {χ : Wing → Plane → ℝ} {K M : ℝ}
    (cut : ∀ w, ChartCutoff U w (χ w) K) (hM : 0≤M) :
    ∃ C ≥ (1:ℝ), ∀ w, ∀ {f : Plane → ℝ},
      (∀ z ∈ chartRectangle U, FiniteJetBound 11 M f z) →
      boundedJointJet 11 C (fun p => χ w p * f p) := by
  obtain ⟨a,ha,att⟩ := chart_cutoff_finite_jet_high (cut .attracting) hM
  obtain ⟨b,_,rep⟩ := chart_cutoff_finite_jet_high (cut .repelling) hM
  refine ⟨max a b,ha.trans (le_max_left ..),?_⟩
  intro w f hf
  cases w
  · exact smaller_joint (att hf) le_rfl (le_max_left ..)
  · exact smaller_joint (rep hf) le_rfl (le_max_right ..)

private theorem transport_ceiling {c₀ M_b M_c M_R : ℝ}
    (hc : 0<c₀) (hb : 0≤M_b) (hd : 0≤M_c) (hp : 1≤M_R) :
    ∃ B > (0:ℝ), ∀ (b c a : Plane → ℝ), (∀ p, c₀ ≤ c p) → 11*M_b ≤ c₀/4 →
      boundedJointJet 11 M_b b → boundedJointJet 11 M_c c → boundedJointJet 11 M_R a →
      ∃ V, boundedJointJet 10 B V ∧
        ∀ p : Plane, b p * fderiv ℝ V p (1,0) + c p * V p = a p := by
  have general (B : ℝ) (h : ∀ (b c a : Plane → ℝ), (∀ p, c₀ ≤ c p) → 11*M_b ≤ c₀/4 →
      boundedJointJet 11 M_b b → boundedJointJet 11 M_c c → boundedJointJet 11 M_R a →
      ∃ V, boundedJointJet 10 B V ∧
        ∀ p : Plane, b p * fderiv ℝ V p (1,0) + c p * V p = a p) :
      ∃ C > (0:ℝ), ∀ (b c a : Plane → ℝ), (∀ p, c₀ ≤ c p) → 11*M_b ≤ c₀/4 →
      boundedJointJet 11 M_b b → boundedJointJet 11 M_c c → boundedJointJet 11 M_R a →
      ∃ V, boundedJointJet 10 C V ∧
        ∀ p : Plane, b p * fderiv ℝ V p (1,0) + c p * V p = a p := by
    refine ⟨max 1 B,lt_max_of_lt_left zero_lt_one,?_⟩
    intro b c a t s x y z
    obtain ⟨V,j,e⟩ := h b c a t s x y z
    exact ⟨V,smaller_joint j le_rfl (le_max_right ..),e⟩
  apply general (resolventSupBudget_high c₀ M_b M_c M_R)
  exact fun _ _ _ => transportStep_global_pde_high hc hb hd (zero_le_one.trans hp)

private theorem transport_radius {R M_b M_b_hat b B_sf D_phys : ℝ} {U' : Uniform}
    (valid' : U'.valid) (hRp : 0<R) (hMb : 0<M_b) (hMbhat1 : 1≤M_b_hat)
    (db : 0<b) (hBsf1 : 1≤B_sf) (hD1 : 1≤D_phys) :
    ∃ r₀ ∈ Ioc 0 R, ∀ r ∈ Ioc 0 r₀,
      r ≤ 1 ∧ r^2 * M_b_hat ≤ M_b ∧ r^2 * (B_sf + 1) ≤ b / 8 ∧
      r^2 * (max |U'.Llo - 1| |U'.Lhi + 1| + 1) ≤ b / 8 ∧
      r^2 * (2 * B_sf + D_phys) ≤ U'.δ / 8 ∧
      r^2 * (max |U'.Llo| |U'.Lhi| + 1) ≤ b / 4 := by
  let L_abs := max |U'.Llo - 1| |U'.Lhi + 1| + 1
  have hLabs_pos : 0 < L_abs := by dsimp [L_abs]; positivity
  let L_bd := max |U'.Llo| |U'.Lhi| + 1
  have hLbd_pos : 0 < L_bd := by dsimp [L_bd]; positivity
  let r_sq_cap := min 1 (min (M_b / M_b_hat) (min ((b / 8) / (B_sf + 1))
    (min ((b / 8) / L_abs) (min ((U'.δ / 8) / (2 * B_sf + D_phys)) ((b / 4) / L_bd)))))
  have hr_sq_cap_pos : 0 < r_sq_cap := by
    dsimp [r_sq_cap]
    refine lt_min zero_lt_one (lt_min (div_pos hMb (by linarith))
      (lt_min (div_pos (by linarith [db]) (by linarith))
      (lt_min (div_pos (by linarith [db]) hLabs_pos)
      (lt_min (div_pos (by linarith [valid'.1]) (by linarith [hBsf1, hD1]))
        (div_pos (by linarith [db]) hLbd_pos)))))
  let r₀ : ℝ := min R (min 1 (Real.sqrt r_sq_cap))
  have hr₀_pos : 0 < r₀ := lt_min hRp (lt_min zero_lt_one (Real.sqrt_pos.mpr hr_sq_cap_pos))
  have hr₀_R : r₀ ≤ R := min_le_left ..
  have hr₀_1 : r₀ ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have hr_sq_bounds : ∀ r ∈ Ioc 0 r₀,
      r ≤ 1 ∧ r^2 * M_b_hat ≤ M_b ∧ r^2 * (B_sf + 1) ≤ b / 8 ∧ r^2 * L_abs ≤ b / 8 ∧
      r^2 * (2 * B_sf + D_phys) ≤ U'.δ / 8 ∧ r^2 * L_bd ≤ b / 4 := by
    intro r hr
    have hr1 : r ≤ 1 := hr.2.trans hr₀_1
    have hsq : r^2 ≤ r_sq_cap := by
      have hrt : r ≤ Real.sqrt r_sq_cap := hr.2.trans ((min_le_right ..).trans (min_le_right ..))
      calc r^2 ≤ (Real.sqrt r_sq_cap)^2 := pow_le_pow_left₀ hr.1.le hrt 2
        _ = r_sq_cap := Real.sq_sqrt hr_sq_cap_pos.le
    refine ⟨hr1, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := hsq.trans ((min_le_right ..).trans (min_le_left ..))
      exact (le_div_iff₀ (by linarith)).mp h1
    · have h1 := hsq.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
      exact (le_div_iff₀ (by linarith)).mp h1
    · have h1 := hsq.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
      exact (le_div_iff₀ hLabs_pos).mp h1
    · have h1 := hsq.trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))))
      exact (le_div_iff₀ (by linarith [hBsf1, hD1])).mp h1
    · have h1 := hsq.trans ((min_le_right ..).trans ((min_le_right ..).trans
        ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))))
      exact (le_div_iff₀ hLbd_pos).mp h1
  exact ⟨r₀,⟨hr₀_pos,hr₀_R⟩,hr_sq_bounds⟩

set_option maxHeartbeats 2300000 in
/-- Resolve the order-eleven cutoff equation on the selected high-regularity
reference. The coefficient has ten uniform derivatives on the plane. -/
theorem FittedFamily.transport {ρ : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform}
    {φ_s : Data ρ → ℝ → ℝ} {R H Bf ℓf : ℝ} {X : FittedData ρ}
    (fit : FittedFamily G F U φ_s R H Bf ℓf X) (hn : normalized G) (hRp : 0<R) :
    ∃ r₀ ∈ Ioc 0 R, ∃ B > (0:ℝ), ∀ J∈G, ∀ θ : F.Param, ∀ r ∈ Ioc 0 r₀, ∀ w,
      ∃ V, FittedTransport J (F.atParam θ) (φ_s J) X w r B V := by
  let U' := X.base
  let b := X.d
  obtain ⟨Ω,hΩ,R₀,H₀,K,η,Bt₀,W,_,_,geo⟩ := fit.chart
  have box := weaken_field_tolerance geo.field geo.tolerance.2
  have valid' := fit.base
  have hUδ_le_8 := fit.small
  have h3δ_lt_b2 : 3*U'.δ < b/2 := geo.room
  have h5δ_lt_b2 : 5*U'.δ/2 < b/2 := by linarith only [geo.room,fit.base.1]
  obtain ⟨P_7,hP1,D_phys,hD1,curve,hD_phys⟩ := uniform_critical_rate_jets hΩ hn geo 13
  let χ := X.χ
  obtain ⟨K_χ,_,hcut⟩ := fit.cut
  obtain ⟨Bt, hBt1, htabs⟩ := family_cubic_bounds F
  let B_sf := max 1 X.B
  have hBsf1 : 1 ≤ B_sf := le_max_left ..
  let A_cub := Bt ^ 3 + 1
  have hAcub1 : 1 ≤ A_cub := by dsimp [A_cub]; exact le_add_of_nonneg_left (pow_nonneg (zero_le_one.trans hBt1) 3)
  obtain ⟨M_div, hMdiv1, hdiv_uni⟩ :=
    dividedFastRate_uniform_jet_high (ρ := ρ) valid' hUδ_le_8 box.radius_pos (by linarith [h3δ_lt_b2]) hP1 hBsf1 hD1
  obtain ⟨M_flow, hMflow1, hflow_uni⟩ :=
    dividedFlowRate_uniform_jet_high (ρ := ρ) valid' hUδ_le_8 box.radius_pos (by linarith [h3δ_lt_b2]) hP1 hBsf1 hD1
  obtain ⟨M_def, hMdef1, hdef_uni⟩ :=
    collarDefectCoeff_uniform_jet_high (ρ := ρ) valid' hUδ_le_8 box.radius_pos (by linarith [h3δ_lt_b2]) hP1 hBsf1 hD1 hAcub1
  obtain ⟨M_damp, hMdamp1, hdamp_uni⟩ :=
    collarDampingCoeff_uniform_jet_high (ρ := ρ) valid' hUδ_le_8 box.radius_pos (by linarith [h3δ_lt_b2]) hP1 hBsf1 hD1
  let c₀ : ℝ := U'.δ / 2
  have hc₀_pos : 0 < c₀ := half_pos valid'.1
  obtain ⟨M_b_hat,hMbhat1,cut_b⟩ := cutoff_wings hcut (zero_le_one.trans hMdiv1)
  obtain ⟨M_c_cut,hMccut1,cut_c⟩ := cutoff_wings hcut
    (add_nonneg (zero_le_one.trans hMdamp1) hc₀_pos.le)
  obtain ⟨M_R,hMR1,cut_R⟩ := cutoff_wings hcut (zero_le_one.trans hMdef1)
  let M_b : ℝ := c₀ / 44
  have hMb0 : 0 ≤ M_b := by dsimp [M_b]; positivity
  have h_small_Mb : 11 * M_b ≤ c₀ / 4 := by dsimp [M_b]; linarith
  let M_c : ℝ := c₀ + M_c_cut
  have hMc0 : 0 ≤ M_c := by dsimp [M_c]; linarith [hc₀_pos, hMccut1]
  obtain ⟨B_coeff,hBcoeff_pos,solve⟩ := transport_ceiling hc₀_pos hMb0 hMc0 hMR1
  obtain ⟨r₀,⟨hr₀_pos,hr₀_R⟩,hr_sq_bounds⟩ := transport_radius valid' hRp
    (by dsimp [M_b]; positivity : 0 < M_b) hMbhat1 box.radius_pos hBsf1 hD1
  have hφ_box : ∀ J ∈ G, ∀ x, |x| < 3 * U'.δ → JetBound (𝕜 := ℝ) 13 P_7 (φ_s J) x ∧ |φ_s J x| ≤ b / 4 :=
    fun J hj x hx => ⟨curve J hj x hx,(geo.graph J hj x hx.le).1⟩
  refine ⟨r₀,⟨hr₀_pos,hr₀_R⟩,B_coeff,hBcoeff_pos,?_⟩
  intro J hJ θ r hr w
  obtain ⟨hr1,hrb,hrB,hrL,hr_δ,_⟩ := hr_sq_bounds r hr
  let Sf_w := X.Sf J r w
  have hSf_jet : boundedJointJet 12 B_sf Sf_w :=
    smaller_joint (fit.ref J hJ r ⟨hr.1,hr.2.trans hr₀_R⟩ w).high (by decide) (le_max_right ..)
  let T₀ := F.atParam θ
  have hT₀ := htabs θ
  have hT₀_cub : |Cubic.alpha T₀| ≤ A_cub ∧ |Cubic.beta T₀| ≤ A_cub := hT₀.2.2.2.2.2.2.2.2
  let c_w : Plane → ℝ := collarDampingCoeff J (φ_s J) Sf_w w r
  let b_g : Plane → ℝ := fun p => w.sign * r^2 * (χ w p * dividedFastRate J (φ_s J) Sf_w r p)
  let c_g : Plane → ℝ := fun p => c₀ + χ w p * (c_w p - c₀)
  let R_g : Plane → ℝ := cutCollarDefectCoeff J T₀ (φ_s J) Sf_w (χ w) w r
  have hdiv_cut : boundedJointJet 11 M_b_hat (fun p => χ w p * dividedFastRate J (φ_s J) Sf_w r p) := by
    have hf := fun z hz => (hdiv_uni hr.1 hr1 hrB hrL (hφ_box J hJ) hSf_jet (hD_phys J hJ) z hz).mono
      (by decide : 11 ≤ 12) le_rfl
    exact cut_b w hf
  have hb_jet : boundedJointJet 11 M_b b_g := by
    refine ⟨contDiff_const.mul hdiv_cut.1, fun p k hk => ?_⟩
    have he := iteratedFDeriv_const_smul_apply' (R := ℝ) (a := w.sign * r^2)
      ((hdiv_cut.1.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 11)).contDiffAt (x := p))
    change ‖iteratedFDeriv ℝ k (fun q => (w.sign * r^2) • (χ w q * dividedFastRate J (φ_s J) Sf_w r q)) p‖ ≤ M_b
    rw [he, norm_smul, Real.norm_eq_abs, abs_mul,
      show |w.sign| = 1 by cases w <;> simp [Wing.sign], one_mul, abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left (hdiv_cut.2 p k hk) (sq_nonneg r)).trans hrb
  have hc_cut : boundedJointJet 11 M_c_cut (fun p => χ w p * (c_w p - c₀)) := by
    have hd := hdamp_uni hr.1 hr1 hrB hrL (hφ_box J hJ) hSf_jet (hD_phys J hJ) (w := w)
    have hsub : ∀ z ∈ chartRectangle U', FiniteJetBound 11 (M_damp + c₀) (fun p => c_w p - c₀) z :=
      fun z hz => (hd z hz).sub (FiniteJetBound.const c₀ (by simp [abs_of_pos hc₀_pos]) 11 z)
    exact cut_c w hsub
  have hc_jet : boundedJointJet 11 M_c c_g := by
    refine ⟨contDiff_const.add hc_cut.1, fun p k hk => ?_⟩
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have h0 : |χ w p * (c_w p - c₀)| ≤ M_c_cut := by
        simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hc_cut.2 p 0 (by decide)
      exact (abs_add_le c₀ _).trans (by rw [abs_of_pos hc₀_pos]; exact add_le_add le_rfl h0)
    | succ k =>
      have hk_inf : ((k + 1 : ℕ) : ℕ∞ω) ≤ 11 := by exact_mod_cast hk
      have he := fun_iteratedFDeriv_add_apply (f := fun _ : Plane => c₀)
        (g := fun q => χ w q * (c_w q - c₀)) (contDiffAt_const.of_le hk_inf)
        (hc_cut.1.contDiffAt.of_le hk_inf) (i := k + 1) (x := p)
      change ‖iteratedFDeriv ℝ (k + 1) (fun q => c₀ + χ w q * (c_w q - c₀)) p‖ ≤ M_c
      rw [he, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, zero_add]
      exact (hc_cut.2 p (k + 1) hk).trans (by dsimp [M_c]; linarith [hc₀_pos])
  have hR_jet : boundedJointJet 11 M_R R_g := by
    have hd := hdef_uni hr.1 hr1 hrB hrL hT₀_cub (hφ_box J hJ) hSf_jet (hD_phys J hJ) (w := w)
    exact cut_R w hd
  have damp (p) (nz : χ w p ≠ 0) : c₀ ≤ c_w p := by
    obtain ⟨hnear, hl2⟩ := (hcut w).support p nz
    have hrect : p ∈ chartRectangle U' := ⟨abs_le.mp hnear.1, hl2⟩
    exact fitted_damping box valid' h5δ_lt_b2 hD1 hr.1 hr1 hrB hrL hr_δ hJ
      (fun x hx => ⟨(geo.graph J hJ x hx).1,(geo.graph J hJ x hx).2.2.1⟩)
      (fun x hx => (geo.graph J hJ x hx.le).2.2.2) (fun q hq =>
        ⟨(hD_phys J hJ q hq).regular,fun k hk => (hD_phys J hJ q hq).bound k (by omega)⟩)
      (smaller_joint hSf_jet (by decide) le_rfl) w hrect hnear
  have hc_lo : ∀ p, c₀ ≤ c_g p := by
    intro p
    by_cases hχ0 : χ w p = 0
    · simp [c_g, hχ0]
    exact le_add_of_nonneg_right (mul_nonneg ((hcut w).range p).1 (sub_nonneg.mpr (damp p hχ0)))
  obtain ⟨V,joint,pde⟩ := solve b_g c_g R_g
    hc_lo h_small_Mb hb_jet hc_jet hR_jet
  refine ⟨V,joint,smaller_joint joint (by decide) le_rfl,?_,hrB,hrL,?_,damp,?_⟩
  · intro z hz
    change χ w z=0 at hz
    have law := pde z
    simp only [b_g,c_g,R_g,cutCollarDefectCoeff,hz,zero_mul,mul_zero,zero_add,add_zero] at law
    exact (mul_eq_zero.mp law).resolve_left hc₀_pos.ne'
  · intro z hz
    exact (hflow_uni hr.1 hr1 hrB hrL (hφ_box J hJ) hSf_jet (hD_phys J hJ) z hz).regular.of_le (by decide)
  intro z hz
  have one : χ w z = 1 := (hcut w).plateau z hz
  have law := pde z
  simpa only [b_g,c_g,c_w,R_g,cutCollarDefectCoeff,one,one_mul,add_sub_cancel] using law


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
