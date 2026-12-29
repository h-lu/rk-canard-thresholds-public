module
public import RKPilot.GeneralTableau.DotMatchedShiftedFifth
public import RKPilot.GeneralTableau.DotMatchedShiftedExtension
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings AdmissionJets
open CommonCompletion ActualDetuningReadback ActualGluedWingReadback
open FlowLimit EnhancedFlow NumericRoot NumericRoot.Sharp MatchedCollar
open scoped ContDiff Topology
noncomputable section


theorem zero_shift (U : Uniform) (w : Wing) (h : ℝ) : CollarShift U w 1 h 0 :=
      ⟨⟨contDiff_const,fun z k _ => by
        change ‖iteratedFDeriv ℝ k (fun _ : Plane => (0:ℝ)) z‖ ≤ _
        by_cases e : k = 0
        · rw [e,norm_iteratedFDeriv_zero,norm_zero]; positivity
        rw [iteratedFDeriv_const_of_ne e,Pi.zero_apply,norm_zero]; positivity⟩,
        fun _ _ => rfl,fun _ _ => rfl⟩

/-! Same reference and same physical geometry in the two flow obligations.
The extension budget follows EnhancedFlowSelection. -/
set_option maxHeartbeats 3500000 in
theorem shifted_flow_on_chart {ρ Ω : Radii} {G : Set (Data ρ)} {F : Family}
    {χ : Wing→Plane→ℝ} {R' H' H₀ H₂ P E Kₑ K C M κ ℓ : ℝ}
    {U : Uniform} {φ : Data ρ → ℝ → ℝ} {R H A d Kf η Bt₀ W B σ D : ℝ}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (hn : normalized G)
    (geo : CollarChartBounds Ω G F U φ R H A d Kf η Bt₀ W)
    (valid : U.valid) (bp : 0<B) (sp : 0<σ) (d1 : 1≤D)
    (crit : ∀ J∈G, critical J U (φ J))
    (dom : ∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω)
    (p1 : 1≤P) (curve : ∀ J∈G, ∀ x, |x|<3*U.δ → JetBound (𝕜 := ℝ) 7 P (φ J) x)
    (r' : R'∈Ioc 0 R) (h' : 0<H') (h₀ : 0<H₀) (h₂ : 0<H₂) (mp : 0<M)
    (maps : ∀ J∈G, ∀ θ : F.Param,
      ∀ r ∈ Ioc 0 R', ∀ h∈ Ioc 0 H', ∀ {E Kₑ K C : ℝ}
      {S : Wing→Plane→ℝ} {e : Wing→Plane≃ₜ Plane} {a : Wing→ℝ→ℝ}
      {N : Wing→ℝ→ℕ} {y : Wing→ℝ→ℝ},
      (∀ w, ShiftedPaste (F.atParam θ) J (φ J) U w d r h B σ E Kₑ K C D
        (S w) (e w) (a w) (N w) (y w)) →
      (∀ w, ∀ x∈collar U.δ w ∪ bridge U.δ w, ∀ L∈Icc U.Llo U.Lhi,
        ‖(x,gluedHeight (F.atParam θ) J (φ J) U w d r h (S w) (a w) (N w) (outward w*x,L))‖ ≤ 3*d/8) ∧
      mapOK (bridgeAdmissionGeometry U (P+max B D)) (φ J) J (F.atParam θ) r h
        (gluedSelection (F.atParam θ) J (φ J) U d r h S a N))
    (sel : ∀ J∈G, ∀ w, ∀ θ : F.Param, ∀ r ∈ Ioc 0 R, ∀ h ∈ Ioc 0 H₂, ∀ g, CollarShift U w 1 h g →
        ∃ S e a N y, ShiftedPaste (F.atParam θ) J (φ J) U w d r h B σ E Kₑ K C D S e a N y ∧
          ∀ H₀ M Sf, 0<M → h ∈ Ioc 0 H₀ → FittedReference F J (φ J) U w d r H₀ A κ ℓ B M (χ w) Sf →
            ∀ z, |S z-Sf z| ≤ (2*(M+1)/κ)*h) :
    ∃ R₁ ∈ Ioc 0 R', ∃ Bf > (0:ℝ), ∃ ℓf > (0:ℝ), ∀ J∈G, ∀ r ∈ Ioc 0 R₁,
      ∀ Sf : Wing→Plane→ℝ, (∀ w, FittedReference F J (φ J) U w d r H₀ A κ ℓ B M (χ w) (Sf w)) →
      ∃ f, flowOK (bridgeAdmissionGeometry U (P+max B D)) (φ J) J r f ∧
        enhanced (bridgeAdmissionGeometry U (P+max B D)) (φ J) J r Bf ℓf f ∧
        ∀ w x L, f.m w x L = φ J x+r^2*Sf w (x,L) := by
  classical
  have dp := geo.field.radius_pos
  have region := geo.region
  have graphRegion := geo.physical.1
  have lo := geo.physical.2.1
  let P_max := max 1 (max (max B D + 1) (max |U.Llo| |U.Lhi|))
  have hP_max1 : 1 ≤ P_max := le_max_left ..
  obtain ⟨R_field, Rfp, M_F, MF1, M_Ψ, MΨ1, M_Φ, MΦ1, _Rf1, rjets⟩ :=
    uniform_floored_slope_jets hΩ hn hP_max1
  let R_enh := min (min R' 1) R_field
  have Renh_p : 0 < R_enh := lt_min (lt_min r'.1 zero_lt_one) Rfp
  have toR' {r : ℝ} (hr : r ∈ Ioc 0 R_enh) : r ∈ Ioc 0 R' :=
    ⟨hr.1,hr.2.trans ((min_le_left ..).trans (min_le_left ..))⟩
  have inR {r : ℝ} (hr : r ∈ Ioc 0 R_enh) : r ∈ Ioc 0 R := ⟨hr.1,(toR' hr).2.trans r'.2⟩
  have inRf {r : ℝ} (hr : r ∈ Ioc 0 R_enh) : r ∈ Ioc 0 R_field := ⟨hr.1, hr.2.trans (min_le_right ..)⟩
  have boundPos : 0 < P + max B D := by linarith only [p1, bp, le_max_left B D]
  let B_ext := eulerJetBudget (max B D) M_Φ 7
  have hD1 : 1 ≤ max B D := d1.trans (le_max_right B D)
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
  obtain ⟨rows, _, weights⟩ := tables θ₀
  refine ⟨R_enh,⟨Renh_p,(min_le_left ..).trans (min_le_left ..)⟩,B_enh,B_enh_p,ℓ_enh,ℓ_enh_p,?_⟩
  intro J hj r hr Sf ref
  have r1 : r ≤ 1 := hr.2.trans ((min_le_left ..).trans (min_le_right ..))
  have hℓ_rad : ℓ_enh * r ≤ U.δ / 2 :=
    (mul_le_mul_of_nonneg_left r1 ℓ_enh_p.le).trans
      (by rw [mul_one]; exact (min_le_right ..).trans (min_le_right ..))
  have rate (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) : SliceBounds (vector J (r^2) (r^2*L)) (r^2) d Kf η := by
    have m := (geo.radii r (inR hr)).2.2
    have ll := geo.detuning L ⟨by linarith only [hl.1],by linarith only [hl.2]⟩
    apply field_slice hΩ hn geo.field geo.tolerance.1 hj ⟨sq_nonneg _,(geo.radii r (inR hr)).1⟩
    · linarith only [le_mul_of_one_le_right (sq_nonneg r) geo.width,m,dp]
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    linarith only [mul_le_mul_of_nonneg_left ll (sq_nonneg r),m,dp]
  let Hf := min H' (min H₀ H₂)
  have hfp : 0<Hf := lt_min h' (lt_min h₀ h₂)
  let h := positiveSteps Hf
  have hp (i) : 0<h i := (positiveSteps_mem hfp i).1
  have faces (i) : h i≤H' ∧ h i≤H₀ ∧ h i≤H₂ := by
    simpa only [Hf,le_min_iff] using (positiveSteps_mem hfp i).2
  obtain ⟨u,ul⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hlim : Tendsto h (u : Filter ℕ) (𝓝 0) := (positiveSteps_limit Hf).mono_left ul
  choose S e a N y seed estimate using fun i w =>
    sel J hj w θ₀ r (inR hr) (h i) ⟨hp i,(faces i).2.2⟩ _ (zero_shift U w (h i))
  have cert (i) := maps J hj θ₀ r (toR' hr) (h i) ⟨hp i,(faces i).1⟩ (seed i)
  have conv (w) (p) : Tendsto (fun i => S i w p) (u : Filter ℕ) (𝓝 (Sf w p)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h0 : Tendsto (fun i => (2*(M+1)/κ)*h i) (u : Filter ℕ) (𝓝 0) := by
      simpa using hlim.const_mul (2*(M+1)/κ)
    apply squeeze_zero (fun _ => dist_nonneg) _ h0
    intro i
    rw [Real.dist_eq]
    exact estimate i w H₀ M (Sf w) mp ⟨hp i,(faces i).2.1⟩ (ref w) p
  have physReg (w : Wing) (x : ℝ) (_ : x ∈ collar U.δ w ∪ bridge U.δ w) (L : ℝ)
      (hl : L ∈ Icc U.Llo U.Lhi) (qy : ℝ) (hnorm : ‖(x, qy)‖ ≤ 3 * d / 8) :
      ContDiffAt ℝ ω (physicalRates J) ((x, qy), (r^2, r^2 * L)) := by
    apply physical_rates_regular hn hj
    have hst : ((x, qy) : Plane) ∈ U.stageRegion := by
      rw [region, mem_ball_zero_iff]
      exact hnorm.trans_lt (by linarith only [dp])
    have hdom := dom r (inR hr) L hl (x, qy) hst
    intro j
    exact (hdom j).trans (hΩ j).2
  have flow (w : Wing) :=
    shifted_limit_five (T := F.atParam θ₀) (J := J) (φ := φ J) (w := w)
      (S := fun i => S i w) (e := fun i => e i w) (a := fun i => a i w)
      (N := fun i => N i w) (y := fun i => y i w)
      u valid sp region dp hr.1 r1 bp.le (zero_le_one.trans d1) (zero_le_one.trans p1)
      (zero_le_one.trans geo.field.bound_one) rows weights (F.order θ₀.1 θ₀.2)
      (fun L hl => (rate L hl).bounded) (fun L hl => (rate L hl).lip)
      (physReg w) (curve J hj) hp hlim (fun i => seed i w)
      (fun i => pasteInterior_of_map valid lo (cert i).2 w) (conv w) (fun i => (cert i).1 w)
  choose g data' using flow
  have data (w) := And.intro (ref w).flow (data' w)
  let Zf : Selection := ⟨fun w x L => φ J x + r^2 * Sf w (x, L), fun w x L => g w (x, L)⟩
  have eq (w : Wing) (x L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) : Zf.paste U.δ w x L = g w (x, L) := by
    unfold Selection.paste
    split_ifs with hx
    · exact ((data w).2.2.1 (x, L) ⟨hx, hl⟩).symm
    · rfl
  have hflow_ext (w : Wing) :=
    shifted_bridge_extension (T := F.atParam θ₀) (J := J) (φ := φ J) (U := U) (w := w)
      (d := d) (r := r) (P := P) (P_max := P_max) (M_F := M_F) (M_Ψ := M_Ψ) (M_Φ := M_Φ)
      u ul valid hr.1 r1 bp.le d1 (zero_le_one.trans p1) hD1 MΨ1 MΦ1 MF1 le_rfl
      (fun p hp => rjets J hj w r (inRf hr) p hp) (crit J hj).1 sp (curve J hj)
      (fun i => seed i w)
      (data w).2.2.2.2.2 (data w).2.2.2.1 (data w).2.2.2.2.1
      ℓ_enh ℓ_enh_p hℓ_step hℓ_den hℓ_rad
  refine ⟨Zf,?_,?_,fun w x L => rfl⟩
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

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
