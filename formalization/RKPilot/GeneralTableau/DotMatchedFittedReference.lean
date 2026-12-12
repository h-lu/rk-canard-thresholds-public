module
public import RKPilot.GeneralTableau.DotMatchedLimitReadback
import all RKPilot.GeneralTableau.MatchedCollarPairing
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open CommonCompletion MatchedCollar AdmissionJets Filter GraphTangent OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

/-- Reference on the same chart that permits exterior corrections.
The second coefficient vanishes on the whole open physical neighbourhood.
The global estimate in h is a value estimate. -/
structure FittedReference {ρ : Radii} (F : Family) (J : Data ρ) (φ : ℝ → ℝ)
    (U : Uniform) (w : Wing) (d r H A κ ℓ B M : ℝ) (χ Sf : Plane → ℝ) : Prop where
  high : boundedJointJet 12 B Sf
  room : ∀ z, |Sf z| ≤ A-1/3 ∧ ‖fderiv ℝ Sf z‖ ≤ ℓ-1
  flow : FlowCollarData J U φ w d r B Sf
  band : ∀ z, |Sf z| ≤ A
  slope : ∀ z, ‖fderiv ℝ Sf z‖ ≤ ℓ
  zero : ∀ z, χ z = 0 → Sf z = 0
  tangent : ∀ z, transitionTangentDefect J φ w (r^2) κ χ Sf z = 0
  quadratic : ∀ z ∈ normalBase U w, transitionQuadratic J φ w (r^2) χ Sf z = 0
  jet : ∀ θ : F.Param, ∀ z, TimeJet2
    (completedGraphResidual (F.atParam θ) J φ w d (r^2) κ χ Sf z) 0 0
    (2*transitionQuadratic J φ w (r^2) χ Sf z)
  smooth : ∀ θ : F.Param, ∀ h ∈ Ioc 0 H,
    ContDiff ℝ 6 (blendedTrialDefect (F.atParam θ) J φ w d r h κ χ Sf)
  value : ∀ θ : F.Param, ∀ h ∈ Ioc 0 H, ∀ z,
    |blendedTrialDefect (F.atParam θ) J φ w d r h κ χ Sf z| ≤ M*h^2

variable {ρ Ω : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
  {R H H₁ A d K η Bt W Kχ κ C B ℓ : ℝ} {a1 : 1 ≤ A} {χ : Wing → Plane → ℝ}

set_option maxHeartbeats 1200000 in
theorem reference_from_zero_shift
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (geo : CollarChartBounds Ω G F U φ R H A d K η Bt W)
    (valid : U.valid) (δ8 : U.δ ≤ 1/8) (cut : ∀ w, ChartCutoff U w (χ w) Kχ)
    (kp : 0 < κ) (bp : 0 < B) (lp : 1 < ℓ) (step : H₁ ∈ Ioc 0 H)
    (seqs : ∀ J ∈ G, ∀ w, ∀ θ : F.Param, ∀ r ∈ Ioc 0 R, ∀ h ∈ Ioc 0 H₁,
      ∃ E P D S e, coupledChart (F.atParam θ) J (φ J) U w d (r^2) h A κ C a1 (χ w) E P D ∧
        invariantStripGraph E P A S ∧ boundedJointJet 13 B S ∧
        (∀ z, |S z| ≤ A-1/3) ∧ graphSlope (ℓ-1) S ∧
        NumericCollarData J (F.atParam θ) U (φ J) w d r h B S e) :
    ∃ M > (0:ℝ), ∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ w, ∃ Sf,
      FittedReference F J (φ J) U w d r H₁ A κ ℓ B M (χ w) Sf := by
  classical
  obtain ⟨C₁,c1,firstOrder⟩ := uniform_blended_first_order hΩ hn geo valid δ8 a1
  have c0 := zero_lt_one.trans_le c1
  refine ⟨graphFirstOrderBudget C₁ B,by unfold graphFirstOrderBudget; positivity,?_⟩
  intro J hj r hr w
  let i₀ : Fin F.pieces := ⟨0,F.inhabitedPieces⟩
  let θ₀ : F.Param := ⟨i₀,Classical.choice (F.nonempty i₀)⟩
  let ht := positiveSteps H₁
  have htmem (i : ℕ) : ht i ∈ Ioc 0 H :=
    ⟨(positiveSteps_mem step.1 i).1,(positiveSteps_mem step.1 i).2.trans step.2⟩
  have seq (i : ℕ) := seqs J hj w θ₀ r hr (ht i) (positiveSteps_mem step.1 i)
  choose Es Ps Ds Ss es charts inv high room slope nums using seq
  have sj (i) := (nums i).joint
  have dp := geo.field.radius_pos
  obtain ⟨u,ul⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have htlim : Tendsto ht (u : Filter ℕ) (𝓝 0) := (positiveSteps_limit H₁).mono_left ul
  obtain ⟨Sf,Sfreg,Sfcap,Slim,SflimDer⟩ := global_joint_limit u 6 bp.le
    (fun i => (sj i).1) (fun i => (sj i).2)
  obtain ⟨Z,zreg,zcap,zlim,_⟩ := global_joint_limit u 12 bp.le
    (fun i => (high i).1) (fun i => (high i).2)
  have same : Z = Sf := funext fun z => tendsto_nhds_unique (zlim z) (Slim z)
  have smooth : boundedJointJet 12 B Sf := same ▸ (show boundedJointJet 12 B Z from ⟨zreg,zcap⟩)
  have slack (z : Plane) : |Sf z| ≤ A-1/3 ∧ ‖fderiv ℝ Sf z‖ ≤ ℓ-1 := by
    have m : graphSlope (ℓ-1) Sf := fun x y =>
      le_of_tendsto ((Slim x).sub (Slim y)).abs (Eventually.of_forall fun i => slope i x y)
    exact ⟨le_of_tendsto (Slim z).abs (Eventually.of_forall fun i => room i z),
      norm_fderiv_le_of_lip' ℝ (sub_nonneg.mpr lp.le) (Eventually.of_forall fun t => m t z)⟩
  have sfBand (z : Plane) : |Sf z| ≤ A :=
    le_of_tendsto (Slim z).abs (Eventually.of_forall fun i => (inv i).1 z)
  have sl (z : Plane) : ‖fderiv ℝ Sf z‖ ≤ ℓ := (slack z).2.trans (sub_le_self _ zero_le_one)
  have zero (z : Plane) (hz : χ w z = 0) : Sf z = 0 := by
    have a (i) : Ss i z = 0 := by
      have fix := (inv i).2.1 z
      change Ss i (Es i (Ss i z) z) = Ps i z (Ss i z) at fix
      rw [(charts i).fixed.cutoff,((charts i).normal_formula z).1 _ (by linarith only [(inv i).1 z]),hz] at fix
      simp only [zero_mul,mul_zero,add_zero,Prod.mk.eta] at fix
      exact (mul_eq_zero.mp (by linarith only [fix] : κ*ht i*Ss i z=0)).resolve_left
        (mul_pos kp (htmem i).1).ne'
    exact tendsto_nhds_unique (Slim z)
      (tendsto_const_nhds.congr (fun i => (a i).symm))
  have tangent (z : Plane) (hz : χ w z≠0) :
      transitionTangentDefect J (φ J) w (r^2) κ (χ w) Sf z=0 := by
    obtain ⟨roomZ,sliceZ⟩ := transition_chart_room hΩ hn geo valid hj hr (cut w) hz (sfBand z)
    let rate := blendedRate J (φ J) w (r^2) κ (χ w)
    have inp : Continuous (fun v : ℝ => chartInput (φ J) (r^2) v z) := by
      dsimp [chartInput,liftHeight]; fun_prop
    have vc : ContinuousAt (fun v => vector J (r^2) (r^2*z.2) (chartInput (φ J) (r^2) v z)) (Sf z) :=
      ContinuousAt.comp (f := fun v => chartInput (φ J) (r^2) v z) (x := Sf z)
        (sliceZ.regular _ (roomZ.trans (by linarith only [dp]))).continuousAt inp.continuousAt
    have cont : ContinuousAt (rate z) (Sf z) := by
      have c1 := (vc.fst.const_mul w.sign).const_mul (χ w z)
      have normal := ((vc.snd.sub (vc.fst.const_mul (deriv (φ J) z.1))).const_mul w.sign).div_const (r^2)
      have c2 := (normal.const_mul (χ w z)).sub (continuousAt_id.const_mul ((1-χ w z)*κ))
      exact c1.prodMk c2
    have law := completed_limit_tangent (u:Filter ℕ) (sq_nonneg r) (geo.radii r hr).1
      (zero_le_one.trans c1) bp.le (fun i => (htmem i).1) htlim
      inv
      (fun i => firstOrder J hj θ₀ w r hr (ht i) (htmem i) (cut w) (charts i))
      sj z (Slim z) (SflimDer (by decide) z) cont
    change (rate z (Sf z)).2=fderiv ℝ Sf z ((rate z (Sf z)).1,0) at law
    have eq : ((rate z (Sf z)).1,0)=(rate z (Sf z)).1 • ((1,0):Plane) := by
      ext <;> simp
    rw [eq,map_smul,smul_eq_mul] at law
    unfold transitionTangentDefect
    rw [slice_deriv_eq ((Sfreg.contDiffAt (x := z)).differentiableAt (by decide))]
    change (rate z (Sf z)).2-fderiv ℝ Sf z (1,0)*(rate z (Sf z)).1=0
    linarith only [law,show fderiv ℝ Sf z (1,0)*(rate z (Sf z)).1=
      (rate z (Sf z)).1*fderiv ℝ Sf z (1,0) by ring]
  have full (z : Plane) : transitionTangentDefect J (φ J) w (r^2) κ (χ w) Sf z=0 := by
    by_cases h : χ w z = 0
    · simp [transitionTangentDefect,blendedRate,h,zero z h]
    exact tangent z h
  have rate (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) : SliceBounds (vector J (r^2) (r^2*L)) (r^2) d K η := by
    have m := (geo.radii r hr).2.2
    have ll := geo.detuning L ⟨by linarith only [hl.1],by linarith only [hl.2]⟩
    apply field_slice hΩ hn geo.field geo.tolerance.1 hj ⟨sq_nonneg _,(geo.radii r hr).1⟩
    · linarith only [le_mul_of_one_le_right (sq_nonneg r) geo.width,m,dp]
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    linarith only [mul_le_mul_of_nonneg_left ll (sq_nonneg r),m,dp]
  have flow := flow_collar_of_specified_limit (T:=F.atParam θ₀) (φ:=φ J) (J:=J)
    u valid geo.region geo.physical.1 dp hr.1 (zero_le_one.trans geo.field.bound_one)
    (geo.tables θ₀ .attracting).1 (geo.tables θ₀ .attracting).2 (F.order θ₀.1 θ₀.2)
    (fun x hx => (geo.graph J hj x hx).2.2.1) (fun L hl => (rate L hl).bounded)
    (fun L hl => (rate L hl).lip) htlim (fun i => (htmem i).1) nums (cut w)
    ⟨Sfreg,Sfcap⟩ Slim tangent
  refine ⟨Sf,smooth,slack,flow,sfBand,sl,zero,full,?_,?_,?_,?_⟩
  · intro z hz
    have ne : χ w z ≠ 0 := by rw [(cut w).plateau _ hz]; exact one_ne_zero
    obtain ⟨roomZ,sliceZ⟩ := transition_chart_room hΩ hn geo valid hj hr (cut w) ne (sfBand z)
    have xb : |z.1| ≤ 3*U.δ := by linarith only [((cut w).support z ne).1.1,valid.1]
    exact plateau_quadratic_zero (sq_pos_of_pos hr.1) (cut w) hz
      ((geo.graph J hj z.1 xb).2.2.1.of_le (by decide))
      (Sfreg.contDiffAt.of_le (by decide))
      ((sliceZ.regular _ (roomZ.trans (half_le_self dp.le))).differentiableAt (by decide)) tangent
  · intro θ z
    by_cases ne : χ w z ≠ 0
    · exact transition_reference_time_jet hΩ hn geo valid hj hr (cut w) ⟨Sfreg,Sfcap⟩
        sfBand tangent θ ne
    have zz := not_not.mp ne
    have a : completedGraphResidual (F.atParam θ) J (φ J) w d (r^2) κ (χ w) Sf z =
        fun _ => 0 := by
      funext h
      simp [completedGraphResidual,zz,zero z zz]
    rw [a]
    exact ⟨contDiffAt_const,rfl,by simp,by simp [transitionQuadratic,zz]⟩
  · intro θ h hh
    obtain ⟨Ex,Px,Dx,_,_,c,_⟩ := seqs J hj w θ r hr h hh
    have reg := (c.smooth.of_le (by simp : (6:ℕ∞ω) ≤ ∞)).comp (contDiff_id.prodMk Sfreg)
    have eq : blendedTrialDefect (F.atParam θ) J (φ J) w d r h κ (χ w) Sf =
        fun z => (Dx (z,Sf z)).2-Sf (Dx (z,Sf z)).1 := by
      funext z
      rw [c.forward]
      exact (literal_completed_graph_residual c z (sfBand z)).symm
    rw [eq]
    exact reg.snd.sub (Sfreg.comp reg.fst)
  intro θ h hh z
  obtain ⟨Ex,Px,Dx,_,_,c,_⟩ := seqs J hj w θ r hr h hh
  let Rz := blendedRate J (φ J) w (r^2) κ (χ w) z (Sf z)
  have eq : Rz.2 - fderiv ℝ Sf z (Rz.1,0) = 0 := by
    have a := full z
    unfold transitionTangentDefect at a
    rw [slice_deriv_eq ((Sfreg.contDiffAt (x:=z)).differentiableAt (by decide))] at a
    change Rz.2-fderiv ℝ Sf z (1,0)*Rz.1 = 0 at a
    rw [show (Rz.1,0)=Rz.1 • ((1,0):Plane) by ext <;> simp,map_smul,smul_eq_mul,mul_comm]
    exact a
  have est := completed_graph_first_order_residual (sq_nonneg r) (geo.radii r hr).1
    hh.1.le c0.le bp.le (firstOrder J hj θ w r hr h ⟨hh.1,hh.2.trans step.2⟩ (cut w) c)
    (Sfreg.of_le (by decide)) (fun z => by rw [← norm_iteratedFDeriv_one]; exact Sfcap z 1 (by decide))
    (fun z => Sfcap z 2 (by decide)) sfBand z
  change |Px z (Sf z)-Sf (Ex (Sf z) z)-h*(Rz.2-fderiv ℝ Sf z (Rz.1,0))| ≤ _ at est
  rw [eq,mul_zero,sub_zero,literal_completed_graph_residual c z (sfBand z)] at est
  exact est

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
