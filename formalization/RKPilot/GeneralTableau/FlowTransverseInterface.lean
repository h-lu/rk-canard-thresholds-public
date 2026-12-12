module
public import RKPilot.GeneralTableau.FlowSlopeEstimate

/-! Original-class transverse matching derivative with all choices in
the inherited independent-step order. This extends the actual selected
inner trajectories, not the full flowOK or the displacement theorem. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric MeasureTheory Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open ActualGluedWingReadback
open scoped Topology ContDiff
noncomputable section

/-- The normalized coefficient estimates are available on every fixed
outward window once its radius is small enough. The remaining fields
give the true physical split derivative, with an O(r²) physical error
and a strictly positive class-uniform lower bound. -/
structure TransverseMatchingPair {n : ℕ} {ρ : Radii} (T : Table n) (J : Data ρ)
    (φ : ℝ → ℝ) (U : Uniform) (d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df a K E c : ℝ)
    (Y : Wing → Plane → ℝ) : Prop where
  actual : ContinuousMatchingPair T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df Y
  core : ∀ t ≥ 1, t ≤ U.δ/(2*r) → coreScale U K t*r < a →
    ∀ w, ∀ L ∈ Icc U.Llo U.Lhi, ∀ z ∈ Icc 0 t,
      CoreJets J w r (Y w) (z,L) (windowJetBudget U K C t) ∧
      |responseRate J w r (Y w) (z,L)-4*z| ≤ windowCoefficientBudget U K C t*r ∧
      |responseForcing J w r (Y w) (z,L)-modelForcing J w z| ≤ windowCoefficientBudget U K C t*r
  normalized : ∀ L ∈ Icc U.Llo U.Lhi,
    |normalizedSplitSlope U r Y L-slopeCoefficient J| ≤ E*r
  physical : ∀ L ∈ Icc U.Llo U.Lhi,
    let s := derivWithin (split (innerFlowReading r Y) r) (Icc (r^2*U.Llo) (r^2*U.Lhi)) (r^2*L)
    |s-r*slopeCoefficient J| ≤ E*r^2 ∧ c*r ≤ s
  interior : ∀ L ∈ Ioo U.Llo U.Lhi,
    let s := deriv (split (innerFlowReading r Y) r) (r^2*L)
    |s-r*slopeCoefficient J| ≤ E*r^2 ∧ c*r ≤ s

/-- Uniform radius for a fixed finite inner cutoff. In particular the
hypotheses in TransverseMatchingPair.core are not limits assumed of the
chosen graphs. The radius depends only on uniform constants and t. -/
theorem fixed_core_radius {U : Uniform} {R a K t : ℝ}
    (valid : U.valid) (Rp : 0 < R) (ap : 0 < a) (kp : 0 ≤ K) (t1 : 1 ≤ t) :
    ∃ Rₜ ∈ Ioc 0 R, ∀ r ∈ Ioc 0 Rₜ, t ≤ U.δ/(2*r) ∧ coreScale U K t*r < a := by
  let q := coreScale U K t
  have tp : 0 < t := zero_lt_one.trans_le t1
  have qp : 0 < q := coreScale_pos U kp tp.le
  let Rₜ := min R (min (U.δ/(2*t)) (a/(2*q)))
  have rtp : 0 < Rₜ := lt_min Rp (lt_min (div_pos valid.1 (by positivity)) (div_pos ap (by positivity)))
  refine ⟨Rₜ,⟨rtp,min_le_left ..⟩,?_⟩
  intro r hr
  have rp := hr.1
  have rδ : r ≤ U.δ/(2*t) := hr.2.trans ((min_le_right ..).trans (min_le_left ..))
  have ra : r ≤ a/(2*q) := hr.2.trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨(le_div_iff₀ (by positivity : 0 < 2*r)).mpr ?_,?_⟩
  · nlinarith only [(le_div_iff₀ (by positivity : 0 < 2*t)).mp rδ]
  · change q*r < a
    have h := (le_div_iff₀ (by positivity : 0 < 2*q)).mp ra
    nlinarith only [h,ap]

theorem physical_error_of_normalized {ρ : Radii} {J : Data ρ} {U : Uniform}
    {r E c L : ℝ} {Y : Wing → Plane → ℝ} (rp : 0 < r)
    (err : |normalizedSplitSlope U r Y L-slopeCoefficient J| ≤ E*r)
    (low : c ≤ normalizedSplitSlope U r Y L) :
    let s := derivWithin (split (innerFlowReading r Y) r) (Icc (r^2*U.Llo) (r^2*U.Lhi)) (r^2*L)
    |s-r*slopeCoefficient J| ≤ E*r^2 ∧ c*r ≤ s := by
  let s := derivWithin (split (innerFlowReading r Y) r) (Icc (r^2*U.Llo) (r^2*U.Lhi)) (r^2*L)
  have eq : s = r*normalizedSplitSlope U r Y L := by
    unfold normalizedSplitSlope s
    field_simp [rp.ne']
  change |s-r*slopeCoefficient J| ≤ E*r^2 ∧ c*r ≤ s
  rw [eq,← mul_sub,abs_mul,abs_of_pos rp]
  exact ⟨(mul_le_mul_of_nonneg_left err rp.le).trans_eq (by ring),
    by simpa only [mul_comm c r] using mul_le_mul_of_nonneg_left low rp.le⟩

set_option maxHeartbeats 1600000 in
/-- A class-uniform asymptotic positive transverse derivative of the
original continuous splitting on the actually constructed pair.
For every J and positive r, choose the two trajectories before
varying the independent numerical tableau and physical step.
The actual RK glued wings and their first stopped chains remain
available on that same geometry. No flow root is asserted. -/
theorem uniform_actual_transverse_flow_slope {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∃ Bₗₗ > (0:ℝ), ∃ Bₘ > (0:ℝ), ∃ Bᵥ > (0:ℝ),
      ∃ KΓ ≥ (1:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀, ∃ Kf ≥ (1:ℝ), ∃ Df ≥ (1:ℝ),
      ∃ a > (0:ℝ), ∃ K ≥ (1:ℝ), ∃ E > (0:ℝ), ∃ c > (0:ℝ),
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ), ∃ θ₀ : F.Param,
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      (∀ J ∈ G, 2*c ≤ slopeCoefficient J) ∧
      (∀ t ≥ 1, ∃ Rₜ ∈ Ioc 0 R, ∀ r ∈ Ioc 0 Rₜ, t ≤ U.δ/(2*r) ∧ coreScale U K t*r < a) ∧
      ∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∃ Y : Wing → Plane → ℝ,
        TransverseMatchingPair (F.atParam θ₀) J (φ J) U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df a K E c Y ∧
        ∀ θ : F.Param, ∀ h ∈ Ioc 0 H,
          ∃ (S : Wing → Plane → ℝ) (e : Wing → Plane ≃ₜ Plane) (aₛ : Wing → ℝ → ℝ)
            (N : Wing → ℝ → ℕ) (y : Wing → ℝ → ℝ),
            let T := F.atParam θ
            let M := gluedSelection T J (φ J) U d r h S aₛ N
            ∀ w, GluedWing T J (φ J) U w d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ (S w) (e w) (aₛ w) (N w) (y w) ∧
              ∀ L ∈ Icc U.Llo U.Lhi, ∀ u ∈ Icc 0 (U.δ/2),
                ∃ k z, PaperStoppedChain T J U w d r h L u M k z ∧
                  ∀ k' z', PaperStoppedChain T J U w d r h L u M k' z' → k = k' ∧ ∀ j ≤ k, z j = z' j := by
  obtain ⟨b,Kbox,box⟩ := field_box hΩ hn (show (0:ℝ) < 1/128 by norm_num)
  obtain ⟨a,ap,a1,K,k1,field⟩ := uniform_weighted_field hΩ hn
  let Ω' : Radii := fun i => min (Ω i) (b/4)
  have bp := box.radius_pos
  have smaller (i : Fin 4) : 0 < Ω' i ∧ Ω' i < ρ i :=
    ⟨lt_min (hΩ i).1 (by positivity),(min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨R₀,R₀p,H,Hp,B,bp₁,Bₗₗ,bll,Bₘ,bm,Bᵥ,bv,KΓ,kg,C,cp,ℓ,lp,Kf,kf,Df,df,U,φ,d,dp,θ₀,
    valid,region,crit,win,dom,selected⟩ := uniform_actual_flow_response smaller hn F CW A₀ ℓ₀
  have probe : ((d/2,0):Plane) ∈ U.stageRegion := by
    rw [region,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨by change |d/2| < d; rw [abs_of_pos (half_pos dp)]; linarith,by simpa using dp⟩
  have da : d ≤ b := by
    have p := dom R₀ ⟨R₀p,le_rfl⟩ U.Llo ⟨le_rfl,valid.2.1.le⟩ _ probe 0
    have h : d/2 < b/4 := by
      simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] using
        (p.trans_le (min_le_right (Ω 0) (b/4)) : ‖coords (d/2,0) (R₀^2) (R₀^2*U.Llo) 0‖ < b/4)
    linarith only [h,bp]
  have width : 0 < U.Lhi-U.Llo := sub_pos.mpr valid.2.1
  have growth0 : 0 ≤ responseGrowth U Bₗₗ Bₘ Bᵥ KΓ := by
    unfold responseGrowth
    have := zero_le_one.trans kg
    positivity
  have kp := zero_le_one.trans k1
  have kfp := zero_le_one.trans kf
  have dfp := zero_le_one.trans df
  let E := slopeErrorBudget U K C Kf Df a B (responseGrowth U Bₗₗ Bₘ Bᵥ KΓ)
  have Ep : 0 < E := slopeErrorBudget_pos valid kp cp.le kfp dfp ap bp₁.le growth0
  obtain ⟨cD,cDp,lower⟩ := hn.2.2.1
  let c := cD*Real.sqrt (Real.pi/2)/2
  have sqrtp : 0 < Real.sqrt (Real.pi/2) := Real.sqrt_pos.mpr (by positivity)
  have cpos : 0 < c := by unfold c; positivity
  have coef (J : Data ρ) (hj : J ∈ G) : 2*c ≤ slopeCoefficient J := by
    have b := mul_le_mul_of_nonneg_right (lower J hj) sqrtp.le
    unfold c slopeCoefficient
    linarith only [b]
  let R := min R₀ (min 1 (min (U.δ/2) (c/E)))
  have Rp : 0 < R := lt_min R₀p (lt_min zero_lt_one (lt_min (half_pos valid.1) (div_pos cpos Ep)))
  have radius {r : ℝ} (hr : r ∈ Ioc 0 R) : r ∈ Ioc 0 R₀ := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  refine ⟨R,Rp,H,Hp,B,bp₁,Bₗₗ,bll,Bₘ,bm,Bᵥ,bv,KΓ,kg,C,cp,ℓ,lp,Kf,kf,Df,df,
    a,ap,K,k1,E,Ep,c,cpos,U,φ,d,dp,θ₀,valid,region,crit,
    (fun J hj r hr => win J hj r (radius hr)),
    (fun r hr L hl p hp i => (dom r (radius hr) L hl p hp i).trans_le (min_le_left ..)),
    coef,(fun t ht => fixed_core_radius valid Rp ap kp ht),?_⟩
  intro J hj r hr
  have rp := hr.1
  have r1 : r ≤ 1 := hr.2.trans ((min_le_right ..).trans (min_le_left ..))
  have rd : r ≤ U.δ/2 := hr.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have Z1 : 1 ≤ U.δ/(2*r) := (le_div_iff₀ (by positivity)).mpr (by linarith only [rd])
  have er : E*r ≤ c := by
    have h := (le_div_iff₀ Ep).mp (hr.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
    nlinarith only [h]
  obtain ⟨Y,pair,actualNumeric⟩ := selected J hj r (radius hr)
  obtain ⟨DJ,jets⟩ := field J hj
  have err := actual_transverse_slope_error box hj valid region da (crit J hj) ap a1 k1 cp.le kfp dfp bp₁.le
    growth0 DJ jets pair rp r1 Z1
  have low (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) : c ≤ normalizedSplitSlope U r Y L := by
    have e := (abs_le.mp (err L hl)).1
    change -(E*r) ≤ normalizedSplitSlope U r Y L-slopeCoefficient J at e
    linarith only [e,coef J hj,er]
  refine ⟨Y,⟨pair,?_,err,?_,?_⟩,actualNumeric⟩
  · intro t ht cap sm w L hl z hz
    have core := actual_compact_core_jets box hj valid region da (crit J hj) a1 k1 cp.le jets pair rp ht cap sm w L hl z hz
    have M := windowJetBudget_ge U kp cp.le (zero_le_one.trans ht)
    exact ⟨core,actual_response_coefficient_errors rp r1 (kp.trans M) hz (DJ.trans M) core⟩
  · intro L hl
    exact physical_error_of_normalized rp (err L hl) (low L hl)
  · intro L hl
    have ne : Icc (r^2*U.Llo) (r^2*U.Lhi) ∈ 𝓝 (r^2*L) :=
      Icc_mem_nhds (mul_lt_mul_of_pos_left hl.1 (sq_pos_of_pos rp))
        (mul_lt_mul_of_pos_left hl.2 (sq_pos_of_pos rp))
    have e := physical_error_of_normalized rp (err L ⟨hl.1.le,hl.2.le⟩) (low L ⟨hl.1.le,hl.2.le⟩)
    dsimp only at e ⊢
    rwa [derivWithin_of_mem_nhds ne] at e

end
end RKPilot.SmallStep.CompactFold.FlowLimit
