module
public import RKPilot.GeneralTableau.FlowFlight

/-! The original-class two-wing continuous matching interface. The same
physical critical curve, detuning interval, stage ball, and independent
positive radius and step faces are used for the still-retained RK
selections. The continuous reference is chosen before θ and h. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric MeasureTheory Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open ActualGluedWingReadback
open scoped Topology ContDiff
noncomputable section

def normalizedSplitSlope (U : Uniform) (r : ℝ) (Y : Wing → Plane → ℝ) (L : ℝ) :=
  derivWithin (split (innerFlowReading r Y) r) (Icc (r^2*U.Llo) (r^2*U.Lhi)) (r^2*L)/r

def responseIntegralGap {ρ : Radii} (J : Data ρ) (r : ℝ) (Y : Wing → Plane → ℝ) (L t : ℝ) :=
  -(∫ z in 0..t, wingKernel J .repelling r (Y .repelling) L z*responseForcing J .repelling r (Y .repelling) (z,L))+
    (∫ z in 0..t, wingKernel J .attracting r (Y .attracting) L z*responseForcing J .attracting r (Y .attracting) (z,L))

def terminalResponseGap {ρ : Radii} (J : Data ρ) (U : Uniform) (r : ℝ) (Y : Wing → Plane → ℝ) (L t : ℝ) :=
  wingKernel J .repelling r (Y .repelling) L t*responseColumn U r (Y .repelling) (t,L)-
    wingKernel J .attracting r (Y .attracting) L t*responseColumn U r (Y .attracting) (t,L)

/-- One pair of original-field inner trajectories, including its exact
normalized matching derivative and uniform envelope for both tails.
This is a partial continuous-flow admission, not the full flowOK. -/
structure ContinuousMatchingPair {n : ℕ} {ρ : Radii} (T : Table n) (J : Data ρ)
    (φ : ℝ → ℝ) (U : Uniform) (d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df : ℝ)
    (Y : Wing → Plane → ℝ) : Prop where
  selected : SelectedFlowLimit T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Y
  variation : ∀ w, FlowResponse J U w r (Y w)
  estimates : ∀ w, ActualResponseBounds J φ U w r Kf Df (Y w)
  flight : ∀ w, ∀ L ∈ Icc U.Llo U.Lhi,
    ∃ T > (0:ℝ), ∃ z P, ActualFlight J U w r L (Y w) T z P
  slope : ∀ L ∈ Icc U.Llo U.Lhi,
    HasDerivWithinAt (split (innerFlowReading r Y) r)
      (r*(responseColumn U r (Y .repelling) (0,L)-responseColumn U r (Y .attracting) (0,L)))
        (Icc (r^2*U.Llo) (r^2*U.Lhi)) (r^2*L)
  exact : ∀ L ∈ Icc U.Llo U.Lhi, ∀ t ∈ Icc 0 (U.δ/(2*r)),
    normalizedSplitSlope U r Y L = terminalResponseGap J U r Y L t+responseIntegralGap J r Y L t
  localized : ∀ L ∈ Icc U.Llo U.Lhi, ∀ t ∈ Icc 0 (U.δ/(2*r)),
    |normalizedSplitSlope U r Y L-responseIntegralGap J r Y L t| ≤
      2*gaussianEnvelope U Kf t*(B+responseGrowth U Bₗₗ Bₘ Bᵥ KΓ*t)
  kernel : ∀ w, ∀ L ∈ Icc U.Llo U.Lhi, ∀ t ∈ Icc 0 (U.δ/(2*r)),
    0 < wingKernel J w r (Y w) L t ∧ wingKernel J w r (Y w) L t ≤ gaussianEnvelope U Kf t
  weighted_forcing : ∀ w, ∀ L ∈ Icc U.Llo U.Lhi, ∀ t ∈ Icc 0 (U.δ/(2*r)),
    |wingKernel J w r (Y w) L t*responseForcing J w r (Y w) (t,L)| ≤
      gaussianEnvelope U Kf t*forcingBudget U Kf Df*(1+t)^2

set_option maxHeartbeats 1300000 in
/-- Class-uniform existence of the actual continuous inner branch and
its exact Gaussian-localized two-wing matching derivative, on the
same fixed-target numerical interface at every independently positive
step. No slope sign, common height or threshold root is assumed. -/
theorem uniform_actual_flow_response {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∃ Bₗₗ > (0:ℝ), ∃ Bₘ > (0:ℝ), ∃ Bᵥ > (0:ℝ),
      ∃ KΓ ≥ (1:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀, ∃ Kf ≥ (1:ℝ), ∃ Df ≥ (1:ℝ),
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ), ∃ θ₀ : F.Param,
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∃ Y : Wing → Plane → ℝ,
        ContinuousMatchingPair (F.atParam θ₀) J (φ J) U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df Y ∧
        ∀ θ : F.Param, ∀ h ∈ Ioc 0 H,
          ∃ (S : Wing → Plane → ℝ) (e : Wing → Plane ≃ₜ Plane) (a : Wing → ℝ → ℝ)
            (N : Wing → ℝ → ℕ) (y : Wing → ℝ → ℝ),
            let T := F.atParam θ
            let M := gluedSelection T J (φ J) U d r h S a N
            ∀ w, GluedWing T J (φ J) U w d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ (S w) (e w) (a w) (N w) (y w) ∧
              ∀ L ∈ Icc U.Llo U.Lhi, ∀ u ∈ Icc 0 (U.δ/2),
                ∃ k z, PaperStoppedChain T J U w d r h L u M k z ∧
                  ∀ k' z', PaperStoppedChain T J U w d r h L u M k' z' → k = k' ∧ ∀ j ≤ k, z j = z' j := by
  obtain ⟨a₀,Kf,box⟩ := field_box hΩ hn (show (0:ℝ) < 1/128 by norm_num)
  obtain ⟨δ,δp,room,_,ψ,Mref,_,curves⟩ := InnerReference.uniform hΩ hn box
  obtain ⟨Df,df1,rates⟩ := uniform_rate_derivative hΩ hn box
  let Ω' : Radii := fun i => min (Ω i) (δ/4)
  have smaller (i : Fin 4) : 0 < Ω' i ∧ Ω' i < ρ i :=
    ⟨lt_min (hΩ i).1 (by positivity), (min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨R,Rp,H,Hp,B,bp,Bₗₗ,bll,Bₘ,bm,Bᵥ,bv,KΓ,kg,C,cp,ℓ,lp,U,φ,d,dp,θ₀,
    valid,region,crit,win,dom,pair⟩ := uniform_inner_flow_pair smaller hn F CW A₀ ℓ₀
  let R' := min R 1
  have R'p : 0 < R' := lt_min Rp zero_lt_one
  have radius {r : ℝ} (hr : r ∈ Ioc 0 R') : r ∈ Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  have probe : ((d/2,0):Plane) ∈ U.stageRegion := by
    rw [region,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨by change |d/2| < d; rw [abs_of_pos (half_pos dp)]; linarith,by simpa using dp⟩
  have half : d/2 < δ/4 := by
    have b := dom R ⟨Rp,le_rfl⟩ U.Llo ⟨le_rfl,valid.2.1.le⟩ _ probe 0
    simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] using
      (b.trans_le (min_le_right ..) : ‖coords (d/2,0) (R^2) (R^2*U.Llo) 0‖ < δ/4)
  have da : d ≤ a₀/2 := by linarith only [half,room,δp]
  refine ⟨R',R'p,H,Hp,B,bp,Bₗₗ,bll,Bₘ,bm,Bᵥ,bv,KΓ,kg,C,cp,ℓ,lp,Kf,box.bound_one,Df,df1,U,φ,d,dp,θ₀,
    valid,region,crit,(fun J hj r hr => win J hj r (radius hr)),
    (fun r hr L hl p hp i => (dom r (radius hr) L hl p hp i).trans_le (min_le_left ..)),?_⟩
  intro J hj r hr
  have rp := hr.1
  have r1 : r ≤ 1 := hr.2.trans (min_le_right ..)
  have pCrit := (crit J hj).2.2 (2*U.δ) ⟨by linarith only [valid.1],le_rfl⟩
  have δd : 2*U.δ < d := (le_abs_self _).trans_lt ((norm_fst_le ((2*U.δ,φ J (2*U.δ)):Plane)).trans_lt
    (mem_ball_zero_iff.mp (region ▸ valid.2.2.2.2.2.2.2 pCrit.2)))
  obtain ⟨⟨_,graph⟩,reference⟩ := curves J hj
  have ref := InnerReference.on_selected box hj valid region (crit J hj) δd
    (da.trans (by linarith only [box.radius_pos])) (by linarith only [half,δp]) room δp graph reference
  have params (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) : r^2 ≤ a₀/2 ∧ |r^2*L| ≤ a₀/2 := by
    have co := dom r (radius hr) L hl _ probe
    have v : r^2 < δ/4 := by
      have b := (co 2).trans_le (min_le_right (Ω 2) (δ/4))
      simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)] using b
    have l : |r^2*L| < δ/4 := by
      have b := (co 3).trans_le (min_le_right (Ω 3) (δ/4))
      simpa [coords,Complex.norm_real,Real.norm_eq_abs] using b
    exact ⟨by linarith only [v,room,δp],by linarith only [l,room,δp]⟩
  obtain ⟨Y,selected,selectedNumerical⟩ := pair J hj r (radius hr)
  have domain (w : Wing) (p : Plane) (hp : p ∈ innerDomain U r) :
      coords (innerPoint w r (Y w) p) (r^2) (r^2*p.2) ∈ disc ρ := by
    have bd : innerPoint w r (Y w) p ∈ U.stageRegion := by
      rw [region,mem_ball_zero_iff]
      linarith only [(selected.wings w).room p hp,dp]
    exact fun i => (dom r (radius hr) p.2 hp.2 _ bd i).trans (smaller i).2
  have response (w : Wing) := actual_flow_variation hn hj valid rp (selected.wings w) (domain w)
  obtain ⟨smooth,db,lip⟩ := rates J hj
  have envelopes (w : Wing) := actual_response_bounds box hΩ hn hj valid region da dp rp r1 df1
    (crit J hj) ref (selected.wings w) params smooth db lip
  have kp := zero_le_one.trans box.bound_one
  refine ⟨Y,⟨selected,response,envelopes,?_,?_,?_,?_,?_,?_⟩,selectedNumerical⟩
  · intro w L hl; exact actual_inner_flight hn hj (selected.wings w) valid rp (domain w) hl
  · intro L hl; exact flow_split_derivative selected.wings valid rp hl
  · intro L hl t ht
    have e := two_wing_response selected.wings response valid rp hl ht
    unfold normalizedSplitSlope terminalResponseGap responseIntegralGap
    dsimp only at e
    rw [e]
    ring
  · intro L hl t ht
    have e := localized_section_slope selected response envelopes valid rp kp hl ht
    let Irep := ∫ z in 0..t, wingKernel J .repelling r (Y .repelling) L z*
      responseForcing J .repelling r (Y .repelling) (z,L)
    let Iatt := ∫ z in 0..t, wingKernel J .attracting r (Y .attracting) L z*
      responseForcing J .attracting r (Y .attracting) (z,L)
    change |normalizedSplitSlope U r Y L+Irep-Iatt| ≤ _ at e
    change |normalizedSplitSlope U r Y L-(-Irep+Iatt)| ≤ _
    rw [show normalizedSplitSlope U r Y L-(-Irep+Iatt) =
      normalizedSplitSlope U r Y L+Irep-Iatt by ring]
    exact e
  · intro w L hl t ht
    exact ⟨responseKernel_positive ..,actual_kernel_envelope (response w) (envelopes w) rp kp hl ht⟩
  · intro w L hl t ht
    exact actual_weighted_forcing_bound (response w) (envelopes w) rp kp hl ht

end
end RKPilot.SmallStep.CompactFold.FlowLimit
