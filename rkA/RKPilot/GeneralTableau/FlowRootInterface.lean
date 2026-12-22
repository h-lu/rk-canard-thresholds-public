module
public import RKPilot.GeneralTableau.FlowMatchingRoot

/-! Original-class continuous matching root. The same selected inner
flow pair is chosen before either the numerical tableau or its
independent positive physical step. Only the radius upper face is
reduced; no analytical or numerical data class is restricted. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric MeasureTheory Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open ActualGluedWingReadback
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 1600000 in
/-- The actual normalized continuous split has the original affine
value profile (uniform O(r) error), and a unique simple physical
matching root at r² center(J)+O(r³). At that root the actual selected
continuous wings match at x=0. The inherited numerical wings and
stopped chains are retained without claiming any numerical root or
threshold-displacement law. This is not full flowOK admission. -/
theorem uniform_actual_continuous_matching_root {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∃ Bₗₗ > (0:ℝ), ∃ Bₘ > (0:ℝ), ∃ Bᵥ > (0:ℝ),
      ∃ KΓ ≥ (1:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀, ∃ Kf ≥ (1:ℝ), ∃ Df ≥ (1:ℝ),
      ∃ a > (0:ℝ), ∃ K ≥ (1:ℝ), ∃ E > (0:ℝ), ∃ c > (0:ℝ), ∃ V > (0:ℝ), ∃ CW > (0:ℝ),
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ), ∃ θ₀ : F.Param,
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      V < 2*c*CW ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Ioo U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      (∀ J ∈ G, 2*c ≤ slopeCoefficient J) ∧
      (∀ t ≥ 1, ∃ Rₜ ∈ Ioc 0 R, ∀ r ∈ Ioc 0 Rₜ, t ≤ U.δ/(2*r) ∧ coreScale U K t*r < a) ∧
      ∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∃ (Y : Wing → Plane → ℝ) (lam : ℝ),
        RootedMatchingPair (F.atParam θ₀) J (φ J) U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df a K E c V CW Y lam ∧
        ∀ θ : F.Param, ∀ h ∈ Ioc 0 H,
          ∃ (S : Wing → Plane → ℝ) (e : Wing → Plane ≃ₜ Plane) (aₛ : Wing → ℝ → ℝ)
            (N : Wing → ℝ → ℕ) (y : Wing → ℝ → ℝ),
            let T := F.atParam θ
            let M := gluedSelection T J (φ J) U d r h S aₛ N
            ∀ w, GluedWing T J (φ J) U w d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ (S w) (e w) (aₛ w) (N w) (y w) ∧
              ∀ L ∈ Icc U.Llo U.Lhi, ∀ u ∈ Icc 0 (U.δ/2),
                ∃ k z, PaperStoppedChain T J U w d r h L u M k z ∧
                  ∀ k' z', PaperStoppedChain T J U w d r h L u M k' z' → k = k' ∧ ∀ j ≤ k, z j = z' j := by
  -- First obtain the verified actual pair on a fixed neighbourhood with
  -- the positive radius-one window. The ultimate CW is chosen only
  -- after the uniform value error is known.
  obtain ⟨R₀,R₀p,H,Hp,B,bp,Bₗₗ,bll,Bₘ,bm,Bᵥ,bv,KΓ,kg,C,cp,ℓ,lp,Kf,kf,Df,df,
    a,ap,K,k1,E,Ep,c,cpos,U,φ,d,dp,θ₀,valid,region,crit,win,dom,coef,_,selected⟩ :=
    uniform_actual_transverse_flow_slope hΩ hn F 1 A₀ ℓ₀
  obtain ⟨a',ap',M,m1,data⟩ := uniform_value_data_bounds hΩ hn
  have kp := zero_le_one.trans k1
  have mp := zero_le_one.trans m1
  let V := splitValueErrorBudget U d K C M (min a a')
  have Vp : 0 < V := splitValueErrorBudget_pos valid dp.le kp cp.le mp
  let CW := 1+V/(2*c)
  have CWp : 0 < CW := by unfold CW; positivity
  have margin : V < 2*c*CW := by
    have eq : 2*c*CW = 2*c+V := by unfold CW; field_simp [cpos.ne']
    rw [eq]
    linarith only [cpos]
  let R := min R₀ (min 1 (min (U.δ/2) (R₀/(2*CW))))
  have Rp : 0 < R :=
    lt_min R₀p (lt_min zero_lt_one (lt_min (half_pos valid.1) (div_pos R₀p (by positivity))))
  have radius {r : ℝ} (hr : r ∈ Ioc 0 R) : r ∈ Ioc 0 R₀ :=
    ⟨hr.1, hr.2.trans (min_le_left ..)⟩
  have window (J : Data ρ) (hj : J ∈ G) (r : ℝ) (hr : r ∈ Ioc 0 R) :
      ∀ L, |L-center J| ≤ CW*r → L ∈ Ioo U.Llo U.Lhi := by
    have cap : r ≤ R₀/(2*CW) :=
      hr.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
    have wr : CW*r ≤ R₀/2 := by
      have h := (le_div_iff₀ (by positivity : 0 < 2*CW)).mp cap
      nlinarith only [h]
    have lo := win J hj R₀ ⟨R₀p,le_rfl⟩ (center J-R₀)
      (by rw [show center J-R₀-center J = -R₀ by ring,abs_neg,abs_of_pos R₀p,one_mul])
    have hi := win J hj R₀ ⟨R₀p,le_rfl⟩ (center J+R₀)
      (by rw [show center J+R₀-center J = R₀ by ring,abs_of_pos R₀p,one_mul])
    intro L hl
    exact ⟨by linarith only [lo.1,(abs_le.mp hl).1,wr,R₀p],
      by linarith only [hi.2,(abs_le.mp hl).2,wr,R₀p]⟩
  refine ⟨R,Rp,H,Hp,B,bp,Bₗₗ,bll,Bₘ,bm,Bᵥ,bv,KΓ,kg,C,cp,ℓ,lp,Kf,kf,Df,df,a,ap,K,k1,E,Ep,c,cpos,
    V,Vp,CW,CWp,U,φ,d,dp,θ₀,valid,region,crit,margin,window,
    (fun r hr => dom r (radius hr)),coef,(fun t ht => fixed_core_radius valid Rp ap kp ht),?_⟩
  intro J hj r hr
  have rp := hr.1
  have r1 : r ≤ 1 := hr.2.trans ((min_le_right ..).trans (min_le_left ..))
  have rd : r ≤ U.δ/2 := hr.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have Z1 : 1 ≤ U.δ/(2*r) := (le_div_iff₀ (by positivity)).mpr (by linarith only [rd])
  obtain ⟨Y,pair,numeric⟩ := selected J hj r (radius hr)
  have domain (w : Wing) (p : Plane) (hp : p ∈ innerDomain U r) :
      coords (innerPoint w r (Y w) p) (r^2) (r^2*p.2) ∈ disc ρ := by
    have h := (pair.actual.selected.wings w).room p hp
    have room : innerPoint w r (Y w) p ∈ U.stageRegion := by
      rw [region,mem_ball_zero_iff]
      exact h.trans_lt (half_lt_self dp)
    intro i
    exact (dom r (radius hr) p.2 hp.2 _ room i).trans (hΩ i).2
  have profile := actual_split_value_error hn hj valid pair (data J hj) ap ap' rp r1 Z1 dp.le kp cp.le mp domain
  obtain ⟨lam,root⟩ := actual_flow_root_from_profile pair rp cpos CWp (coef J hj) margin (window J hj r hr) profile
  refine ⟨Y,lam,⟨pair,?_,root⟩,numeric⟩
  intro w L hl
  have e := actual_one_wing_value_error hn hj valid pair (data J hj) ap ap' rp r1 Z1 dp.le kp cp.le mp domain w hl
  exact e.trans_eq (by unfold V splitValueErrorBudget; ring)

end
end RKPilot.SmallStep.CompactFold.FlowLimit
