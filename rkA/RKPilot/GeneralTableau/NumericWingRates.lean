module
public import RKPilot.GeneralTableau.NumericRecurrence

/-! Read the numerical and continuous graphs at identical outward
abscissae. The fast and normal bounds are derived on the retained
original selections, including the central section. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit
open ActualGluedWingReadback
open scoped ContDiff
noncomputable section

def innerInterval (U : Uniform) (r : ℝ) : Set ℝ := Icc 0 (U.δ/(2*r))

def scaledReading (r : ℝ) (Y : Plane → ℝ) (L z : ℝ) : ℝ := Y (z,L)/r^2

theorem chart_reading {r : ℝ} (rp : 0 < r) (w : Wing) (Y : Plane → ℝ) (L z : ℝ) :
    physicalChart w r (z,scaledReading r Y L z) = innerPoint w r Y (z,L) := by
  rw [physicalChart_apply,innerPoint]
  refine Prod.ext rfl ?_
  unfold scaledReading
  field_simp [rp.ne']

theorem read_chainPoint {r : ℝ} (rp : 0 < r) (M : Selection) (U : Uniform) (w : Wing) (L z : ℝ) :
    innerRead w r (chainPoint M U w r L z) = (z,scaledReading r (innerHeight M U w r) L z) := by
  have e := congrArg (innerRead w r) (chart_reading rp w (innerHeight M U w r) L z)
  rw [inner_physical w rp] at e
  exact e.symm

/-- These are consequences of bounded drift and genuine physical
room. The ordinate is in the paper's inner height units. -/
structure ScaledReadingBounds {ρ : Radii} (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform)
    (w : Wing) (a d r L K : ℝ) (u : ℝ → ℝ) : Prop where
  room : ∀ z ∈ innerInterval U r, ‖physicalChart w r (z,u z)‖ ≤ d/2
  box : ∀ z ∈ innerInterval U r, (z,u z) ∈ scaledBox w r L a
  fast : ∀ z ∈ innerInterval U r, (scaledRates J w r L (z,u z)).1 ∈ Icc (1/16:ℝ) 4
  tube : ∀ z ∈ innerInterval U r, |r^2*u z-φ (outward w*(r*z))| ≤ pointTubeBudget U*r^2
  size : ∀ z ∈ innerInterval U r, ‖scaledState w r L (z,u z)‖ ≤ r*(pointSizeBudget U K*(1+z))
  slow : ∀ z ∈ innerInterval U r, |(scaledRates J w r L (z,u z)).2| ≤ K*pointSizeBudget U K*(1+z)

theorem actual_reading_bounds {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ} {φ : ℝ → ℝ}
    {U : Uniform} {w : Wing} {a K d r L : ℝ} {Y : Plane → ℝ}
    (box : FieldBox Ω ρ G a K (1/128)) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (hj : J ∈ G) (valid : U.valid) (crit : critical J U φ)
    (region : U.stageRegion = ball 0 d) (dp : 0 < d) (da : d ≤ a/2)
    (rp : 0 < r) (r1 : r ≤ 1) (hl : L ∈ Icc U.Llo U.Lhi)
    (ep : r^2 ≤ a/2) (lp : |r^2*L| ≤ a/2)
    (room : ∀ z ∈ innerInterval U r, ‖innerPoint w r Y (z,L)‖ ≤ d/2)
    (fast : ∀ z ∈ innerInterval U r,
      (parts J (r^2) (r^2*L) (innerPoint w r Y (z,L))).1 ∈ Icc (r^2/16) (4*r^2)) :
    ScaledReadingBounds J φ U w a d r L K (scaledReading r Y L) := by
  let u := scaledReading r Y L
  have ap := box.radius_pos
  have rq (z : ℝ) (hz : z ∈ innerInterval U r) : ‖physicalChart w r (z,u z)‖ ≤ d/2 := by
    rw [chart_reading rp]; exact room z hz
  have stateRoom (z : ℝ) (hz : z ∈ innerInterval U r) :
      ‖scaledState w r L (z,u z)‖ ≤ a/2 := by
    rw [scaledState_apply]
    exact norm_prod_le_iff.mpr ⟨(rq z hz).trans (by linarith only [dp,da]),
      norm_prod_le_iff.mpr ⟨by simpa [abs_of_nonneg (sq_nonneg r)] using ep,lp⟩⟩
  have ft (z : ℝ) (hz : z ∈ innerInterval U r) :
      (parts J (r^2) (r^2*L) (physicalChart w r (z,u z))).1 ∈ Icc (r^2/16) (4*r^2) := by
    rw [chart_reading rp]; exact fast z hz
  have tube (z : ℝ) (hz : z ∈ innerInterval U r) :
      |r^2*u z-φ (outward w*(r*z))| ≤ pointTubeBudget U*r^2 ∧
      ‖scaledState w r L (z,u z)‖ ≤ r*(pointSizeBudget U K*(1+z)) := by
    let q := physicalChart w r (z,u z)
    have x : q.1 = outward w*(r*z) := congrArg Prod.fst (physicalChart_apply ..)
    have xr : q.1 ∈ Icc (-2*U.δ) (2*U.δ) := by
      rw [show -2*U.δ = -(2*U.δ) by ring]
      exact abs_le.mp (show |q.1| ≤ 2*U.δ by
        rw [x,abs_mul,outward_abs,one_mul,abs_of_nonneg (mul_nonneg rp.le hz.1)]
        nlinarith only [(le_div_iff₀ (by positivity : 0 < 2*r)).mp hz.2,valid.1])
    have cv := crit.2.2 _ xr
    have cr := mem_ball_zero_iff.mp (region ▸ valid.2.2.2.2.2.2.2 cv.2)
    have fb := ft z hz
    have fp : |(parts J (r^2) (r^2*L) q).1| ≤ 4*r^2 :=
      (abs_of_nonneg ((by positivity : 0 ≤ r^2/16).trans fb.1)).trans_le fb.2
    have b := actual_point_tube box hj rp r1 hl hz.1 x ((rq z hz).trans (by linarith))
      (cr.le.trans (by linarith)) cv.1 (ep.trans (by linarith)) (lp.trans (by linarith)) fp
    rw [scaledState_apply]
    have y : q.2 = r^2*u z := congrArg Prod.snd (physicalChart_apply ..)
    rw [x,y] at b
    exact b
  refine ⟨rq,stateRoom,?_,fun z hz => (tube z hz).1,fun z hz => (tube z hz).2,?_⟩
  · intro z hz
    unfold scaledRates
    rw [rateRead_apply,scaledState_apply]
    have f := ft z hz
    change (parts J (r^2) (r^2*L) (physicalChart w r (z,u z))).1/r^2 ∈ _
    exact ⟨(le_div_iff₀ (sq_pos_of_pos rp)).mpr (by linarith only [f.1]),(div_le_iff₀ (sq_pos_of_pos rp)).mpr f.2⟩
  · intro z hz
    unfold scaledRates
    rw [rateRead_apply]
    change |outward w*(physicalRates J (scaledState w r L (z,u z))).2/r| ≤ _
    rw [abs_div,abs_of_pos rp,abs_mul,outward_abs,one_mul]
    have s := stateRoom z hz
    rw [scaledState_apply] at s
    have e := original_slow_size box hΩ hn hj (s.trans (by linarith))
    rw [← scaledState_apply] at e
    have e' : |(physicalRates J (scaledState w r L (z,u z))).2| ≤ K*‖scaledState w r L (z,u z)‖ := by
      rw [physicalRates,scaledState_apply]
      simpa only using (show |(parts J (r^2) (r^2*L) (physicalChart w r (z,u z))).2| ≤
        K*‖((physicalChart w r (z,u z),(r^2,r^2*L)):Plane × Plane)‖ by
          rw [← scaledState_apply]; exact e)

    exact (div_le_iff₀ rp).mpr (e'.trans ((mul_le_mul_of_nonneg_left (tube z hz).2 (zero_le_one.trans box.bound_one)).trans_eq (by ring)))

theorem actual_numerical_reading {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ} {φ : ℝ → ℝ}
    {T : Table n} {U : Uniform} {M : Selection} {w : Wing} {a K d r L h B : ℝ}
    (box : FieldBox Ω ρ G a K (1/128)) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (hj : J ∈ G) (valid : U.valid) (crit : critical J U φ)
    (region : U.stageRegion = ball 0 d) (dp : 0 < d) (da : d ≤ a/2)
    (rp : 0 < r) (r1 : r ≤ 1) (hl : L ∈ Icc U.Llo U.Lhi)
    (ep : r^2 ≤ a/2) (lp : |r^2*L| ≤ a/2) (B0 : 0 ≤ B) (small : StepSmall B K h)
    (row : A06.RowBound T.1 B) (inv : A06.RowBound (inverseTable T).1 B) (ord : orderTwo T)
    (wt : ∑ i, |T.2.1 i| ≤ B)
    (chains : ∀ l ∈ Icc U.Llo U.Lhi, ∀ u ∈ Icc 0 (U.δ/2), ∃ k z, PaperStoppedChain T J U w d r h l u M k z) :
    ScaledReadingBounds J φ U w a d r L K (scaledReading r (innerHeight M U w r) L) := by
  let Y := innerHeight M U w r
  have edges (z : ℝ) (hz : z ∈ innerInterval U r) := outward_edge w rp chains (p := (z,L)) ⟨hz,hl⟩
  apply actual_reading_bounds box hΩ hn hj valid crit region dp da rp r1 hl ep lp
    (Y := Y) (fun z hz => (edges z hz).1)
  intro z hz
  obtain ⟨z',mesh,br⟩ := (edges z hz).2
  obtain ⟨ord',row',wt'⟩ := outward_table ord row inv wt w
  rw [region] at br
  exact actual_branch_fast_band box hΩ hn hj rp r1 (by norm_num) B0 small
    (by linarith only [da,box.radius_pos]) (by linarith only [ep,box.radius_pos]) (by linarith only [lp,box.radius_pos])
    ((edges z hz).1.trans (by linarith)) row' ord' wt' br rfl rfl mesh

def spatialSlope {ρ : Radii} (J : Data ρ) (w : Wing) (r L : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  (scaledRates J w r L (z,u z)).2/(scaledRates J w r L (z,u z)).1

theorem slope_from_response {A C g z r K E p R σ : ℝ}
    (rp : 0 < r) (z0 : 0 ≤ z) (E0 : 0 ≤ E) (K0 : 0 ≤ K) (sg : |σ| = 1)
    (fast : A ∈ Icc (1/8:ℝ) 3) (col : C ∈ Icc (1/2:ℝ) 2) (slowcol : |g| ≤ K)
    (law : A*R = σ*r*g+p*C) (low : z/72-E*r ≤ R) :
    z/1152-2*(3*E+K)*r ≤ p := by
  have cp : 0 < C := (by norm_num : (0:ℝ)<1/2).trans_le col.1
  have ap : 0 ≤ A := (by norm_num : (0:ℝ)≤1/8).trans fast.1
  have s : |σ*r*g| ≤ r*K := by
    rw [abs_mul,abs_mul,sg,one_mul,abs_of_pos rp]
    exact mul_le_mul_of_nonneg_left slowcol rp.le
  have q : z/576-(3*E+K)*r ≤ p*C := by
    have e := mul_le_mul_of_nonneg_right low ap
    have b := mul_le_mul_of_nonneg_right fast.1 (show 0 ≤ z/72 by positivity)
    have c := mul_le_mul_of_nonneg_right fast.2 (show 0 ≤ E*r by positivity)
    nlinarith only [law,(abs_le.mp s).2,e,b,c]
  apply le_of_mul_le_mul_right _ cp
  have b := mul_le_mul_of_nonneg_right col.2 (show 0 ≤ z/1152 by positivity)
  have c := mul_le_mul_of_nonneg_right col.1 (show 0 ≤ 2*(3*E+K)*r by positivity)
  nlinarith only [q,b,c]

/-- The lower normal rate from the frozen continuous pair also provides
a lower bound for its true spatial slope, in the outward coordinate. -/
theorem actual_flow_spatial {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ} {φ : ℝ → ℝ}
    {U : Uniform} {w : Wing} {a K d r L Kf Df Kg B Bll : ℝ} {Y : Plane → ℝ}
    (box : FieldBox Ω ρ G a K (1/128)) (_hn : normalized G) (hj : J ∈ G)
    (rp : 0 < r) (Kf0 : 0 ≤ Kf) (hl : L ∈ Icc U.Llo U.Lhi)
    (g : InnerFlowWing J φ U w d r Kg B Bll Y)
    (rates : ActualResponseBounds J φ U w r Kf Df Y)
    (bounds : ScaledReadingBounds J φ U w a d r L K (scaledReading r Y L))
    (reg : ∀ q : Plane × Plane, ‖q‖ ≤ a → ContDiffAt ℝ ω (physicalRates J) q)
    (db : ∀ q : Plane × Plane, ‖q‖ < a → ‖fderiv ℝ (physicalRates J) q‖ ≤ K) :
    let u := scaledReading r Y L
    let p := spatialSlope J w r L u
    ∀ z ∈ innerInterval U r,
      HasDerivWithinAt u (p z) (innerInterval U r) z ∧
      (scaledRates J w r L (z,u z)).2 = p z*(scaledRates J w r L (z,u z)).1 ∧
      (1/8:ℝ) ≤ (scaledRates J w r L (z,u z)).1 ∧
      |p z| ≤ 8*K*pointSizeBudget U K*(1+z) ∧ z/1152-2*(3*responseLoss U Kf+K)*r ≤ p z := by
  dsimp only
  let u := scaledReading r Y L
  let p := spatialSlope J w r L u
  intro z hz
  let q := innerPoint w r Y (z,L)
  let f := flowRates J w r Y (z,L)
  let A := dividedFast J w r Y (z,L)
  let col := heightRateColumn J w r Y (z,L)
  have hp : (z,L) ∈ innerDomain U r := ⟨hz,hl⟩
  have ss : scaledState w r L (z,u z) = flowState w r Y (z,L) := by
    rw [scaledState_apply,chart_reading rp]; rfl
  have F : scaledRates J w r L (z,u z) = (A,outward w*f.2/r) := by
    rw [scaledRates,ss,rateRead_apply]; rfl
  have fast : A ∈ Icc (1/8:ℝ) 3 := by
    have d := (g.tangent (z,L) hp).1
    change f.1 ∈ Icc (r^2/8) (3*r^2) at d
    exact ⟨(le_div_iff₀ (sq_pos_of_pos rp)).mpr (by linarith only [d.1]),
      (div_le_iff₀ (sq_pos_of_pos rp)).mpr d.2⟩
  have ap : 0 < A := (by norm_num : (0:ℝ)<1/8).trans_le fast.1
  have pform : p z = outward w*f.2/r/A := by unfold p spatialSlope; rw [F]
  have derivative : HasDerivWithinAt u (p z) (innerInterval U r) z := by
    have d := (spatial_slice_derivative g.regular hz hl).div_const (r^2)
    have e := (g.tangent (z,L) hp).2
    change fderivWithin ℝ Y (innerDomain U r) (z,L) (1,0)*f.1 =
      (outward w*r)*(r^2*f.2) at e
    have fn : f.1 ≠ 0 := (flowRates_positive g rp hp).ne'
    have eq : fderivWithin ℝ Y (innerDomain U r) (z,L) (1,0)/r^2 = p z := by
      rw [pform]; unfold A dividedFast
      change _ = outward w*f.2/r/(f.1/r^2)
      field_simp [rp.ne',fn]
      nlinarith only [e]
    exact eq ▸ d
  have tangent : (scaledRates J w r L (z,u z)).2 = p z*(scaledRates J w r L (z,u z)).1 := by
    rw [F,pform]; field_simp [ap.ne']
  have cap := bounds.slow z hz
  have ps : |p z| ≤ 8*K*pointSizeBudget U K*(1+z) := by
    rw [pform,abs_div,abs_of_pos ap]
    change |(scaledRates J w r L (z,u z)).2| ≤ _ at cap
    rw [F] at cap
    change |outward w*f.2/r| ≤ _ at cap
    apply (div_le_iff₀ ap).mpr
    have e := mul_le_mul_of_nonneg_right fast.1 (show 0 ≤ 8*K*pointSizeBudget U K*(1+z) by
      unfold pointSizeBudget pointTubeBudget detuningWidth
      have := zero_le_one.trans box.bound_one
      have := hz.1
      positivity)
    nlinarith only [cap,e]
  have sr : ‖flowState w r Y (z,L)‖ ≤ a/2 := by
    have e := bounds.box z hz
    change ‖scaledState w r L (z,u z)‖ ≤ a/2 at e
    rwa [ss] at e
  have normcol : ‖col‖ ≤ K := by
    have b := (fderiv ℝ (physicalRates J) (flowState w r Y (z,L))).le_of_opNorm_le
      (db _ (sr.trans_lt (half_lt_self box.radius_pos))) (((0,1),0):Plane × Plane)
    rw [show ‖(((0,1),0):Plane × Plane)‖ = 1 by norm_num [Prod.norm_def],mul_one] at b
    exact b
  have vertical : -col.1 ∈ Icc (1/2:ℝ) 2 := by
    have line : HasDerivAt (fun y : ℝ => (((q.1,y),(r^2,r^2*L)):Plane × Plane)) ((0,1),0) q.2 :=
      ((hasDerivAt_const _ q.1).prodMk (hasDerivAt_id' _)).prodMk (hasDerivAt_const _ _)
    have dd := ((reg (flowState w r Y (z,L)) (sr.trans (by linarith only [box.radius_pos]))).differentiableAt (by simp)).hasFDerivAt
    have c := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt q.2 (dd.comp_hasDerivAt q.2 line)
    change HasDerivAt (fun y => (parts J (r^2) (r^2*L) (q.1,y)).1) col.1 q.2 at c
    have rstate : ‖((q,(r^2,r^2*L)):Plane × Plane)‖ ≤ a/2 := sr
    obtain ⟨qr,pr⟩ := norm_prod_le_iff.mp rstate
    have b := norm_prod_le_iff.mp pr
    have margin := fast_vertical box (by norm_num) hj (qr.trans_lt (half_lt_self box.radius_pos))
      (b.1.trans (by linarith only [box.radius_pos])) (b.2.trans (by linarith only [box.radius_pos])) c.differentiableAt
    rw [c.deriv] at margin
    exact ⟨by linarith only [(abs_le.mp margin).2],by linarith only [(abs_le.mp margin).1]⟩
  have law : A*responseRate J w r Y (z,L) = outward w*r*col.2+p z*(-col.1) := by
    rw [pform]; unfold responseRate
    change A*(outward w*(r*col.2/A-(f.2/r)*col.1/A^2)) = _
    field_simp [ap.ne',rp.ne']; ring
  have E0 : 0 ≤ responseLoss U Kf := by
    unfold responseLoss slowErrorBudget tubeBudget detuningWidth; positivity
  refine ⟨derivative,tangent,by rw [F]; exact fast.1,ps,?_⟩
  exact slope_from_response rp hz.1 E0 (zero_le_one.trans box.bound_one) (outward_abs w)
    fast vertical ((norm_snd_le _).trans normcol) law (rates.rate_lower (z,L) hp)

end
end RKPilot.SmallStep.CompactFold.NumericRoot
