module
public import RKPilot.GeneralTableau.SharpActualMesh
public import RKPilot.GeneralTableau.SharpMoments

/-! The value moments on the actual numerical chain, with the
endpoint-aligned comparison with the already selected continuous
wing. There is no second existence construction for either wing or
for the roots. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit
open ActualGluedWingReadback ParallelWeightedTransport
open scoped ContDiff
noncomputable section

def normalJetBudget (U : Uniform) (B Kb Db Kf K C a : ℝ) :=
  16*flowModelBudget U K C Kb a+Kb+8*Kb*pointSizeBudget U Kb*
    (flowModelBudget U K C Kb a+Db*localizedStateBudget U B Kb Db Kf)

def meshJetBudget (U : Uniform) (B Kb Db Kf K C a : ℝ) :=
  flowModelBudget U K C Kb a+2*localizedStateBudget U B Kb Db Kf+
    trapezoidBudget B (cellScaleBudget B Kb Db (pointSizeBudget U Kb)) Db

def cellJetBudget (U : Uniform) (B Kb Db Kf K C a : ℝ) :=
  normalJetBudget U B Kb Db Kf K C a+meshJetBudget U B Kb Db Kf K C a

def productJetBudget (U : Uniform) (B Kb Db Kf K C a : ℝ) :=
  cellJetBudget U B Kb Db Kf K C a+
    8*(5*cellJetBudget U B Kb Db Kf K C a+(normalUpper U Kb)^2)*comparisonAmplitude U Kf Kb

def actualMomentBudget (U : Uniform) (B Kb Db Kf K C a : ℝ) :=
  quadratureBudget comparisonExponent (U.δ/4) (productJetBudget U B Kb Db Kf K C a) 9

/-- A strengthened exact prefix interface. The weights and signed
defects belong to a specific actual chain; the choice at coincident
heights is stated explicitly. The quadrature estimate is for *every*
even quadratic test on that chain, hence in particular for the two
signed polynomials of the frozen residual. -/
structure ActualMomentPrefix {n : ℕ} {ρ : Radii} (T : Table n) (J : Data ρ) (U : Uniform)
    (w : Wing) (d r h L B Kb Db Kf K C a : ℝ) (M : Selection) (Y : Plane → ℝ) : Prop where
  transport : ∃ (k : ℕ) (z : ℕ → ℝ) (N : ℕ) (v : ℝ → ℝ),
    PaperStoppedChain T J U w d r h L 0 M k z ∧
    N ≤ k ∧ 0 < N ∧ U.δ/(4*r) ≤ z N ∧
    (∀ j < N, z j < U.δ/(4*r)) ∧
    (∀ j ≤ N, z j ∈ innerInterval U r) ∧
    let m := scaledReading r (innerHeight M U w r) L
    let f := scaledReading r Y L
    let p := spatialSlope J w r L f
    let F := scaledRates J w r L
    let A := fun j => alignedFactor (h*r) (v (z j)) (v (z (j+1)))
    let ρ := fun j => realCellDefect F m f p v (h*r) (z j) (z (j+1))
    let e := fun j => m (z j)-f (z j)
    let P := fun j => ∏ k ∈ Finset.range j,A k
    (∀ t ∈ innerInterval U r,
      (F (t,m t)).2-p t*(F (t,m t)).1 = v t*(m t-f t) ∧
      t/2304-normalLoss U Kf Kb*r ≤ v t ∧ |v t| ≤ normalUpper U Kb*(1+t) ∧
      (m t = f t → v t = flowNormalColumn J w r L f t)) ∧
    (∀ j ≤ N, |e j| ≤ localizedStateBudget U B Kb Db Kf*r^2*(1+z j)^5) ∧
    (∀ j ≤ N, |v (z j)-2*z j| ≤ normalJetBudget U B Kb Db Kf K C a*r*(1+z j)^7) ∧
    (∀ j < N, |z (j+1)-z j-(h*r)/2| ≤ meshJetBudget U B Kb Db Kf K C a*(h*r)*r*(1+z (j+1))^7) ∧
    (∀ j < N, e j = A j*e (j+1)+ρ j ∧ 0 < A j ∧
      Real.log (A j) ≤ -(1/4608:ℝ)*(h*r)*z (j+1)+(3*normalLoss U Kf Kb/2)*(h*r) ∧
      |ρ j| ≤ chordResidualBudget B (comparisonScale B Kb Db (pointSizeBudget U Kb)) Db*
        (1+z (j+1))^5*(h*r)^3) ∧
    |e N| ≤ 2*pointTubeBudget U ∧
    (∀ j ≤ N, 0 < P j ∧ P j ≤ comparisonAmplitude U Kf Kb*Real.exp (-comparisonExponent*(z j)^2)) ∧
    (∀ j ≤ N, |P j-Real.exp (-2*(z j)^2)| ≤ productJetBudget U B Kb Db Kf K C a*
      r*(1+z j)^10*Real.exp (-comparisonExponent*(z j)^2)) ∧
    |P N*e N| ≤ sectionShield U Kf Kb*Real.exp (-shieldDecay U/r^2) ∧
    e 0 = P N*e N+(∑ j ∈ Finset.range N,P j*ρ j) ∧
    ∀ ξ : ℕ → ℝ, (∀ j < N, ξ j ∈ Icc (z j) (z (j+1))) → ∀ u v₀ : ℝ,
      |(h*r)*(∑ j ∈ Finset.range N,P j*evenTest u v₀ (ξ j))-
        (u+v₀/4)*Real.sqrt (Real.pi/2)| ≤
      (|u|+|v₀|)*actualMomentBudget U B Kb Db Kf K C a*r

/-- Analytic bounds used to establish the real-prefix moments. Keeping
these data makes subsequent signed local Taylor estimates applicable
to exactly the same flow and numerical readings. -/
structure ActualMomentAnalyticReadback {ρ : Radii} (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform)
    (w : Wing) (b d r h L Kb Db : ℝ) (M : Selection) (Y : Plane → ℝ) : Prop where
  radius_one : r ≤ 1
  step_one : h ≤ 1
  expanding : 1 ≤ U.δ/(2*r)
  normal_small : h*normalUpper U Kb*(1+U.δ/2) ≤ 1
  numerical : ScaledReadingBounds J φ U w b d r L Kb (scaledReading r (innerHeight M U w r) L)
  flow : ScaledReadingBounds J φ U w b d r L Kb (scaledReading r Y L)
  field : ScaledFieldJets J w r L b Kb Db
  regular : ∀ q : Plane × Plane, ‖q‖ ≤ b → ContDiffAt ℝ ω (physicalRates J) q
  derivative_bound : ∀ q : Plane × Plane, ‖q‖ < b → ‖fderiv ℝ (physicalRates J) q‖ ≤ Kb

set_option maxHeartbeats 2200000 in
/-- Derive all Gaussian moment hypotheses on the actual original
class. The continuous pair is exactly the parent's pair and the
numerical prefix is read from the parent's same first stopped chain.
At a zero height gap choose the actual vertical normal derivative. -/
theorem actual_moment_prefix {n n₀ : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)}
    {J : Data ρ} {φ : ℝ → ℝ} {T : Table n} {T₀ : Table n₀} {U : Uniform} {w : Wing}
    {M : Selection} {Y : Wing → Plane → ℝ}
    {b Kb Db Bt d r h L Hf C ℓ B Bll Bm Bv KΓ Kf Df a K E c : ℝ}
    (box : FieldBox Ω ρ G b Kb (1/128)) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (hJ : J ∈ G) (valid : U.valid) (crit : critical J U φ)
    (region : U.stageRegion = ball 0 d) (dp : 0 < d) (da : d ≤ b/2)
    (rp : 0 < r) (r1 : r ≤ 1) (Z1 : 1 ≤ U.δ/(2*r)) (hl : L ∈ Icc U.Llo U.Lhi)
    (ep : r^2 ≤ b/2) (lp : |r^2*L| ≤ b/2)
    (B0 : 0 ≤ Bt) (D0 : 0 ≤ Db) (Kf0 : 0 ≤ Kf) (K0 : 0 ≤ K) (C0 : 0 ≤ C) (ap : 0 < a)
    (small : StepSmall Bt Kb h) (normalSmall : h*normalUpper U Kb*(1+U.δ/2) ≤ 1)
    (cap : 3*(h*r) ≤ U.δ/(4*r))
    (row : A06.RowBound T.1 Bt) (inv : A06.RowBound (inverseTable T).1 Bt) (ord : orderTwo T)
    (wt : ∑ i, |T.2.1 i| ≤ Bt)
    (reg : ∀ q : Plane × Plane, ‖q‖ ≤ b → ContDiffAt ℝ ω (physicalRates J) q)
    (db : ∀ q : Plane × Plane, ‖q‖ < b → ‖fderiv ℝ (physicalRates J) q‖ ≤ Kb)
    (lip : ∀ p q : Plane × Plane, ‖p‖ ≤ 3*b/4 → ‖q‖ ≤ 3*b/4 →
      ‖fderiv ℝ (physicalRates J) p-fderiv ℝ (physicalRates J) q‖ ≤ Db*‖p-q‖)
    (pair : TransverseMatchingPair T₀ J φ U d r Hf C ℓ B Bll Bm Bv KΓ Kf Df a K E c Y)
    (chains : ∀ l ∈ Icc U.Llo U.Lhi, ∀ u ∈ Icc 0 (U.δ/2), ∃ k z, PaperStoppedChain T J U w d r h l u M k z) :
    ActualMomentPrefix T J U w d r h L Bt Kb Db Kf K C a M (Y w) ∧
      ActualMomentAnalyticReadback J φ U w b d r h L Kb Db M (Y w) := by
  classical
  let H := h*r
  let Xm := innerHeight M U w r
  let m := scaledReading r Xm L
  let f := scaledReading r (Y w) L
  let p := spatialSlope J w r L f
  let F := scaledRates J w r L
  let Bc := chordResidualBudget Bt (comparisonScale Bt Kb Db (pointSizeBudget U Kb)) Db
  let S := localizedStateBudget U Bt Kb Db Kf
  let Df₀ := flowModelBudget U K C Kb a
  let Vp := 8*Kb*pointSizeBudget U Kb
  let Vn := normalUpper U Kb
  let amp := comparisonAmplitude U Kf Kb
  let α := comparisonExponent
  let Cn := normalJetBudget U Bt Kb Db Kf K C a
  let Cm := meshJetBudget U Bt Kb Db Kf K C a
  let Cj := cellJetBudget U Bt Kb Db Kf K C a
  let Cp := productJetBudget U Bt Kb Db Kf K C a
  have Kb0 := zero_le_one.trans box.bound_one
  have hp := small.positive
  have Hp : 0 < H := by dsimp [H]; positivity
  have Hr : H ≤ r := by dsimp [H]; simpa using mul_le_mul_of_nonneg_right small.upper rp.le
  have H1 := Hr.trans r1
  have αp : 0 < α := by norm_num [α,comparisonExponent]
  have amp1 : 1 ≤ amp := by
    unfold amp comparisonAmplitude
    rw [show (1:ℝ) = Real.exp 0 by simp]
    apply Real.exp_le_exp.mpr
    unfold comparisonExponent
    positivity
  have P0 : 0 ≤ pointSizeBudget U Kb := by unfold pointSizeBudget pointTubeBudget detuningWidth; positivity
  have Vp0 : 0 ≤ Vp := by unfold Vp; positivity
  have Vn0 : 0 ≤ Vn := by unfold Vn normalUpper; positivity
  have DL := flowModelBudget_nonneg U K0 C0 Kb0 ap
  have S0 := localizedStateBudget_nonneg U B0 Kb0 D0 Kf0
  have Cn0 : 0 ≤ Cn := by unfold Cn normalJetBudget; positivity
  have Cs0 : 0 ≤ cellScaleBudget Bt Kb Db (pointSizeBudget U Kb) := by
    unfold cellScaleBudget physicalTravelBudget; positivity
  have Ct0 := trapezoidBudget_nonneg B0 Cs0 D0
  have Cm0 : 0 ≤ Cm := by unfold Cm meshJetBudget; positivity
  have Cj0 : 0 ≤ Cj := by unfold Cj cellJetBudget; positivity
  have CnCj : Cn ≤ Cj := by change Cn ≤ Cn+Cm; linarith
  have CmCj : Cm ≤ Cj := by change Cm ≤ Cn+Cm; linarith
  have Cp0 : 0 ≤ Cp := by unfold Cp productJetBudget; change 0 ≤ Cj+8*(5*Cj+Vn^2)*amp; positivity
  have jets := actual_scaled_field_jets (L := L) hΩ hn hJ rp r1 box.radius_pos Kb0 D0 reg db lip w
  have bm := actual_numerical_reading box hΩ hn hJ valid crit region dp da rp r1 hl ep lp B0 small row inv ord wt chains
  have g := pair.actual.selected.wings w
  have bf : ScaledReadingBounds J φ U w b d r L Kb f := by
    apply actual_reading_bounds box hΩ hn hJ valid crit region dp da rp r1 hl ep lp
      (fun z hz => g.room (z,L) ⟨hz,hl⟩)
    intro z hz
    have e := (g.tangent (z,L) ⟨hz,hl⟩).1
    change (parts J (r^2) (r^2*L) (innerPoint w r (Y w) (z,L))).1 ∈ Icc (r^2/8) (3*r^2) at e
    exact ⟨by linarith only [e.1,sq_nonneg r],by linarith only [e.2,sq_nonneg r]⟩
  have flow := actual_flow_spatial box hn hJ rp Kf0 hl g (pair.actual.estimates w) bf reg db
  have compared := actual_prefix_comparison box hΩ hn hJ valid crit region dp da rp r1 hl ep lp B0 D0 Kf0
    small normalSmall cap row inv ord wt reg db lip g (pair.actual.estimates w) chains
  obtain ⟨k,z,N,v₀,chain,Nk,Np,stop,first,nodes,cols,cells₀,terminal,_,_,_,_⟩ := compared.transport
  dsimp only at cols cells₀ terminal
  have mesh (j : ℕ) (hjN : j < N) := chain.mesh j (hjN.trans_le Nk)
  have zero : z 0 = 0 := chain.node0.trans (zero_div _)
  let e := fun j => m (z j)-f (z j)
  have nodeErr := actual_node_localization (U := U) valid rp Hp Hr H1 B0 Kb0 D0 Kf0 stop
    (fun j hj => (nodes j hj).1) mesh cells₀ terminal
  have model (t : ℝ) (ht : t ∈ innerInterval U r) :=
    actual_flow_model_jets pair rp ap box.radius_pos K0 C0 Kb0 Z1 hl bf db ht
  let v := fun t => if m t = f t then flowNormalColumn J w r L f t else v₀ t
  have columns (t : ℝ) (ht : t ∈ innerInterval U r) :
      (F (t,m t)).2-p t*(F (t,m t)).1 = v t*(m t-f t) ∧
      t/2304-normalLoss U Kf Kb*r ≤ v t ∧ |v t| ≤ Vn*(1+t) ∧ (m t=f t → v t=flowNormalColumn J w r L f t) := by
    by_cases eq : m t = f t
    · have low := (flow t ht).2.2.2.2
      have up := (flow t ht).2.2.2.1
      have vert := actual_vertical_column_bounds box hJ rp bf reg db ht
      have E0 : 0 ≤ responseLoss U Kf := by unfold responseLoss slowErrorBudget tubeBudget detuningWidth; positivity
      have b := flow_normal_column_bounds rp ht.1 Kb0 E0 vert.1 vert.2 low
      rw [show v t = flowNormalColumn J w r L f t from ite_eq_left eq]
      refine ⟨?_,b.1,?_,fun _ => rfl⟩
      · rw [eq,sub_self,mul_zero,(flow t ht).2.1,sub_self]
      · unfold flowNormalColumn
        have e := mul_le_mul_of_nonneg_left up (show 0 ≤ (2:ℝ) by norm_num)
        have c := mul_le_mul_of_nonneg_right r1 Kb0
        have d := mul_nonneg Kb0 ht.1
        unfold Vn normalUpper
        exact b.2.trans (by nlinarith only [e,c,d])
    · rw [show v t = v₀ t from ite_eq_right eq]
      exact ⟨(cols t ht).1,(cols t ht).2.1,(cols t ht).2.2,fun h => (eq h).elim⟩
  have state (j : ℕ) (hj : j ≤ N) : |e j| ≤ S*r^2*(1+z j)^5 := (nodeErr j hj).2
  have normalJet (j : ℕ) (hj : j ≤ N) :
      |v (z j)-2*z j| ≤ Cn*r*(1+z j)^7 := by
    let t := z j
    have ht := nodes j hj
    have mo := model t ht
    have fl := flow t ht
    have pjet := spatial_slope_model ht.1 rp DL fl.2.2.1 fl.2.1 mo.1 mo.2.1
    have vert := actual_vertical_secants box hJ rp (bm.box t ht) (bf.box t ht)
    have tj := jets.taylor (t,f t) (bf.box t ht) (t,m t) (bm.box t ht)
    have dif : ((t,m t):Plane)-(t,f t) = (m t-f t) • ((0,1):Plane) := by ext <;> simp
    rw [dif,map_smul,show ‖(m t-f t) • ((0,1):Plane)‖ = |m t-f t| by
      rw [norm_smul,Real.norm_eq_abs,show ‖((0,1):Plane)‖ = 1 by norm_num [Prod.norm_def],mul_one]] at tj
    have T := (norm_fst_le _).trans tj
    change |(F (t,m t)).1-(F (t,f t)).1-
      (m t-f t)*(scaledColumn J w r (scaledState w r L (t,f t)) (0,1)).1| ≤ _ at T
    rw [mul_comm (m t-f t)] at T
    have vcol := actual_vertical_column_bounds box hJ rp bf reg db ht
    exact normal_model_from_local_states rp r1 ht.1 DL D0 Kb0 Vp0 S0
      (state j hj) fl.2.2.2.1 pjet mo.2.2 vcol.2 T vert.2 fl.2.1 (columns t ht).1
      (fun h => (columns t ht).2.2.2 (sub_eq_zero.mp h))
  have fastJet (j : ℕ) (hjN : j ≤ N) :
      |(F (z j,m (z j))).1-1/2| ≤ (Df₀+2*S)*r*(1+z j)^6 := by
    let t := z j
    have ht := nodes j hjN
    have mo := (model t ht).1
    have fast := (actual_vertical_secants box hJ rp (bm.box t ht) (bf.box t ht)).1
    have e := abs_sub ((F (t,m t)).1-(F (t,f t)).1+(m t-f t)) (m t-f t)
    rw [add_sub_cancel_right] at e
    have b := state j hjN
    have d : |(F (t,m t)).1-(F (t,f t)).1| ≤ 2*(S*r^2*(1+t)^5) := by
      change |m t-f t| ≤ S*r^2*(1+t)^5 at b
      change |(F (t,m t)).1-(F (t,f t)).1+(m t-f t)| ≤ (1/128:ℝ)*|m t-f t| at fast
      nlinarith only [e,fast,b,abs_nonneg (m t-f t)]
    have h := abs_sub_le ((F (t,m t)).1) ((F (t,f t)).1) (1/2)
    have p := pow_le_pow_right₀ (show 1 ≤ 1+t by linarith only [ht.1]) (show 5 ≤ 6 by decide)
    have rs := mul_le_of_le_one_right rp.le r1
    have e := mul_le_mul rs p (by have := ht.1; positivity) rp.le
    exact h.trans (by nlinarith only [d,mo,mul_le_mul_of_nonneg_left e (show 0 ≤ 2*S by positivity)])
  obtain ⟨ord',row',wt'⟩ := outward_table ord row inv wt w
  have br (j : ℕ) (hj : j < N) :
      branch (inverseTable (oriented T w)) (vector J (r^2) (r^2*L)) (ball 0 d) (outward w) h
        (physicalChart w r (z j,m (z j))) (physicalChart w r (z (j+1),m (z (j+1)))) := by
    have h := (chain.return_branch j (hj.trans_le Nk) _).mpr rfl
    change branch (inverseTable (oriented T w)) (vector J (r^2) (r^2*L)) U.stageRegion (-w.sign) _
      (innerPoint w r Xm (z j,L)) (innerPoint w r Xm (z (j+1),L)) at h
    rw [region,show -w.sign = outward w by cases w <;> norm_num [Wing.sign,outward],
      ← chart_reading rp w Xm L (z j),← chart_reading rp w Xm L (z (j+1))] at h
    exact h
  have meshJet (j : ℕ) (hj : j < N) : |z (j+1)-z j-H/2| ≤ Cm*H*r*(1+z (j+1))^7 := by
    let t := z j
    let s := z (j+1)
    have ht := nodes j hj.le
    have hs := nodes (j+1) (by omega)
    have tc : t ≤ s := by dsimp [s,t]; linarith only [(mesh j hj).1,Hp]
    let q := physicalChart w r (t,m t)
    let q' := physicalChart w r (s,m s)
    have ms : ‖((q,(r^2,r^2*L)):Plane × Plane)‖ ≤ r*(pointSizeBudget U Kb*(1+s)) := by
      rw [← scaledState_apply]
      exact (bm.size t ht).trans (by gcongr)
    have fast : |(parts J (r^2) (r^2*L) q).1| ≤ 4*r^2 := by
      have e := bm.fast t ht
      rw [scaledRates,rateRead_apply,scaledState_apply] at e
      change (parts J (r^2) (r^2*L) q).1/r^2 ∈ Icc (1/16:ℝ) 4 at e
      have p := (le_div_iff₀ (sq_pos_of_pos rp)).mp e.1
      rw [abs_of_nonneg (by linarith only [p,sq_nonneg r])]
      exact (div_le_iff₀ (sq_pos_of_pos rp)).mp e.2
    have rk := actual_scaled_rk_defect box hΩ hn hJ rp r1 B0 D0 P0 hs.1 small da ep lp
      ((bm.room t ht).trans (by linarith)) ((bm.room s hs).trans (by linarith))
      ms fast row' ord' wt' (br j hj) jets
    dsimp only at rk
    rw [inner_physical w rp,inner_physical w rp] at rk
    have x := (norm_fst_le _).trans rk.1
    change |s-t-H/2*((F (t,m t)).1+(F (s,m s)).1)| ≤ _ at x
    have bound := x.trans (mul_le_mul_of_nonneg_right (trapezoid_power_bound B0 Cs0 D0 hs.1) (pow_nonneg Hp.le 3))
    have defEq : trapezoidBudget Bt (cellScaleBudget Bt Kb Db (pointSizeBudget U Kb)) Db*(1+s)^3*H^3 =
        trapezoidBudget Bt (cellScaleBudget Bt Kb Db (pointSizeBudget U Kb)) Db*H^3*(1+s)^3 := by ring
    rw [defEq] at bound
    exact mesh_model_from_rates rp r1 Hp Hr ht.1 tc (by positivity : 0 ≤ Df₀+2*S) Ct0
      (fastJet j hj.le) (fastJet (j+1) (by omega)) bound
  let A := fun j => alignedFactor H (v (z j)) (v (z (j+1)))
  let ρ := fun j => realCellDefect F m f p v H (z j) (z (j+1))
  have cells (j : ℕ) (hj : j < N) :
      e j = A j*e (j+1)+ρ j ∧ 0 < A j ∧
      Real.log (A j) ≤ -(1/4608:ℝ)*H*z (j+1)+(3*normalLoss U Kf Kb/2)*H ∧
      |ρ j| ≤ Bc*(1+z (j+1))^5*H^3 := by
    have ff := actual_aligned_cell box hΩ hn hJ rp r1 dp da ep lp B0 D0 Kf0 small normalSmall row' ord' wt' jets bm bf
      (fun z hz => ⟨(flow z hz).1,(flow z hz).2.1,(flow z hz).2.2.1,(flow z hz).2.2.2.1⟩)
      (fun t ht => ⟨(columns t ht).1,(columns t ht).2.1,(columns t ht).2.2.1⟩)
      (nodes j hj.le) (nodes (j+1) (by omega)) (mesh j hj) (br j hj)
    exact ⟨ff.1,ff.2.1,ff.2.2.1,ff.2.2.2.trans (mul_le_mul_of_nonneg_right
      (cell_budget_power B0 (zero_le_one.trans (comparisonScale_ge B0 Kb0 D0 P0).1) D0
        (by have b := (nodes (j+1) (by omega : j+1 ≤ N)).1; linarith only [b])) (pow_nonneg Hp.le 3))⟩
  let b₀ := transportRates U Kf Kb Kf0 Kb0
  obtain ⟨weights,endTerm,_,_⟩ := actual_weighted_transport b₀ rfl rfl Hp H1
    (chordResidualBudget_nonneg B0 (zero_le_one.trans (comparisonScale_ge B0 Kb0 D0 P0).1) D0)
    (by unfold pointTubeBudget detuningWidth; positivity : 0 ≤ 2*pointTubeBudget U)
    zero (fun j hj => (nodes j hj).1) mesh (fun j hj => (cells j hj).1)
    (fun j hj => ⟨(cells j hj).2.1,(cells j hj).2.2.1⟩) (fun j hj => (cells j hj).2.2.2) terminal
  have exponent : b₀.exponent = α := by norm_num [b₀,transportRates,Rates.exponent,α,comparisonExponent]
  have amplitude : transportAmplitude b₀ = amp := by
    unfold transportAmplitude amp comparisonAmplitude
    rw [exponent]
    congr 1
    have q : b₀.loss/b₀.lower = 12*normalLoss U Kf Kb := by dsimp [b₀,transportRates]; ring
    rw [q]
  rw [amplitude,exponent] at weights endTerm
  have smallAt (t : ℝ) (ht : t ∈ innerInterval U r) : |H*v t/2| ≤ 1/2 := by
    have b : r*(1+t) ≤ 1+U.δ/2 := by
      have e := (le_div_iff₀ (by positivity : 0 < 2*r)).mp ht.2
      nlinarith only [e,r1]
    rw [abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ)),abs_mul,abs_of_pos Hp]
    apply (div_le_iff₀ (by norm_num : 0 < (2:ℝ))).mpr
    have e := mul_le_mul_of_nonneg_left (columns t ht).2.2.1 Hp.le
    have q := mul_le_mul_of_nonneg_left b (mul_nonneg hp.le Vn0)
    dsimp [H] at e
    exact by nlinarith only [e,q,normalSmall]
  have logJet (j : ℕ) (hj : j < N) :
      |Real.log (A j)+2*(z (j+1)^2-z j^2)| ≤ (5*Cj+Vn^2)*H*r*(1+z (j+1))^9 := by
    have ht := nodes j hj.le
    have hs := nodes (j+1) (by omega : j+1 ≤ N)
    have ts : z j ≤ z (j+1) := by linarith only [(mesh j hj).1,Hp]
    exact aligned_log_comparison Hp Hr ht.1 ts Cj0 Vn0 (smallAt _ ht) (smallAt _ hs)
      (columns _ ht).2.2.1 (columns _ hs).2.2.1
      ((normalJet j hj.le).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right CnCj rp.le) (by have := ht.1; positivity)))
      ((normalJet (j+1) (by omega)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right CnCj rp.le) (by have := hs.1; positivity)))
      ((meshJet j hj).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right CmCj Hp.le) rp.le) (by have := hs.1; positivity)))
  let P := fun j => ∏ k ∈ Finset.range j,A k
  have cmp := prefix_weight_comparison rp Hp αp (by norm_num [α,comparisonExponent]) amp1
    (show 0 ≤ 5*Cj+Vn^2 by positivity) zero (fun j hj => (nodes j hj).1) mesh
    (fun j hj => (cells j hj).2.1) (fun j hj => (weights j hj).2) logJet
  have productCmp (j : ℕ) (hj : j ≤ N) :
      |P j-Real.exp (-2*(z j)^2)| ≤ Cp*r*(1+z j)^10*Real.exp (-α*(z j)^2) := by
    have Cb : 8*(5*Cj+Vn^2)*amp ≤ Cp := by change _ ≤ Cj+_; linarith
    exact (cmp j hj).trans (by have := (nodes j hj).1; gcongr)
  have meshCmp (j : ℕ) (hj : j < N) :
      |z (j+1)-z j-H/2| ≤ Cp*H*r*(1+z (j+1))^9 := by
    have b : Cj ≤ Cp := by
      change Cj ≤ Cj+8*(5*Cj+Vn^2)*amp
      have h : 0 ≤ 8*(5*Cj+Vn^2)*amp := by positivity
      linarith only [h]
    have e : Cm ≤ Cp := CmCj.trans b
    have h := (nodes (j+1) (by omega : j+1 ≤ N)).1
    have grow : (1+z (j+1))^7 ≤ (1+z (j+1))^9 :=
      pow_le_pow_right₀ (by linarith only [h]) (by decide)
    exact (meshJet j hj).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e Hp.le) rp.le)
      grow (by positivity) (by positivity))
  have tail : Real.exp (-α*(z N)^2) ≤ Real.exp (-shieldDecay U/r^2) := by
    apply Real.exp_le_exp.mpr
    have e := pow_le_pow_left₀ (show 0 ≤ U.δ/(4*r) by have := valid.1; positivity) stop 2
    have q : shieldDecay U/r^2 = α*(U.δ/(4*r))^2 := by unfold shieldDecay α; ring
    rw [neg_div,q]
    nlinarith only [mul_le_mul_of_nonneg_left e αp.le]
  have terminalBound : |P N*e N| ≤ sectionShield U Kf Kb*Real.exp (-shieldDecay U/r^2) :=
    endTerm.trans (mul_le_mul_of_nonneg_left tail (section_budgets_nonneg U B0 Kb0 D0 Kf0).2)
  refine ⟨⟨⟨k,z,N,v,chain,Nk,Np,stop,first,nodes,columns,state,normalJet,meshJet,cells,terminal,
    weights,productCmp,terminalBound,endpoint_green (fun j hj => (cells j hj).1),?_⟩⟩,
    ⟨r1,small.upper,Z1,normalSmall,bm,bf,jets,reg,db⟩⟩
  intro ξ hx u v₁
  have endEq : U.δ/4/r = U.δ/(4*r) := by ring
  exact even_quadrature rp Hp Hr H1 αp (by norm_num [α,comparisonExponent])
    (by have := valid.1; positivity : 0 < U.δ/4) Cp0 zero (fun j hj => (nodes j hj).1)
    (endEq.symm ▸ stop) mesh meshCmp productCmp hx u v₁

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
