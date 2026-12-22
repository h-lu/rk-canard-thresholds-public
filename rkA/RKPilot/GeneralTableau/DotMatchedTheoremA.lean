module
public import RKPilot.GeneralTableau.DotMatchedTrialScaled
public import RKPilot.GeneralTableau.DotMatchedFineReduction
import all RKPilot.GeneralTableau.NormalConsistency
import all RKPilot.GeneralTableau.MatchedCollarCoefficient
import all RKPilot.GeneralTableau.AdmissionDividedJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical AdmissionJets MatchedCollar EnhancedFlow
open ReferenceJets FlowLimit ActualDetuningReadback
open scoped ContDiff Topology
noncomputable section


variable {ρ : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform}
    {φ : Data ρ → ℝ → ℝ} {R H Bf ℓf B : ℝ} {X : FittedData ρ}
    {J : Data ρ} {r h : ℝ} {θ : F.Param} {w : Wing} {V : Plane → ℝ}

set_option maxHeartbeats 1200000 in
/-- Taylor in actual step time, after division by the two powers of the
radius. The step cutoff is independent of the admitted positive radius. -/
theorem FittedFamily.fine (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hn : normalized G) (rp : 0<R) (hp : 0<H) (bp : 0<B) :
    fineEstimate G F φ R H B X := by
  obtain ⟨C,c1,jets⟩ := fit.motion hn hp B
  obtain ⟨Q,q1,eqj⟩ := fit.equilibrium_jets hn B
  let R₁ := min R (min (1/2) (1/Q))
  let H₁ := min (H/2) (min 1 (1/(3*B)))
  have cp := zero_lt_one.trans_le c1
  have qp := zero_lt_one.trans_le q1
  refine ⟨R₁,⟨by unfold R₁; positivity,min_le_left ..⟩,
    H₁,⟨by unfold H₁; positivity,(min_le_left ..).trans (half_le_self hp.le)⟩,C,cp,?_⟩
  intro J hj θ r rr w V sol points h hh z hz k hk
  have hr : r ∈ Ioc 0 R := ⟨rr.1,rr.2.trans (min_le_left ..)⟩
  have half : r ≤ 1/2 := rr.2.trans ((min_le_right ..).trans (min_le_left ..))
  let i : CriticalSample G F φ X R B := ⟨J,hj,θ,r,hr,half,w,V,sol,z,hz⟩
  let S := X.Sf J r w
  have room : |collarGamma J (φ J) z| ≤ X.A+1 := by
    have bd : |(S z-collarGamma J (φ J) z)/r^2| ≤ Q := (eqj i).value
    rw [abs_div,abs_of_nonneg (sq_nonneg r)] at bd
    have br := (le_div_iff₀ qp).mp (show r ≤ 1/Q from
      rr.2.trans ((min_le_right ..).trans (min_le_right ..)))
    have r2 := pow_le_of_le_one hr.1.le (by linarith only [half] : r≤1) (by decide : (2:ℕ)≠0)
    have a := (le_abs_self (S z-collarGamma J (φ J) z)).trans
      ((div_le_iff₀ (sq_pos_of_pos hr.1)).mp bd)
    have b := (abs_le.mp ((div_le_iff₀ (sq_pos_of_pos hr.1)).mp bd)).1
    have s : |S z| ≤ X.A := (fit.ref J hj r hr w).band z
    apply abs_le.mpr
    constructor <;> linarith only [a,b,(abs_le.mp s).1,(abs_le.mp s).2,
      mul_le_mul_of_nonneg_right r2 qp.le,br]
  have sm := hh.2
  simp only [H₁,le_min_iff] at sm
  obtain ⟨h2,h1,hb⟩ := sm
  have cost : h^2*B ≤ 1/3 := by
    have m := (le_div_iff₀ (by positivity : 0<3*B)).mp hb
    linarith only [m,mul_le_mul_of_nonneg_right (pow_le_of_le_one hh.1.le h1 (by decide : (2:ℕ)≠0)) bp.le]
  let f := fun p => (r^2)⁻¹ • timedTrial (F.atParam θ) J (φ J) w X.d r X.κ (X.χ w) S V p
  have op : IsOpen (normalBase X.base w) := isOpen_ball.prod isOpen_ball
  have est : FiniteJetBound 4 (C*h^4) (fun y => f (y,h)) z := by
    apply finite_jet_parameter 4 4 hh.1.le cp.le
    · intro t ht
      have tc := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 2) bp.le).trans cost
      exact jets ⟨i,t,⟨ht.1,ht.2.trans h2⟩,ht.2.trans h1,tc,room⟩
    intro j hj4
    filter_upwards [op.mem_nhds hz] with y hy
    exact fit.trial_flat hn hj hr sol points hy j hj4
  have e := est.smul (r^2)
  rw [abs_of_nonneg (sq_nonneg r),mul_comm] at e
  refine (e.congr_eventuallyEq (f₂:=physicalTrialDefect (F.atParam θ) J (φ J) w X.d r h
    (dividedTrial S V r h)) ?_).bound k hk
  filter_upwards [op.mem_nhds hz] with y hy
  unfold f S
  rw [smul_inv_smul₀ (sq_pos_of_pos hr.1).ne',fit.timed_physical J θ hr.1 V hy h]

/-- The original statement, including existence of a matched rule and
comparison for every matched rule on the resulting uniform data. -/
theorem theorem_A : RKPilot.SmallStep.Statement := by
  apply statement_of_fine_estimate
  intro ρ G F U φ R H Bf ℓf B X fit hn rp hp bp
  exact fit.fine hn rp hp bp

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
