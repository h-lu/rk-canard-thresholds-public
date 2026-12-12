module
public import RKPilot.GeneralTableau.DotMatchedTrialTime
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

theorem timedTrial_eq {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ) (φ : ℝ → ℝ)
    (w : Wing) (d r κ : ℝ) (χ S V : Plane → ℝ) (rp : 0<r) (z : Plane) (t : ℝ) :
    timedTrial T J φ w d r κ χ S V (z,t) =
      blendedTrialDefect T J φ w d r t κ χ (dividedTrial S V r t) z :=
  lifted_trial_eq T J φ w d r κ χ S V z _ rp

theorem FittedFamily.trial_zero (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hj : J∈G) (hr : r∈Ioc 0 R)
    (sol : FittedTransport J (F.atParam θ) (φ J) X w r B V)
    {z : Plane} (hz : X.χ w z = 0) (t : ℝ) :
    timedTrial (F.atParam θ) J (φ J) w X.d r X.κ (X.χ w) (X.Sf J r w) V (z,t) = 0 := by
  simp [timedTrial,liftedTrial,hz,(fit.ref J hj r hr w).zero z hz,sol.zero z hz]

theorem FittedFamily.cut_region (fit : FittedFamily G F U φ R H Bf ℓf X)
    (w) (z) (nz : X.χ w z ≠ 0) : z ∈ chartRectangle X.base := by
  obtain ⟨_,_,cut⟩ := fit.cut
  obtain ⟨a,b⟩ := (cut w).support z nz
  exact ⟨abs_le.mp a.1,b⟩

set_option maxHeartbeats 1300000 in
/-- Global C⁷ estimate of the unmodified completed step. Time
differentiation at the quadratic trial agrees at zero with that at Sf.
No invariant numerical graph is used in this estimate. -/
theorem FittedFamily.coarse (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hn : normalized G) (hp : 0<H) (B : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ J ∈ G, ∀ θ : F.Param, ∀ r ∈ Ioc 0 R, r≤1/2 →
      ∀ w V, FittedTransport J (F.atParam θ) (φ J) X w r B V →
      ∀ h ∈ Ioc 0 (H/2), h≤1 → h^2*B≤1/3 →
        boundedJointJet 7 (C*h^2) (blendedTrialDefect (F.atParam θ) J (φ J) w X.d r h X.κ
          (X.χ w) (dividedTrial (X.Sf J r w) V r h)) := by
  obtain ⟨C,c1,jets⟩ := fit.trial_jets hn hp B
  obtain ⟨_,_,inc⟩ := fit.timed_increments hn hp 1
  refine ⟨C,c1,?_⟩
  intro J hj θ r hr half w V sol h hh h1 cost
  have ref := fit.ref J hj r hr w
  let T := F.atParam θ
  let f := timedTrial T J (φ J) w X.d r X.κ (X.χ w) (X.Sf J r w) V
  have flat (z : Plane) (i : ℕ) (hi : i<2) : iteratedDeriv i (fun t => f (z,t)) 0 = 0 := by
    by_cases nz : X.χ w z = 0
    · have e : (fun t => f (z,t)) = fun _ => 0 := funext (fit.trial_zero hj hr sol nz)
      rw [e]
      by_cases h0 : i=0
      · simp [h0]
      rw [show i=1 by omega,iteratedDeriv_one]; simp
    have reg := inc J hj θ w r hr half z (fit.cut_region w z nz)
      _ ((ref.band z).trans (by linarith)) 0 (by rw [abs_zero]; positivity)
    exact lifted_trial_flat T J (φ J) w X.d r X.κ (X.χ w) (X.Sf J r w) V z hr.1
      (ref.high.1.differentiable (by decide)) (sol.high.1.differentiable (by decide))
      (reg.regular.differentiableAt (by decide)) (ref.jet θ z) i hi
  have cp : 0≤C := zero_le_one.trans c1
  have all (z : Plane) : FiniteJetBound 7 (C*h^2) (fun y => f (y,h)) z := by
    by_cases hz : z ∈ chartRectangle X.base
    · apply finite_jet_parameter 2 7 hh.1.le cp _ (fun i hi => Eventually.of_forall fun y => flat y i hi)
      intro t ht
      have tc : t^2*B ≤ 1/3 := by
        have bp : 0 ≤ B := (norm_nonneg _).trans (sol.high.2 z 0 (by decide))
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 2) bp).trans cost
      exact jets ⟨J,hj,θ,r,hr,half,w,V,sol,z,hz,t,⟨ht.1,ht.2.trans hh.2⟩,ht.2.trans h1,tc⟩
    have cl : IsClosed (chartRectangle X.base) := isClosed_Icc.prod isClosed_Icc
    have eq : (fun _ : Plane => (0:ℝ)) =ᶠ[𝓝 z] fun y => f (y,h) := by
      filter_upwards [cl.isOpen_compl.mem_nhds hz] with y hy
      exact (fit.trial_zero hj hr sol (not_ne_iff.mp (fun nz => hy (fit.cut_region w y nz))) h).symm
    exact (FiniteJetBound.const (0:ℝ) (by simp; positivity) _ _).congr_eventuallyEq eq
  have e : blendedTrialDefect T J (φ J) w X.d r h X.κ (X.χ w)
      (dividedTrial (X.Sf J r w) V r h) = fun y => f (y,h) :=
    funext fun y => (timedTrial_eq T J (φ J) w X.d r X.κ _ _ _ hr.1 y h).symm
  rw [e]
  exact ⟨contDiff_iff_contDiffAt.mpr (fun z => (all z).regular),fun z => (all z).bound⟩

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
