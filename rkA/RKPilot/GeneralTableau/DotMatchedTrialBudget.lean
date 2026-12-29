module
public import RKPilot.GeneralTableau.DotMatchedTrialGlobal
public import RKPilot.GeneralTableau.DotMatchedFittedStatement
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

/-- The only local inequality still required in PhysicalTrial. -/
def trialFine {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) (φ : ℝ→ℝ)
    (X : FittedData ρ) (w : Wing) (r h D : ℝ) (V : Plane → ℝ) :=
  ∀ z ∈ normalBase X.base w, ∀ k ≤ 4,
    ‖iteratedFDeriv ℝ k (physicalTrialDefect T J φ w X.d r h
      (dividedTrial (X.Sf J r w) V r h)) z‖ ≤ D*h^4*r^2

theorem FittedFamily.trial_budget (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hn : normalized G) (hp : 0<H) (bp : 0<B) :
    ∃ H₁ ∈ Ioc 0 H, ∃ C ≥ (1:ℝ),
      ∀ J ∈ G, ∀ θ : F.Param, ∀ r ∈ Ioc 0 R, r≤1/2 →
      ∀ w V, FittedTransport J (F.atParam θ) (φ J) X w r B V →
      ∀ h ∈ Ioc 0 H₁,
        let W := dividedTrial (X.Sf J r w) V r h
        boundedJointJet 10 C W ∧
        (∀ z, |W z| ≤ X.A ∧ ‖fderiv ℝ W z‖ ≤ X.ℓ) ∧
        (∀ z, z ∉ chartRectangle X.base → W z = 0) ∧
        boundedJointJet 7 (C*h^2) (blendedTrialDefect (F.atParam θ) J (φ J) w X.d r h X.κ
          (X.χ w) W) ∧
        ∀ D, trialFine J (F.atParam θ) (φ J) X w r h D V →
          PhysicalTrial (F.atParam θ) J (φ J) X.base w X.d r h X.A X.κ X.ℓ
            (max C D) (X.χ w) W := by
  obtain ⟨M,m1,coarse⟩ := fit.coarse hn hp B
  let C := max M (X.B+1)
  let H₁ := min (H/2) (min 1 (1/(3*B)))
  have c1 : 1 ≤ C := m1.trans (le_max_left ..)
  refine ⟨H₁,⟨by unfold H₁; positivity,(min_le_left ..).trans (half_le_self hp.le)⟩,C,c1,?_⟩
  intro J hj θ r hr rh w V sol h hh W
  have hh' := hh.2
  simp only [H₁,le_min_iff] at hh'
  obtain ⟨h2,h1,hb⟩ := hh'
  have hp' := hh.1
  have cost : h^2*B ≤ 1/3 := by
    have q := (le_div_iff₀ (by positivity : 0<3*B)).mp hb
    linarith only [q,mul_le_mul_of_nonneg_right (pow_le_of_le_one hp'.le h1 (by decide : (2:ℕ)≠0)) bp.le]
  have scale : |h^2*r^2| * B ≤ 1/3 := by
    rw [abs_of_nonneg (by positivity)]
    have r2 : r^2 ≤ 1 := pow_le_one₀ hr.1.le (by linarith only [rh])
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg h) r2) bp.le).trans cost
  have ref := fit.ref J hj r hr w
  have sj : boundedJointJet 10 X.B (X.Sf J r w) := smaller_joint ref.high (by decide) le_rfl
  have vj := scale_joint sol.high (h^2*r^2)
  have sum (z) : FiniteJetBound 10 (X.B+|h^2*r^2| * B) W z :=
    (show FiniteJetBound 10 X.B (X.Sf J r w) z from ⟨sj.1.contDiffAt,sj.2 z⟩).add
      (show FiniteJetBound 10 (|h^2*r^2| * B) (fun y => h^2*r^2*V y) z from
        ⟨vj.1.contDiffAt,vj.2 z⟩)
  have size : boundedJointJet 10 C W :=
    ⟨contDiff_iff_contDiffAt.mpr (fun z => (sum z).regular),fun z k hk =>
      ((sum z).bound k hk).trans (le_max_of_le_right (by linarith only [scale]))⟩
  have band (z) : |W z| ≤ X.A ∧ ‖fderiv ℝ W z‖ ≤ X.ℓ := by
    refine ⟨trial_band (ref.room z).1 ?_ ⟨hr.1,rh⟩ cost,?_⟩
    · simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using sol.high.2 z 0 (by decide)
    let Y := fun z => h^2*r^2*V z
    have lim : ‖fderiv ℝ Y z‖ ≤ 1/3 := by
      rw [← norm_iteratedFDeriv_one]
      exact (vj.2 z 1 (by decide)).trans scale
    change ‖fderiv ℝ (fun y => X.Sf J r w y+Y y) z‖ ≤ _
    rw [fderiv_fun_add (sj.1.differentiable (by decide) _) (vj.1.differentiable (by decide) _)]
    exact (norm_add_le ..).trans (by linarith only [(ref.room z).2,lim])
  have outside (z) (hz : z ∉ chartRectangle X.base) : W z=0 := by
    have zero := not_ne_iff.mp (fun nz => hz (fit.cut_region w z nz))
    simp [W,dividedTrial,ref.zero z zero,sol.zero z zero]
  have co := coarse J hj θ r hr rh w V sol h ⟨hp',h2⟩ h1 cost
  refine ⟨size,band,outside,smaller_joint co le_rfl
    (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg h)),?_⟩
  intro D test
  refine ⟨smaller_joint size (by decide) (le_max_left ..),fun z => (band z).1,
    fun z => (band z).2,outside,smaller_joint co le_rfl
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_left ..)) (sq_nonneg h)),?_⟩
  exact fun z hz k hk => (test z hz k hk).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) (by positivity))

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
