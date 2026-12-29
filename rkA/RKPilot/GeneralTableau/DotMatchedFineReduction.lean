module
public import RKPilot.GeneralTableau.DotMatchedTrialBudget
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

/-- The remaining estimate for the actual branch formula. In particular
no output graph, root or trace comparability is postulated here. -/
def fineEstimate (G : Set (Data ρ)) (F : Family)
    (φ : Data ρ → ℝ → ℝ) (R H B : ℝ) (X : FittedData ρ) : Prop :=
  ∃ R' ∈ Ioc 0 R, ∃ H' ∈ Ioc 0 H, ∃ M > (0:ℝ),
    ∀ J ∈ G, ∀ θ : F.Param, ∀ r ∈ Ioc 0 R', ∀ w V,
      FittedTransport J (F.atParam θ) (φ J) X w r B V →
      (∀ z ∈ normalBase X.base w, FittedPoint J (F.atParam θ) (φ J) X w r V z) →
      ∀ h ∈ Ioc 0 H', trialFine J (F.atParam θ) (φ J) X w r h M V

theorem FittedFamily.tests_of_fine (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hn : normalized G) (hp : 0<H) (bp : 0<B)
    {D : ℝ} {V : Data ρ → F.Param → ℝ → Wing → Plane → ℝ}
    (co : FittedCoefficient G F U φ R H B D X V)
    (fine : fineEstimate G F φ R H B X) :
    ∃ R' ∈ Ioc 0 R, ∃ H' ∈ Ioc 0 H, ∃ M > (0:ℝ), trialTests G F φ R' H' X M V := by
  obtain ⟨R₁,r₁,H₁,h₁,M,mp,fine⟩ := fine
  obtain ⟨H₂,h₂,C,_,prep⟩ := fit.trial_budget hn hp bp
  refine ⟨min R₁ (1/2),⟨lt_min r₁.1 (by norm_num),(min_le_left ..).trans r₁.2⟩,
    min H₁ H₂,⟨lt_min h₁.1 h₂.1,(min_le_left ..).trans h₁.2⟩,max C M,lt_max_of_lt_right mp,?_⟩
  intro J hj θ r h ht w
  have rr : r ∈ Ioc 0 R₁ := ⟨ht.1.1,ht.1.2.trans (min_le_left ..)⟩
  have hr : r ∈ Ioc 0 R := ⟨rr.1,rr.2.trans r₁.2⟩
  have sol := co.transport J hj θ r hr w
  have test := fine J hj θ r rr w _ sol (co.physical J hj θ r hr w)
    h ⟨ht.2.1,ht.2.2.trans (min_le_left ..)⟩
  exact (prep J hj θ r hr (ht.1.2.trans (min_le_right ..)) w _ sol h
    ⟨ht.2.1,ht.2.2.trans (min_le_right ..)⟩).2.2.2.2 M test

theorem statement_of_fine_estimate (proof :
    ∀ {ρ : Radii} {G : Set (Data ρ)} {F : Family} {U φ R H Bf ℓf B X},
      FittedFamily G F U φ R H Bf ℓf X → normalized G → 0<R → 0<H → 0<B →
      fineEstimate G F φ R H B X) : Statement := by
  apply statement_of_fitted_residuals
  intro Ω ρ hΩ G hn F
  obtain ⟨U,φ,R,H,W,c,C,A,P,Q,B,b,K,g,_,_,M,mp,l,lp,X,fit,V,vp,D,dp,Y,co,_⟩ :=
    uniform_fitted_rule_laws hΩ hn F
  have rp := g.sectionData.radius.1
  have hp := g.sectionData.step.1
  exact ⟨U,φ,R,H,W,c,C,A,P,Q,B,b,K,g,M,mp,l,lp,X,fit,V,vp,D,dp,Y,co,
    fit.tests_of_fine hn hp vp co (proof fit hn rp hp vp)⟩

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
