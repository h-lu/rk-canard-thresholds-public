module
public import RKPilot.GeneralTableau.DotMatchedFittedValue
public import RKPilot.GeneralTableau.DotMatchedFittedGeometry
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings AdmissionJets
open CommonCompletion ActualDetuningReadback ActualGluedWingReadback
open FlowLimit EnhancedFlow NumericRoot NumericRoot.Sharp MatchedCollar
open scoped ContDiff Topology
noncomputable section


variable {ρ Ω : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform}
    {φ : Data ρ → ℝ → ℝ} {R H Bf ℓf BV D b : ℝ} {X : FittedData ρ}
    {V : Data ρ → F.Param → ℝ → Wing → Plane → ℝ}

/-- A single coefficient for every step size, selected before h. -/
structure FittedCoefficient (G : Set (Data ρ)) (F : Family) (U : Uniform)
    (φ : Data ρ → ℝ → ℝ) (R H BV D : ℝ) (X : FittedData ρ)
    (V : Data ρ → F.Param → ℝ → Wing → Plane → ℝ) : Prop where
  transport : ∀ J ∈ G, ∀ θ, ∀ r ∈ Ioc 0 R, ∀ w,
    FittedTransport J (F.atParam θ) (φ J) X w r BV (V J θ r w)
  literal : ∀ J ∈ G, ∀ θ, ∀ r ∈ Ioc 0 R, ∀ w,
    jetBounds (fun x L => V J θ r w (x,L)) (collar U.δ w) (Icc U.Llo U.Lhi) 3 1 (fun _ => BV)
  physical : ∀ J ∈ G, ∀ θ, ∀ r ∈ Ioc 0 R, ∀ w, ∀ z ∈ normalBase X.base w,
    FittedPoint J (F.atParam θ) (φ J) X w r (V J θ r w) z
  step : ∀ J ∈ G, ∀ θ r h, rect R H r h → ∀ w,
    pastedTrialBound J (F.atParam θ) U X w r h D (V J θ r w)
  value : ∀ J ∈ G, ∀ θ r h, rect R H r h → ∀ w, ∀ z ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi,
    |physicalTrialDefect (F.atParam θ) J (φ J) w X.d r h
      (dividedTrial (X.Sf J r w) (V J θ r w) r h) z| ≤ D*h^4*r^2

def trialTests (G : Set (Data ρ)) (F : Family) (φ : Data ρ → ℝ → ℝ) (R H : ℝ)
    (X : FittedData ρ) (b : ℝ) (V : Data ρ → F.Param → ℝ → Wing → Plane → ℝ) :=
  ∀ J ∈ G, ∀ θ r h, rect R H r h → X.test J (φ J) (F.atParam θ) r h b (V J θ r)

theorem FittedFamily.match_of_tests (fit : FittedFamily G F U φ R H Bf ℓf X)
    (co : FittedCoefficient G F U φ R H BV D X V)
    (bf : 0<Bf) (lf : 0<ℓf) {R' H' : ℝ} (rr : R'≤R) (hh : H'∈Ioc 0 H)
    (bp : 0<b) (test : trialTests G F φ R' H' X b V) :
    ∃ H₁ ∈ Ioc 0 H', ∃ p, matched G F U φ R' H₁ p ∧ p.flow = X.f ∧
      ∀ J θ r w x L, p.collarJet J θ r w x L = V J θ r w (x,L) := by
  classical
  let : Inhabited Selection := ⟨⟨fun _ _ _ => 0,fun _ _ _ => 0⟩⟩
  obtain ⟨H₁,h₁,C,_,fitstep⟩ := (fit.restrict rr hh).fit b bp
  choose! m maps residual using fun J hj θ r hr h (ht : h ∈ Ioc 0 H₁) =>
    fitstep J hj θ r hr h ht (V J θ r) (test J hj θ r h ⟨hr,ht.1,ht.2.trans h₁.2⟩)
  let p : Rule ρ F := ⟨X.f,m,fun J θ r w x L => V J θ r w (x,L)⟩
  refine ⟨H₁,h₁,p,?_,rfl,fun _ _ _ _ _ _ => rfl⟩
  refine ⟨max Bf (max BV C),lt_max_of_lt_left bf,ℓf,lf,?_⟩
  intro J hj θ r h ht
  have hr : r ∈ Ioc 0 R := ⟨ht.1.1,ht.1.2.trans rr⟩
  obtain ⟨fl,enh,_⟩ := fit.flow J hj r hr
  refine ⟨fl,enhance_budget enh hr.1 (le_max_left ..),maps J hj θ r ht.1 h ht.2,?_⟩
  intro w
  refine ⟨jetBounds_mono (co.literal J hj θ r hr w) (fun _ _ => le_max_of_le_right
    (le_max_left ..)),?_⟩
  exact jetBounds_mono (residual J hj θ r ht.1 h ht.2 w) (fun _ _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_right ..)) (pow_nonneg ht.2.1.le _)) (pow_nonneg hr.1.le _))

/-- All selections, section laws and one-step cancellations lie on one
geometry. The exhibited admitted map has a first-order uniform bound. -/
theorem uniform_fitted_rule_laws (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) :
    ∃ U φ R H W c C A P Q B b K, SectionGeometry Ω G F U φ R H W c C A P Q B b K ∧
    independentLaw G F U φ R H W c C ∧
    (∀ R' ∈ Ioc 0 R, ∀ H' ∈ Ioc 0 H,
      ∀ p, matched G F U φ R' H' p → ruleParameterLaw G p R' H' W c) ∧
    ∃ Bf > (0:ℝ), ∃ ℓf > (0:ℝ), ∃ X, FittedFamily G F U φ R H Bf ℓf X ∧
    ∃ BV > (0:ℝ), ∃ D > (0:ℝ), ∃ V, FittedCoefficient G F U φ R H BV D X V ∧
    ∃ p, admittedRule G F U φ R H p ∧ p.flow = X.f ∧
      (∀ J θ r w x L, p.collarJet J θ r w x L = V J θ r w (x,L)) ∧
      ∀ J ∈ G, ∀ θ r h, rect R H r h → ∀ w x L,
        |(p.map J θ r h).m w x L-(p.flow J r).m w x L| ≤ r^2*((2*(X.M+1)/X.κ)*h) := by
  classical
  obtain ⟨U,φ,R,H,W,c,C,A,P,Q,B,b,K,g,M,mp,l,lp,X,fit⟩ := fitted_section_geometry hΩ hn F
  have d := g.sectionData
  obtain ⟨R₁,r₁,BV,bv,sel⟩ := fit.transport hn d.radius.1
  choose! V tr using sel
  obtain ⟨H₁,h₁,D,dp,step⟩ := fit.cancellation g.physical hΩ hn d.step.1 bv
  obtain ⟨H₂,h₂,read⟩ := fit.read_value hn d.step.1 bv
  let Hf := min H₁ H₂
  have hf : Hf ∈ Ioc 0 H := ⟨lt_min h₁.1 h₂.1,(min_le_left ..).trans h₁.2⟩
  have rad : Ioc 0 R₁ ⊆ Ioc 0 R := Ioc_subset_Ioc_right r₁.2
  have g' := g.restrict hn r₁ hf
  have fit' := fit.restrict r₁.2 hf
  have law : ∀ J ∈ G, ∀ θ r h, rect R₁ Hf r h → ∀ w,
      pastedTrialBound J (F.atParam θ) U X w r h D (V J θ r w) :=
    fun J hj θ r h ht w => step J hj θ r (rad ht.1) ((rad ht.1).2.trans d.radius.2)
      w _ (tr J hj θ r ht.1 w) h ⟨ht.2.1,ht.2.2.trans (min_le_left ..)⟩
  refine ⟨U,φ,R₁,Hf,W,c,C,A,P,Q,B,b,K,g',g'.independent,
    fun _ rr _ hh => (g'.restrict hn rr hh).all_rules hΩ hn,
    M,mp,l,lp,X,fit',BV,bv,D,dp,V,⟨tr,?_,?_,law,?_⟩,?_⟩
  · intro J hj θ r hr w
    exact literal_mixed_bounds (p:=3) (q:=1) (n:=4) (by decide)
      (collar_uniqueDiff fit.valid w) (uniqueDiffOn_Icc fit.valid.2.1)
      (by intro z _; rfl) (tr J hj θ r hr w).joint
  · exact fun J hj θ r hr w => (tr J hj θ r hr w).physical fit hn hj (rad hr)
  · intro J hj θ r h ht w
    exact read J hj θ r (rad ht.1) ((rad ht.1).2.trans d.radius.2)
      w _ (tr J hj θ r ht.1 w) h ⟨ht.2.1,ht.2.2.trans (min_le_right ..)⟩ D (law J hj θ r h ht w)
  · let : Inhabited Selection := ⟨⟨fun _ _ _ => 0,fun _ _ _ => 0⟩⟩
    choose! m maps bound using fit'.map
    exact ⟨⟨X.f,m,fun J θ r w x L => V J θ r w (x,L)⟩,
      ⟨M,mp,l,lp,fun J hj θ r h ht => ⟨(fit'.flow J hj r ht.1).1,(fit'.flow J hj r ht.1).2.1,
        maps J hj θ r ht.1 h ht.2⟩⟩,rfl,fun _ _ _ _ _ _ => rfl,
      fun J hj θ r h ht => bound J hj θ r ht.1 h ht.2⟩

/-- A sufficient local estimate. The premise involves the known flow
and coefficient and the one-step expression, with no map selection,
matching condition or root estimate requested. -/
def fittedResiduals : Prop :=
  ∀ Ω ρ : Radii, (∀ i, 0 < Ω i ∧ Ω i < ρ i) →
    ∀ G : Set (Data ρ), normalized G → ∀ F : Family,
      ∃ U φ R H W c C A P Q B b K, SectionGeometry Ω G F U φ R H W c C A P Q B b K ∧
      ∃ Bf > (0:ℝ), ∃ ℓf > (0:ℝ), ∃ X, FittedFamily G F U φ R H Bf ℓf X ∧
      ∃ BV > (0:ℝ), ∃ D > (0:ℝ), ∃ V, FittedCoefficient G F U φ R H BV D X V ∧
      ∃ R' ∈ Ioc 0 R, ∃ H' ∈ Ioc 0 H, ∃ M > (0:ℝ), trialTests G F φ R' H' X M V

theorem statement_of_fitted_residuals (proof : fittedResiduals) : Statement := by
  apply statement_of_matching_on_geometry
  intro Ω ρ hΩ G hn F
  obtain ⟨U,φ,R,H,W,c,C,A,P,Q,B,b,K,g,_,bf,_,lf,_,fit,_,_,_,_,_,co,R',rr,H',hh,_,mp,test⟩ :=
    proof Ω ρ hΩ G hn F
  obtain ⟨H₁,h₁,p,args,_⟩ := fit.match_of_tests co bf lf rr.2 hh mp test
  exact ⟨U,φ,R,H,W,c,C,A,P,Q,B,b,K,g,R',rr,H₁,⟨h₁.1,h₁.2.trans hh.2⟩,p,args⟩

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
