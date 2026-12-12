module
public import RKPilot.GeneralTableau.DotMatchedUniformComparison
import all RKPilot.GeneralTableau.Collar
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
  {J : Data ρ} {f m : Selection} {R b K r L t s : ℝ} {w : Wing}

variable {F : Family} {H W c C A B P Q : ℝ}

theorem SectionGeometry.restrict (g : SectionGeometry Ω G F U φ R H W c C A P Q B b K)
    (hn : normalized G) {R' H' : ℝ} (rr : R' ∈ Ioc 0 R) (hh : H' ∈ Ioc 0 H) :
    SectionGeometry Ω G F U φ R' H' W c C A P Q B b K := by
  have rad : Ioc 0 R' ⊆ Ioc 0 R := Ioc_subset_Ioc_right rr.2
  have st : Ioc 0 H' ⊆ Ioc 0 H := Ioc_subset_Ioc_right hh.2
  have d := g.sectionData
  have v := g.physical
  have h1 := hh.2.trans d.step.2
  have exits := fun J hj r (hr : r ∈ Ioc 0 R') θ h (ht : h ∈ Ioc 0 H') =>
    g.exit J hj r (rad hr) θ h (st ht)
  obtain ⟨M,Mp,l,lp,ex⟩ := g.exactGraph
  refine ⟨?_,⟨v.field,v.valid,v.crit,v.stage,fun r hr => v.params r (rad hr),v.outward_slow⟩,
    fun r hr => g.dom r (rad hr),g.Wpos,g.Cpos,fun J hj θ r h ht =>
      g.independent J hj θ r h ⟨rad ht.1,st ht.2⟩,⟨M,Mp,l,lp,fun J hj r hr => ex J hj r (rad hr)⟩,
    matched_exit_control hn h1 exits,exits⟩
  exact ⟨d.valid,⟨rr.1,rr.2.trans d.radius.2⟩,⟨hh.1,h1⟩,d.lower,d.decay,d.constants,
    by linarith only [d.width,rr.2],
    (mul_le_mul_of_nonneg_left rr.2 (mul_nonneg (by norm_num) d.constants.1.le)).trans d.small,
    fun J hj r hr => d.window J hj r (rad hr),d.coef,fun J hj r hr => d.flow J hj r (rad hr),
    fun J hj r hr f hf θ h ht => d.pair J hj r (rad hr) f hf θ h (st ht)⟩

/-- The same choice functions as in Rule, with all graph admissions.
This predicate contains no condition on their relative collar height. -/
def admittedRule {ρ : Radii} (G : Set (Data ρ)) (F : Family) (U : Uniform)
    (φ : Data ρ → ℝ → ℝ) (R H : ℝ) (p : Rule ρ F) :=
  ∃ B > (0:ℝ), ∃ ℓ > (0:ℝ), ∀ J ∈ G, ∀ θ r h, rect R H r h →
    flowOK U (φ J) J r (p.flow J r) ∧ enhanced U (φ J) J r B ℓ (p.flow J r) ∧
    mapOK U (φ J) J (F.atParam θ) r h (p.map J θ r h)

theorem SectionGeometry.admissions (g : SectionGeometry Ω G F U φ R H W c C A P Q B b K) :
    ∃ p, admittedRule G F U φ R H p := by
  classical
  let : Inhabited Selection := ⟨⟨fun _ _ _ => 0,fun _ _ _ => 0⟩⟩
  obtain ⟨M,Mp,l,lp,ex⟩ := g.exactGraph
  choose! f flow using ex
  choose! m maps using fun J hj θ r h hr => (g.independent J hj θ r h hr).2.1
  exact ⟨⟨f,m,fun _ _ _ _ _ _ => 0⟩,M,Mp,l,lp,fun J hj θ r h hr =>
    ⟨(flow J hj r hr.1).1,(flow J hj r hr.1).2,maps J hj θ r h hr⟩⟩

/-- Independent existence and signed root law, and the full universal
part of StatementA. The exhibited admitted selections are not claimed
to satisfy the collar matching condition. -/
theorem uniform_theorem_A_rule_laws {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∃ W > (0:ℝ),
    ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ,
      U.valid ∧ (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ z ∈ U.stageRegion,
        coords z (r^2) (r^2*L) ∈ disc Ω) ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ W*r → L ∈ Icc U.Llo U.Lhi) ∧
      independentLaw G F U φ R H W c C ∧ (∃ p, admittedRule G F U φ R H p) ∧
      (∃ D > (0:ℝ), ∀ J ∈ G, ∀ θ r h, rect R H r h → Real.exp (-(c/4)/r^2) ≤ h →
        ∀ f, flowOK U (φ J) J r f → ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
          let x := physicalZero J m r W-physicalZero J f r W
          |x/(h^2*r^4)-coefficient J (F.atParam θ)| ≤ D*r) ∧
      (∀ p, matched G F U φ R H p → ruleParameterLaw G p R H W c) ∧
      ∀ R' ∈ Ioc 0 R, ∀ H' ∈ Ioc 0 H,
        ∀ p, matched G F U φ R' H' p → ruleParameterLaw G p R' H' W c := by
  obtain ⟨U,φ,R,H,W,c,C,A,P,Q,B,b,K,g⟩ := section_geometry hΩ hn F
  have d := g.sectionData
  exact ⟨R,d.radius.1,H,d.step.1,C,g.Cpos,c,d.lower,W,g.Wpos,U,φ,d.valid,g.dom,g.physical.crit,
    fun J hj r hr L hl => Ioo_subset_Icc_self (d.window J hj r hr L hl),
    g.independent,g.admissions,g.independent.exp_scale d.lower g.Cpos d.radius.2 d.step.2,
    g.all_rules hΩ hn,fun _ rr _ hh => (g.restrict hn rr hh).all_rules hΩ hn⟩

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
