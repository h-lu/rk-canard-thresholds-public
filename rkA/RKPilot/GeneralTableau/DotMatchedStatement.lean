module
public import RKPilot.GeneralTableau.DotMatchedGround
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.StageMap

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

/-- The outstanding selection problem. The graph comparison results on
a SectionGeometry persist on any smaller positive rectangle. -/
def matchingOnGeometry : Prop :=
  ∀ Ω ρ : Radii, (∀ i, 0 < Ω i ∧ Ω i < ρ i) →
    ∀ G : Set (Data ρ), normalized G → ∀ F : Family,
      ∃ U φ R H W c C A P Q B b K, SectionGeometry Ω G F U φ R H W c C A P Q B b K ∧
        ∃ R' ∈ Ioc 0 R, ∃ H' ∈ Ioc 0 H, ∃ p, matched G F U φ R' H' p

/-- Conditional reduction to existence. The conclusion is the literal
specification from StatementA. -/
theorem statement_of_matching_on_geometry (build : matchingOnGeometry) : Statement := by
  intro Ω ρ hΩ G hn F
  obtain ⟨U,φ,R,H,W,c,C,A,P,Q,B,b,K,g,R',rr,H',hh,ex⟩ := build Ω ρ hΩ G hn F
  have a := g.restrict hn rr hh
  have d := a.sectionData
  exact ⟨R',rr.1,H',hh.1,C,a.Cpos,c,d.lower,W,a.Wpos,1,U,φ,d.valid,a.dom,a.physical.crit,
    fun J hj r hr L hl => Ioo_subset_Icc_self (d.window J hj r hr L hl),
    a.independent,ex,a.all_rules hΩ hn⟩

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
