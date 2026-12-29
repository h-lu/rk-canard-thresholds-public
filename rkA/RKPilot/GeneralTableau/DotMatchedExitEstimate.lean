module
public import RKPilot.GeneralTableau.DotMatchedFixedTerminal
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.Field

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
  {J : Data ρ} {f m : Selection} {R b K r L t s : ℝ} {w : Wing}

variable {F : Family} {H W c C A P Q B : ℝ}

structure SectionGeometry {ρ : Radii} (Ω : Radii) (G : Set (Data ρ)) (F : Family)
    (U : Uniform) (φ : Data ρ → ℝ → ℝ) (R H W c C A P Q B b K : ℝ) : Prop where
  sectionData : SectionData G F U φ R H W c c A P Q B
  physical : PhysicalBox Ω G U φ R b K
  dom : ∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ z ∈ U.stageRegion,
    coords z (r^2) (r^2*L) ∈ disc Ω
  Wpos : 0 < W
  Cpos : 0 < C
  independent : independentLaw G F U φ R H W c C
  exactGraph : ∃ M > (0:ℝ), ∃ ℓ > (0:ℝ), ∀ J ∈ G, ∀ r ∈ Ioc 0 R,
    ∃ f, flowOK U (φ J) J r f ∧ enhanced U (φ J) J r M ℓ f
  terminal : MatchedExitControl G F U φ R H
  exit : ∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ θ : F.Param, ∀ h ∈ Ioc 0 H,
    ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
    ∀ w, ∀ L ∈ Icc U.Llo U.Lhi, ∃ k u, AdmittedExit J (F.atParam θ) U w r h L m k u

theorem section_geometry {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) :
    ∃ U φ R H W c C A P Q B b K, SectionGeometry Ω G F U φ R H W c C A P Q B b K := by
  obtain ⟨Ω',hΩ',inc,b,K,make⟩ := physical_box_domain hΩ hn
  obtain ⟨R,Rp,H,_,W,Wp,c,_,C,Cp,U,φ,A,P,Q,B,g,dom,crit,law,ex,term,exit⟩ :=
    actual_section_data hΩ' hn F
  exact ⟨U,φ,R,H,W,c,C,A,P,Q,B,b,K,g,make U φ R Rp g.valid crit dom,
    fun r hr L hl z hz => inc _ (dom r hr L hl z hz),Wp,Cp,law,ex,term,exit⟩

structure ExitEstimate {ρ : Radii} {F : Family} (p : Rule ρ F) (U : Uniform)
    (J : Data ρ) (θ : F.Param) (w : Wing) (r L h : ℝ) (k : ℕ) (u : ℕ → ℝ) (K D : ℝ) : Prop where
  chain : AdmittedExit J (F.atParam θ) U w r h L (p.map J θ r h) k u
  evolution : ∃ a C, 0 ≤ C ∧ C ≤ D ∧
    TraceEvolution J U w r L h (p.flow J r) (p.map J θ r h) k u a K C
  divided : ∀ i ≤ k, |traceGap (p.flow J r) (p.map J θ r h) w L (u i)/h^2| ≤ D/r
  at_overlap :
    |traceGap (p.flow J r) (p.map J θ r h) w L (u k)/h^2-
      r^4*p.collarJet J θ r w (outward w*(3*U.δ/4)) L| ≤ D*h*r^4

set_option maxHeartbeats 900000 in
theorem SectionGeometry.estimate (g : SectionGeometry Ω G F U φ R H W c C A P Q B b K)
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (p : Rule ρ F)
    (hm : matched G F U φ R H p) :
    ∃ H' ∈ Ioc 0 H, ∃ D > (0:ℝ), ∀ J ∈ G, ∀ θ r h, rect R H' r h →
      ∀ w, ∀ L ∈ Icc U.Llo U.Lhi, (∃ k u, ExitEstimate p U J θ w r L h k u K D) ∧
      ∀ k u, AdmittedExit J (F.atParam θ) U w r h L (p.map J θ r h) k u →
        ExitEstimate p U J θ w r L h k u K D := by
  obtain ⟨D,d1,tay⟩ := g.physical.stage_taylor hΩ hn
  obtain ⟨T,T1,ord⟩ := A06.family_bounds F
  obtain ⟨M,Mp,ℓ,_,rule⟩ := hm
  have v := g.physical.valid
  have Lp := v.2.2.1
  have hi := v.2.2.2.2.1
  have kp := zero_lt_one.trans_le g.physical.field.bound_one
  let H' := min H (1/(K+2*U.graphBound))
  let e := exitRates v kp.le
  let Z := traceDefectBudget U T K D
  have Z0 : 0 ≤ Z := trace_budget_nonneg v (zero_le_one.trans T1) kp.le (zero_le_one.trans d1)
  let X := exitBulkCost e Z+2*M*transportAmplitude e
  let E := max Z (max X (M*(1+U.driftHi)))
  have Ep : 0 < E := lt_of_lt_of_le (by positivity : 0 < M*(1+U.driftHi))
    ((le_max_right ..).trans (le_max_right ..))
  refine ⟨H',⟨lt_min g.sectionData.step.1 (by positivity),min_le_left ..⟩,E,Ep,?_⟩
  intro J hj θ r h rect' w L hl
  have hr := rect'.1
  have hh : h ∈ Ioc 0 H := ⟨rect'.2.1,rect'.2.2.trans (min_le_left ..)⟩
  have h1 := hh.2.trans g.sectionData.step.2
  have r1 := hr.2.trans g.sectionData.radius.2
  have sm : h*(K+2*U.graphBound) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    (rect'.2.2.trans (min_le_right ..))
  obtain ⟨hf,_,ha,jets⟩ := rule J hj θ r h ⟨hr,hh⟩
  obtain ⟨row,inv,wt⟩ := ord θ
  suffices all : ∀ k u, AdmittedExit J (F.atParam θ) U w r h L (p.map J θ r h) k u →
      ExitEstimate p U J θ w r L h k u K E by
    obtain ⟨k,u,chain⟩ := g.exit J hj r hr θ h hh _ ha w L hl
    exact ⟨⟨k,u,all k u chain⟩,all⟩
  intro k u chain
  obtain ⟨a,ev⟩ := g.physical.evolution hj hr r1 hh.1 h1 sm hl hf ha chain
    (tay J hj w r hr r1 L hl) T1 (zero_le_one.trans d1) (F.order θ.1 θ.2) row inv wt
  obtain ⟨_,close,endpt⟩ := fixed_overlap_terminal v hr.1 r1 hh.1 hl hf ha chain Mp
    (jets w).1 (jets w).2
  have bound := ev.matched_estimate chain v kp.le Z0 hr.1 r1 hh.1 h1 Mp endpt
  refine ⟨chain,⟨a,Z,Z0,le_max_left ..,ev⟩,?_,?_⟩
  · intro i hle
    have x : X ≤ E := (le_max_left ..).trans (le_max_right ..)
    exact (bound i hle).trans (div_le_div_of_nonneg_right x hr.1.le)
  · have x : M*(1+U.driftHi) ≤ E := (le_max_right ..).trans (le_max_right ..)
    exact close.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right x hh.1.le) (by positivity))

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
