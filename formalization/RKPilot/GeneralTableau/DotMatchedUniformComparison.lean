module
public import RKPilot.GeneralTableau.DotMatchedActualMesh
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.StageMap

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
  {J : Data ρ} {f m : Selection} {R b K r L t s : ℝ} {w : Wing}

variable {F : Family} {p : Rule ρ F} {θ : F.Param} {H W c C A B P Q : ℝ}

def bridgeLaw (U : Uniform) (p : Rule ρ F) (J : Data ρ) (θ : F.Param) (w : Wing)
    (r L K : ℝ) := traceSlopeLaw J (inverseTable (oriented (F.atParam θ) w)) U w r L K (p.flow J r)

set_option maxHeartbeats 1600000 in
theorem SectionGeometry.meshes (g : SectionGeometry Ω G F U φ R H W c C A P Q B b K)
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (p : Rule ρ F)
    (hm : matched G F U φ R H p) :
    ∃ H₀ ∈ Ioc 0 H, ∃ M > (0:ℝ),
      ∀ J ∈ G, ∀ θ r h, rect R H₀ r h → ∀ w, ∀ L ∈ Icc U.Llo U.Lhi,
        let law := bridgeLaw U p J θ w r L K
        stableLaw law (overlapDistance U) (traceStability U K) ∧
        ∃ k u, MeshTrace (overlapDistance U) h ((M/r^2)^428) (meshGoal U p J θ w r L)
          law k u (meshValue p J θ w r L h u) ∧
          ∀ i < k, (u (i+1)-u i)*traceStability U K ≤ 1/2 := by
  obtain ⟨H',hs,E,Ep,est⟩ := g.estimate hΩ hn p hm
  obtain ⟨D,d1,Z,z0,jets⟩ := g.physical.jets hΩ hn
  obtain ⟨S,s1,tables⟩ := A06.family_bounds F
  obtain ⟨_,_,_,_,rule⟩ := hm
  have v := g.physical.valid
  have lo := v.2.2.2.1
  have hi := v.2.2.2.2.1
  have gb := v.2.2.1
  have kp := zero_lt_one.trans_le g.physical.field.bound_one
  have dp := zero_lt_one.trans_le d1
  have sp := zero_lt_one.trans_le s1
  let η := traceStability U K
  have η0 : 0 ≤ η := traceStability_nonneg v kp.le
  let M := 2+E+K+3*U.graphBound+U.driftHi+U.driftLo⁻¹+D+Z+S
  have mp : 0 < M := by unfold M; positivity
  let a := 1/(1+K+2*U.graphBound+2*U.driftHi*η)
  have ap : 0 < a := by unfold a; positivity
  refine ⟨min H' a,⟨lt_min hs.1 ap,(min_le_left ..).trans hs.2⟩,M,mp,?_⟩
  intro J hj θ r h hr w L hl
  have rp := hr.1.1
  have r1 := hr.1.2.trans g.sectionData.radius.2
  have hp := hr.2.1
  have hh : h ∈ Ioc 0 H' := ⟨hp,hr.2.2.trans (min_le_left ..)⟩
  have ht : h ∈ Ioc 0 H := ⟨hp,hh.2.trans hs.2⟩
  have sm := (le_div_iff₀ (by positivity : 0 < 1+K+2*U.graphBound+2*U.driftHi*η)).mp
    (hr.2.2.trans (min_le_right ..))
  have sm1 : h*(K+2*U.graphBound) ≤ 1 := by
    linarith only [sm,hp,mul_nonneg (mul_pos hp hi).le η0]
  have sm2 : U.driftHi*h*η ≤ 1/2 := by
    linarith only [sm,hp,mul_pos hp kp,mul_pos hp gb]
  obtain ⟨hf,_,ma,_⟩ := rule J hj θ r h ⟨hr.1,ht⟩
  obtain ⟨k,u,ee⟩ := (est J hj θ r h ⟨hr.1,hh⟩ w L hl).1
  have r2 : r^2 ≤ 1 := pow_le_one₀ rp.le r1
  have em : E/r ≤ M/r^2 := by
    rw [div_le_div_iff₀ rp (sq_pos_of_pos rp)]
    have e : E ≤ M := by unfold M; linarith only [kp,gb,hi,inv_pos.mpr lo,dp,z0,sp]
    nlinarith only [mul_le_mul_of_nonneg_right e rp.le,mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right rp.le r1) Ep.le]
  have mm : M ≤ M/r^2 := (le_div_iff₀ (sq_pos_of_pos rp)).mpr (mul_le_of_le_one_right mp.le r2)
  have two : 2 ≤ M/r^2 := le_trans (by unfold M; linarith only [Ep,kp,gb,hi,inv_pos.mpr lo,dp,z0,sp]) mm
  let scale : CellScale := ⟨M/r^2,h,two,hp,ht.2.trans g.sectionData.step.2⟩
  have room : ScaleRoom scale U r := by
    refine ⟨v,rp,r1,le_trans ?_ mm,?_,?_⟩
    · unfold M; linarith only [Ep,kp,gb,inv_pos.mpr lo,dp,z0,sp]
    · rw [mul_inv,← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (by unfold M; linarith only [Ep,kp,gb,hi,dp,z0,sp]) (sq_nonneg _)
    · exact div_le_div_of_nonneg_right (by unfold M; linarith only [Ep,kp,gb,hi,inv_pos.mpr lo,dp,z0,sp])
        (sq_nonneg _)
  have j : CellJets scale J U w r L K D Z := by
    refine ⟨jets J hj w r hr.1 r1 L hl,le_trans ?_ mm,le_trans ?_ mm,le_trans ?_ mm⟩ <;>
      unfold M <;> linarith only [Ep,kp,gb,hi,inv_pos.mpr lo,dp,z0,sp]
  have km : K+2*U.graphBound ≤ scale.M := le_trans
    (by unfold M; linarith only [Ep,gb,hi,inv_pos.mpr lo,dp,z0,sp]) mm
  have st : S ≤ scale.M := le_trans (by unfold M; linarith only [Ep,kp,gb,hi,inv_pos.mpr lo,dp,z0]) mm
  obtain ⟨row,inv,wt⟩ := tables θ
  have e := ee.mesh room j hf ma hl (fun i => (row i).trans st) (fun i => (inv i).trans st)
    (wt.trans st) Ep em km sm1
  refine ⟨traceSlopeLaw_stable v kp.le rp hf hl _ w,k,u,e,?_⟩
  intro i lt
  have width := (ee.chain.mesh i lt).2.trans (mul_le_of_le_one_right (mul_pos hi hp).le r2)
  exact (mul_le_mul_of_nonneg_right width η0).trans sm2


theorem ruleSection_wings (p : Rule ρ F) (J : Data ρ) (θ : F.Param)
    (r L h : ℝ) (rp : 0 < r) :
    ruleSection p J θ r L h/h^2 =
      dividedGap (p.flow J r) (p.map J θ r h) .repelling L h 0-
      dividedGap (p.flow J r) (p.map J θ r h) .attracting L h 0 := by
  simp only [ruleSection,detuningSplit,split,dividedGap,traceGap,traceY,mul_zero,
    mul_div_cancel_left₀ _ (sq_pos_of_pos rp).ne']
  ring

set_option maxHeartbeats 800000 in
/-- Only the original matching jets, graph admissions and field hypotheses
are used. The two steps vary independently on a fixed interval. -/
theorem SectionGeometry.two_steps (g : SectionGeometry Ω G F U φ R H W c C A P Q B b K)
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (p : Rule ρ F)
    (hm : matched G F U φ R H p) :
    ∃ H₀ ∈ Ioc 0 H, ∃ D > (0:ℝ), ∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ θ : F.Param,
      ∀ L ∈ Icc U.Llo U.Lhi, ∀ h ∈ Ioc 0 H₀, ∀ s ∈ Ioc 0 H₀,
      |ruleSection p J θ r L h/h^2-ruleSection p J θ r L s/s^2| ≤ (D/r^856)*(h+s) := by
  obtain ⟨H₀,hh,M,mp,data⟩ := g.meshes hΩ hn p hm
  let η := traceStability U K
  let T := overlapDistance U
  have v := g.physical.valid
  have kp := zero_le_one.trans g.physical.field.bound_one
  have η0 := traceStability_nonneg v kp
  have tp : 0 < T := by unfold T overlapDistance; have := v.1; positivity
  let D := Real.exp (2*η*T)*M^428*(1+T)
  have dp : 0 < D := by unfold D; positivity
  refine ⟨H₀,hh,2*D,by positivity,?_⟩
  intro J hj r hr θ L hl h ht s hs
  let d := fun h w => dividedGap (p.flow J r) (p.map J θ r h) w L h 0
  have wing (w : Wing) : |d h w-d s w| ≤ D/r^856*(h+s) := by
    obtain ⟨stable,k,u,m,small⟩ := data J hj θ r h ⟨hr,ht⟩ w L hl
    obtain ⟨_,l,y,n,_⟩ := data J hj θ r s ⟨hr,hs⟩ w L hl
    have rp := hr.1
    have e := m.compare n (by positivity) ht.1 hs.1 stable η0 small
    simp only [meshValue,m.start,n.start] at e
    refine e.trans_eq ?_
    change Real.exp (2*η*T)*((M/r^2)^428*(h+s)*(1+T)) = _
    rw [div_pow,← pow_mul]
    unfold D
    ring
  rw [ruleSection_wings p J θ r L h hr.1,ruleSection_wings p J θ r L s hr.1]
  change |d h .repelling-d h .attracting-(d s .repelling-d s .attracting)| ≤ _
  rw [show d h .repelling-d h .attracting-(d s .repelling-d s .attracting) =
    (d h .repelling-d s .repelling)-(d h .attracting-d s .attracting) by ring]
  exact ((abs_sub ..).trans (add_le_add (wing .repelling) (wing .attracting))).trans_eq (by ring)

theorem SectionGeometry.step_comparison (g : SectionGeometry Ω G F U φ R H W c C A P Q B b K)
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (p : Rule ρ F)
    (hm : matched G F U φ R H p) : sectionStepComparison G p W R H := by
  obtain ⟨H₀,hh,D,dp,law⟩ := g.two_steps hΩ hn p hm
  refine ⟨H₀,hh,D,dp,856,?_⟩
  intro J hj r hr θ L hl h ht s hs
  have cap : H₀*r^856 ≤ H₀ := mul_le_of_le_one_right hh.1.le
    (pow_le_one₀ hr.1.le (hr.2.trans g.sectionData.radius.2))
  exact law J hj r hr θ L (Ioo_subset_Icc_self (g.sectionData.window J hj r hr L hl))
    h ⟨ht.1,ht.2.trans cap⟩ s ⟨hs.1,hs.2.trans cap⟩

/-- All parameter conclusions for every matched rule on this geometry. -/
theorem SectionGeometry.all_rules (g : SectionGeometry Ω G F U φ R H W c C A P Q B b K)
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) :
    ∀ p, matched G F U φ R H p → ruleParameterLaw G p R H W c :=
  fun p hm => g.sectionData.rule_law p hm (g.step_comparison hΩ hn p hm)


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
