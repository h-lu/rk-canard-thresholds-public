module
public import RKPilot.GeneralTableau.DotMatchedParameterLaw
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

/-- The last three conclusions of Statement with the original order
of choices and with tail exponent one. -/
def ruleParameterLaw {ρ : Radii} {F : Family} (G : Set (Data ρ)) (p : Rule ρ F)
    (r₀ h₀ CW c : ℝ) : Prop :=
      ∃ R ∈ Ioc 0 r₀, ∃ H ∈ Ioc 0 h₀, ∃ Cₚ > (0:ℝ),
      ∃ lamf : Data ρ → ℝ → ℝ, ∃ lamm : Data ρ → F.Param → ℝ → ℝ → ℝ,
      (∀ J ∈ G, ∀ θ r h, rect R H r h →
        simple J (p.flow J r) r CW c (lamf J r) ∧ simple J (p.map J θ r h) r CW c (lamm J θ r h) ∧
        |lamm J θ r h-lamf J r-coefficient J (F.atParam θ)*h^2*r^4| ≤
          Cₚ*h^2*r^4*(r+h*r+tail 1 c r)) ∧
      (∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ J ∈ G, ∀ θ r h, rect R H r h → r < δ →
        |(lamm J θ r h-lamf J r)/(h^2*r^4)-coefficient J (F.atParam θ)| < ε) ∧
      ∀ r ∈ Ioc 0 R, ∃ hStar ∈ Ioc 0 H, ∃ Cᵣ > (0:ℝ), ∃ κ : Data ρ → F.Param → ℝ,
        ∀ J ∈ G, ∀ θ, |κ J θ-coefficient J (F.atParam θ)*r^4| ≤ Cₚ*(r^5+tail 1 c r) ∧
        ∀ h ∈ Ioc 0 hStar, |lamm J θ r h-lamf J r-h^2*κ J θ| ≤ Cᵣ*h^3


theorem SectionData.rule_law {ρ : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform}
    {φ : Data ρ → ℝ → ℝ} {R H W c κ A P Q B : ℝ}
    (g : SectionData G F U φ R H W c κ A P Q B)
    (p : Rule ρ F) (hp : matched G F U φ R H p) (steps : sectionStepComparison G p W R H) :
    ruleParameterLaw G p R H W c := by
  classical
  obtain ⟨M,Mp,a,ha,N,cost,pos,est⟩ := g.parameter_estimates p hp steps
  let lf := fun (J : Data ρ) (r : ℝ) => physicalZero J (p.flow J r) r W
  let lm := fun (J : Data ρ) (θ : F.Param) (r h : ℝ) => physicalZero J (p.map J θ r h) r W
  refine ⟨R,⟨g.radius.1,le_rfl⟩,H,⟨g.step.1,le_rfl⟩,M,Mp,lf,lm,?_,?_,?_⟩
  · intro J hj θ r h rect'
    obtain ⟨_,sf,_,map⟩ := est r rect'.1 J hj θ
    obtain ⟨sm,val,_⟩ := map h rect'.2
    have rp := rect'.1.1
    have ht := rect'.2.1
    have tail0 : 0 ≤ tail 1 c r := by unfold tail; positivity
    refine ⟨sf,sm,val.trans ?_⟩
    rw [show M*h^2*r^5=M*h^2*r^4*r by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [tail0,mul_pos ht rp]) (by positivity)
  · intro ε ep
    refine ⟨ε/M,by positivity,?_⟩
    intro J hj θ r h rect' small
    obtain ⟨_,_,_,map⟩ := est r rect'.1 J hj θ
    have val := (map h rect'.2).2.1
    have rp := rect'.1.1
    have ht := rect'.2.1
    have pp : 0 < h^2*r^4 := by positivity
    rw [show (lm J θ r h-lf J r)/(h^2*r^4)-coefficient J (F.atParam θ) =
      (lm J θ r h-lf J r-coefficient J (F.atParam θ)*h^2*r^4)/(h^2*r^4) by field_simp [pp.ne'],
      abs_div,abs_of_pos pp,div_lt_iff₀ pp]
    exact val.trans_lt ((show M*h^2*r^5=r*M*(h^2*r^4) by ring).trans_lt
      (mul_lt_mul_of_pos_right ((lt_div_iff₀ Mp).mp small) pp))
  intro r hr
  have rp := hr.1
  have r1 := hr.2.trans g.radius.2
  have test : a*r^N ∈ Ioc 0 H := ⟨mul_pos ha.1 (pow_pos rp N),
    (mul_le_of_le_one_right ha.1.le (pow_le_one₀ rp.le r1)).trans ha.2⟩
  choose! k cert using est r hr
  refine ⟨_,test,_,pos r rp,k,?_⟩
  intro J hj θ
  obtain ⟨_,near,all⟩ := cert J hj θ
  refine ⟨near.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) Mp.le),?_⟩
  · unfold tail; positivity
  intro h hh
  exact (all h ⟨hh.1,hh.2.trans test.2⟩).2.2 hh.2

/-- The independently admitted law already gives a uniform signed
quotient down to an exponentially small step, on the same geometry.
The lower bound on h is essential to this particular estimate. -/
theorem independentLaw.exp_scale {ρ : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform}
    {φ : Data ρ → ℝ → ℝ} {R H W c C : ℝ}
    (law : independentLaw G F U φ R H W c C) (cp : 0 < c) (Cp : 0 < C)
    (r1 : R ≤ 1) (h1 : H ≤ 1) :
    ∃ D > (0:ℝ), ∀ J ∈ G, ∀ θ r h, rect R H r h → Real.exp (-(c/4)/r^2) ≤ h →
      ∀ f, flowOK U (φ J) J r f → ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
        let x := physicalZero J m r W-physicalZero J f r W
        |x/(h^2*r^4)-coefficient J (F.atParam θ)| ≤ D*r := by
  let S := ((3:ℕ).factorial:ℝ)/(c/2)^3
  have sp : 0 < S := by unfold S; positivity
  refine ⟨C*(2+S),by positivity,?_⟩
  intro J hj θ r h ht lb f hf m hm x
  obtain ⟨lf,lm,sf,sm,err⟩ := (law J hj θ r h ht).2.2 f hf m hm
  have same : x = lm-lf := congrArg₂ (·-·)
    (sm.2.2 _ (simple_readback ⟨lm,sm⟩).1) (sf.2.2 _ (simple_readback ⟨lf,sf⟩).1)
  have rp := ht.1.1
  have hp := ht.2.1
  have pp : 0 < h^2*r^4 := by positivity
  have tail₀ : tail 1 (c/2) r ≤ S*r^5 := by
    have e := DotUniformRoot.gaussian_tail_le_power (M:=1) (k:=5) (n:=3)
      (half_pos cp) rp (ht.1.2.trans r1) (by norm_num)
    simpa only [S,zpow_ofNat] using e
  have sub : tail 1 c r ≤ h^2*(S*r^5) := by
    rw [show tail 1 c r = Real.exp (-(c/4)/r^2)^2*tail 1 (c/2) r by
      unfold tail
      rw [sq (Real.exp (-(c/4)/r^2)),mul_left_comm _ (r^(-(1:ℤ))),← Real.exp_add,← Real.exp_add]
      congr 2
      ring]
    exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le lb 2) tail₀
      (by unfold tail; positivity) (sq_nonneg _)
  rw [same,show (lm-lf)/(h^2*r^4)-coefficient J (F.atParam θ) =
      (lm-lf-coefficient J (F.atParam θ)*h^2*r^4)/(h^2*r^4) by field_simp [pp.ne'],
    abs_div,abs_of_pos pp,div_le_iff₀ pp]
  have room := mul_le_of_le_one_left (by positivity : 0 ≤ h^2*r^5) (ht.2.2.trans h1)
  refine err.trans ?_
  rw [show C*(2+S)*r*(h^2*r^4)=C*(h^2*r^5+h^2*r^5+h^2*(S*r^5)) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add (by linarith only [room]) sub) Cp.le

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
