module
public import RKPilot.GeneralTableau.DotMatchedCollarTrial
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open MatchedCollar AdmissionJets
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform}
  {φ : Data ρ → ℝ → ℝ} {γ M B ℓ r h R H : ℝ} {f m : Selection} {J : Data ρ}

/-- Both height identities are on the full closed collar of the selected graphs.
W is the trial height in divided coordinates. -/
def trialReadback (U : Uniform) (ψ : ℝ → ℝ) (f m : Selection) (V : Wing → Plane → ℝ)
    (γ M r h : ℝ) :=
  ∀ w, ∃ L P σ S W, TrialStep γ M h L r P σ S W ∧
    ∀ x ∈ collar U.δ w, ∀ l ∈ Icc U.Llo U.Lhi,
      m.m w x l = ψ x+r^2*S (x,l) ∧
      f.m w x l+h^2*r^4*V w (x,l) = ψ x+r^2*W (x,l)

theorem trial_readback_uniform (valid : U.valid) (gp : 0 < γ) (mp : 0 < M) :
    ∃ C > (0:ℝ), ∀ {ψ f m V r h}, trialReadback U ψ f m V γ M r h →
      0 < r → 0 < h → h ≤ 1 → ∀ w,
        jetBounds (fun x l => m.m w x l-f.m w x l-h^2*r^4*V w (x,l))
          (collar U.δ w) (Icc U.Llo U.Lhi) 3 1 (fun _ => C*h^3*r^4) := by
  obtain ⟨C,cp,bound⟩ := trial_error_uniform gp mp.le
  refine ⟨C,cp,?_⟩
  intro ψ f m V r h read rp hp h1 w
  obtain ⟨L,P,σ,S,W,tr,id⟩ := read w
  have jet := scale_joint (bound tr rp hp h1) (r^2)
  rw [abs_of_nonneg (sq_nonneg r),show r^2*(C*h^3*r^2)=C*h^3*r^4 by ring] at jet
  refine literal_mixed_bounds (n:=4) (by decide) (collar_uniqueDiff valid w)
    (uniqueDiffOn_Icc valid.2.1) ?_ jet
  rintro ⟨x,l⟩ hx
  obtain ⟨a,b⟩ := id x hx.1 l hx.2
  simp only [Function.uncurry_apply_pair,Pi.sub_apply]
  linarith only [a,b]

theorem enhance_budget {ψ : ℝ → ℝ} (e : enhanced U ψ J r M ℓ f) (rp : 0 < r) (mb : M ≤ B) :
    enhanced U ψ J r B ℓ f := by
  constructor
  · intro w
    obtain ⟨same,inside,a,b⟩ := e.1 w
    exact ⟨same,inside,jetBounds_mono a (fun _ _ => mul_le_mul_of_nonneg_right mb (sq_nonneg r)),
      jetBounds_mono b (fun _ _ => div_le_div_of_nonneg_right mb (by positivity))⟩
  · intro w
    obtain ⟨v,same,j,eq⟩ := e.2 w
    exact ⟨v,same,jetBounds_mono j (fun _ _ => div_le_div_of_nonneg_right mb (by positivity)),eq⟩

/-- A sufficient local construction problem. In particular V is fixed
before h, and the enhanced flow graph is fixed before both θ and h. -/
def trialSelections {ρ : Radii} (G : Set (Data ρ)) (F : Family) (U : Uniform)
    (φ : Data ρ → ℝ → ℝ) (R H : ℝ) : Prop :=
  ∃ γ > (0:ℝ), ∃ M > (0:ℝ), ∃ ℓ > (0:ℝ), ∀ J ∈ G, ∀ r ∈ Ioc 0 R,
    ∃ f, flowOK U (φ J) J r f ∧ enhanced U (φ J) J r M ℓ f ∧
      ∀ θ : F.Param, ∃ V : Wing → Plane → ℝ, (∀ w, boundedJointJet 4 M (V w)) ∧
        ∀ h ∈ Ioc 0 H, ∃ m, mapOK U (φ J) J (F.atParam θ) r h m ∧
          trialReadback U (φ J) f m V γ M r h

theorem matched_of_trial_selections (valid : U.valid) (h1 : H ≤ 1)
    (build : trialSelections G F U φ R H) : ∃ p, matched G F U φ R H p := by
  classical
  let : Inhabited Selection := ⟨⟨fun _ _ _ => 0,fun _ _ _ => 0⟩⟩
  obtain ⟨γ,gp,M,mp,ℓ,lp,ex⟩ := build
  obtain ⟨C,cp,bound⟩ := trial_readback_uniform valid gp mp
  choose! f flow enh sel using ex
  choose! V jet steps using sel
  choose! m maps trials using steps
  let p : Rule ρ F := ⟨f,fun J θ r h => m J r θ h,fun J θ r w x l => V J r θ w (x,l)⟩
  refine ⟨p,max M C,lt_max_of_lt_left mp,ℓ,lp,?_⟩
  intro J hj θ r h ht
  refine ⟨flow J hj r ht.1,enhance_budget (enh J hj r ht.1) ht.1.1 (le_max_left ..),
    maps J hj r ht.1 θ h ht.2,?_⟩
  intro w
  constructor
  · have j := literal_mixed_bounds (g:=p.collarJet J θ r w) (p:=3) (q:=1) (n:=4) (by decide)
      (collar_uniqueDiff valid w) (uniqueDiffOn_Icc valid.2.1)
      (by intro z _; rfl) (jet J hj r ht.1 θ w)
    exact jetBounds_mono j (fun _ _ => le_max_left ..)
  · have j := bound (trials J hj r ht.1 θ h ht.2) ht.1.1 ht.2.1 (ht.2.2.trans h1) w
    exact jetBounds_mono j (fun _ _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg ht.2.1.le _)) (pow_nonneg ht.1.1.le _))

theorem statement_of_trial_selections (build :
    ∀ Ω ρ : Radii, (∀ i, 0 < Ω i ∧ Ω i < ρ i) →
      ∀ G : Set (Data ρ), normalized G → ∀ F : Family,
        ∃ U φ R H W c C A P Q B b K, SectionGeometry Ω G F U φ R H W c C A P Q B b K ∧
          ∃ R' ∈ Ioc 0 R, ∃ H' ∈ Ioc 0 H, trialSelections G F U φ R' H') : Statement := by
  apply statement_of_matching_on_geometry
  intro Ω ρ hΩ G hn F
  obtain ⟨U,φ,R,H,W,c,C,A,P,Q,B,b,K,g,R',rr,H',hh,ex⟩ := build Ω ρ hΩ G hn F
  exact ⟨U,φ,R,H,W,c,C,A,P,Q,B,b,K,g,R',rr,H',hh,
    matched_of_trial_selections g.sectionData.valid (hh.2.trans g.sectionData.step.2) ex⟩

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
