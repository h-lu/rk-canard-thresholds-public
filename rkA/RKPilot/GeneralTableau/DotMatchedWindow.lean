module
public import RKPilot.GeneralTableau.DotMatchedSectionRoots
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

/-- Canonical readback of the unique physical zero of an admitted
selection. The fallback is unused on the admitted rectangle. -/
def physicalZero {ρ : Radii} (J : Data ρ) (S : Selection) (r W : ℝ) : ℝ :=
  by classical exact if e : ∃ l, root J S r W l then e.choose else 0

theorem simple_readback {ρ : Radii} {J : Data ρ} {S : Selection} {r W c : ℝ}
    (e : ∃ l, simple J S r W c l) : simple J S r W c (physicalZero J S r W) := by
  obtain ⟨l,h⟩ := e
  have ex : ∃ x, root J S r W x := ⟨l,h.1⟩
  unfold physicalZero
  rw [dite_eq_left ex,h.2.2 _ ex.choose_spec]
  exact h

def sectionSlope {ρ : Radii} (J : Data ρ) (s : Selection) (r W : ℝ) :=
  deriv (detuningSplit s r) (physicalZero J s r W/r^2)

def correctedHeight {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) (f m : Selection)
    (r W h L : ℝ) :=
  detuningSplit m r L-detuningSplit f r L+sectionSlope J f r W*coefficient J T*(h*r)^2

/-- The uniform geometry and estimates actually supplied by the signed
common section. All later reads use the roots of these same selections. -/
structure SectionData {ρ : Radii} (G : Set (Data ρ)) (F : Family)
    (U : Uniform) (φ : Data ρ → ℝ → ℝ) (R H W c κ A P Q B : ℝ) : Prop where
  valid : U.valid
  radius : R ∈ Ioc 0 1
  step : H ∈ Ioc 0 1
  lower : 0 < c
  decay : 0 < κ
  constants : 0 < A ∧ 0 < P ∧ 0 < Q ∧ 0 < B
  width : 2*R ≤ W
  small : 4*A*R ≤ c
  window : ∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ W*r → L ∈ Ioo U.Llo U.Lhi
  coef : ∀ J ∈ G, ∀ θ, |coefficient J (F.atParam θ)| ≤ B
  flow : ∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ f, flowOK U (φ J) J r f →
    simple J f r W c (physicalZero J f r W) ∧
    ∀ L, |L-center J| ≤ W*r → |deriv (detuningSplit f r) L-r^3*slopeCoefficient J| ≤ A*r^4
  pair : ∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ f, flowOK U (φ J) J r f →
    ∀ θ : F.Param, ∀ h ∈ Ioc 0 H, ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
    simple J m r W c (physicalZero J m r W) ∧
      let E := correctedHeight J (F.atParam θ) f m r W h
      ∀ L, |L-center J| ≤ W*r → |E L| ≤ P*h^2*r^6+Q*Real.exp (-κ/r^2) ∧
        DifferentiableAt ℝ E L ∧
        ∀ x, |x-center J| ≤ W*r → |deriv E L-deriv E x| ≤ 4*U.graphBound*|L-x|

variable {ρ : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
  {R H W c κ A P Q B : ℝ} {J : Data ρ} {r h : ℝ} {θ : F.Param} {f m : Selection}

theorem SectionData.read (g : SectionData G F U φ R H W c κ A P Q B)
    (hj : J ∈ G) (hr : r ∈ Ioc 0 R) (ht : h ∈ Ioc 0 H)
    (hf : flowOK U (φ J) J r f) (hm : mapOK U (φ J) J (F.atParam θ) r h m) :
    let u := physicalZero J f r W/r^2
    let v := physicalZero J m r W/r^2
    let n := sectionSlope J f r W
    let x := physicalZero J m r W-physicalZero J f r W
    let e := correctedHeight J (F.atParam θ) f m r W h v
    c*r^3 ≤ n ∧ x = r^2*(v-u) ∧
    ∃ b, c*r^3/2 ≤ b ∧ |b-n| ≤ 2*A*r^4 ∧ |b-n| ≤ 2*U.graphBound*|v-u| ∧
      b*x = n*coefficient J (F.atParam θ)*h^2*r^4-r^2*e := by
  intro u v n x e
  obtain ⟨sf,sl⟩ := g.flow J hj r hr f hf
  have sm := (g.pair J hj r hr f hf θ h ht m hm).1
  have small := (mul_le_mul_of_nonneg_left hr.2
    (show 0 ≤ 4*A by have := g.constants.1; positivity)).trans g.small
  obtain ⟨b,low,near,chord,eq⟩ := flow_root_secant g.valid hr.1 g.lower small hf sf
    (g.window J hj r hr) sl (v:=v) sm.1.1
  have diff : x = r^2*(v-u) := by unfold x u v; field_simp [hr.1.ne']
  have zero : detuningSplit m r v = 0 := by
    unfold detuningSplit v
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hr.1).ne']
    exact sm.1.2
  refine ⟨(simple_detuning_slope hr.1 g.lower sf).2,diff,b,low,near,chord,?_⟩
  change detuningSplit f r v = b*(v-u) at eq
  unfold e correctedHeight n
  rw [diff,zero,eq]
  ring

/-- Above every prescribed polynomial step scale the coefficient is
uniform for *arbitrary* admissions, with no use of a matching condition. -/
theorem SectionData.above_power (g : SectionData G F U φ R H W c κ A P Q B)
    {a : ℝ} (ap : 0 < a) (N : ℕ) :
    ∃ D > (0:ℝ), ∀ J ∈ G, ∀ θ : F.Param, ∀ r h, rect R H r h → a*r^N ≤ h →
      ∀ f, flowOK U (φ J) J r f → ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
        let x := physicalZero J m r W-physicalZero J f r W
        |x/(h^2*r^4)-coefficient J (F.atParam θ)| ≤ D*r := by
  obtain ⟨S,Sp,high⟩ := section_above_power ap g.decay N
  obtain ⟨Ap,Pp,Qp,Bp⟩ := g.constants
  have cp := g.lower
  refine ⟨2*(2*A*B+(P+Q*S))/c,by positivity,?_⟩
  intro J hj θ r h ht lb f hf m hm x
  obtain ⟨_,_,b,low,gap,_,id⟩ := g.read hj ht.1 ht.2 hf hm
  obtain ⟨sm,val⟩ := g.pair J hj r ht.1 f hf θ h ht.2 m hm
  have est := (val _ sm.1.1).1
  have v := est.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (high r ⟨ht.1.1,ht.1.2.trans g.radius.2⟩ h lb) Qp.le))
  rw [show P*h^2*r^6+Q*(S*h^2*r^6)=(P+Q*S)*h^2*r^6 by ring] at v
  have e := matched_root_first ht.1.1 cp (g.coef J hj θ) low gap v id
  have rp := ht.1.1
  have hp := ht.2.1
  have pos : 0 < h^2*r^4 := by positivity
  rw [show x/(h^2*r^4)-coefficient J (F.atParam θ) =
      (x-coefficient J (F.atParam θ)*h^2*r^4)/(h^2*r^4) by field_simp [pos.ne'],
    abs_div,abs_of_pos pos,div_le_iff₀ pos]
  exact e.trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
