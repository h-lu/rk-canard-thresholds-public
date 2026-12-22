module
public import RKPilot.GeneralTableau.IndependentWingDisplacement

/-! A scope check for the remaining existence obligation. Inner values
and all the certified within-inner jets cannot constrain an arbitrary
extension up to the incoming collar. This example is deliberately
not an admitted graph and is not a counterexample to the manuscript. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.IndependentWings
open Set Metric Physical FlowLimit NumericRoot OverlapOrbit CoupledTransport.SelectedWing
open scoped ContDiff
noncomputable section

theorem inner_flow_congr {ρ : Radii} {J : Data ρ} {φ : ℝ→ℝ} {U : Uniform}
    {w : Wing} {d r K B Bll : ℝ} {Y Z : Plane→ℝ}
    (g : InnerFlowWing J φ U w d r K B Bll Y)
    (same : EqOn Z Y (innerDomain U r)) (valid : U.valid) (rp : 0<r) :
    InnerFlowWing J φ U w d r K B Bll Z := by
  let I := innerDomain U r
  have dy (p : Plane) (hp : p∈I) : fderivWithin ℝ Z I p=fderivWithin ℝ Y I p :=
    fderivWithin_congr same (same hp)
  have point (p : Plane) (hp : p∈I) : innerPoint w r Z p=innerPoint w r Y p := by
    unfold innerPoint; rw [same hp]
  have centered : EqOn (centeredHeight J φ w r Z) (centeredHeight J φ w r Y) I := by
    intro p hp; unfold centeredHeight; rw [same hp]
  have dc (p : Plane) (hp : p∈I) :
      fderivWithin ℝ (centeredHeight J φ w r Z) I p=fderivWithin ℝ (centeredHeight J φ w r Y) I p :=
    fderivWithin_congr centered (centered hp)
  have sec (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) : (0,L)∈I :=
    ⟨⟨le_rfl,(div_pos valid.1 (by positivity)).le⟩,hl⟩
  refine ⟨g.regular.congr same,?_,?_,g.centered_regular.congr centered,?_,?_,?_⟩
  · intro p hp
    rw [point p hp]; exact g.room p hp
  · intro p hp
    dsimp only
    rw [point p hp,dy p hp]; exact g.tangent p hp
  · intro p hp q hq
    dsimp only
    rw [dc p hp,dc q hq]; exact g.centered_lip p hp q hq
  · intro L hl
    rw [dy _ (sec L hl)]; exact g.section_bound L hl
  · intro l hl L hL
    dsimp only
    rw [dy _ (sec l hl),dy _ (sec L hL)]; exact g.section_lip l hl L hL

/-- Even the full selected InnerFlowWing certificate and the exact
split function allow an extension which violates full admission.
The modified ordinate is outside the stage ball at the repelling
side section x=δ, which is beyond the certified inner half-bridge.
This does not assert that the parent's chosen extension is bad. -/
theorem same_inner_trace_not_full_admission {ρ : Radii} {J : Data ρ} {φ : ℝ→ℝ} {U : Uniform}
    {d r K B Bll : ℝ} {Y : Wing→Plane→ℝ}
    (valid : U.valid) (region : U.stageRegion=ball 0 d) (_dp : 0<d) (rp : 0<r)
    (g : ∀ w, InnerFlowWing J φ U w d r K B Bll (Y w)) :
    ∃ Z : Wing→Plane→ℝ,
      (∀ w, EqOn (Z w) (Y w) (innerDomain U r)) ∧
      (∀ w, InnerFlowWing J φ U w d r K B Bll (Z w)) ∧
      split (innerFlowReading r Z) r=split (innerFlowReading r Y) r ∧
      ¬ flowOK U φ J r (innerFlowReading r Z) := by
  classical
  let Z := fun (w : Wing) (p : Plane) => if p.1∈innerInterval U r then Y w p else d+1
  have zero : (0:ℝ)∈innerInterval U r := ⟨le_rfl,(div_pos valid.1 (by positivity)).le⟩
  have eq (w : Wing) : EqOn (Z w) (Y w) (innerDomain U r) := by
    intro p hp
    exact ite_eq_left hp.1
  refine ⟨Z,eq,fun w => inner_flow_congr (g w) (eq w) valid rp,?_,?_⟩
  · funext lam
    simp only [split,innerFlowReading,mul_zero,zero_div,Z,ite_eq_left zero]
  · intro ad
    have hx : U.δ∈bridge U.δ .repelling := ⟨valid.1.le,le_rfl⟩
    have hl : U.Llo∈Icc U.Llo U.Lhi := ⟨le_rfl,valid.2.1.le⟩
    have bad : U.δ/r∉innerInterval U r := by
      intro h
      have a := (le_div_iff₀ (by positivity : 0<2*r)).mp h.2
      have q : (U.δ/r)*(2*r)=2*U.δ := by field_simp [rp.ne']
      linarith only [a,q,valid.1]
    have room := admitted_point_room ad.1 valid region .repelling (Or.inr hx) hl
    rw [paste_on_bridge ad.1 .repelling hx hl] at room
    change ‖(U.δ,Z .repelling (outward Wing.repelling*U.δ/r,U.Llo))‖≤d at room
    simp only [outward,one_mul,Z,ite_eq_right bad] at room
    have e := (norm_snd_le ((U.δ,d+1):Plane)).trans room
    change |d+1|≤d at e
    linarith only [e,le_abs_self (d+1)]

/-- Outstanding nonemptiness obligation for the same uniform geometry
and independently positive rectangle used in the universal law.
This is a specification, not an inhabited theorem or an assumption
of uniform_displacement_of_independent_admissions. -/
def FullAdmissionNonempty {ρ : Radii} (G : Set (Data ρ)) (F : Family)
    (U : Uniform) (φ : Data ρ→ℝ→ℝ) (R H : ℝ) : Prop :=
  (∀ J∈G, ∀ r∈Ioc 0 R, ∃ f, flowOK U (φ J) J r f) ∧
  (∀ J∈G, ∀ θ : F.Param, ∀ r∈Ioc 0 R, ∀ h∈Ioc 0 H,
    ∃ m, mapOK U (φ J) J (F.atParam θ) r h m)

end
end RKPilot.SmallStep.CompactFold.IndependentWings
