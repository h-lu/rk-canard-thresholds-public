module
public import RKPilot.GeneralTableau.MatchedCommonNormalSlopeTransport
import all RKPilot.GeneralTableau.MatchedCommonCompletionField

/-! A nonempty invariant C¹ cone about the actual reference graph,
inside the *original* R12 strip and slope class. The relative value
budget is O(h²ν), by the R12 nonlinear secant and actual cubic
on-reference readback. The relative first state derivative budget
is O(h²), using the variable normal damping and cubic C¹ defect.
No higher derivatives or completeness of this C¹ cone are asserted. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

def RelativeFirstJetCone (Sf : Plane→ℝ) (ν h Av Aj : ℝ) (S : Plane→ℝ) : Prop :=
  ContDiff ℝ 1 S ∧ (∀ z, |S z-Sf z|≤Av*h^2*ν) ∧
    ∀ z, ‖fderiv ℝ (fun u=>S u-Sf u) z‖≤Aj*h^2

def NumericalFirstJetConeInvariance (P : State→State) (Sf : Plane→ℝ)
    (ν h Av Aj B D : ℝ) : Prop :=
  RelativeFirstJetCone Sf ν h Av Aj Sf ∧
    ∀ S : Plane→ℝ, RelativeFirstJetCone Sf ν h Av Aj S →
      (∀ z, (z,S z)∈normalStrip Sf) ∧
      (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) ∧
      ∃ σ : Plane→Plane,
        Function.LeftInverse σ (numericalGraphBase P S) ∧
        Function.RightInverse σ (numericalGraphBase P S) ∧
        ContDiff ℝ 1 σ ∧
        (∀ z u, (1-ν*D*h*(B+1))*‖σ z-σ u‖≤‖z-u‖) ∧
        RelativeFirstJetCone Sf ν h Av Aj (numericalGraphHeight P S σ)

theorem relative_first_jet_cone_reference {Sf : Plane→ℝ} {ν h Av Aj : ℝ}
    (ν0 : 0≤ν) (Av0 : 0≤Av) (Aj0 : 0≤Aj) (sr : ContDiff ℝ 1 Sf) :
    RelativeFirstJetCone Sf ν h Av Aj Sf := by
  refine ⟨sr,fun z=>?_,fun z=>?_⟩
  · rw [sub_self,abs_zero]
    positivity
  · rw [show (fun u=>Sf u-Sf u)=(fun _ : Plane=>(0:ℝ)) from funext fun _=>sub_self _,
      fderiv_const_apply,norm_zero]
    positivity

/-- The cone is a genuine sub-class of the original R12 test graphs;
its slope condition concerns the difference from the same reference. -/
theorem relative_first_jet_cone_test_class {Sf S : Plane→ℝ} {ν h Av Aj B : ℝ}
    (ref : boundedJointJet 6 B Sf) (vSmall : Av*h^2*ν≤1) (jSmall : Aj*h^2≤1)
    (cone : RelativeFirstJetCone Sf ν h Av Aj S) :
    (∀ z, (z,S z)∈normalStrip Sf) ∧ (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) ∧
      ∀ z u, |(S z-Sf z)-(S u-Sf u)|≤Aj*h^2*‖z-u‖ := by
  have sr : ContDiff ℝ 1 Sf := ref.1.of_le (by decide)
  have r : ContDiff ℝ 1 (fun u=>S u-Sf u) := cone.1.sub sr
  have relativeLip (z u : Plane) : |(S z-Sf z)-(S u-Sf u)|≤Aj*h^2*‖z-u‖ :=
    (convex_univ : Convex ℝ (univ:Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun p _=>r.differentiable (by decide) p) (fun p _=>cone.2.2 p) (mem_univ u) (mem_univ z)
  refine ⟨fun z=>(cone.2.1 z).trans vSmall,?_,relativeLip⟩
  intro z u
  have sd := (bounded_slope (by decide : (1:ℕ)≤6) ref).2 z u
  rw [show S z-S u=(S z-Sf z-(S u-Sf u))+(Sf z-Sf u) by ring]
  calc _≤|(S z-Sf z)-(S u-Sf u)|+|Sf z-Sf u| := abs_add_le ..
    _≤Aj*h^2*‖z-u‖+B*‖z-u‖ := add_le_add (relativeLip z u) sd
    _≤1*‖z-u‖+B*‖z-u‖ := add_le_add (mul_le_mul_of_nonneg_right jSmall (norm_nonneg _)) le_rfl
    _=_ := by ring

set_option maxHeartbeats 2500000 in
/-- True invariant first-jet cone on the actual common map. The value
part uses the actual fixed-target nonlinear secant, while the slope
part uses the separate variable-damping transport recurrence. -/
theorem numerical_relative_first_jet_cone {P : State→State} {Sf : Plane→ℝ}
    {w : Wing} {ν κ H K γ A B D Cd h Mc lam Av Aj Cref : ℝ}
    {χ : Plane→ℝ} {sat : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (Hp : 0<H) (hh : h∈Ioc 0 H)
    (B0 : 0≤B) (D0 : 0≤D) (Cd0 : 0≤Cd) (Mc0 : 0≤Mc) (lamp : 0<lam)
    (Av0 : 0≤Av) (Aj0 : 0≤Aj)
    (vSmall : Av*h^2*ν≤1) (jSmall : Aj*h^2≤1) (timeSmall : lam*h≤1)
    (radiusSmall : ν*D*(B+1)≤lam/8)
    (valueBudget : Cref≤lam*Av)
    (slopeBudget : 2*Mc*(B+1)*Av+((1+3*B)*Cd)*(B+1)≤lam*Aj/4)
    (ref : boundedJointJet 6 B Sf) (strip : ∀ z, |Sf z|≤A)
    (flow : AmbientTimeData w ν κ H K γ χ Sf sat g refg)
    (cj : boundedJointJet 5 Mc (completedNormalDamping w ν κ χ Sf))
    (clo : ∀ z, lam≤completedNormalDamping w ν κ χ Sf z)
    (pj : ∀ p : State, |p.2|<A+2 →
      FiniteJetBound 1 (D*h) (fun q=>P q-q) p ∧
      FiniteJetBound 1 (ν*D*h) (fun q=>(P q).1-q.1) p)
    (dj : ∀ p∈normalStrip Sf,
      FiniteJetBound 1 (Cd*h^3) (fun q=>P q-g q h) p ∧
      FiniteJetBound 1 (ν*Cd*h^3) (fun q=>(P q).1-(g q h).1) p)
    (inverse : ∀ S : Plane→ℝ, ContDiff ℝ 1 S →
      (∀ z, (z,S z)∈normalStrip Sf) → (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) →
      ∃ σ : Plane→Plane, Function.LeftInverse σ (numericalGraphBase P S) ∧
        Function.RightInverse σ (numericalGraphBase P S) ∧
        (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧ ∀ z, DifferentiableAt ℝ σ z)
    (sec : NumericalInterpolationSecant P Sf (B+1) (ν*D*h) (1-lam*h))
    (refValue : ∃ σf : Plane→Plane, Function.LeftInverse σf (numericalGraphBase P Sf) ∧
      Function.RightInverse σf (numericalGraphBase P Sf) ∧
      ∀ z, |numericalGraphHeight P Sf σf z-Sf z|≤Cref*h^3*ν) :
    NumericalFirstJetConeInvariance P Sf ν h Av Aj B D := by
  let L := B+1
  let E := Av*h^2*ν
  let J := Aj*h^2
  let N := (1+3*B)*Cd
  let β := 1-ν*D*h*L
  have h0 := hh.1.le
  have L1 : 1≤L := by dsimp [L]; linarith only [B0]
  have E0 : 0≤E := by positivity
  have J0 : 0≤J := by positivity
  have sfReg : ContDiff ℝ 1 Sf := ref.1.of_le (by decide)
  have sfCone := relative_first_jet_cone_reference (h:=h) ν0 Av0 Aj0 sfReg
  have sfTest := relative_first_jet_cone_test_class ref vSmall jSmall sfCone
  obtain ⟨σf,lf,_,vf⟩ := refValue
  have baseLoss : ν*D*h*L≤lam*h/8 := by
    have e := mul_le_mul_of_nonneg_right radiusSmall h0
    change ν*D*L*h≤lam/8*h at e
    nlinarith only [e]
  have βp : 0<β := by dsimp [β]; linarith only [baseLoss,timeSmall]
  have damp := exp_normal_gap (mul_nonneg lamp.le h0) timeSmall
  have slope : relativeSlopeBudget lam Mc L E J N h≤β*J := by
    unfold relativeSlopeBudget β E J
    have e1 := mul_le_mul_of_nonneg_right damp J0
    have e2 := mul_le_mul_of_nonneg_right ν1 (show 0≤2*Mc*L*Av*h^3 by positivity)
    have e3 := mul_le_mul_of_nonneg_right slopeBudget (pow_nonneg h0 3)
    have e4 := mul_le_mul_of_nonneg_right baseLoss J0
    have e5 : 0≤lam*Aj*h^3 := by positivity
    change Real.exp (-(lam*h))*(Aj*h^2)+2*Mc*h*L*(Av*h^2*ν)+N*h^3*L≤_
    change Real.exp (-(lam*h))*J≤(1-lam*h/2)*J at e1
    change (2*Mc*L*Av+N*L)*h^3≤lam*Aj/4*h^3 at e3
    nlinarith only [e1,e2,e3,e4,e5]
  refine ⟨sfCone,?_⟩
  intro S cone
  obtain ⟨ss,sl,rel⟩ := relative_first_jet_cone_test_class ref vSmall jSmall cone
  obtain ⟨σ,left,right,invLip,invDiff⟩ := inverse S cone.1 ss sl
  have transport := ambient_relative_slope_transport ν0 ν1 Hp ⟨h0,hh.2⟩ B0 D0 Cd0 Mc0 lamp.le L1 E0 J0
    βp ref strip flow cj clo cone.1 ss sl cone.2.1 rel left right invLip invDiff pj dj
  obtain ⟨iReg,oReg,base,_,dout⟩ := transport
  have cmp := numerical_secant_endpoint_contraction sec sfReg cone.1 sfTest.1 ss sfTest.2.1 sl cone.2.1 lf left
  have value (z : Plane) : |numericalGraphHeight P S σ z-Sf z|≤E := by
    let x := numericalGraphHeight P S σ z
    let y := numericalGraphHeight P Sf σf z
    have b : |x-Sf z|≤(1-lam*h)*E+Cref*h^3*ν := by
      rw [show x-Sf z=(x-y)+(y-Sf z) by ring]
      exact (abs_add_le ..).trans (add_le_add (cmp z) (vf z))
    have e := mul_le_mul_of_nonneg_right valueBudget (show 0≤h^3*ν by positivity)
    exact b.trans (by unfold E; nlinarith only [e])
  have deriv (z : Plane) : ‖fderiv ℝ (fun u=>numericalGraphHeight P S σ u-Sf u) z‖≤J :=
    le_of_mul_le_mul_left ((dout z).trans slope) βp
  exact ⟨ss,sl,σ,left,right,iReg,base,⟨oReg,value,deriv⟩⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
