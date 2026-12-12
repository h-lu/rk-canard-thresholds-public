module
public import RKPilot.GeneralTableau.MatchedCommonClosedCone

/-! The exact fixed graph of the actual numerical transform on the
uniformly completed R13 cone. Both its value and relative slope
bounds survive the completion. No C¹ conclusion is inferred
merely from uniform convergence. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction
open scoped Topology ContDiff BigOperators NNReal BoundedContinuousFunction
noncomputable section

def NumericalClosedConeFixedGraph (P : State→State) (Sf : Plane→ℝ)
    (ν h Av Aj B : ℝ) : Prop :=
  ∃ (S : Plane →ᵇ ℝ) (σ : Plane→Plane),
    S∈closedRelativeFirstJetCone Sf ν h Av Aj ∧
    RelativeClosedConeBounds Sf ν h Av Aj B S ∧
    Function.LeftInverse σ (numericalGraphBase P S) ∧
    Function.RightInverse σ (numericalGraphBase P S) ∧
    (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧
    (∀ z, (P (z,S z)).2=S (P (z,S z)).1) ∧
    (∀ z, P (σ z,S (σ z))=(z,S z)) ∧
    ∀ Y : Plane →ᵇ ℝ, Y∈closedRelativeFirstJetCone Sf ν h Av Aj →
      (∀ z, (P (z,Y z)).2=Y (P (z,Y z)).1) → Y=S

/-- Banach fixed point on the genuine uniform closure. Both the
forward and predecessor invariance are the actual P identities. -/
theorem numerical_closed_cone_fixed_graph {P : State→State} {Sf : Plane→ℝ}
    {ν h Av Aj B D A Q : ℝ} (ν0 : 0≤ν) (h0 : 0≤h) (D0 : 0≤D) (B0 : 0≤B)
    (Q0 : 0≤Q) (Q1 : Q<1) (small : ν*D*h*(B+1)≤1/2)
    (sfReg : ContDiff ℝ 1 Sf) (sfBound : ∀ z, |Sf z|≤A)
    (cone : NumericalFirstJetConeInvariance P Sf ν h Av Aj B D)
    (sec : NumericalInterpolationSecant P Sf (B+1) (ν*D*h) Q)
    (jets : ∀ p : State, |p.2|<A+2 →
      FiniteJetBound 1 (D*h) (fun q=>P q-q) p ∧ FiniteJetBound 1 (ν*D*h) (fun q=>(P q).1-q.1) p) :
    NumericalClosedConeFixedGraph P Sf ν h Av Aj B := by
  classical
  let space := ↥(closedRelativeFirstJetCone Sf ν h Av Aj)
  let _ : CompleteSpace space := (closed_relative_first_jet_cone_complete Sf ν h Av Aj).completeSpace_coe
  obtain ⟨s,sm⟩ := closed_relative_first_jet_cone_nonempty sfReg sfBound cone
  let _ : Nonempty space := ⟨⟨s,sm⟩⟩
  obtain ⟨transform,σ,contract,inverse,image⟩ :=
    numerical_closed_cone_transform ν0 h0 D0 B0 Q0 Q1 small sfReg sfBound cone sec jets
  let S := contract.fixedPoint transform
  have fix : transform S=S := contract.fixedPoint_isFixedPt
  have read (z : Plane) : numericalGraphHeight P S.val (σ S) z=S.val z := by
    have e := congrArg (fun Y : space=>Y.val z) fix
    rw [image S z] at e
    exact e
  obtain ⟨left,right,lip⟩ := inverse S
  have fw (z : Plane) : (P (z,S.val z)).2=S.val (P (z,S.val z)).1 := by
    have e := read (numericalGraphBase P S.val z)
    unfold numericalGraphHeight at e
    rw [left z] at e
    exact e
  have back (z : Plane) : P (σ S z,S.val (σ S z))=(z,S.val z) := by
    apply Prod.ext
    · exact right z
    · exact read z
  refine ⟨S.val,σ S,S.property,closed_relative_first_jet_cone_bounds sfReg cone S.property,left,right,lip,fw,back,?_⟩
  intro Y hy law
  let y : space := ⟨Y,hy⟩
  have yfix : transform y=y := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro z
    rw [image y z]
    change (P (σ y z,Y (σ y z))).2=Y z
    rw [law (σ y z),show (P (σ y z,Y (σ y z))).1=z from (inverse y).2.1 z]
  exact congrArg Subtype.val (contract.fixedPoint_unique yfix)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
