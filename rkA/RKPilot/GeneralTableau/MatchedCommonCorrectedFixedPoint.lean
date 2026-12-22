module
public import RKPilot.GeneralTableau.MatchedCommonCorrectionResidual

/-! Pass from the actual corrected residual to the error of the
already constructed R14 fixed graph. The corrected graph need
only be an admissible R12 test graph, not a member of the same
closed cone with its particular Av and Aj budgets. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction
open scoped Topology ContDiff BigOperators NNReal BoundedContinuousFunction
noncomputable section

set_option maxHeartbeats 1800000 in
/-- Contract the difference at the *fixed target*, using actual
inverse sources for both graphs. Division pays only the proved
strict gap λh; no division by the reference base speed occurs. -/
theorem numerical_corrected_fixed_graph_error {P : State→State} {Sf V : Plane→ℝ}
    {S : Plane →ᵇ ℝ} {σ τ : Plane→Plane} {ν h Av Aj B D M C lam : ℝ}
    (hp : 0<h) (lamp : 0<lam)
    (fixed : C1ClosedConeFixedGraphData P Sf ν h Av Aj B S σ)
    (sec : NumericalInterpolationSecant P Sf (B+1) (ν*D*h) (1-lam*h))
    (vr : ContDiff ℝ 1 (correctedReferenceGraph Sf V ν h))
    (vs : ∀ z, (z,correctedReferenceGraph Sf V ν h z)∈normalStrip Sf)
    (vl : ∀ z u, |correctedReferenceGraph Sf V ν h z-correctedReferenceGraph Sf V ν h u|≤(B+1)*‖z-u‖)
    (vb : ∀ z, |correctedReferenceGraph Sf V ν h z-Sf z|≤ν*h^2*M)
    (left : Function.LeftInverse τ (numericalGraphBase P (correctedReferenceGraph Sf V ν h)))
    (res : ∀ z, |numericalGraphHeight P (correctedReferenceGraph Sf V ν h) τ z-
      correctedReferenceGraph Sf V ν h z|≤C*h^4*ν) :
    ∀ z, |S z-correctedReferenceGraph Sf V ν h z|≤(C/lam)*h^3*ν := by
  let Y := correctedReferenceGraph Sf V ν h
  let Eset := range (fun z : Plane=>|S z-Y z|)
  let E := sSup Eset
  have ne : Eset.Nonempty := ⟨_,mem_range_self 0⟩
  have up : BddAbove Eset := by
    refine ⟨Av*h^2*ν+ν*h^2*M,?_⟩
    rintro x ⟨z,rfl⟩
    change |S z-Y z|≤_
    rw [show S z-Y z=(S z-Sf z)-(Y z-Sf z) by ring]
    exact (abs_sub ..).trans (add_le_add (fixed.2.1.1 z) (vb z))
  have diff (z : Plane) : |Y z-S z|≤E := by
    rw [abs_sub_comm]
    exact le_csSup up (mem_range_self z)
  have contract := numerical_secant_endpoint_contraction sec fixed.2.2.1.1 vr
    fixed.2.1.2.2.1 vs fixed.2.1.2.2.2 vl diff fixed.2.2.2.1 left
  have fheight (z : Plane) : numericalGraphHeight P S σ z=S z := by
    have law := fixed.2.2.2.2.2.2.2.2.1 z
    exact congrArg Prod.snd law
  have error (z : Plane) : |S z-Y z|≤(1-lam*h)*E+C*h^4*ν := by
    have t := contract z
    rw [fheight z,abs_sub_comm] at t
    exact (abs_sub_le _ (numericalGraphHeight P Y τ z) _).trans (add_le_add t (res z))
  have sup : E≤(1-lam*h)*E+C*h^4*ν := by
    apply csSup_le ne
    rintro x ⟨z,rfl⟩
    exact error z
  have gap : (lam*h)*E≤C*h^4*ν := by linarith only [sup]
  have eq : (lam*h)*((C/lam)*h^3*ν)=C*h^4*ν := by
    field_simp
  have bd : E≤(C/lam)*h^3*ν :=
    le_of_mul_le_mul_left (gap.trans_eq eq.symm) (mul_pos lamp hp)
  intro z
  exact (le_csSup up (mem_range_self z)).trans bd

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
