module
public import RKPilot.GeneralTableau.MatchedCommonNumericalTangentIdentification

/-! Recover the exact original R13 differentiable cone on its fixed
graph. The recovered derivative is the continuous invariant tangent
section of the actual numerical map, not a derivative of a
reference-map iterate or a formal differentiation of a uniform limit. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction
open scoped Topology ContDiff BigOperators NNReal BoundedContinuousFunction
noncomputable section

def C1ClosedConeFixedGraphData (P : State→State) (Sf : Plane→ℝ)
    (ν h Av Aj B : ℝ) (S : Plane →ᵇ ℝ) (σ : Plane→Plane) : Prop :=
    S∈closedRelativeFirstJetCone Sf ν h Av Aj ∧
    RelativeClosedConeBounds Sf ν h Av Aj B S ∧
    RelativeFirstJetCone Sf ν h Av Aj S ∧
    Function.LeftInverse σ (numericalGraphBase P S) ∧
    Function.RightInverse σ (numericalGraphBase P S) ∧
    ContDiff ℝ 1 σ ∧
    (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧
    (∀ z, (P (z,S z)).2=S (P (z,S z)).1) ∧
    (∀ z, P (σ z,S (σ z))=(z,S z)) ∧
    numericalInvariantTangent P S (fderiv ℝ S) ∧
    (∀ Y : Plane →ᵇ ℝ, Y∈closedRelativeFirstJetCone Sf ν h Av Aj →
      (∀ z, (P (z,Y z)).2=Y (P (z,Y z)).1) → Y=S)

def NumericalC1ClosedConeFixedGraph (P : State→State) (Sf : Plane→ℝ)
    (ν h Av Aj B : ℝ) : Prop :=
  ∃ (S : Plane →ᵇ ℝ) (σ : Plane→Plane), C1ClosedConeFixedGraphData P Sf ν h Av Aj B S σ

set_option maxHeartbeats 2600000 in
/-- Regularity of the same Banach fixed graph. The absolute
auxiliary tangent cone only constructs a continuous tangent;
the sharp relative derivative bound is then recovered from the
closed relative Lipschitz inequality, without loss of constants. -/
theorem numerical_closed_cone_fixed_graph_c1 {P : State→State} {Sf : Plane→ℝ}
    {ν h Av Aj B D A Q m ℓ : ℝ} (ν0 : 0≤ν) (h0 : 0≤h) (D0 : 0≤D) (B0 : 0≤B)
    (Aj0 : 0≤Aj) (Q0 : 0≤Q) (Q1 : Q<1) (small : ν*D*h*(B+1)≤1/2)
    (m0 : 0≤m) (lB : B+1≤ℓ)
    (tcone : D*h+m*ℓ≤ℓ*(1-(ν*D*h)*(1+ℓ)))
    (tgap : m+(ν*D*h)*(1+ℓ)+ℓ*(ν*D*h)<1)
    (dgap : m+ℓ*(ν*D*h)<1-(ν*D*h)*(B+1))
    (sfReg : ContDiff ℝ 1 Sf) (sfBound : ∀ z, |Sf z|≤A)
    (cone : NumericalFirstJetConeInvariance P Sf ν h Av Aj B D)
    (sec : NumericalInterpolationSecant P Sf (B+1) (ν*D*h) Q)
    (jets : ∀ p : State, |p.2|<A+2 →
      FiniteJetBound 1 (D*h) (fun q=>P q-q) p ∧ FiniteJetBound 1 (ν*D*h) (fun q=>(P q).1-q.1) p)
    (vert : ∀ p∈normalStrip Sf, |(verticalColumn P p).2|≤m) :
    NumericalC1ClosedConeFixedGraph P Sf ν h Av Aj B := by
  obtain ⟨S,σ,Sm,Sb,left,right,lip,fixed,back,unique⟩ :=
    numerical_closed_cone_fixed_graph ν0 h0 D0 B0 Q0 Q1 small sfReg sfBound cone sec jets
  have k0 : 0≤ν*D*h := by positivity
  have L1 : 1≤B+1 := by linarith
  have l1 : 1≤ℓ := L1.trans lB
  have l0 : 0≤ℓ := zero_le_one.trans l1
  have ss := Sb.2.2.1
  have slope := Sb.2.2.2
  have cap (z : Plane) : |S z|≤A+1 := by
    have nb : |S z-Sf z|≤1 := ss z
    have e := abs_add_le (S z-Sf z) (Sf z)
    rw [sub_add_cancel] at e
    exact e.trans ((add_le_add nb (sfBound z)).trans_eq (add_comm _ _))
  have sl (z u : Plane) : |S z-S u|≤ℓ*‖z-u‖ :=
    (slope z u).trans (mul_le_mul_of_nonneg_right lB (norm_nonneg _))
  have ilip : LipschitzWith 2 σ := LipschitzWith.of_dist_le_mul fun z u=>by
    rw [dist_eq_norm,dist_eq_norm]; exact lip z u
  obtain ⟨Ht,Hc,Hb,Hlaw⟩ := numerical_tangent_section k0 m0 l0 tcone tgap S.continuous ilip.continuous ss cap left jets vert
  have hv (z : Plane) : |((z,S z):State).2|<A+2 := (cap z).trans_lt (by linarith)
  have regular (z : Plane) : DifferentiableAt ℝ P (z,S z) := by
    have j := ((jets (z,S z) (hv z)).1.regular.add (contDiffAt_id (x:=(z,S z))))
    have r : ContDiffAt ℝ 1 P (z,S z) :=
      j.congr_of_eventuallyEq (Eventually.of_forall fun q=>show P q=P q-q+q by abel)
    exact r.differentiableAt (by decide)
  have bc (z : Plane) : ‖(verticalColumn P (z,S z)).1‖≤ν*D*h :=
    numerical_vertical_base_column_bound (regular z) (jets (z,S z) (hv z)).2
  have lower := numerical_inverse_sharp_bound k0 L1 cap slope right (fun p hp=>(jets p hp).2)
  have der := numerical_hasFDerivAt_of_invariantTangent l1 k0 m0 dgap sl Hb fixed Hlaw regular bc
    (fun z=>vert (z,S z) (ss z)) ilip.continuous left right lower
  have eq : fderiv ℝ (S : Plane→ℝ)=Ht := funext fun z=>(der z).fderiv
  have c1 : ContDiff ℝ 1 (S : Plane→ℝ) := contDiff_one_iff_fderiv.mpr
    ⟨fun z=>(der z).differentiableAt,by rw [eq]; exact Hc⟩
  have jl : LipschitzWith ⟨Aj*h^2,mul_nonneg Aj0 (sq_nonneg h)⟩ (fun z=>S z-Sf z) :=
    LipschitzWith.of_dist_le_mul fun z u=>by
      rw [Real.dist_eq,dist_eq_norm]; exact Sb.2.1 z u
  have rc : RelativeFirstJetCone Sf ν h Av Aj S :=
    ⟨c1,Sb.1,fun _=>norm_fderiv_le_of_lipschitz ℝ jl⟩
  obtain ⟨_,_,τ,_,tr,τreg,_,_⟩ := cone.2 S rc
  have σreg : ContDiff ℝ 1 σ := numerical_inverse_unique left tr ▸ τreg
  exact ⟨S,σ,Sm,Sb,rc,left,right,σreg,lip,fixed,back,eq ▸ Hlaw,unique⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
