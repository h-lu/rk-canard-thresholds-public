module
public import RKPilot.GeneralTableau.MatchedCommonSecantContraction

/-! Sharpen the inverse-source estimate on the actual numerical
graph and retain C¹ regularity of that inverse. Both bounds refer
to the actual two-sided numerical inverse, not a reference base
flow or a replacement selector. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

theorem numerical_graph_lift_lip {S : Plane→ℝ} {L : ℝ} (L1 : 1≤L)
    (slope : ∀ z u, |S z-S u|≤L*‖z-u‖) (z u : Plane) :
    ‖((z,S z):State)-(u,S u)‖≤L*‖z-u‖ := by
  rw [norm_prod_le_iff,Real.norm_eq_abs]
  exact ⟨le_mul_of_one_le_left (norm_nonneg _) L1,slope z u⟩

/-- A sharp inverse-source bound: retain the near-identity factor
1−CL rather than replace it by the coarser inverse Lipschitz bound
2. This is necessary for a closing O(h) normal gap. -/
theorem numerical_inverse_sharp_bound {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane}
    {A C L : ℝ} (C0 : 0≤C) (L1 : 1≤L)
    (cap : ∀ z, |S z|≤A+1) (slope : ∀ z u, |S z-S u|≤L*‖z-u‖)
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (jet : ∀ p : State, |p.2|<A+2 → FiniteJetBound 1 C (fun q=>(P q).1-q.1) p) :
    ∀ z u, (1-C*L)*‖σ z-σ u‖≤‖z-u‖ := by
  let T := numericalGraphBase P S
  have lower (z u : Plane) : (1-C*L)*‖z-u‖≤‖T z-T u‖ := by
    have d := ambient_base_increment_lipschitz jet (z,S z) (u,S u) (cap z) (cap u)
    have b : ‖(T z-z)-(T u-u)‖≤(C*L)*‖z-u‖ := by
      calc _≤C*‖((z,S z):State)-(u,S u)‖ := d
        _≤C*(L*‖z-u‖) := mul_le_mul_of_nonneg_left (numerical_graph_lift_lip L1 slope z u) C0
        _=_ := by ring
    have eq : z-u=(T z-T u)-((T z-z)-(T u-u)) := by abel
    have e := norm_sub_le (T z-T u) ((T z-z)-(T u-u))
    rw [←eq] at e
    linarith only [e,b]
  intro z u
  have b := lower (σ z) (σ u)
  rw [show T (σ z)=z from right z,show T (σ u)=u from right u] at b
  exact b

set_option maxHeartbeats 1500000 in
/-- C¹ regularity of the actual inverse and aligned output. We
differentiate both inverse identities and use the continuous
derivative of the actual total input-base map. This avoids
assuming inverse regularity or a new local branch. -/
theorem numerical_aligned_C1 {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane}
    {A Cv : ℝ} (cap : ∀ z, |S z|≤A+1) (sr : ContDiff ℝ 1 S)
    (left : Function.LeftInverse σ (numericalGraphBase P S))
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (invLip : ∀ z u, ‖σ z-σ u‖≤2*‖z-u‖)
    (invDiff : ∀ z, DifferentiableAt ℝ σ z)
    (jet : ∀ p : State, |p.2|<A+2 → FiniteJetBound 1 Cv (fun q=>P q-q) p) :
    ContDiff ℝ 1 σ ∧ ContDiff ℝ 1 (numericalGraphHeight P S σ) := by
  let T := numericalGraphBase P S
  let V := fun z=>(P (z,S z)).2
  let lift := fun z=>(z,S z)
  have liftReg : ContDiff ℝ 1 lift := contDiff_id.prodMk sr
  have pReg (p : State) (hv : |p.2|<A+2) : ContDiffAt ℝ 1 P p := by
    have r := (jet p hv).regular.add (contDiffAt_id (x:=p))
    exact r.congr_of_eventuallyEq (Eventually.of_forall fun q=>show P q=P q-q+q by abel)
  have r (z : Plane) : ContDiffAt ℝ 1 P (lift z) :=
    pReg (lift z) ((cap z).trans_lt (by linarith))
  have treg : ContDiff ℝ 1 T := contDiff_iff_contDiffAt.mpr fun z=>(r z).fst.comp z liftReg.contDiffAt
  have vreg : ContDiff ℝ 1 V := contDiff_iff_contDiffAt.mpr fun z=>(r z).snd.comp z liftReg.contDiffAt
  have ilip : LipschitzWith 2 σ := LipschitzWith.of_dist_le_mul fun z u=>by
    rw [dist_eq_norm,dist_eq_norm]; exact invLip z u
  let J := fun z=>fderiv ℝ T (σ z)
  let I := fun z=>fderiv ℝ σ z
  have cj : Continuous J := (treg.continuous_fderiv (by decide)).comp ilip.continuous
  have ib (z : Plane) : ‖I z‖≤2 := norm_fderiv_le_of_lipschitz ℝ ilip
  have jt (z : Plane) : (I z).comp (J z)=ContinuousLinearMap.id ℝ Plane := by
    have dT := (treg.differentiable (by decide) (σ z)).hasFDerivAt
    have dσ : HasFDerivAt σ (I z) (T (σ z)) := by
      rw [show T (σ z)=z from right z]
      exact (invDiff z).hasFDerivAt
    have d := dσ.comp (σ z) dT
    have e : HasFDerivAt (σ ∘ T) (ContinuousLinearMap.id ℝ Plane) (σ z) :=
      (hasFDerivAt_id (σ z)).congr_of_eventuallyEq (Eventually.of_forall left)
    exact d.unique e
  have tj (z : Plane) : (J z).comp (I z)=ContinuousLinearMap.id ℝ Plane := by
    have dT := (treg.differentiable (by decide) (σ z)).hasFDerivAt
    have d := dT.comp z (invDiff z).hasFDerivAt
    have e : HasFDerivAt (T ∘ σ) (ContinuousLinearMap.id ℝ Plane) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq (Eventually.of_forall right)
    exact d.unique e
  have eq (z u : Plane) : I z-I u=(I z).comp ((J u-J z).comp (I u)) := by
    apply ContinuousLinearMap.ext
    intro v
    have a : J u (I u v)=v := congrArg (fun L : Plane→L[ℝ] Plane=>L v) (tj u)
    have b : I z (J z (I u v))=I u v :=
      congrArg (fun L : Plane→L[ℝ] Plane=>L (I u v)) (jt z)
    change I z v-I u v=I z (J u (I u v)-J z (I u v))
    rw [map_sub,a,b]
  have dif (z u : Plane) : ‖I z-I u‖≤4*‖J z-J u‖ := by
    rw [eq z u]
    calc _≤‖I z‖*‖(J u-J z).comp (I u)‖ := ContinuousLinearMap.opNorm_comp_le .. 
      _≤‖I z‖*(‖J u-J z‖*‖I u‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ..) (norm_nonneg _)
      _≤2*(‖J u-J z‖*2) := mul_le_mul (ib z)
        (mul_le_mul_of_nonneg_left (ib u) (norm_nonneg _)) (by positivity) zero_le_two
      _=4*‖J z-J u‖ := by rw [norm_sub_rev (J u)]; ring
  have cI : Continuous I := continuous_iff_continuousAt.mpr fun z=>Metric.continuousAt_iff.mpr (by
    intro ε ep
    obtain ⟨δ,δp,near⟩ := Metric.continuousAt_iff.mp (cj.continuousAt (x:=z)) (ε/4) (by positivity)
    refine ⟨δ,δp,fun {u} hu=>?_⟩
    have e := near hu
    rw [dist_eq_norm] at e
    rw [dist_eq_norm]
    exact (dif u z).trans_lt (by linarith only [e]))
  have σreg : ContDiff ℝ 1 σ := contDiff_one_iff_fderiv.mpr ⟨invDiff,cI⟩
  exact ⟨σreg,vreg.comp σreg⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
