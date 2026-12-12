module
public import RKPilot.GeneralTableau.MatchedCommonClosedConeFixedPoint
import all RKPilot.GeneralTableau.GraphTangent

/-! The continuous tangent section over the actual closed-cone fixed
graph. The earlier generic column/update algebra is applied to
derivatives of the literal common map at the actual inverse source.
No product-coordinate diffeomorphism or reference transport is
assumed for that map. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction
open scoped Topology ContDiff BigOperators NNReal BoundedContinuousFunction
noncomputable section

def numericalInvariantTangent (P : State→State) (S : Plane→ℝ) (H : Plane→Plane→L[ℝ] ℝ) : Prop :=
  ∀ z, (fderiv ℝ (fun p=>(P p).2) (z,S z)).comp (graphPlane (H z)) =
    (H (numericalGraphBase P S z)).comp
      ((fderiv ℝ (fun p=>(P p).1) (z,S z)).comp (graphPlane (H z)))

private theorem numerical_tangent_columns {P : State→State} {p : State} {b k m : ℝ}
    (j : FiniteJetBound 1 b (fun q=>P q-q) p)
    (bj : FiniteJetBound 1 k (fun q=>(P q).1-q.1) p)
    (m0 : 0≤m) (vert : |(verticalColumn P p).2|≤m) :
    GraphTangent.Columns (fderiv ℝ (fun q=>(P q).1-q.1) p) k k ∧
      GraphTangent.Columns (fderiv ℝ (fun q=>(P q).2) p) b m := by
  let U := fderiv ℝ (fun q=>(P q).1-q.1) p
  let V := fderiv ℝ (fun q=>(P q).2) p
  let X := ContinuousLinearMap.inl ℝ Plane ℝ
  let Y := ContinuousLinearMap.inr ℝ Plane ℝ
  have k0 := (norm_nonneg _).trans bj.value
  have b0 := (norm_nonneg _).trans j.value
  have u : ‖U‖≤k := by rw [←norm_iteratedFDeriv_one]; exact bj.bound 1 le_rfl
  have x1 : ‖X‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z=>by
    rw [one_mul]
    change max ‖z‖ ‖(0:ℝ)‖≤‖z‖
    rw [norm_zero,max_eq_left (norm_nonneg _)]
  have y1 : ‖Y‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v=>by
    rw [one_mul]
    change max ‖(0:Plane)‖ ‖v‖≤‖v‖
    rw [norm_zero,max_eq_right (norm_nonneg _)]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact (ContinuousLinearMap.opNorm_comp_le U X).trans
      ((mul_le_mul u x1 (norm_nonneg _) k0).trans_eq (mul_one _))
  · exact (ContinuousLinearMap.opNorm_comp_le U Y).trans
      ((mul_le_mul u y1 (norm_nonneg _) k0).trans_eq (mul_one _))
  · have pr : ContDiffAt ℝ 1 P p := (j.regular.add (contDiffAt_id (x:=p))).congr_of_eventuallyEq
      (Eventually.of_forall fun z=>show P z=P z-z+z by abel)
    let W := fderiv ℝ (fun q=>(P q).2-q.2) p
    have jv := firstJet_snd j
    have wb : ‖W‖≤b := by
      rw [←norm_iteratedFDeriv_one]
      exact jv.bound 1 le_rfl
    have t : HasFDerivAt (fun q=>(P q).2-q.2) (V-ContinuousLinearMap.snd ℝ Plane ℝ) p :=
      (pr.snd.differentiableAt (by decide)).hasFDerivAt.fun_sub hasFDerivAt_snd
    have W_eq : W=V-ContinuousLinearMap.snd ℝ Plane ℝ := t.fderiv
    have eq : V.comp X=W.comp X := by
      rw [W_eq]
      apply ContinuousLinearMap.ext
      intro z
      change V (z,0)=V (z,0)-0
      rw [sub_zero]
    change ‖V.comp X‖≤b
    rw [eq]
    exact (ContinuousLinearMap.opNorm_comp_le W X).trans
      ((mul_le_mul wb x1 (norm_nonneg _) b0).trans_eq (mul_one _))
  · have pr : ContDiffAt ℝ 1 P p := (j.regular.add (contDiffAt_id (x:=p))).congr_of_eventuallyEq
      (Eventually.of_forall fun z=>show P z=P z-z+z by abel)
    have eq : V=(ContinuousLinearMap.snd ℝ Plane ℝ).comp (fderiv ℝ P p) :=
      (pr.differentiableAt (by decide)).hasFDerivAt.snd.fderiv
    have vunit : |V verticalUnit|≤m := by rw [eq]; exact vert
    apply ContinuousLinearMap.opNorm_le_bound _ m0
    intro t
    change ‖V ((0:Plane),t)‖≤m*‖t‖
    rw [show (((0:Plane),t):State)=t • verticalUnit by
      apply Prod.ext
      · change (0:Plane)=t • (0:Plane)
        rw [smul_zero]
      · change t=t*1
        rw [mul_one],
      map_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left vunit (abs_nonneg t)).trans_eq (mul_comm _ _)

set_option maxHeartbeats 2400000 in
/-- Solve the actual tangent-plane equation over a fixed continuous
graph by contraction on bounded continuous slope sections.
All derivative rows are sampled at the actual numerical source. -/
theorem numerical_tangent_section {P : State→State} {Sf S : Plane→ℝ} {σ : Plane→Plane}
    {A b k m ℓ : ℝ} (k0 : 0≤k) (m0 : 0≤m) (lp : 0≤ℓ)
    (cone : b+m*ℓ≤ℓ*(1-k*(1+ℓ))) (gap : m+k*(1+ℓ)+ℓ*k<1)
    (sc : Continuous S) (ic : Continuous σ)
    (ss : ∀ z, (z,S z)∈normalStrip Sf) (cap : ∀ z, |S z|≤A+1)
    (left : Function.LeftInverse σ (numericalGraphBase P S))
    (jets : ∀ p : State, |p.2|<A+2 →
      FiniteJetBound 1 b (fun q=>P q-q) p ∧ FiniteJetBound 1 k (fun q=>(P q).1-q.1) p)
    (vert : ∀ p∈normalStrip Sf, |(verticalColumn P p).2|≤m) :
    ∃ H : Plane→Plane→L[ℝ] ℝ, Continuous H ∧ (∀ z, ‖H z‖≤ℓ) ∧ numericalInvariantTangent P S H := by
  let T := fun p : State=>(P p).1
  let V := fun p : State=>(P p).2
  let inc := fun p : State=>T p-p.1
  let source := fun y : Plane=>(σ y,S (σ y))
  have sourceC : Continuous source := ic.prodMk (sc.comp ic)
  have hv (y : Plane) : |(source y).2|<A+2 := (cap _).trans_lt (by linarith)
  have pr (p : State) (hp : |p.2|<A+2) : ContDiffAt ℝ 1 P p :=
    ((jets p hp).1.regular.add (contDiffAt_id (x:=p))).congr_of_eventuallyEq
      (Eventually.of_forall fun z=>show P z=P z-z+z by abel)
  let U' := fun y=>fderiv ℝ inc (source y)
  let V' := fun y=>fderiv ℝ V (source y)
  have cu : Continuous U' := continuous_iff_continuousAt.mpr fun y=>
    ((jets (source y) (hv y)).2.regular.continuousAt_fderiv one_ne_zero).comp sourceC.continuousAt
  have cv : Continuous V' := continuous_iff_continuousAt.mpr fun y=>
    ((pr (source y) (hv y)).snd.continuousAt_fderiv one_ne_zero).comp sourceC.continuousAt
  have cols (y : Plane) := numerical_tangent_columns
    (jets (source y) (hv y)).1 (jets (source y) (hv y)).2 m0 (vert (source y) (ss (σ y)))
  let space := ↥{H : Plane →ᵇ (Plane→L[ℝ] ℝ) | ∀ z, ‖H z‖≤ℓ}
  have closed : IsClosed {H : Plane →ᵇ (Plane→L[ℝ] ℝ) | ∀ z, ‖H z‖≤ℓ} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z=>isClosed_le
      (BoundedContinuousFunction.lipschitz_eval_const z).continuous.norm continuous_const
  let _ : CompleteSpace space := closed.isComplete.completeSpace_coe
  let next (H : space) (y : Plane) :=
    GraphTangent.update (U' y) (V' y) (H.val (σ y)) (H.val y)
  have bound (H : space) (y : Plane) : ‖next H y‖≤ℓ :=
    GraphTangent.update_bound (cols y).1 (cols y).2 cone (H.property _) (H.property y)
  let transform (H : space) : space := by
    have c := H.val.continuous.comp ic
    have cn : Continuous (next H) :=
      (GraphTangent.continuous_row cv c).sub (H.val.continuous.clm_comp (GraphTangent.continuous_row cu c))
    have diameter (x y : Plane) : dist (next H x) (next H y)≤ℓ+ℓ := by
      rw [dist_eq_norm]
      exact (norm_sub_le ..).trans (add_le_add (bound H x) (bound H y))
    exact ⟨BoundedContinuousFunction.mkOfBound ⟨next H,cn⟩ (ℓ+ℓ) diameter,bound H⟩
  let q := m+k*(1+ℓ)+ℓ*k
  have q0 : 0≤q := by unfold q; positivity
  have contract : ContractingWith ⟨q,q0⟩ transform := by
    refine ⟨gap,LipschitzWith.of_dist_le_mul fun H K=>?_⟩
    change dist (transform H).val (transform K).val≤q*dist H.val K.val
    apply (BoundedContinuousFunction.dist_le (mul_nonneg q0 dist_nonneg)).mpr
    intro y
    have point (z : Plane) : ‖H.val z-K.val z‖≤dist H.val K.val := by
      rw [←dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist (f:=H.val) (g:=K.val) z
    change dist (next H y) (next K y)≤_
    rw [dist_eq_norm]
    exact GraphTangent.update_change (cols y).1 (cols y).2 (H.property _) (K.property y) (point _) (point y)
  let _ : Nonempty space := ⟨⟨BoundedContinuousFunction.const Plane 0,fun _=>by simpa using lp⟩⟩
  let H := contract.fixedPoint transform
  refine ⟨H.val,H.val.continuous,H.property,?_⟩
  intro z
  let y := numericalGraphBase P S z
  have fix := congrArg (fun K : space=>K.val y) contract.fixedPoint_isFixedPt
  change GraphTangent.update (U' y) (V' y) (H.val (σ y)) (H.val y)=H.val y at fix
  have l : σ y=z := left z
  simp only [GraphTangent.update,U',V',source,l,GraphTangent.row_eq] at fix
  have pHeight : |S z|<A+2 := (cap z).trans_lt (by linarith)
  have di : HasFDerivAt inc (fderiv ℝ T (z,S z)-ContinuousLinearMap.fst ℝ Plane ℝ) (z,S z) :=
    ((pr (z,S z) pHeight).fst.differentiableAt (by decide)).hasFDerivAt.fun_sub hasFDerivAt_fst
  rw [di.fderiv,ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub] at fix
  have proj : (ContinuousLinearMap.fst ℝ Plane ℝ).comp (graphPlane (H.val z))=ContinuousLinearMap.id ℝ Plane :=
    ContinuousLinearMap.ext fun _=>rfl
  rw [proj,ContinuousLinearMap.comp_id] at fix
  change (fderiv ℝ V _).comp _=(H.val y).comp ((fderiv ℝ T _).comp _)
  linear_combination (norm := abel) fix

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
