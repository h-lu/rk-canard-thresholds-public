module
public import RKPilot.GeneralTableau.MatchedCommonCorrectedGraph
import all RKPilot.GeneralTableau.MatchedCommonCompletionField

/-! First joint base jets for the actual corrected-normal transport.
The time integration lemma estimates actual finite differences
before taking the state derivative. In particular it does not
assume differentiability of an integral in its state parameter. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

theorem first_jet_of_base_lipschitz {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Plane→Y} {C : ℝ} (C0 : 0≤C) (reg : ContDiff ℝ 1 f)
    (val : ∀ z, ‖f z‖≤C) (lip : ∀ z u, ‖f z-f u‖≤C*‖z-u‖) :
    ∀ z, FiniteJetBound 1 C f z := by
  have l : LipschitzWith ⟨C,C0⟩ f := LipschitzWith.of_dist_le_mul fun z u=>by
    rw [dist_eq_norm,dist_eq_norm]; exact lip z u
  exact fun z=>firstJet_of reg.contDiffAt (val z) (norm_fderiv_le_of_lipschitz ℝ l)

theorem graph_restricted_first_jet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : State→Y} {S : Plane→ℝ} {C L : ℝ} (L1 : 1≤L)
    (sr : ContDiff ℝ 1 S) (sl : ∀ z u, |S z-S u|≤L*‖z-u‖)
    {z : Plane} (j : FiniteJetBound 1 C f (z,S z)) :
    FiniteJetBound 1 (C*L) (fun u=>f (u,S u)) z := by
  let lift := fun u : Plane=>(u,S u)
  have r : ContDiff ℝ 1 lift := contDiff_id.prodMk sr
  have l : LipschitzWith ⟨L,zero_le_one.trans L1⟩ lift :=
    LipschitzWith.of_dist_le_mul fun u v=>by rw [dist_eq_norm,dist_eq_norm]; exact numerical_graph_lift_lip L1 sl u v
  have d := (j.regular.differentiableAt (by decide)).hasFDerivAt.comp z (r.differentiable (by decide) z).hasFDerivAt
  have C0 := (norm_nonneg _).trans j.value
  have a : ‖fderiv ℝ f (lift z)‖≤C := by rw [←norm_iteratedFDeriv_one]; exact j.bound 1 le_rfl
  apply firstJet_of (j.regular.comp z r.contDiffAt)
  · exact j.value.trans (le_mul_of_one_le_right C0 L1)
  · rw [d.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul a (norm_fderiv_le_of_lipschitz ℝ l) (norm_nonneg _) C0)

theorem scalar_product_first_jet {f g : Plane→ℝ} {z : Plane} {A B : ℝ}
    (j : FiniteJetBound 1 A f z) (k : FiniteJetBound 1 B g z) :
    FiniteJetBound 1 (2*A*B) (fun u=>f u*g u) z := by
  have A0 := (norm_nonneg _).trans j.value
  have B0 := (norm_nonneg _).trans k.value
  have b := j.mul k
  rwa [pow_one,max_eq_right A0,max_eq_right B0] at b

theorem scalar_over_base_jet {f : Plane→ℝ} {T : Plane→Plane} {z : Plane} {C L : ℝ}
    (L1 : 1≤L) (j : boundedJointJet 1 C f) (tr : ContDiffAt ℝ 1 T z)
    (td : ‖fderiv ℝ T z‖≤L) :
    FiniteJetBound 1 (C*L) (fun u=>f (T u)) z := by
  have a : ‖f (T z)‖≤C := by simpa only [norm_iteratedFDeriv_zero] using j.2 (T z) 0 (by decide)
  have b : ‖fderiv ℝ f (T z)‖≤C := by rw [←norm_iteratedFDeriv_one]; exact j.2 _ 1 le_rfl
  have C0 := (norm_nonneg _).trans a
  have d := (j.1.differentiable (by decide) (T z)).hasFDerivAt.comp z (tr.differentiableAt (by decide)).hasFDerivAt
  apply firstJet_of (j.1.contDiffAt.comp z tr)
  · exact a.trans (le_mul_of_one_le_right C0 L1)
  · rw [d.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul b td (norm_nonneg _) C0)

/-- Only two base jets are needed for a *differentiated* composition
difference. Both target arguments and the derivative of the base
increment appear. -/
theorem two_jet_scalar_base_difference {f : Plane→ℝ} {T F : Plane→Plane} {z : Plane}
    {B C L : ℝ} (B0 : 0≤B) (L0 : 0≤L)
    (jet : boundedJointJet 2 B f)
    (tr : ContDiffAt ℝ 1 T z) (fr : ContDiffAt ℝ 1 F z) (fd : ‖fderiv ℝ F z‖≤L)
    (dj : FiniteJetBound 1 C (fun u=>T u-F u) z) :
    FiniteJetBound 1 ((1+L)*B*C) (fun u=>f (T u)-f (F u)) z := by
  have C0 := (norm_nonneg _).trans dj.value
  have sr : ContDiff ℝ 1 f := jet.1.of_le (by decide)
  have slope := (bounded_slope (by decide : (1:ℕ)≤2) jet).2
  have dlip (x y : Plane) : ‖fderiv ℝ f x-fderiv ℝ f y‖≤B*‖x-y‖ := by
    exact (convex_univ : Convex ℝ (univ:Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun p _=>(jet.1.fderiv_right (m:=1) (by decide)).differentiable (by decide) p)
      (fun p _=>by rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]; exact jet.2 p 2 (by decide))
      (mem_univ y) (mem_univ x)
  apply firstJet_of ((sr.contDiffAt.comp z tr).sub (sr.contDiffAt.comp z fr))
  · have a := (slope (T z) (F z)).trans (mul_le_mul_of_nonneg_left dj.value B0)
    rw [Real.norm_eq_abs]
    exact a.trans (by nlinarith only [mul_nonneg (mul_nonneg L0 B0) C0])
  · let U := fderiv ℝ f (T z)
    let V := fderiv ℝ f (F z)
    let X := fderiv ℝ T z
    let Y := fderiv ℝ F z
    have dT : HasFDerivAt (fun u=>f (T u)) (U.comp X) z :=
      ((sr.differentiable (by decide) (T z)).hasFDerivAt.comp z (tr.differentiableAt (by decide)).hasFDerivAt)
    have dF : HasFDerivAt (fun u=>f (F u)) (V.comp Y) z :=
      ((sr.differentiable (by decide) (F z)).hasFDerivAt.comp z (fr.differentiableAt (by decide)).hasFDerivAt)
    have dd := dT.fun_sub dF
    have db : HasFDerivAt (fun u=>T u-F u) (X-Y) z :=
      (tr.differentiableAt (by decide)).hasFDerivAt.fun_sub (fr.differentiableAt (by decide)).hasFDerivAt
    have xy : ‖X-Y‖≤C := by rw [←db.fderiv,←norm_iteratedFDeriv_one]; exact dj.bound 1 le_rfl
    have ub : ‖U‖≤B := by rw [←norm_iteratedFDeriv_one]; exact jet.2 _ 1 (by decide)
    have uv : ‖U-V‖≤B*C := (dlip (T z) (F z)).trans (mul_le_mul_of_nonneg_left dj.value B0)
    have eq : U.comp X-V.comp Y=U.comp (X-Y)+(U-V).comp Y := by
      apply ContinuousLinearMap.ext
      intro v
      change U (X v)-V (Y v)=U (X v-Y v)+(U (Y v)-V (Y v))
      rw [map_sub]; ring
    change ‖fderiv ℝ (fun u=>f (T u)-f (F u)) z‖≤_
    rw [dd.fderiv,eq]
    calc _≤‖U.comp (X-Y)‖+‖(U-V).comp Y‖ := norm_add_le ..
      _≤‖U‖*‖X-Y‖+‖U-V‖*‖Y‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le ..) (ContinuousLinearMap.opNorm_comp_le ..)
      _≤B*C+(B*C)*L := add_le_add (mul_le_mul ub xy (norm_nonneg _) B0)
        (mul_le_mul uv fd (norm_nonneg _) (mul_nonneg B0 C0))
      _=_ := by ring

/-- Integrate a uniformly bounded first base jet in time, by a
mean-value estimate for actual outputs and their finite differences.
The endpoint regularity is verified independently on the actual map. -/
theorem time_integrate_base_first_jet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R A : ℝ→Plane→Y} {C h : ℝ} (C0 : 0≤C) (h0 : 0≤h)
    (zero : ∀ z, R 0 z=0)
    (der : ∀ z t, t∈Icc 0 h → HasDerivAt (fun s=>R s z) (A t z) t)
    (jets : ∀ z t, t∈Icc 0 h → FiniteJetBound 1 C (A t) z)
    (reg : ContDiff ℝ 1 (R h)) :
    ∀ z, FiniteJetBound 1 (C*h) (R h) z := by
  have hm : h∈Icc 0 h := ⟨h0,le_rfl⟩
  have zm : (0:ℝ)∈Icc 0 h := ⟨le_rfl,h0⟩
  apply first_jet_of_base_lipschitz (mul_nonneg C0 h0) reg
  · intro z
    have e := (convex_Icc (0:ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht=>(der z t ht).hasDerivWithinAt) (fun t ht=>(jets z t ht).value) zm hm
    simpa only [zero z,sub_zero,Real.norm_eq_abs,abs_of_nonneg h0] using e
  · intro z u
    have bd (t : ℝ) (ht : t∈Icc 0 h) : ‖A t z-A t u‖≤C*‖z-u‖ := by
      exact (convex_univ : Convex ℝ (univ:Set Plane)).norm_image_sub_le_of_norm_fderiv_le
        (fun x _=>(jets x t ht).regular.differentiableAt (by decide))
        (fun x _=>by rw [←norm_iteratedFDeriv_one]; exact (jets x t ht).bound 1 le_rfl)
        (mem_univ u) (mem_univ z)
    have e := (convex_Icc (0:ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht=>((der z t ht).sub (der u t ht)).hasDerivWithinAt) bd zm hm
    change ‖R h z-R h u-(R 0 z-R 0 u)‖≤C*‖z-u‖*‖h-0‖ at e
    rw [zero z,zero u,sub_self,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg h0] at e
    exact e.trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
