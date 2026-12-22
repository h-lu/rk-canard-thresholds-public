module
public import RKPilot.GeneralTableau.MatchedCommonHessianFibreSplit
import all RKPilot.GeneralTableau.MatchedCommonCorrectedHessianRecurrence

/-! The prealigned second residual is evaluated at the
corrected graph's own target. Its second chain-rule term
uses the already accepted first residual jet and gains a
further h, rather than losing the inverse distortion gap. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

theorem numerical_aligned_c2 {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane}
    (sr : ContDiff ℝ 2 S) (ir : ContDiff ℝ 1 σ)
    (pr : ∀ z,ContDiffAt ℝ 2 P (z,S z))
    (left : Function.LeftInverse σ (numericalGraphBase P S))
    (right : Function.RightInverse σ (numericalGraphBase P S)) :
    ContDiff ℝ 2 σ ∧ ContDiff ℝ 2 (numericalGraphHeight P S σ) := by
  let T := numericalGraphBase P S
  let V := fun z : Plane=>(P (z,S z)).2
  have lift : ContDiff ℝ 2 (fun z : Plane=>(z,S z)) := contDiff_id.prodMk sr
  have tr : ContDiff ℝ 2 T := contDiff_iff_contDiffAt.mpr fun z=>by
    change ContDiffAt ℝ 2 ((fun p : State=>(P p).1) ∘ (fun z : Plane=>(z,S z))) z
    exact (pr z).fst.comp z lift.contDiffAt
  have vr : ContDiff ℝ 2 V := contDiff_iff_contDiffAt.mpr fun z=>by
    change ContDiffAt ℝ 2 ((fun p : State=>(P p).2) ∘ (fun z : Plane=>(z,S z))) z
    exact (pr z).snd.comp z lift.contDiffAt
  have reg : ContDiff ℝ 2 σ := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    let z := σ y
    have ey : T z=y := right y
    let A := fderiv ℝ T z
    let B := fderiv ℝ σ (T z)
    have dT : HasFDerivAt T A z := (tr.differentiable (by decide) z).hasFDerivAt
    have dσ : HasFDerivAt σ B (T z) := (ir.differentiable (by decide) _).hasFDerivAt
    have d₁ : B.comp A=ContinuousLinearMap.id ℝ Plane :=
      (dσ.comp z dT).unique ((hasFDerivAt_id z).congr_of_eventuallyEq (Eventually.of_forall left))
    have d₂ : A.comp B=ContinuousLinearMap.id ℝ Plane := by
      have dT' : HasFDerivAt T A (σ (T z)) := by rw [left z]; exact dT
      exact (dT'.comp (T z) dσ).unique ((hasFDerivAt_id (T z)).congr_of_eventuallyEq (Eventually.of_forall right))
    let e : Plane ≃L[ℝ] Plane :=
      ⟨LinearEquiv.ofLinearMap A.toLinearMap B.toLinearMap
        (by exact congrArg ContinuousLinearMap.toLinearMap d₂)
        (by exact congrArg ContinuousLinearMap.toLinearMap d₁),A.continuous,B.continuous⟩
    have de : HasFDerivAt T (e : Plane→L[ℝ] Plane) z := dT
    have t := tr.contDiffAt (x:=z)
    have s : ContDiffAt ℝ 2 σ (T z) :=
      (t.to_localInverse de (by decide)).congr_of_eventuallyEq
        ((t.hasStrictFDerivAt de (by decide)).localInverse_unique (Eventually.of_forall left))
    exact ey ▸ s
  exact ⟨reg,vr.comp reg⟩

/-- The candidate's total input-base map has a second jet of
order h; its derivative has the sharp ν-small increment. -/
theorem numerical_graph_base_second_bound {P : State→State} {Sc : Plane→ℝ} {z : Plane}
    {ν h D C M L : ℝ}
    (ν0 : 0≤ν) (h0 : 0≤h) (D0 : 0≤D) (C0 : 0≤C) (M0 : 0≤M) (L1 : 1≤L)
    (cr : ContDiff ℝ 2 Sc) (slope : ∀ z u, |Sc z-Sc u|≤L*‖z-u‖)
    (pj : ContDiffAt ℝ 2 P (z,Sc z)) (p2 : ‖iteratedFDeriv ℝ 2 P (z,Sc z)‖≤C*h)
    (base : FiniteJetBound 1 (ν*D*h) (fun p=>(P p).1-p.1) (z,Sc z))
    (c2 : ‖iteratedFDeriv ℝ 2 Sc z‖≤M) :
    let T := numericalGraphBase P Sc
    ‖fderiv ℝ T z‖≤1+ν*D*h*L ∧ ‖iteratedFDeriv ℝ 2 T z‖≤(C*L^2+ν*D*M)*h := by
  let T := numericalGraphBase P Sc
  let X := fun p : State=>(P p).1
  let J := graphPlane (fderiv ℝ Sc z)
  let ls := fun u : Plane=>(u,Sc u)
  let A := fderiv ℝ (fun p : State=>(P p).1-p.1) (ls z)
  have reg : ContDiff ℝ 2 ls := contDiff_id.prodMk cr
  have dl : fderiv ℝ ls z=J :=
    ((hasFDerivAt_id z).prodMk ((cr.differentiable (by decide) z).hasFDerivAt)).fderiv
  have jd : ‖J‖≤L := graph_plane_opNorm L1 slope z
  have jnorm (a : Plane) : ‖J a‖≤L*‖a‖ := J.le_of_opNorm_le jd a
  have ab : ‖A‖≤ν*D*h := by rw [←norm_iteratedFDeriv_one]; exact base.bound 1 le_rfl
  have bD : fderiv ℝ T z=A.comp J+ContinuousLinearMap.id ℝ Plane := by
    have d := (base.regular.differentiableAt (by decide)).hasFDerivAt.comp z
      ((reg.differentiable (by decide) z).hasFDerivAt)
    have e := (d.add (hasFDerivAt_id z)).congr_of_eventuallyEq (Eventually.of_forall fun u=>show T u=(T u-u)+u by abel)
    rw [e.fderiv,dl]
  have xb := numerical_base_vertical_bound (pj.of_le (by decide)) base
  refine ⟨?_,?_⟩
  · rw [bD]
    exact (norm_add_le ..).trans ((add_le_add ((ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul ab jd (norm_nonneg _) (by positivity))) ContinuousLinearMap.norm_id_le).trans_eq (by ring))
  · apply SecondVariation.norm_of_unit (by positivity)
    intro a b ha hb
    have d := SecondVariation.comp (f:=X) (g:=ls) pj.fst reg.contDiffAt a b
    change secondVariation T z a b=_ at d
    rw [numerical_graph_lift_second cr.contDiffAt a b,dl,map_smul] at d
    rw [d]
    have c := SecondVariation.norm_bound c2 a b
    have p := SecondVariation.norm_bound p2 (J a) (J b)
    have e : ‖J a‖≤L := (jnorm a).trans (mul_le_of_le_one_right (zero_le_one.trans L1) ha)
    have f : ‖J b‖≤L := (jnorm b).trans (mul_le_of_le_one_right (zero_le_one.trans L1) hb)
    have u : ‖secondVariation Sc z a b‖≤M := c.trans
      (by nlinarith only [mul_le_of_le_one_right M0 ha,mul_le_of_le_one_right (show 0≤M*‖a‖ by positivity) hb])
    have v : ‖secondVariation X (ls z) (J a) (J b)‖≤C*h*L^2 := by
      rw [show secondVariation X (ls z) (J a) (J b)=
        (secondVariation P (ls z) (J a) (J b)).1 from
          SecondVariation.linear_comp (ContinuousLinearMap.fst ℝ Plane ℝ) pj (J a) (J b)]
      exact (norm_fst_le _).trans (p.trans ((mul_le_mul (mul_le_mul_of_nonneg_left e (by positivity)) f (norm_nonneg _) (by positivity)).trans_eq (by ring)))
    refine (norm_add_le ..).trans ?_
    rw [norm_smul]
    exact (add_le_add (mul_le_mul u xb (norm_nonneg _) M0) v).trans_eq (by ring)

set_option maxHeartbeats 1400000 in
/-- R17's first residual jet controls the second target
chain-rule term at O(h⁵ν). The unevaluated Hessian of the
aligned residual is explicitly retained at Fc(z), not at
the fixed graph's target y. -/
theorem corrected_residual_second_alignment {P : State→State} {Sc : Plane→ℝ} {τ : Plane→Plane}
    {ν h D C M L E : ℝ} (ν0 : 0≤ν) (h0 : 0≤h) (D0 : 0≤D) (C0 : 0≤C) (M0 : 0≤M)
    (L1 : 1≤L) (E0 : 0≤E)
    (cr : ContDiff ℝ 2 Sc) (ir : ContDiff ℝ 1 τ)
    (slope : ∀ z u, |Sc z-Sc u|≤L*‖z-u‖)
    (left : Function.LeftInverse τ (numericalGraphBase P Sc))
    (right : Function.RightInverse τ (numericalGraphBase P Sc))
    (pr : ∀ z,ContDiffAt ℝ 2 P (z,Sc z))
    (p2 : ∀ z,‖iteratedFDeriv ℝ 2 P (z,Sc z)‖≤C*h)
    (base : ∀ z, FiniteJetBound 1 (ν*D*h) (fun p=>(P p).1-p.1) (z,Sc z))
    (c2 : ∀ z, ‖iteratedFDeriv ℝ 2 Sc z‖≤M)
    (r1 : ∀ z, ‖fderiv ℝ (fun u=>numericalGraphHeight P Sc τ u-Sc u) z‖≤E*h^4*ν) :
    let Fc := numericalGraphBase P Sc
    let res := fun z=>numericalGraphHeight P Sc τ z-Sc z
    ContDiff ℝ 2 τ ∧ ContDiff ℝ 2 res ∧
    ∀ z, ‖iteratedFDeriv ℝ 2 (fun u=>relativeNormalOutput Sc P (u,Sc u)) z‖≤
      (1+ν*D*h*L)^2*‖iteratedFDeriv ℝ 2 res (Fc z)‖+E*(C*L^2+ν*D*M)*h^5*ν := by
  let Fc := numericalGraphBase P Sc
  let res := fun z=>numericalGraphHeight P Sc τ z-Sc z
  have a := numerical_aligned_c2 cr ir pr left right
  have rreg : ContDiff ℝ 2 res := a.2.sub cr
  have freg : ContDiff ℝ 2 Fc := contDiff_iff_contDiffAt.mpr fun z=>by
    change ContDiffAt ℝ 2 ((fun p : State=>(P p).1) ∘ (fun z : Plane=>(z,Sc z))) z
    exact (pr z).fst.comp z (contDiff_id.prodMk cr).contDiffAt
  refine ⟨a.1,rreg,?_⟩
  intro z
  have b := numerical_graph_base_second_bound ν0 h0 D0 C0 M0 L1 cr slope (pr z) (p2 z) (base z) (c2 z)
  change ‖fderiv ℝ Fc z‖≤_ ∧ ‖iteratedFDeriv ℝ 2 Fc z‖≤_ at b
  rw [corrected_prealigned_residual_readback left]
  apply SecondVariation.norm_of_unit (by positivity)
  intro u v hu hv
  change ‖secondVariation (fun z=>res (Fc z)) z u v‖≤_
  rw [SecondVariation.comp rreg.contDiffAt freg.contDiffAt]
  have hess := SecondVariation.norm_bound (f:=Fc) (s:=z) b.2 u v
  have e : ‖secondVariation Fc z u v‖≤(C*L^2+ν*D*M)*h := hess.trans
    (by nlinarith only [mul_le_of_le_one_right (show 0≤(C*L^2+ν*D*M)*h by positivity) hu,
      mul_le_of_le_one_right (show 0≤(C*L^2+ν*D*M)*h*‖u‖ by positivity) hv])
  have first := ((fderiv ℝ res (Fc z)).le_of_opNorm_le (r1 (Fc z)) _).trans
    (mul_le_mul_of_nonneg_left e (show 0≤E*h^4*ν by positivity))
  have b1 : ‖fderiv ℝ Fc z u‖≤1+ν*D*h*L := ((fderiv ℝ Fc z).le_of_opNorm_le b.1 u).trans
    (mul_le_of_le_one_right (by positivity) hu)
  have b2 : ‖fderiv ℝ Fc z v‖≤1+ν*D*h*L := ((fderiv ℝ Fc z).le_of_opNorm_le b.1 v).trans
    (mul_le_of_le_one_right (by positivity) hv)
  have second := (SecondVariation.norm_bound (f:=res) (s:=Fc z) le_rfl _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left b1 (norm_nonneg _)) b2 (norm_nonneg _) (by positivity))
  exact (norm_add_le ..).trans ((add_le_add first second).trans_eq (by ring))

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
