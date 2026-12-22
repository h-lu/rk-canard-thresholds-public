module
public import RKPilot.GeneralTableau.MatchedCommonDifferentiatedNormalFlow
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! The differentiated transport cancellation after the *actual*
corrected numerical inverse. The remaining unknown high-order
derivative is localized to the projected cubic numerical defect,
not to reference-flow transport. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def correctedTargetTransportResidual (Sf V R3 : Plane→ℝ) (time : State→State)
    (ν h : ℝ) (τ : Plane→Plane) (z : Plane) : ℝ :=
  relativeNormalOutput Sf time (τ z,correctedReferenceGraph Sf V ν h (τ z))-
    ν*h^2*V z+ν*h^3*R3 z

def correctedTargetCubicDefectResidual (Sf V R3 : Plane→ℝ) (P time : State→State)
    (ν h : ℝ) (τ : Plane→Plane) (z : Plane) : ℝ :=
  relativeNormalDefect Sf P time (τ z,correctedReferenceGraph Sf V ν h (τ z))-
    ν*h^3*R3 z

def correctedTargetTransportBudget (M MR Mc Q L K D Cd : ℝ) : ℝ :=
  2*(correctedNormalTimeBudget M MR Mc Q L K+(1+2*L)*M*Cd*L+2*MR*D*L)

set_option maxHeartbeats 2500000 in
/-- The time-map and numerical targets differ by a cubic base
first jet with an extra ν. The shift of the cubic source from
the input to the numerical target has the base-increment first
jet νDh. These distinct shifts give the sharp O(h⁴ν) first
jet of the actual inverse-aligned transport correction. -/
theorem differentiated_corrected_target_transport {P : State→State} {Sf V R3 χ : Plane→ℝ}
    {τ : Plane→Plane} {w : Wing} {ν κ H K γ h M MR Mc Q L lam D Cd A : ℝ}
    {sat : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (Hp : 0<H) (hh : h∈Icc 0 H) (h1 : h≤1)
    (K0 : 0≤K) (M0 : 0≤M) (MR0 : 0≤MR) (Mc0 : 0≤Mc) (Q0 : 0≤Q)
    (L1 : 1≤L) (lam0 : 0≤lam) (D0 : 0≤D) (Cd0 : 0≤Cd)
    (refReg : ContDiff ℝ 1 Sf) (sfBound : ∀ z, |Sf z|≤A)
    (vj : boundedJointJet 4 M V) (rj : boundedJointJet 5 MR R3)
    (cutj : boundedJointJet 1 Q χ)
    (cj : boundedJointJet 5 Mc (completedNormalDamping w ν κ χ Sf))
    (clo : ∀ z, lam≤completedNormalDamping w ν κ χ Sf z)
    (tang : ∀ z, χ z≠0 → z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0)
    (law : ∀ z, continuousNormalOperator w ν κ χ Sf V z=R3 z)
    (flow : AmbientTimeData w ν κ H K γ χ Sf sat g refg)
    (sr : ContDiff ℝ 1 (correctedReferenceGraph Sf V ν h))
    (ss : ∀ z, (z,correctedReferenceGraph Sf V ν h z)∈normalStrip Sf)
    (sl : ∀ z u, |correctedReferenceGraph Sf V ν h z-correctedReferenceGraph Sf V ν h u|≤L*‖z-u‖)
    (right : Function.RightInverse τ (numericalGraphBase P (correctedReferenceGraph Sf V ν h)))
    (ir : ContDiff ℝ 1 τ) (il : ∀ z u, ‖τ z-τ u‖≤2*‖z-u‖)
    (bj : ∀ p : State, |p.2|<A+2 → FiniteJetBound 1 (ν*D*h) (fun q=>(P q).1-q.1) p)
    (dj : ∀ p∈normalStrip Sf, FiniteJetBound 1 (ν*Cd*h^3) (fun q=>(P q).1-(g q h).1) p) :
    ∀ z, FiniteJetBound 1 (correctedTargetTransportBudget M MR Mc Q L K D Cd*h^4*ν)
      (correctedTargetTransportResidual Sf V R3 (fun p=>g p h) ν h τ) z := by
  let S := correctedReferenceGraph Sf V ν h
  let lift := fun z : Plane=>(z,S z)
  let T := numericalGraphBase P S
  let Z := fun z=>(g (lift z) h).1
  let e := ν*h^2
  let N := fun z=>relativeNormalOutput Sf (fun p=>g p h) (lift z)
  let C := correctedNormalTimeBudget M MR Mc Q L K+(1+2*L)*M*Cd*L+2*MR*D*L
  have h0 := hh.1
  have e0 : 0≤e := by positivity
  have L0 := zero_le_one.trans L1
  have ht : h∈Icc (-(2*H)) (2*H) := ⟨by linarith only [Hp,h0],by linarith only [Hp,hh.2]⟩
  have lr : ContDiff ℝ 1 lift := contDiff_id.prodMk sr
  have Zreg : ContDiff ℝ 1 Z := (flow.short.regular h ht).fst.comp lr
  have Zlip : LipschitzWith ⟨2*L,by positivity⟩ Z :=
    LipschitzWith.of_dist_le_mul fun z u=>by
      rw [dist_eq_norm,dist_eq_norm]
      change ‖Z z-Z u‖≤2*L*‖z-u‖
      exact ((norm_fst_le (g (lift z) h-g (lift u) h)).trans (flow.short.lip _ _ h ht)).trans
        ((mul_le_mul_of_nonneg_left (numerical_graph_lift_lip L1 sl z u) (by norm_num)).trans_eq (by ring))
  have cap (z : Plane) : |S z|<A+2 := by
    have b := abs_add_le (S z-Sf z) (Sf z)
    rw [sub_add_cancel] at b
    have a : |S z-Sf z|≤1 := ss z
    linarith only [b,a,sfBound z]
  have Tinc (z : Plane) : FiniteJetBound 1 (ν*D*h*L) (fun u=>T u-u) z :=
    graph_restricted_first_jet L1 sr sl (bj (lift z) (cap z))
  have Treg : ContDiff ℝ 1 T := contDiff_iff_contDiffAt.mpr fun z=>
    ((Tinc z).regular.add contDiffAt_id).congr_of_eventuallyEq
      (Eventually.of_forall fun u=>show T u=T u-u+u by abel)
  have TZ (z : Plane) : FiniteJetBound 1 (ν*Cd*h^3*L) (fun u=>T u-Z u) z :=
    graph_restricted_first_jet L1 sr sl (dj (lift z) (ss z))
  have Vshift (z : Plane) : FiniteJetBound 1 ((1+2*L)*M*(ν*Cd*h^3*L)) (fun u=>V (T u)-V (Z u)) z :=
    two_jet_scalar_base_difference M0 (by positivity : 0≤2*L)
      (jet_mono' vj (by decide : 2≤4) le_rfl) Treg.contDiffAt Zreg.contDiffAt
      (norm_fderiv_le_of_lipschitz ℝ Zlip) (TZ z)
  have Rshift (z : Plane) : FiniteJetBound 1 ((1+1)*MR*(ν*D*h*L)) (fun u=>R3 (T u)-R3 u) z :=
    two_jet_scalar_base_difference (F:=id) MR0 zero_le_one (jet_mono' rj (by decide : 2≤5) le_rfl)
      Treg.contDiffAt contDiffAt_id (by rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le) (Tinc z)
  let pre := fun z=>N z-e*V (T z)+ν*h^3*R3 (T z)
  have prj (z : Plane) : FiniteJetBound 1 (C*h^4*ν) pre z := by
    have a := differentiated_corrected_normal_time_residual ν0 ν1 Hp hh h1 K0 M0 MR0 Mc0 Q0 L1 lam0
      refReg vj rj cutj cj clo tang law flow sr ss sl z
    have b := (Vshift z).smul e
    rw [abs_of_nonneg e0] at b
    have c := (Rshift z).smul (ν*h^3)
    rw [abs_of_nonneg (show 0≤ν*h^3 by positivity)] at c
    have small : ν*h≤1 := (mul_le_mul ν1 h1 h0 zero_le_one).trans_eq (one_mul 1)
    have b' := mul_le_mul_of_nonneg_right small (show 0≤(1+2*L)*M*Cd*L*h^4*ν by positivity)
    have c' := mul_le_mul_of_nonneg_right ν1 (show 0≤2*MR*D*L*h^4*ν by positivity)
    refine (((a.sub b).add c).mono le_rfl ?_).congr_eventuallyEq (Eventually.of_forall fun u=>?_ )
    · unfold C
      dsimp [e]
      nlinarith only [b',c']
    · change N u-e*V (Z u)+ν*h^3*R3 u-e • (V (T u)-V (Z u))+(ν*h^3) • (R3 (T u)-R3 u)=pre u
      simp only [smul_eq_mul,pre]
      ring
  have pl : boundedJointJet 1 (C*h^4*ν) pre :=
    ⟨contDiff_iff_contDiffAt.mpr fun z=>(prj z).regular,fun z k hk=>(prj z).bound k hk⟩
  have ilip : LipschitzWith 2 τ := LipschitzWith.of_dist_le_mul fun z u=>by
    rw [dist_eq_norm,dist_eq_norm]; exact il z u
  intro z
  have j := scalar_over_base_jet (z:=z) (by norm_num : (1:ℝ)≤2) pl ir.contDiffAt
    (norm_fderiv_le_of_lipschitz ℝ ilip)
  refine (j.mono le_rfl ?_).congr_eventuallyEq (Eventually.of_forall fun u=>?_ )
  · unfold C correctedTargetTransportBudget
    apply le_of_eq
    ring
  · change N (τ u)-e*V (T (τ u))+ν*h^3*R3 (T (τ u))=_
    rw [show T (τ u)=u from right u]
    rfl

/-- Exact separation of the *actual* corrected residual. This
identity localizes the missing differentiated cubic defect term
without assuming its first jet has the desired order. -/
theorem corrected_target_residual_decomposition {P time : State→State} {Sf V R3 : Plane→ℝ}
    {τ : Plane→Plane} {ν h : ℝ}
    (right : Function.RightInverse τ (numericalGraphBase P (correctedReferenceGraph Sf V ν h))) :
    (fun z=>numericalGraphHeight P (correctedReferenceGraph Sf V ν h) τ z-correctedReferenceGraph Sf V ν h z)=
      fun z=>correctedTargetCubicDefectResidual Sf V R3 P time ν h τ z+
        correctedTargetTransportResidual Sf V R3 time ν h τ z := by
  funext z
  unfold numericalGraphHeight correctedTargetCubicDefectResidual correctedTargetTransportResidual
    relativeNormalDefect relativeNormalOutput
  rw [show (P (τ z,correctedReferenceGraph Sf V ν h (τ z))).1=z from right z]
  unfold correctedReferenceGraph
  ring

/-- The currently available actual cubic defect jet on the
corrected graph, pulled back by its actual inverse. Its slope has
no extra ν factor in the full R11/R13 ambient estimate. -/
theorem corrected_target_cubic_defect_first_jet {P time : State→State} {Sf V R3 : Plane→ℝ}
    {τ : Plane→Plane} {ν h L N MR : ℝ}
    (L1 : 1≤L) (ν0 : 0≤ν) (h0 : 0≤h)
    (sr : ContDiff ℝ 1 (correctedReferenceGraph Sf V ν h))
    (ss : ∀ z, (z,correctedReferenceGraph Sf V ν h z)∈normalStrip Sf)
    (sl : ∀ z u, |correctedReferenceGraph Sf V ν h z-correctedReferenceGraph Sf V ν h u|≤L*‖z-u‖)
    (ir : ContDiff ℝ 1 τ) (il : ∀ z u, ‖τ z-τ u‖≤2*‖z-u‖)
    (dj : ∀ p∈normalStrip Sf, FiniteJetBound 1 (N*h^3) (relativeNormalDefect Sf P time) p)
    (rj : boundedJointJet 5 MR R3) :
    ∀ z, FiniteJetBound 1 ((2*N*L+ν*MR)*h^3) (correctedTargetCubicDefectResidual Sf V R3 P time ν h τ) z := by
  let S := correctedReferenceGraph Sf V ν h
  let d := fun z=>relativeNormalDefect Sf P time (z,S z)
  have dpoint (z : Plane) : FiniteJetBound 1 (N*h^3*L) d z :=
    graph_restricted_first_jet L1 sr sl (dj (z,S z) (ss z))
  have dbl : boundedJointJet 1 (N*h^3*L) d :=
    ⟨contDiff_iff_contDiffAt.mpr fun z=>(dpoint z).regular,fun z k hk=>(dpoint z).bound k hk⟩
  have ilip : LipschitzWith 2 τ := LipschitzWith.of_dist_le_mul fun z u=>by
    rw [dist_eq_norm,dist_eq_norm]; exact il z u
  intro z
  have a := scalar_over_base_jet (z:=z) (by norm_num : (1:ℝ)≤2) dbl ir.contDiffAt (norm_fderiv_le_of_lipschitz ℝ ilip)
  have b := (jet_point (jet_mono' rj (by decide : 1≤5) le_rfl) z).smul (ν*h^3)
  rw [abs_of_nonneg (show 0≤ν*h^3 by positivity)] at b
  exact (a.sub b).mono le_rfl (by ring_nf; rfl)

/-- First derivative of the actual corrected residual: the sharp
transport term is additive to the literal cubic defect derivative.
A sharp bound for the latter, not another reference proxy, would
give the sharp differentiated residual. The reverse estimate
also holds, so the remaining obstruction is exact. -/
theorem corrected_target_residual_derivative_boundary {P time : State→State} {Sf V R3 : Plane→ℝ}
    {τ : Plane→Plane} {ν h Ct Cd' : ℝ}
    (right : Function.RightInverse τ (numericalGraphBase P (correctedReferenceGraph Sf V ν h)))
    (tj : ∀ z, FiniteJetBound 1 (Ct*h^4*ν) (correctedTargetTransportResidual Sf V R3 time ν h τ) z)
    (dj : ∀ z, FiniteJetBound 1 Cd' (correctedTargetCubicDefectResidual Sf V R3 P time ν h τ) z) :
    let res := fun z=>numericalGraphHeight P (correctedReferenceGraph Sf V ν h) τ z-correctedReferenceGraph Sf V ν h z
    let d := correctedTargetCubicDefectResidual Sf V R3 P time ν h τ
    (∀ z, FiniteJetBound 1 (Cd'+Ct*h^4*ν) res z) ∧
    (∀ z, ‖fderiv ℝ res z‖≤‖fderiv ℝ d z‖+Ct*h^4*ν ∧
      ‖fderiv ℝ d z‖≤‖fderiv ℝ res z‖+Ct*h^4*ν) := by
  let res := fun z=>numericalGraphHeight P (correctedReferenceGraph Sf V ν h) τ z-correctedReferenceGraph Sf V ν h z
  let d := correctedTargetCubicDefectResidual Sf V R3 P time ν h τ
  let t := correctedTargetTransportResidual Sf V R3 time ν h τ
  have eq : res=(fun z=>d z+t z) := corrected_target_residual_decomposition right
  refine ⟨fun z=>((dj z).add (tj z)).congr_eventuallyEq (Eventually.of_forall (fun z=>congrFun eq.symm z)),fun z=>?_⟩
  have der := ((dj z).regular.differentiableAt (by decide)).hasFDerivAt.fun_add
    (((tj z).regular.differentiableAt (by decide)).hasFDerivAt)
  have dre : fderiv ℝ res z=fderiv ℝ d z+fderiv ℝ t z := by rw [eq]; exact der.fderiv
  have tb : ‖fderiv ℝ t z‖≤Ct*h^4*ν := by rw [←norm_iteratedFDeriv_one]; exact (tj z).bound 1 le_rfl
  constructor
  · rw [dre]
    exact (norm_add_le ..).trans (add_le_add le_rfl tb)
  · rw [show fderiv ℝ d z=fderiv ℝ res z-fderiv ℝ t z by rw [dre]; exact (add_sub_cancel_right ..).symm]
    exact (norm_sub_le ..).trans (add_le_add le_rfl tb)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
