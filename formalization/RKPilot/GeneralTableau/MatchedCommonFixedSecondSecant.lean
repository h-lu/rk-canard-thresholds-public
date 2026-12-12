module
public import RKPilot.GeneralTableau.MatchedCommonFixedTangentSecant

/-! Close the second-order secants of the existing numerical
fixed graph. The two independent upper faces are used only
for the squared inverse-base distortion, never to compare h
with ν. The conclusion is a Lipschitz joint first derivative,
not an assumed classical second derivative. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

theorem numerical_fixed_graph_joint_derivative_lip {P : State→State} {S Sf : Plane→ℝ} {σ : Plane→Plane}
    {ν h D L C A q lam : ℝ} (ν0 : 0≤ν) (hp : 0<h) (D0 : 0≤D) (L1 : 1≤L)
    (C0 : 0≤C) (lamP : 0<lam)
    (small : ν*D*h*L≤1/2) (gap : lam*h≤(1-ν*D*h*L)^2-q)
    (q0 : 0≤q)
    (sr : ContDiff ℝ 1 S) (ir : ContDiff ℝ 1 σ)
    (cap : ∀ z, |S z|≤A+1)
    (slope : ∀ z u, |S z-S u|≤L*‖z-u‖)
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (fixed : ∀ z, (P (z,S z)).2=S (P (z,S z)).1)
    (tang : numericalInvariantTangent P S (fderiv ℝ S))
    (so : ∀ z, (z,S z)∈normalOpenStrip Sf)
    (jet : ∀ p : State, |p.2|<A+2 →
      FiniteJetBound 1 (D*h) (fun q=>P q-q) p ∧
      FiniteJetBound 1 (ν*D*h) (fun q=>(P q).1-q.1) p)
    (mult : ∀ z, |numericalFixedTargetMultiplier P S σ z|≤q)
    (md : ∀ p∈normalOpenStrip Sf, ∀ q∈normalOpenStrip Sf,
      ‖fderiv ℝ P p-fderiv ℝ P q‖≤C*h*‖p-q‖) :
    ∀ z u, ‖fderiv ℝ S z-fderiv ℝ S u‖≤((1+L)*C*L^2/lam)*‖z-u‖ := by
  let β := 1-ν*D*h*L
  have βp : 0<β := by dsimp [β]; linarith
  have β1 : β≤1 := sub_le_self _ (by positivity)
  have lower := numerical_inverse_sharp_bound (show 0≤ν*D*h by positivity) L1 cap slope right
    (fun p hv=>(jet p hv).2)
  have reg (z : Plane) : DifferentiableAt ℝ P (z,S z) := by
    have e := ((jet (z,S z) ((cap z).trans_lt (by linarith))).1.regular.add (contDiffAt_id (x:=(z,S z))))
    exact (e.congr_of_eventuallyEq (Eventually.of_forall fun u=>show P u=P u-u+u by abel)).differentiableAt (by decide)
  have step := numerical_fixed_tangent_secant βp q0 L1 C0 hp.le sr ir slope right fixed tang reg lower mult
    (fun z u=>md (z,S z) (so z) (u,S u) (so u))
  have L0 := zero_le_one.trans L1
  have sl : LipschitzWith ⟨L,L0⟩ S := LipschitzWith.of_dist_le_mul fun z u=>by
    rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs]
    exact slope z u
  exact numerical_tangent_secant_absorb hp lamP βp β1 q0 (by positivity) L0 gap
    (fun _=>norm_fderiv_le_of_lipschitz ℝ sl) lower step

/-- Second-order Taylor control of the actual numerical
height, simultaneously in physical abscissa and detuning.
The factor ν is retained after removing the critical curve. -/
theorem numerical_fixed_graph_second_remainder {S : Plane→ℝ} {M ν : ℝ}
    (M0 : 0≤M) (ν0 : 0≤ν) (sr : ContDiff ℝ 1 S)
    (lip : ∀ z u, ‖fderiv ℝ S z-fderiv ℝ S u‖≤M*‖z-u‖) :
    (∀ z u, |S u-S z-fderiv ℝ S z (u-z)|≤M*‖u-z‖^2) ∧
    ∀ z u, |ν*S u-ν*S z-ν*fderiv ℝ S z (u-z)|≤ν*M*‖u-z‖^2 := by
  have rem (z u : Plane) : |S u-S z-fderiv ℝ S z (u-z)|≤M*‖u-z‖^2 := by
    simpa only [Real.norm_eq_abs] using NumericRoot.vector_quadratic_remainder (V:=S)
      (convex_univ : Convex ℝ univ) M0
      (fun p _=>(sr.differentiable (by decide) p).hasFDerivAt.hasFDerivWithinAt)
      (fun a _ b _=>lip b a) (mem_univ z) (mem_univ u)
  refine ⟨rem,fun z u=>?_⟩
  rw [show ν*S u-ν*S z-ν*fderiv ℝ S z (u-z)=ν*(S u-S z-fderiv ℝ S z (u-z)) by ring,
    abs_mul,abs_of_nonneg ν0]
  exact (mul_le_mul_of_nonneg_left (rem z u) ν0).trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
