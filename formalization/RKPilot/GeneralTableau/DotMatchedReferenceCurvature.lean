module
public import RKPilot.GeneralTableau.DotMatchedPhysicalResidual
public import RKPilot.GeneralTableau.MatchedCollarTransitionReference
import all RKPilot.GeneralTableau.MatchedCollarPairing
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open CommonCompletion MatchedCollar AdmissionJets Filter GraphTangent OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

/-- Differentiate physical tangency without dividing by the horizontal
velocity. This includes any zero of that velocity. -/
theorem tangent_acceleration {V : Plane → Plane} {φ s : ℝ → ℝ} {x ν : ℝ}
    (curve : ContDiffAt ℝ 2 φ x) (reg : ContDiffAt ℝ 2 s x)
    (field : DifferentiableAt ℝ V (x,φ x+ν*s x))
    (tangent : ∀ᶠ t in 𝓝 x,
      (V (t,φ t+ν*s t)).2 = (deriv φ t+ν*deriv s t)*(V (t,φ t+ν*s t)).1) :
    let p := (x,φ x+ν*s x)
    let a := fderiv ℝ V p (V p)
    a.2 = (deriv φ x+ν*deriv s x)*a.1+
      (iteratedDeriv 2 φ x+ν*iteratedDeriv 2 s x)*(V p).1^2 := by
  let q := fun t => (t,φ t+ν*s t)
  let l := fun t => deriv φ t+ν*deriv s t
  let b := iteratedDeriv 2 φ x+ν*iteratedDeriv 2 s x
  let d := fderiv ℝ V (q x) (1,l x)
  let v := V (q x)
  have u : HasDerivAt q (1,l x) x :=
    (hasDerivAt_id' x).prodMk ((curve.differentiableAt (by decide)).hasDerivAt.add
      ((reg.differentiableAt (by decide)).hasDerivAt.const_mul ν))
  have b' : HasDerivAt l b x := by
    have a := ((curve.derivWithin (m:=1) (by decide)).differentiableAt one_ne_zero).hasDerivAt
    have a' := ((reg.derivWithin (m:=1) (by decide)).differentiableAt one_ne_zero).hasDerivAt
    unfold b
    rw [show 2=1+1 by rfl,iteratedDeriv_succ (n:=1) (f:=φ),iteratedDeriv_succ (n:=1) (f:=s),iteratedDeriv_one,iteratedDeriv_one]
    exact a.add (a'.const_mul ν)
  have f : HasDerivAt (fun y => V (q y)) d x := field.hasFDerivAt.comp_hasDerivAt x u
  have f₁ : HasDerivAt (fun y => (V (q y)).1) d.1 x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x f
  have f₂ : HasDerivAt (fun y => (V (q y)).2) d.2 x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x f
  have law : d.2=b*v.1+l x*d.1 :=
    f₂.unique ((b'.mul f₁).congr_of_eventuallyEq tangent)
  have vv : v=v.1 • ((1,l x) : Plane) := by
    exact Prod.ext (by simp) (by change v.2=v.1*l x; rw [mul_comm]; exact tangent.self_of_nhds)
  have eq : fderiv ℝ V (q x) v = v.1 • d := by
    exact (congrArg (fderiv ℝ V (q x)) vv).trans (map_smul _ _ _)
  change (fderiv ℝ V (q x) v).2 = l x*(fderiv ℝ V (q x) v).1+b*v.1^2
  rw [eq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,law]
  ring

variable {ρ : Radii} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
  {ν κ K : ℝ} {χ Sf : Plane → ℝ} {z : Plane}

theorem plateau_tangent (vp : 0 < ν) (cut : ChartCutoff U w χ K)
    (hz : z ∈ normalBase U w)
    (tan : transitionTangentDefect J φ w ν κ χ Sf z = 0) :
    let f := vector J ν (ν*z.2) (chartInput φ ν (Sf z) z)
    f.2=(deriv φ z.1+ν*deriv (fun x => Sf (x,z.2)) z.1)*f.1 := by
  have q := cut.plateau z hz
  unfold transitionTangentDefect blendedRate dividedPhysicalRate at tan
  simp only [q,one_mul,sub_self,zero_mul,sub_zero] at tan
  cases w <;> simp only [Wing.sign] at tan <;> field_simp at tan <;> dsimp only <;> linarith only [tan]

set_option maxHeartbeats 600000 in
theorem plateau_quadratic_zero (vp : 0 < ν) (cut : ChartCutoff U w χ K)
    (hz : z ∈ normalBase U w) (curve : ContDiffAt ℝ 2 φ z.1) (reg : ContDiffAt ℝ 2 Sf z)
    (field : DifferentiableAt ℝ (vector J ν (ν*z.2)) (chartInput φ ν (Sf z) z))
    (tan : ∀ y, χ y ≠ 0 → transitionTangentDefect J φ w ν κ χ Sf y = 0) :
    transitionQuadratic J φ w ν χ Sf z = 0 := by
  let s := fun t => Sf (t,z.2)
  let V := vector J ν (ν*z.2)
  have t : ∀ᶠ x in 𝓝 z.1, (V (x,φ x+ν*s x)).2 =
      (deriv φ x+ν*deriv s x)*(V (x,φ x+ν*s x)).1 := by
    have m : ∀ᶠ x in 𝓝 z.1, (x,z.2) ∈ normalBase U w :=
      (continuousAt_id.prodMk_nhds continuousAt_const).eventually (cut.open_base.mem_nhds hz)
    filter_upwards [m] with x hx
    exact plateau_tangent (z:=(x,z.2)) vp cut hx (tan _ (by rw [cut.plateau _ hx]; exact one_ne_zero))
  have a := tangent_acceleration (ν:=ν) (s:=s) (V:=V) curve (slice_reg_two reg) field t
  dsimp only [s,V] at a
  unfold transitionQuadratic dividedPhysicalAcceleration dividedPhysicalRate
  simp only [cut.plateau z hz,one_mul,mul_pow,
    show w.sign^2=1 by cases w <;> norm_num [Wing.sign]]
  dsimp only [chartInput,liftHeight]
  field_simp
  linarith only [a]

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
