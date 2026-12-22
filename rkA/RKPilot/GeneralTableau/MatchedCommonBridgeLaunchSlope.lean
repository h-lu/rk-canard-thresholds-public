module
public import RKPilot.GeneralTableau.MatchedCommonBridgePhysicalJet
import all RKPilot.GeneralTableau.MatchedCommonCompletionField

/-! Initial spatial slope on the very same corrected fixed graph.
Differentiate the actual reference tangency on the open agreement
buffer, then use R18's corrected first jet. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def bridgeReferenceSlopeBudget (δ A B W : ℝ) : ℝ :=
  (2*((W+A*B)/δ)+B^2+A*B)/δ

private theorem bridge_slice_derivative {f : Plane→ℝ} {z : Plane}
    (reg : DifferentiableAt ℝ f z) :
    HasDerivAt (fun x=>f (x,z.2)) (axisPartial (1,0) f z) z.1 := by
  exact reg.hasFDerivAt.comp_hasDerivAt z.1 ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))

/-- The reference tangency differentiated in the fixed physical
abscissa, including the derivative of its normal convective term. -/
theorem differentiated_canonical_reference_tangency {ν : ℝ} {Sf : Plane→ℝ} {z : Plane}
    (reg : ContDiff ℝ 2 Sf)
    (tang : ∀ᶠ p in 𝓝 z, p.1-ν*p.2+2*p.1*Sf p+ν*Sf p*axisPartial (1,0) Sf p=0) :
    1+2*Sf z+2*z.1*axisPartial (1,0) Sf z+
      ν*(axisPartial (1,0) Sf z)^2+ν*Sf z*axisPartial (1,0) (axisPartial (1,0) Sf) z=0 := by
  let Sx := axisPartial (1,0) Sf
  have rx : ContDiff ℝ 1 Sx := (ContinuousLinearMap.apply ℝ ℝ (1,0)).contDiff.comp (reg.fderiv_right (by decide))
  have ds := bridge_slice_derivative (reg.differentiable (by decide) z)
  have dx := bridge_slice_derivative (rx.differentiable (by decide) z)
  let f := fun t : ℝ=>t-ν*z.2+2*t*Sf (t,z.2)+ν*Sf (t,z.2)*Sx (t,z.2)
  have atZ : (z.1,z.2)=z := rfl
  have near : f =ᶠ[𝓝 z.1] fun _=>0 := by
    have c : ContinuousAt (fun t : ℝ=>(t,z.2)) z.1 := by fun_prop
    exact c.tendsto.eventually (by rw [atZ]; exact tang)
  have d0 : HasDerivAt f 0 z.1 := (hasDerivAt_const z.1 (0:ℝ)).congr_of_eventuallyEq near
  have d := (((hasDerivAt_id' z.1).sub_const (ν*z.2)).add
      (((hasDerivAt_id' z.1).const_mul (2:ℝ)).mul ds)).add
      ((ds.const_mul ν).mul dx)
  have d' := d.unique d0
  change 1+(2*1*Sf (z.1,z.2)+2*z.1*axisPartial (1,0) Sf z)+
    (ν*axisPartial (1,0) Sf z*Sx (z.1,z.2)+ν*Sf (z.1,z.2)*axisPartial (1,0) Sx z)=0 at d'
  rw [atZ] at d'
  unfold Sx at d'
  linear_combination d'

theorem canonical_bridge_reference_spatial_slope {ν δ A B W : ℝ} {Sf : Plane→ℝ} {z : Plane}
    (ν0 : 0≤ν) (δp : 0<δ) (A0 : 0≤A) (B0 : 0≤B)
    (hx : δ/2≤|z.1|) (hl : |z.2|≤W) (value : |Sf z|≤A)
    (jet : boundedJointJet 2 B Sf)
    (tang : ∀ᶠ p in 𝓝 z, p.1-ν*p.2+2*p.1*Sf p+ν*Sf p*axisPartial (1,0) Sf p=0) :
    |axisPartial (1,0) Sf z|≤bridgeReferenceSlopeBudget δ A B W*ν := by
  let Sx := axisPartial (1,0) Sf
  let Sxx := axisPartial (1,0) Sx
  have dir : ‖((1,0):Plane)‖≤1 := by norm_num [Prod.norm_def]
  have jx := axis_partial_jet (n:=1) dir jet
  have jxx := axis_partial_jet (n:=0) dir jx
  have sx : |Sx z|≤B := by simpa [Sx,Real.norm_eq_abs,norm_iteratedFDeriv_zero] using jx.2 z 0 (by decide)
  have sxx : |Sxx z|≤B := by simpa [Sxx,Sx,Real.norm_eq_abs,norm_iteratedFDeriv_zero] using jxx.2 z 0 (by decide)
  have center := canonical_bridge_reference_center ν0 δp A0 B0 hx hl value sx tang.self_of_nhds
  have eq := differentiated_canonical_reference_tangency (by simpa using jet.1) tang
  change 1+2*Sf z+2*z.1*Sx z+ν*(Sx z)^2+ν*Sf z*Sxx z=0 at eq
  have e : 2*z.1*Sx z= -(2*(Sf z+1/2)+ν*((Sx z)^2+Sf z*Sxx z)) := by linear_combination eq
  have ab := congrArg abs e
  rw [abs_mul (2*z.1),abs_mul (2:ℝ),show |(2:ℝ)|=2 by norm_num,abs_neg] at ab
  have p := abs_add_le (2*(Sf z+1/2)) (ν*((Sx z)^2+Sf z*Sxx z))
  rw [←ab,abs_mul (2:ℝ),show |(2:ℝ)|=2 by norm_num,abs_mul ν,abs_of_nonneg ν0] at p
  have a := abs_add_le ((Sx z)^2) (Sf z*Sxx z)
  rw [abs_of_nonneg (sq_nonneg (Sx z)),abs_mul (Sf z)] at a
  have sx2 := pow_le_pow_left₀ (abs_nonneg _) sx 2
  rw [sq_abs] at sx2
  have b : |(Sx z)^2+Sf z*Sxx z|≤B^2+A*B :=
    a.trans (add_le_add sx2 (mul_le_mul value sxx (abs_nonneg _) A0))
  have c := mul_le_mul_of_nonneg_left b ν0
  have m := mul_le_mul_of_nonneg_right hx (abs_nonneg (Sx z))
  change |Sx z|≤bridgeReferenceSlopeBudget δ A B W*ν
  unfold bridgeReferenceSlopeBudget
  rw [div_mul_eq_mul_div,le_div_iff₀ δp]
  linarith only [p,c,m,center]

/-- A collar point belongs to the open physical agreement buffer,
including the closed detuning faces. Thus the tangency is a true
spatial germ there, not just a pointwise constraint. -/
theorem canonical_reference_launch_slope {ρ : Radii} {F : Family} {U : Uniform}
    {φ : ℝ→ℝ} {w : Wing} {r d B m W : ℝ} {old : TransitionCompletion U} {Sf : Plane→ℝ}
    (valid : U.valid) (rp : 0<r) (B0 : 0≤B) (mp : 0<m)
    (curve : ∀ x, |x|≤3*U.δ→φ x=x^2)
    (ref : TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B old Sf)
    (buf : CompletionBuffer U w m) {z : Plane}
    (hz : z∈collar U.δ w×ˢ Icc U.Llo U.Lhi) (hl : |z.2|≤W) :
    |axisPartial (1,0) Sf z|≤bridgeReferenceSlopeBudget U.δ old.strip B W*r^2 := by
  have near : ∀ᶠ p in 𝓝 z, p∈buf.core :=
    buf.core_open.mem_nhds (buf.core_collar hz)
  have tang : ∀ᶠ p in 𝓝 z, p.1-r^2*p.2+2*p.1*Sf p+r^2*Sf p*axisPartial (1,0) Sf p=0 := by
    filter_upwards [near] with p hp
    have one : buf.χ₀ p=1 := buf.core_one p hp
    have chi := buf.buffer p (by rw [one]; norm_num) p (by rw [sub_self,norm_zero]; exact le_min mp.le (by norm_num))
    exact canonical_reference_buffer_tangent valid rp curve ref
      ((old.cut w).plateau p (buf.support₁ p (by rw [chi]; norm_num)).1)
  have hx : U.δ/2≤|z.1| := by
    cases w <;> have c := hz.1 <;> simp only [collar,mem_Icc] at c <;> linarith only [c.1,c.2,le_abs_self z.1,neg_abs_le z.1]
  have j : boundedJointJet 2 B Sf :=
    ⟨ref.joint.1.of_le (by decide),fun p k hk=>ref.joint.2 p k (by omega)⟩
  exact canonical_bridge_reference_spatial_slope (sq_nonneg r) valid.1 (zero_le_one.trans old.strip_one)
    B0 hx hl (ref.strip z) j tang

/-- Read the sharp initial slope on the actual R18 fixed graph S,
using the h-independent correction and the actual corrected error
jet, not a slope bound of an independently selected collar. -/
theorem corrected_bridge_launch_spatial_slope {ν h K M C : ℝ} {Sf V S : Plane→ℝ} {z : Plane}
    (ν0 : 0≤ν) (h0 : 0≤h) (h1 : h≤1) (M0 : 0≤M) (C0 : 0≤C)
    (sfReg : DifferentiableAt ℝ Sf z) (sReg : DifferentiableAt ℝ S z)
    (vjet : boundedJointJet 4 M V)
    (sfSlope : |axisPartial (1,0) Sf z|≤K*ν)
    (err : FiniteJetBound 1 (C*h^3*ν) (fun z=>S z-correctedReferenceGraph Sf V ν h z) z) :
    |axisPartial (1,0) S z|≤(K+M+C)*ν := by
  let E := fun z=>S z-correctedReferenceGraph Sf V ν h z
  have dE := bridge_slice_derivative (err.regular.differentiableAt (by decide))
  have dSf := bridge_slice_derivative sfReg
  have dS := bridge_slice_derivative sReg
  have dV := bridge_slice_derivative (vjet.1.differentiable (by decide) z)
  have funEq : (fun t : ℝ=>S (t,z.2))=fun t=>E (t,z.2)+Sf (t,z.2)+ν*h^2*V (t,z.2) := by
    funext t
    unfold E correctedReferenceGraph
    ring
  have d' : HasDerivAt (fun t=>S (t,z.2))
      (axisPartial (1,0) E z+axisPartial (1,0) Sf z+ν*h^2*axisPartial (1,0) V z) z.1 := by
    rw [funEq]
    exact (dE.add dSf).add (dV.const_mul (ν*h^2))
  have eq := dS.unique d'
  have dir : ‖((1,0):Plane)‖=1 := by norm_num [Prod.norm_def]
  have ec : ‖fderiv ℝ E z‖≤C*h^3*ν := by rw [←norm_iteratedFDeriv_one]; exact err.bound 1 le_rfl
  have ev : |axisPartial (1,0) E z|≤C*h^3*ν := by
    unfold axisPartial
    exact ((ContinuousLinearMap.le_opNorm (fderiv ℝ E z) (1,0)).trans (by rw [dir,mul_one]; exact ec))
  have vv := (axis_partial_jet (n:=3) dir.le vjet).2 z 0 (by decide)
  have v : |axisPartial (1,0) V z|≤M := by simpa [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using vv
  rw [eq]
  have a := abs_add_le (axisPartial (1,0) E z+axisPartial (1,0) Sf z) (ν*h^2*axisPartial (1,0) V z)
  rw [abs_mul (ν*h^2),abs_of_nonneg (show 0≤ν*h^2 by positivity)] at a
  have b := abs_add_le (axisPartial (1,0) E z) (axisPartial (1,0) Sf z)
  have hv := mul_le_mul_of_nonneg_left v (show 0≤ν*h^2 by positivity)
  have e := mul_le_mul_of_nonneg_right (show h^3≤1 from pow_le_one₀ h0 h1) (show 0≤C*ν by positivity)
  have m := mul_le_mul_of_nonneg_right (show h^2≤1 from pow_le_one₀ h0 h1) (show 0≤M*ν by positivity)
  exact a.trans (by nlinarith only [ev,sfSlope,b,hv,e,m])

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
