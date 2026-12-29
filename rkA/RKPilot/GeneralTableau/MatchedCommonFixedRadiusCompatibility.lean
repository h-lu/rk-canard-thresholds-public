module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusCollarCoordinates

/-! R38. Direct continuous compatibility from the actual h-independent
normal resolvent. The two retained cutoffs equal one on the physical
overlap; we do not take a divided limit of numerical graph bounds. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot.Sharp
open A06 FoldResidual
open scoped Topology ContDiff
noncomputable section

/-- The unchanged outer correction expressed in outward divided
coordinates, with the literal comparison shift removed. -/
def fixedRadiusGamma {n : ℕ} (T : Table n) (w : Wing) (r : ℝ)
    (V : Plane→ℝ) (p : Plane) : ℝ :=
  V (OverlapOrbit.base w p.2 (r*p.1))-heightShift T

set_option maxHeartbeats 1800000 in
/-- Exact physical readback of b, c and R3 in the R09 correction
equation. In particular the shifted coefficient Q0 includes its
full finite-radius term, and the shift occurs in the source identity. -/
theorem actual_fixed_radius_overlap_coefficients {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {φ : ℝ→ℝ} {w : Wing} {r cap κ m B Mv d h0 Bmix : ℝ}
    {buf : CompletionBuffer U w m} {f : Selection} {Sf V : Plane→ℝ}
    (data : ActualFixedRadiusCollarCorrection (ρ:=ρ) T U φ w r cap κ m B Mv buf f Sf V)
    (valid : U.valid) (valid' : (bridgeAdmissionGeometry U cap).valid)
    (Bm1 : 1≤Bmix) (ord : orderTwo T) (rows : RowBound (oriented T w).1 Bmix)
    (faces : HermiteMixedFaces T (bridgeAdmissionGeometry U cap) d r h0 Bmix)
    (geom : ActualFlowComparatorGeometry (bridgeAdmissionGeometry U cap) f w r)
    {z L : ℝ} (hz : z∈fixedRadiusRetainedOverlap U r) (hl : L∈Icc U.Llo U.Lhi) :
    let U' := bridgeAdmissionGeometry U cap
    let j := innerComparatorColumns U' f w r L
    let q := OverlapOrbit.base w L (r*z)
    completedBaseSpeed w (r^2) buf.χ₁ Sf q= -outward w*r^2*j.a z ∧
    completedNormalDamping w (r^2) κ buf.χ₁ Sf q=r*j.p z ∧
    commonCubicSource w (r^2) (Cubic.alpha (oriented T w)) (Cubic.beta (oriented T w)) buf.χ₀ Sf q=
      r*(j.p z*heightShift T-outward w*fixedRadiusActualCoefficient T U' f w r z L) := by
  let U' := bridgeAdmissionGeometry U cap
  let j := innerComparatorColumns U' f w r L
  let q := OverlapOrbit.base w L (r*z)
  let a := j.a z
  let p := j.p z
  let s := outward w
  let X := axisPartial (1,0) Sf q
  let α := Cubic.alpha T
  let β := Cubic.beta T
  let D := s*r*L-2*z*(1/2-a)
  let A := 2*α*a^2+β*(2*z*D-a)
  have rp := faces.radius.1
  have hz' := fixed_radius_retained_overlap_subset valid rp hz
  have geom0 : ActualFlowComparatorGeometry U f w r :=
    ⟨geom.continuous,geom.fast,geom.spatial,geom.detuning,geom.detuningCont⟩
  obtain ⟨av,sx⟩ := fixed_radius_overlap_tangent data valid rp geom0 hz' hl
  change Sf q= -a at av
  change r^2*X=s*r*(p-2*z) at sx
  obtain ⟨cut0,cut1⟩ := fixed_radius_overlap_cutoffs valid rp data.margin buf hz' hl
  change buf.χ₀ q=1 at cut0
  change buf.χ₁ q=1 at cut1
  have tan := ((actual_inner_comparator_derivatives valid' rp hl geom).identities z
    (fixed_radius_overlap_bridge_subset valid rp hz')).1
  change a*p=z-s*r*L at tan
  have de : D=a*(2*z-p) := by unfold D; linear_combination tan
  have sX : r*X=s*(p-2*z) := by
    apply mul_left_cancel₀ rp.ne'
    linear_combination sx
  have proj : 2*q.1+r^2*X=s*r*p := by
    change 2*(s*(r*z))+r^2*X=s*r*p
    rw [sx]
    ring
  have al : Cubic.alpha (oriented T w)=α := by
    cases w <;> first | rfl | exact (Cubic.inverse_coordinates ord).2.1
  have be : Cubic.beta (oriented T w)=β := by
    cases w <;> first | rfl | exact (Cubic.inverse_coordinates ord).2.2
  have cubic := fixed_radius_cubic_input valid' Bm1 ord rows faces geom
    (fixed_radius_overlap_rectangle valid rp hz hl : (z,L)∈fixedRadiusQuadratureRect U' r)
  have Q : fixedRadiusActualCoefficient T U' f w r z L=s*(β*D-p*(A-heightShift T)) := by
    rw [cubic]
    rfl
  have cx : commonCubicX α β Sf q=A := by
    unfold commonCubicX A
    rw [av]
    change 2*α*(-a)^2+β*(2*(s*(r*z))*X+1)*(-a)=2*α*a^2+β*(2*z*D-a)
    rw [show 2*(s*(r*z))*X=2*s*z*(r*X) by ring,sX,de]
    cases w <;> dsimp [s,outward] <;> ring
  have cy : commonCubicY (r^2) β Sf q=β*s*r*D := by
    unfold commonCubicY
    rw [av]
    change β*r^2*(-a)*X=β*s*r*D
    rw [de]
    linear_combination -β*a*sx
  refine ⟨?_,?_,?_⟩
  · unfold completedBaseSpeed completedGraphBase
    dsimp only
    rw [cut1,av]
    cases w <;> dsimp [s,outward,Wing.sign] <;> ring
  · calc
      completedNormalDamping w (r^2) κ buf.χ₁ Sf q= -w.sign*(2*q.1+r^2*X) := by
        unfold completedNormalDamping
        rw [cut1]
        unfold X
        ring
      _=r*p := by rw [proj]; cases w <;> dsimp [s,outward,Wing.sign] <;> ring
  · unfold commonCubicSource
    rw [al,be,cut0,cx,cy]
    change 1*w.sign^3*(β*s*r*D-(2*q.1+r^2*X)*A)=r*(p*heightShift T-s*fixedRadiusActualCoefficient T U' f w r z L)
    rw [proj,Q]
    cases w <;> dsimp [s,outward,Wing.sign] <;> ring

/-- The true spatial derivative of the h-independent correction
in physical divided coordinates. A positive fixed radius is used
only to rewrite the continuous equation. -/
theorem fixed_radius_gamma_spatial {n : ℕ} {T : Table n} {V : Plane→ℝ} {w : Wing}
    {r z L Mv : ℝ} (reg : boundedJointJet 4 Mv V) :
    HasDerivAt (fun t=>fixedRadiusGamma T w r V (t,L))
      (outward w*r*axisPartial (1,0) V (OverlapOrbit.base w L (r*z))) z := by
  let A := fun t=>OverlapOrbit.base w L (r*t)
  have ad : HasDerivAt A (outward w*r,0) z := by
    unfold A OverlapOrbit.base
    simpa only [mul_one] using (((hasDerivAt_id' z).const_mul r).const_mul (outward w)).prodMk (hasDerivAt_const z L)
  have d := ((reg.1.differentiable (by decide) (A z)).hasFDerivAt.comp_hasDerivAt z ad).sub_const (heightShift T)
  have e : fderiv ℝ V (A z) (outward w*r,0)=outward w*r*axisPartial (1,0) V (A z) := by
    rw [show ((outward w*r,0):Plane)=(outward w*r) • ((1,0):Plane) by simp,map_smul]
    rfl
  rw [e] at d
  exact d

set_option maxHeartbeats 1800000 in
/-- The continuous inhomogeneous equation in the same divided
coordinates as R34. The genuine height shift is subtracted only
after applying the R09 equation. -/
theorem actual_fixed_radius_gamma_equation {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {φ : ℝ→ℝ} {w : Wing} {r cap κ m B Mv d h0 Bmix : ℝ}
    {buf : CompletionBuffer U w m} {f : Selection} {Sf V : Plane→ℝ}
    (data : ActualFixedRadiusCollarCorrection (ρ:=ρ) T U φ w r cap κ m B Mv buf f Sf V)
    (valid : U.valid) (valid' : (bridgeAdmissionGeometry U cap).valid)
    (Bm1 : 1≤Bmix) (ord : orderTwo T) (rows : RowBound (oriented T w).1 Bmix)
    (faces : HermiteMixedFaces T (bridgeAdmissionGeometry U cap) d r h0 Bmix)
    (geom : ActualFlowComparatorGeometry (bridgeAdmissionGeometry U cap) f w r)
    {z L : ℝ} (hz : z∈fixedRadiusRetainedOverlap U r) (hl : L∈Icc U.Llo U.Lhi) :
    let U' := bridgeAdmissionGeometry U cap
    HasDerivAt (fun t=>fixedRadiusGamma T w r V (t,L))
      (fixedRadiusNormalRate U' f w r (z,L)*fixedRadiusGamma T w r V (z,L)+
        outward w*fixedRadiusSourceDensity T U' f w r (z,L)) z := by
  let U' := bridgeAdmissionGeometry U cap
  let j := innerComparatorColumns U' f w r L
  let q := OverlapOrbit.base w L (r*z)
  let a := j.a z
  let p := j.p z
  let Q := fixedRadiusActualCoefficient T U' f w r z L
  let s := outward w
  let D := axisPartial (1,0) V q
  have rp := faces.radius.1
  obtain ⟨b,c,R⟩ := actual_fixed_radius_overlap_coefficients data valid valid' Bm1 ord rows faces geom hz hl
  have e := data.equation q
  unfold continuousNormalOperator at e
  rw [b,c,R] at e
  change -s*r^2*a*D+r*p*V q=r*(p*heightShift T-s*Q) at e
  have relation : a*(s*r*D)-p*(V q-heightShift T)=s*Q := by
    apply mul_left_cancel₀ rp.ne'
    linear_combination -e
  have ap : 0<a := (by norm_num : (0:ℝ)<1/16).trans_le
    ((actual_inner_comparator_derivatives valid' rp hl geom).physical z
      (fixed_radius_overlap_bridge_subset valid rp (fixed_radius_retained_overlap_subset valid rp hz))).2.2.1
  have read : s*r*D=p/a*(V q-heightShift T)+s*(Q/a) := by
    field_simp [ap.ne']
    linear_combination relation
  exact (fixed_radius_gamma_spatial (T:=T) (w:=w) (r:=r) (z:=z) (L:=L) data.correction).congr_deriv read

/-- Exact app-tr:continuous-compatibility on the original physical
overlap inside the admitted R36 rectangle, including its closed
faces. This uses the FULL zero-step residual and the R09 equation;
there is no cell-density or differentiated O-bound premise. -/
theorem actual_fixed_radius_continuous_compatibility {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {φ : ℝ→ℝ} {w : Wing} {r cap κ m B Mv d h0 Bmix Kq : ℝ}
    {buf : CompletionBuffer U w m} {f : Selection} {Sf V : Plane→ℝ}
    (data : ActualFixedRadiusCollarCorrection (ρ:=ρ) T U φ w r cap κ m B Mv buf f Sf V)
    (valid : U.valid) (valid' : (bridgeAdmissionGeometry U cap).valid)
    (Bm1 : 1≤Bmix) (ord : orderTwo T) (rows : RowBound (oriented T w).1 Bmix)
    (faces : HermiteMixedFaces T (bridgeAdmissionGeometry U cap) d r h0 Bmix)
    (geom : ActualFlowComparatorGeometry (bridgeAdmissionGeometry U cap) f w r)
    (kernel : QuadratureSpatialJet (fixedRadiusQuadratureRect (bridgeAdmissionGeometry U cap) r)
      (fixedRadiusNormalKernel (bridgeAdmissionGeometry U cap) f w r)
      (quadratureKernelColumn (bridgeAdmissionGeometry U cap) f w r) Kq)
    {z L : ℝ} (hz : z∈fixedRadiusRetainedOverlap U r) (hl : L∈Icc U.Llo U.Lhi) :
    let U' := bridgeAdmissionGeometry U cap
    HasDerivWithinAt (fun t=>fixedRadiusNormalKernel U' f w r (t,L)*fixedRadiusGamma T w r V (t,L))
      (outward w*fixedRadiusWeightedSource T U' f w r (z,L))
      (fixedRadiusRetainedOverlap U r) z := by
  let U' := bridgeAdmissionGeometry U cap
  let I := fixedRadiusRetainedOverlap U r
  let G := fixedRadiusNormalKernel U' f w r
  let v := fixedRadiusGamma T w r V
  have rp := faces.radius.1
  have gamma := actual_fixed_radius_gamma_equation data valid valid' Bm1 ord rows faces geom hz hl
  have kg := (kernel.regular (z,L) (fixed_radius_overlap_rectangle valid rp hz hl)).comp_hasDerivWithinAt z
    ((hasDerivAt_id' z).prodMk (hasDerivAt_const z L)).hasDerivWithinAt
    (s:=I) (fun t ht=>fixed_radius_overlap_rectangle valid rp ht hl)
  rw [fixed_radius_normal_kernel_column_apply] at kg
  simp only [mul_one,mul_zero,add_zero] at kg
  have both := kg.mul gamma.hasDerivWithinAt
  apply both.congr_deriv
  change -(G (z,L))*fixedRadiusNormalRate U' f w r (z,L)*v (z,L)+
    G (z,L)*(fixedRadiusNormalRate U' f w r (z,L)*v (z,L)+outward w*fixedRadiusSourceDensity T U' f w r (z,L))=_
  unfold fixedRadiusWeightedSource
  ring

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
