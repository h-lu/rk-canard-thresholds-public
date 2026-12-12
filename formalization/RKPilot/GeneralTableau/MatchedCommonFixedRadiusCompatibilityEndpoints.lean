module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusCompatibility
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusMultiplierRetained

/-! R38. Endpoint independence on the admitted physical overlap, and
cancellation of the actual moving terminal column. The retained phase
will remain the R37 one. No fixed-count extension outside its germ
is used. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot.Sharp
open A06 FoldResidual
open scoped Topology ContDiff
noncomputable section

/-- The continuous stopped expression, evaluated at a specified endpoint. -/
def fixedRadiusStoppedAt {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (r : ℝ) (V : Plane→ℝ) (p : Plane) : ℝ :=
  fixedRadiusNormalKernel U f w r p*fixedRadiusGamma T w r V p-
    outward w*quadraturePrimitive (fixedRadiusWeightedSource T U f w r) p

/-- The original inner launch radius, not a moved numerical terminal. -/
def fixedRadiusStoppedAnchor {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (r : ℝ) (V : Plane→ℝ) (L : ℝ) : ℝ :=
  fixedRadiusStoppedAt T U f w r V (3*U.δ/(4*r),L)

/-- The fixed-abscissa L column of the stopped expression. The
kernel term is the exact L derivative of its normal-rate integral.
The V term differentiates the original joint correction. -/
def fixedRadiusStoppedLColumn {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (r : ℝ) (V : Plane→ℝ) (p : Plane) : ℝ :=
  (-(fixedRadiusNormalKernel U f w r p)*
      (∫ z in (0:ℝ)..p.1,quadratureRateColumn U f w r (z,p.2) (0,1)))*
      fixedRadiusGamma T w r V p+
    fixedRadiusNormalKernel U f w r p*axisPartial (0,1) V (OverlapOrbit.base w p.2 (r*p.1))-
    outward w*(∫ z in (0:ℝ)..p.1,quadratureWeightedSourceColumn T U f w r (z,p.2) (0,1))

theorem fixed_radius_anchor_mem {U : Uniform} (valid : U.valid) {r : ℝ} (rp : 0<r) :
    3*U.δ/(4*r)∈fixedRadiusRetainedOverlap U r := by
  change U.δ/(2*r)≤3*U.δ/(4*r) ∧ 3*U.δ/(4*r)≤fixedRadiusQuadratureEnd U r
  unfold fixedRadiusQuadratureEnd
  rw [show U.δ/(2*r)=U.δ/r/2 by ring,show 3*U.δ/(4*r)=3/4*(U.δ/r) by ring]
  have e := div_nonneg valid.1.le rp.le
  exact ⟨by linarith only [e],by linarith only [e]⟩

theorem fixed_radius_gamma_moving {n : ℕ} {T : Table n} {V : Plane→ℝ} {w : Wing}
    {r L v Mv : ℝ} {I : Set ℝ} {Z : ℝ→ℝ}
    (reg : boundedJointJet 4 Mv V) (dz : HasDerivWithinAt Z v I L) :
    HasDerivWithinAt (fun l=>fixedRadiusGamma T w r V (Z l,l))
      ((outward w*r*axisPartial (1,0) V (OverlapOrbit.base w L (r*Z L)))*v+
        axisPartial (0,1) V (OverlapOrbit.base w L (r*Z L))) I L := by
  let A := fun l=>OverlapOrbit.base w l (r*Z l)
  let q := A L
  have ad : HasDerivWithinAt A (outward w*(r*v),1) I L :=
    ((dz.const_mul r).const_mul (outward w)).prodMk (hasDerivAt_id' L).hasDerivWithinAt
  have d := (((reg.1.differentiable (by decide) q).hasFDerivAt.comp_hasDerivWithinAt (f:=A) L ad).sub_const (heightShift T))
  change HasDerivWithinAt (fun l=>V (A l)-heightShift T) (fderiv ℝ V q (outward w*(r*v),1)) I L at d
  have col : fderiv ℝ V q (outward w*(r*v),1)=
      (outward w*r*axisPartial (1,0) V q)*v+axisPartial (0,1) V q := by
    rw [show ((outward w*(r*v),1):Plane)= (outward w*(r*v)) • ((1,0):Plane)+(0,1) by simp,
      map_add,map_smul]
    unfold axisPartial
    simp only [smul_eq_mul]
    ring
  rw [col] at d
  exact d

set_option maxHeartbeats 1500000 in
/-- The continuous stopped expression has exactly zero spatial
derivative in the admitted overlap. -/
theorem actual_fixed_radius_stopped_spatial_zero {ρ : Radii} {n : ℕ} {T : Table n}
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
    (source : QuadratureSpatialJet (fixedRadiusQuadratureRect (bridgeAdmissionGeometry U cap) r)
      (fixedRadiusWeightedSource T (bridgeAdmissionGeometry U cap) f w r)
      (quadratureWeightedSourceColumn T (bridgeAdmissionGeometry U cap) f w r) Kq)
    {z L : ℝ} (hz : z∈fixedRadiusRetainedOverlap U r) (hl : L∈Icc U.Llo U.Lhi) :
    HasDerivWithinAt (fun t=>fixedRadiusStoppedAt T (bridgeAdmissionGeometry U cap) f w r V (t,L))
      0 (fixedRadiusRetainedOverlap U r) z := by
  let U' := bridgeAdmissionGeometry U cap
  let I := fixedRadiusRetainedOverlap U r
  let F := fixedRadiusWeightedSource T U' f w r
  let C := quadratureWeightedSourceColumn T U' f w r
  have rp := faces.radius.1
  have Z0 : 0≤fixedRadiusQuadratureEnd U' r := by unfold fixedRadiusQuadratureEnd; exact div_nonneg (mul_nonneg (by norm_num) (div_nonneg valid.1.le rp.le)) (by norm_num)
  have prim := (quadrature_primitive_regular Z0 source).1 (z,L) (fixed_radius_overlap_rectangle valid rp hz hl)
  have dp := prim.comp_hasDerivWithinAt z
    ((hasDerivAt_id' z).prodMk (hasDerivAt_const z L)).hasDerivWithinAt
    (s:=I) (fun t ht=>fixed_radius_overlap_rectangle valid rp ht hl)
  change HasDerivWithinAt (fun t=>quadraturePrimitive F (t,L)) (quadraturePrimitiveColumn F C (z,L) (1,0)) I z at dp
  rw [show quadraturePrimitiveColumn F C (z,L) (1,0)=F (z,L) by simp [quadraturePrimitiveColumn,comparatorColumns_apply]] at dp
  have prod := actual_fixed_radius_continuous_compatibility data valid valid' Bm1 ord rows faces geom kernel hz hl
  exact (prod.sub (dp.const_mul (outward w))).congr_deriv (sub_self _)

set_option maxHeartbeats 1500000 in
/-- Endpoint independence is proved on one connected, verified
subband of the original collar overlap. It is enough for the
actual R37 terminals. -/
theorem actual_fixed_radius_stopped_endpoint_independent {ρ : Radii} {n : ℕ} {T : Table n}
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
    (source : QuadratureSpatialJet (fixedRadiusQuadratureRect (bridgeAdmissionGeometry U cap) r)
      (fixedRadiusWeightedSource T (bridgeAdmissionGeometry U cap) f w r)
      (quadratureWeightedSourceColumn T (bridgeAdmissionGeometry U cap) f w r) Kq)
    {z L : ℝ} (hz : z∈fixedRadiusRetainedOverlap U r) (hl : L∈Icc U.Llo U.Lhi) :
    fixedRadiusStoppedAt T (bridgeAdmissionGeometry U cap) f w r V (z,L)=
      fixedRadiusStoppedAnchor T (bridgeAdmissionGeometry U cap) f w r V L := by
  let U' := bridgeAdmissionGeometry U cap
  let I := fixedRadiusRetainedOverlap U r
  let F := fun t=>fixedRadiusStoppedAt T U' f w r V (t,L)
  let z0 := 3*U.δ/(4*r)
  have h0 : z0∈I := fixed_radius_anchor_mem valid faces.radius.1
  have der (t : ℝ) (ht : t∈I) : HasDerivWithinAt F 0 I t :=
    actual_fixed_radius_stopped_spatial_zero data valid valid' Bm1 ord rows faces geom kernel source ht hl
  have b := (convex_Icc (U.δ/(2*r)) (fixedRadiusQuadratureEnd U r)).norm_image_sub_le_of_norm_hasDerivWithin_le
    der (fun t ht=>show ‖(0:ℝ)‖≤0 by simp) h0 hz
  change F z=F z0
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using b) (norm_nonneg _)))

/-- Literal readback at the original moving radius. -/
theorem fixed_radius_stopped_at_terminal {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) {r : ℝ} (rp : 0<r) (N : ℕ) (p : ℕ→ℝ→Plane) (V : Plane→ℝ) (l : ℝ) :
    retainedFixedRadiusContinuousStoppedExpression T U f w r N p V l=
      fixedRadiusStoppedAt T U f w r V ((p N l).1/r,l) := by
  unfold retainedFixedRadiusContinuousStoppedExpression fixedRadiusStoppedAt fixedRadiusGamma
    retainedHermiteCorrection OverlapOrbit.base quadraturePrimitive
  dsimp only
  rw [show r*((p N l).1/r)=(p N l).1 by field_simp [rp.ne']]

/-- The actual R37 terminal stays in the verified overlap in its
within-I fixed-count germ. The lower face follows from the real
launch radius and continuity; the upper face is the R36 buffer. -/
theorem actual_fixed_radius_terminal_overlap {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h Kmesh L Cquad : ℝ}
    {N : ℕ} {p : ℕ→ℝ→Plane} (valid : U.valid) (rp : 0<r)
    (_hl : L∈Icc U.Llo U.Lhi)
    (motion : FixedRadiusRetainedNodeMotion (ρ:=ρ) T U f w d r h Kmesh L N p)
    (quad : ActualRetainedFixedRadiusQuadrature T U f w r h L Cquad N p)
    (radius : 3*U.δ/(4*r)≤(p N L).1/r) :
    ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,(p N l).1/r∈fixedRadiusRetainedOverlap U r := by
  let Z := fun l=>(p N l).1/r
  have e : U.δ/(2*r)<3*U.δ/(4*r) := by
    rw [show U.δ/(2*r)=U.δ/r/2 by ring,show 3*U.δ/(4*r)=3/4*(U.δ/r) by ring]
    linarith only [div_pos valid.1 rp]
  have d := ((motion.base N le_rfl).1.div_const r).continuousAt
  have lo : ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,U.δ/(2*r)<Z l :=
    (d.eventually (eventually_gt_nhds (e.trans_le radius))).filter_mono nhdsWithin_le_nhds
  filter_upwards [lo,quad.buffer N le_rfl] with l a b
  exact ⟨a.le,b.1.2⟩

set_option maxHeartbeats 1800000 in
/-- The true total L derivative at the numerical moving terminal.
Both endpoint velocities appear in the chain rule and then cancel
by continuous compatibility, leaving precisely the fixed-abscissa
column at that terminal. -/
theorem actual_fixed_radius_moving_terminal_cancellation {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {φ : ℝ→ℝ} {w : Wing} {r cap κ m B Mv d h0 Bmix h Kmesh L Cquad : ℝ}
    {buf : CompletionBuffer U w m} {f : Selection} {Sf V : Plane→ℝ}
    {N : ℕ} {p : ℕ→ℝ→Plane}
    (data : ActualFixedRadiusCollarCorrection (ρ:=ρ) T U φ w r cap κ m B Mv buf f Sf V)
    (valid : U.valid) (valid' : (bridgeAdmissionGeometry U cap).valid)
    (Bm1 : 1≤Bmix) (ord : orderTwo T) (rows : RowBound (oriented T w).1 Bmix)
    (faces : HermiteMixedFaces T (bridgeAdmissionGeometry U cap) d r h0 Bmix)
    (geom : ActualFlowComparatorGeometry (bridgeAdmissionGeometry U cap) f w r)
    (hl : L∈Icc U.Llo U.Lhi)
    (motion : FixedRadiusRetainedNodeMotion (ρ:=ρ) T (bridgeAdmissionGeometry U cap) f w d r h Kmesh L N p)
    (quad : ActualRetainedFixedRadiusQuadrature T (bridgeAdmissionGeometry U cap) f w r h L Cquad N p)
    (radius : 3*U.δ/(4*r)≤(p N L).1/r) :
    let U' := bridgeAdmissionGeometry U cap
    HasDerivWithinAt (retainedFixedRadiusContinuousStoppedExpression T U' f w r N p V)
      (fixedRadiusStoppedLColumn T U' f w r V ((p N L).1/r,L)) (Icc U.Llo U.Lhi) L := by
  let U' := bridgeAdmissionGeometry U cap
  let I := Icc U.Llo U.Lhi
  let Z := fun l=>(p N l).1/r
  let v := deriv (fun l=>(p N l).1) L/r
  let q := (Z L,L)
  let G := fixedRadiusNormalKernel U' f w r
  let a := fixedRadiusGamma T w r V
  let F := fixedRadiusWeightedSource T U' f w r
  have rp := faces.radius.1
  have near := actual_fixed_radius_terminal_overlap valid' rp hl motion quad radius
  have atL := near.self_of_nhdsWithin hl
  have dz : HasDerivWithinAt Z v I L := ((motion.base N le_rfl).1.div_const r).hasDerivWithinAt
  have dg := fixed_radius_gamma_moving (T:=T) (w:=w) (r:=r) data.correction dz
  have slope := ((fixed_radius_gamma_spatial (T:=T) (w:=w) (r:=r) (z:=Z L) (L:=L) data.correction).deriv).symm.trans
    ((actual_fixed_radius_gamma_equation data valid valid' Bm1 ord rows faces geom atL hl).deriv)
  have kg := quad.kernelColumn N le_rfl
  rw [fixed_radius_normal_kernel_column_apply] at kg
  simp only [mul_one] at kg
  have sp := quad.sourceColumn N le_rfl
  change HasDerivWithinAt (fun l=>quadraturePrimitive F (Z l,l))
    (F q*v+(∫ z in (0:ℝ)..Z L,quadratureWeightedSourceColumn T U' f w r (z,L) (0,1))) I L at sp
  rw [slope] at dg
  have ds := (kg.mul dg).sub (sp.const_mul (outward w))
  have dc : HasDerivWithinAt (fun l=>fixedRadiusStoppedAt T U' f w r V (Z l,l))
      (fixedRadiusStoppedLColumn T U' f w r V q) I L := by
    apply ds.congr_deriv
    change -(G q)*(fixedRadiusNormalRate U' f w r q*v+
      (∫ z in (0:ℝ)..Z L,quadratureRateColumn U' f w r (z,L) (0,1)))*a q+
      G q*((fixedRadiusNormalRate U' f w r q*a q+outward w*fixedRadiusSourceDensity T U' f w r q)*v+
        axisPartial (0,1) V (OverlapOrbit.base w L (r*Z L)))-
      outward w*(F q*v+(∫ z in (0:ℝ)..Z L,quadratureWeightedSourceColumn T U' f w r (z,L) (0,1)))=_
    unfold fixedRadiusStoppedLColumn F fixedRadiusWeightedSource
    change _= -(G q)*(∫ z in (0:ℝ)..Z L,quadratureRateColumn U' f w r (z,L) (0,1))*a q+
      G q*axisPartial (0,1) V (OverlapOrbit.base w L (r*Z L))-
      outward w*(∫ z in (0:ℝ)..Z L,quadratureWeightedSourceColumn T U' f w r (z,L) (0,1))
    ring
  exact dc.congr (fun l _=>fixed_radius_stopped_at_terminal T U' f w rp N p V l)
    (fixed_radius_stopped_at_terminal T U' f w rp N p V L)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
