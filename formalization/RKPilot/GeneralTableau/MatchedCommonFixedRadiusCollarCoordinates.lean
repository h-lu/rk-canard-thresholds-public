module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusKernelColumns
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeCorrectedHessian

/-! R38. Read the original R25 flow/correction on the actual physical
collar/bridge overlap. The zero-step cubic coefficient is the full
R34 coefficient, not its small-radius Hermite approximation. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot.Sharp
open scoped Topology ContDiff
noncomputable section

/-- The whole original physical overlap, in the outward divided coordinate. -/
def fixedRadiusCollarOverlap (U : Uniform) (r : ℝ) : Set ℝ :=
  Icc (U.δ/(2*r)) (U.δ/r)

/-- Its part in the already admitted R36 quadrature rectangle. No section
or physical collar is moved; in R38 the retained endpoint must lie here. -/
def fixedRadiusRetainedOverlap (U : Uniform) (r : ℝ) : Set ℝ :=
  Icc (U.δ/(2*r)) (fixedRadiusQuadratureEnd U r)

/-- These are the literal reference and correction clauses of the
accepted ActualAmbientBridgeCorrectedHessian witness. The buffer is on
the original U, and the physical graph is on bridgeAdmissionGeometry U cap.
Sf and V are inputs, not newly selected functions. -/
structure ActualFixedRadiusCollarCorrection {ρ : Radii} {n : ℕ} (T : Table n)
    (U : Uniform) (φ : ℝ→ℝ) (w : Wing) (r cap κ m B Mv : ℝ)
    (buf : CompletionBuffer U w m) (f : Selection) (Sf V : Plane→ℝ) : Prop where
  margin : 0<m
  physical : flowOK (bridgeAdmissionGeometry U cap) φ (canonicalDatum ρ) r f
  criticalPlateau : ∀ x, |x|≤3*U.δ → φ x=x^2
  outerHeight : f.m w=(fun x L=>φ x+r^2*Sf (x,L))
  reference : boundedJointJet 6 B Sf
  correction : boundedJointJet 4 Mv V
  equation : ∀ q, continuousNormalOperator w (r^2) κ buf.χ₁ Sf V q=
    commonCubicSource w (r^2) (Cubic.alpha (oriented T w))
      (Cubic.beta (oriented T w)) buf.χ₀ Sf q

/-- Read the needed clauses directly at the R25 selection's quantifier
levels: f and Sf are fixed at the radius, and V at the tableau, before h.
No additional regularity or overlap equation is required of that witness. -/
theorem fixed_radius_collar_correction_of_selected {ρ : Radii} {F : Family}
    {θ : F.Param} {U : Uniform} {φ : ℝ→ℝ} {w : Wing}
    {r cap m d B Mv : ℝ} {old : TransitionCompletion U}
    {buf : CompletionBuffer U w m} {f : Selection} {Sf V : Plane→ℝ}
    (mp : 0<m)
    (physical : flowOK (bridgeAdmissionGeometry U cap) φ (canonicalDatum ρ) r f)
    (plateau : ∀ x, |x|≤3*U.δ → φ x=x^2)
    (height : f.m w=(fun x L=>φ x+r^2*Sf (x,L)))
    (ref : TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B old Sf)
    (reg : boundedJointJet 4 Mv V)
    (law : ∀ q, continuousNormalOperator w (r^2) old.κ buf.χ₁ Sf V q=
      commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
        (Cubic.beta (oriented (F.atParam θ) w)) buf.χ₀ Sf q) :
    ActualFixedRadiusCollarCorrection (ρ:=ρ) (F.atParam θ) U φ w r cap old.κ m B Mv buf f Sf V :=
  ⟨mp,physical,plateau,height,ref.joint,reg,law⟩

theorem fixed_radius_retained_overlap_subset {U : Uniform} (valid : U.valid)
    {r : ℝ} (rp : 0<r) :
    fixedRadiusRetainedOverlap U r⊆fixedRadiusCollarOverlap U r := by
  intro z hz
  exact ⟨hz.1,hz.2.trans (by
    unfold fixedRadiusQuadratureEnd
    linarith only [div_nonneg valid.1.le rp.le])⟩

theorem fixed_radius_overlap_bridge_subset {U : Uniform} (valid : U.valid)
    {r : ℝ} (rp : 0<r) :
    fixedRadiusCollarOverlap U r⊆Icc 0 (U.δ/r) :=
  fun _ hz=>⟨(div_nonneg valid.1.le (by positivity : 0≤2*r)).trans hz.1,hz.2⟩

theorem fixed_radius_overlap_rectangle {U : Uniform} (valid : U.valid)
    {r z L : ℝ} (rp : 0<r) (hz : z∈fixedRadiusRetainedOverlap U r)
    (hl : L∈Icc U.Llo U.Lhi) : (z,L)∈fixedRadiusQuadratureRect U r :=
  ⟨⟨(div_nonneg valid.1.le (by positivity : 0≤2*r)).trans hz.1,hz.2⟩,hl⟩

theorem fixed_radius_overlap_physical_mem {U : Uniform} (valid : U.valid)
    {r z : ℝ} (rp : 0<r) (w : Wing) (hz : z∈fixedRadiusCollarOverlap U r) :
    outward w*(r*z)∈collar U.δ w ∩ bridge U.δ w ∧
    |outward w*(r*z)|≤U.δ := by
  have lo : U.δ/2≤r*z := by
    have a := (div_le_iff₀ (show 0<2*r by positivity)).mp hz.1
    linarith only [a]
  have hi : r*z≤U.δ := by
    have a := (le_div_iff₀ rp).mp hz.2
    linarith only [a]
  have u0 : 0≤r*z := by linarith only [lo,valid.1]
  cases w <;> simp only [outward,neg_one_mul,one_mul,collar,bridge,mem_inter_iff,mem_Icc] <;>
    exact ⟨⟨⟨by linarith only [lo,hi,valid.1],by linarith only [lo,hi,valid.1]⟩,
      ⟨by linarith only [lo,hi,u0],by linarith only [lo,hi,u0]⟩⟩,
      abs_le.mpr ⟨by linarith only [hi,u0,valid.1],by linarith only [hi,u0,valid.1]⟩⟩

/-- The actual common cutoffs, including the extension field cutoff,
are exactly one on that physical overlap. -/
theorem fixed_radius_overlap_cutoffs {U : Uniform} (valid : U.valid)
    {w : Wing} {r z L m : ℝ} (rp : 0<r) (mp : 0<m)
    (buf : CompletionBuffer U w m)
    (hz : z∈fixedRadiusCollarOverlap U r) (hl : L∈Icc U.Llo U.Lhi) :
    buf.χ₀ (base w L (r*z))=1 ∧ buf.χ₁ (base w L (r*z))=1 := by
  let q := base w L (r*z)
  have core : q∈buf.core := buf.core_collar ⟨(fixed_radius_overlap_physical_mem valid rp w hz).1.1,hl⟩
  have one := buf.core_one q core
  exact ⟨one,buf.buffer q (by rw [one]; norm_num) q
    (by rw [sub_self,norm_zero]; exact le_min mp.le (by norm_num))⟩

theorem fixed_radius_overlap_height {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {φ : ℝ→ℝ} {w : Wing} {r cap κ m B Mv : ℝ}
    {buf : CompletionBuffer U w m} {f : Selection} {Sf V : Plane→ℝ}
    (data : ActualFixedRadiusCollarCorrection (ρ:=ρ) T U φ w r cap κ m B Mv buf f Sf V)
    (valid : U.valid) (rp : 0<r) {z L : ℝ}
    (hz : z∈fixedRadiusCollarOverlap U r) (hl : L∈Icc U.Llo U.Lhi) :
    (innerComparatorColumns U f w r L).Y z=z^2+Sf (base w L (r*z)) := by
  let x := outward w*(r*z)
  have hx := fixed_radius_overlap_physical_mem valid rp w hz
  have pasted := (data.physical.1 w).1 x hx.1 L hl
  have plate := data.criticalPlateau x (by linarith only [hx.2,valid.1])
  have outer := congrFun (congrFun data.outerHeight x) L
  change f.m w x L=φ x+r^2*Sf (x,L) at outer
  change orientedFlowHeight f w (r*z,L)/r^2=z^2+Sf (x,L)
  change f.u w x L/r^2=_
  rw [←pasted,outer,plate]
  have xx : x^2=r^2*z^2 := by unfold x; cases w <;> simp only [outward,neg_one_mul,one_mul] <;> ring
  rw [xx]
  field_simp [rp.ne']

/-- Spatial tangency of the same reference, at every point of the
original overlap, including both closed faces. The derivative is
identified by the actual overlap equality, not by density of RK cells. -/
theorem fixed_radius_overlap_tangent {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {φ : ℝ→ℝ} {w : Wing} {r cap κ m B Mv : ℝ}
    {buf : CompletionBuffer U w m} {f : Selection} {Sf V : Plane→ℝ}
    (data : ActualFixedRadiusCollarCorrection (ρ:=ρ) T U φ w r cap κ m B Mv buf f Sf V)
    (valid : U.valid) (rp : 0<r) (geom : ActualFlowComparatorGeometry U f w r)
    {z L : ℝ} (hz : z∈fixedRadiusCollarOverlap U r) (hl : L∈Icc U.Llo U.Lhi) :
    let j := innerComparatorColumns U f w r L
    let q := base w L (r*z)
    Sf q= -j.a z ∧ r^2*axisPartial (1,0) Sf q=outward w*r*(j.p z-2*z) := by
  let j := innerComparatorColumns U f w r L
  let q := base w L (r*z)
  let I := fixedRadiusCollarOverlap U r
  let A := fun t=>base w L (r*t)
  have eq (t) (ht : t∈I) : j.Y t=t^2+Sf (A t) :=
    fixed_radius_overlap_height data valid rp ht hl
  have av : Sf q= -j.a z := by
    change Sf q= -(z^2-j.Y z)
    linarith only [eq z hz]
  have sub := fixed_radius_overlap_bridge_subset valid rp
  have actual := (actual_inner_comparator_derivatives valid rp hl geom).spatial z (sub hz)
  have inner : HasDerivWithinAt j.Y (j.p z) I z := actual.1.mono sub
  have ad : HasDerivAt A (outward w*r,0) z := by
    unfold A base
    simpa only [mul_one] using (((hasDerivAt_id' z).const_mul r).const_mul (outward w)).prodMk (hasDerivAt_const z L)
  have reg := (data.reference.1.differentiable (by decide)) (A z)
  have outer := (reg.hasFDerivAt.comp_hasDerivAt z ad)
  have od : HasDerivAt (fun t=>Sf (A t)) (outward w*r*axisPartial (1,0) Sf q) z := by
    have col : fderiv ℝ Sf q (outward w*r,0)=outward w*r*axisPartial (1,0) Sf q := by
      rw [show ((outward w*r,0):Plane)=(outward w*r) • ((1,0):Plane) by simp, map_smul]
      rfl
    change HasDerivAt (fun t=>Sf (A t)) (fderiv ℝ Sf q (outward w*r,0)) z at outer
    rwa [col] at outer
  have both : HasDerivWithinAt j.Y (2*z+outward w*r*axisPartial (1,0) Sf q) I z := by
    apply (((hasDerivAt_id' z).pow 2).add od).hasDerivWithinAt.congr (fun t ht=>eq t ht) (eq z hz) |>.congr_deriv
    ring
  have lt : U.δ/(2*r)<U.δ/r := by
    have a := div_pos valid.1 rp
    rw [show U.δ/(2*r)=U.δ/r/2 by ring]
    linarith only [a]
  have uid : UniqueDiffWithinAt ℝ I z := uniqueDiffOn_Icc lt z hz
  have same := (inner.derivWithin uid).symm.trans (both.derivWithin uid)
  refine ⟨av,?_⟩
  cases w <;> simp only [outward,neg_one_mul,one_mul] at same ⊢
  · linear_combination r*same
  · linear_combination -r*same

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
