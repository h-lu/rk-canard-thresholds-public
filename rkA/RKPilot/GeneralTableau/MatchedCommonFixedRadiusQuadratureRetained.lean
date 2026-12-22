module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusQuadraturePrefix

/-! R36. Read the continuous rate and full cubic-source quadrature
on the literal retained moving numerical chart. In particular the
upper endpoint is the actual stopping point, not a fixed cutoff. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport Finset
open A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

def retainedNormalQuadratureError (U : Uniform) (f : Selection) (w : Wing) (r h : ℝ)
    (p : ℕ→ℝ→Plane) (j : ℕ) (l : ℝ) : ℝ :=
  (∫ z in (0:ℝ)..(p j l).1/r,fixedRadiusNormalRate U f w r (z,l))-
    (h*r)*∑ k∈range j,(innerComparatorColumns U f w r l).p ((p k l).1/r)

def retainedCubicQuadratureError {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (r h : ℝ) (p : ℕ→ℝ→Plane) (j : ℕ) (l : ℝ) : ℝ :=
  (∫ z in (0:ℝ)..(p j l).1/r,fixedRadiusWeightedSource T U f w r (z,l))-
    (h*r)*∑ k∈range j,fixedRadiusNormalKernel U f w r ((p k l).1/r,l)*retainedFixedRadiusCoefficient T U f w r p k l

/-- Both literal accumulated quadratures and their moving endpoint
columns on every prefix (including N). The derivative of G and of
the integral keep the actual phase velocity. -/
structure ActualRetainedFixedRadiusQuadrature {n : ℕ} (T : Table n)
    (U : Uniform) (f : Selection) (w : Wing) (r h L C : ℝ) (N : ℕ)
    (p : ℕ→ℝ→Plane) : Prop where
  buffer : ∀ k≤N,∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,((p k l).1/r,l)∈fixedRadiusQuadratureRect U r
  zero : (fun l=>(p 0 l).1/r)=ᶠ[𝓝[Icc U.Llo U.Lhi] L] fun _=>0
  normal : ∀ j≤N,FixedRadiusMovingQuadraturePrefixBound (Icc U.Llo U.Lhi) L (h*r) C
    (retainedNormalQuadratureError U f w r h p j)
  source : ∀ j≤N,FixedRadiusMovingQuadraturePrefixBound (Icc U.Llo U.Lhi) L (h*r) C
    (retainedCubicQuadratureError T U f w r h p j)
  kernelColumn : ∀ j≤N,HasDerivWithinAt
    (fun l=>fixedRadiusNormalKernel U f w r ((p j l).1/r,l))
    (quadratureKernelColumn U f w r ((p j L).1/r,L) (deriv (fun l=>(p j l).1) L/r,1))
    (Icc U.Llo U.Lhi) L
  sourceColumn : ∀ j≤N,HasDerivWithinAt
    (fun l=>∫ z in (0:ℝ)..(p j l).1/r,fixedRadiusWeightedSource T U f w r (z,l))
    (fixedRadiusWeightedSource T U f w r ((p j L).1/r,L)*(deriv (fun l=>(p j l).1) L/r)+
      (∫ z in (0:ℝ)..(p j L).1/r,quadratureWeightedSourceColumn T U f w r (z,L) (0,1)))
    (Icc U.Llo U.Lhi) L

set_option maxHeartbeats 2600000 in
theorem actual_fixed_radius_retained_quadratures {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h Cl Kmesh Cmult L K Dtime Btime Ctime : ℝ}
    {N : ℕ} {p : ℕ→ℝ→Plane}
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (hl : L∈Icc U.Llo U.Lhi)
    (Km0 : 0≤Kmesh) (K1 : 1≤K) (D0 : 0≤Dtime) (C0 : 0≤Ctime)
    (geom : ActualFlowComparatorGeometry U f w r)
    (normal : QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fixedRadiusNormalRate U f w r)
      (quadratureRateColumn U f w r) K)
    (kernel : QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fixedRadiusNormalKernel U f w r)
      (quadratureKernelColumn U f w r) K)
    (source : QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fixedRadiusWeightedSource T U f w r)
      (quadratureWeightedSourceColumn T U f w r) K)
    (speed : QuadratureSpatialJet (fixedRadiusQuadratureRect U r)
      (fun p=>fixedRadiusFlowSpeed U f w r p.1 p.2) (quadratureSpeedColumn U f w r) K)
    (chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N p)
    (motion : FixedRadiusRetainedNodeMotion (ρ:=ρ) T U f w d r h Kmesh L N p)
    (near : ∀ i≤N,∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,((p i l).1/r,l)∈fixedRadiusQuadratureRect U r)
    (zero : (fun l=>(p 0 l).1/r)=ᶠ[𝓝[Icc U.Llo U.Lhi] L] fun _=>0)
    (time : ∀ k<N,FixedRadiusMeshTimeExpansion U f w r h L Dtime Btime Ctime (p (k+1)) (p k)) :
    ActualRetainedFixedRadiusQuadrature T U f w r h L
      (8*(U.δ/r)*fixedRadiusQuadratureCellBudget K (Kmesh*U.δ) Dtime Ctime) N p := by
  let I := Icc U.Llo U.Lhi
  let D := fixedRadiusQuadratureRect U r
  let z := fun j l=>(p j l).1/r
  let a := fun j l=>fixedRadiusFlowSpeed U f w r (z j l) l
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have atL (j : ℕ) (hj : j≤N) : (z j L,L)∈D := by
    have e : L∈{l | (z j l,l)∈D} := mem_of_mem_nhdsWithin hl (near j hj)
    exact e
  have speedPos (q : Plane) (hq : q∈D) : 0<fixedRadiusFlowSpeed U f w r q.1 q.2 :=
    (by norm_num : (0:ℝ)<1/16).trans_le
      ((actual_inner_comparator_derivatives valid rp hq.2 geom).physical q.1 (quadrature_rect_subset valid rp hq).1).2.2.1
  have nearAll (j : ℕ) (hj : j≤N) : ∀ᶠ l in 𝓝[I] L,∀ k<j,(z k l,l)∈D := by
    induction j with
    | zero => exact Eventually.of_forall (fun _ k hk=>by omega)
    | succ j ih =>
      filter_upwards [ih (by omega),near j (by omega)] with l h1 h2
      intro k hk
      by_cases eq : k=j
      · simpa only [eq] using h2
      · exact h1 k (by omega)
  have rate := actual_fixed_radius_retained_quadrature_prefix valid rp hp hl Km0 K1 D0 C0 geom
    normal speed chart motion near zero time
  have src := actual_fixed_radius_retained_quadrature_prefix valid rp hp hl Km0 K1 D0 C0 geom
    source speed chart motion near zero time
  refine ⟨near,zero,?_,?_,?_,?_⟩
  · intro j hj
    apply (rate j hj).congr hl uid
    filter_upwards [nearAll j hj] with l hn
    have sumEq : (∑ k∈range j,a k l*fixedRadiusNormalRate U f w r (z k l,l))=
        ∑ k∈range j,(innerComparatorColumns U f w r l).p (z k l) := by
      apply sum_congr rfl
      intro k hk
      have nz : a k l≠0 := (speedPos _ (hn k (mem_range.mp hk))).ne'
      change a k l*((innerComparatorColumns U f w r l).p (z k l)/a k l)=_
      field_simp [nz]
    unfold retainedNormalQuadratureError retainedQuadratureError quadraturePrimitive
    change _-(h*r)*_=_-(h*r)*∑ k∈range j,a k l*fixedRadiusNormalRate U f w r (z k l,l)
    rw [sumEq]
  · intro j hj
    apply (src j hj).congr hl uid
    filter_upwards [nearAll j hj] with l hn
    have sumEq : (∑ k∈range j,a k l*fixedRadiusWeightedSource T U f w r (z k l,l))=
      ∑ k∈range j,fixedRadiusNormalKernel U f w r (z k l,l)*retainedFixedRadiusCoefficient T U f w r p k l := by
      apply sum_congr rfl
      intro k hk
      have nz : a k l≠0 := (speedPos _ (hn k (mem_range.mp hk))).ne'
      change a k l*(fixedRadiusNormalKernel U f w r (z k l,l)*(retainedFixedRadiusCoefficient T U f w r p k l/a k l))=_
      field_simp [nz]
    unfold retainedCubicQuadratureError retainedQuadratureError quadraturePrimitive
    change _-(h*r)*_=_-(h*r)*∑ k∈range j,a k l*fixedRadiusWeightedSource T U f w r (z k l,l)
    rw [sumEq]
  · intro j hj
    exact quadrature_moving_column kernel.regular (atL j hj) (near j hj)
      ((motion.base j hj).1.div_const r).hasDerivWithinAt
  · intro j hj
    have Z0 : 0≤fixedRadiusQuadratureEnd U r := by unfold fixedRadiusQuadratureEnd; have := valid.1; positivity
    have prim := (quadrature_primitive_regular Z0 source).1
    have e := quadrature_moving_column prim (atL j hj) (near j hj) ((motion.base j hj).1.div_const r).hasDerivWithinAt
    simpa only [quadraturePrimitiveColumn,comparatorColumns_apply,mul_one,quadraturePrimitive] using e

/-- The continuous stopped expression at the actual numerical terminal,
with the same h-independent V. Independence of that terminal is NOT
part of this definition. -/
def retainedFixedRadiusContinuousStoppedExpression {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (r : ℝ) (N : ℕ) (p : ℕ→ℝ→Plane) (V : Plane→ℝ) (l : ℝ) : ℝ :=
  fixedRadiusNormalKernel U f w r ((p N l).1/r,l)*(retainedHermiteCorrection V w (p N) l-heightShift T)-
    outward w*(∫ z in (0:ℝ)..(p N l).1/r,fixedRadiusWeightedSource T U f w r (z,l))

/-- Precisely the multiplier-product error that still separates
the discrete stopped sum and the continuous one. It contains the
terminal product error as well as every forced prefix error. -/
def retainedFixedRadiusMultiplierGap {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (d r h : ℝ) (N : ℕ) (p : ℕ→ℝ→Plane) (V : Plane→ℝ) (l : ℝ) : ℝ :=
  let A := actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p
  let E := fun j=>retainedHermitePrefix A j l-fixedRadiusNormalKernel U f w r ((p j l).1/r,l)
  E N*(retainedHermiteCorrection V w (p N) l-heightShift T)-
    outward w*(h*r)*∑ k∈range N,E k*retainedFixedRadiusCoefficient T U f w r p k l

theorem retained_fixed_radius_continuous_stopped_identity {ρ : Radii} {n : ℕ} (T : Table n)
    (U : Uniform) (f : Selection) (w : Wing) (d r h : ℝ) (N : ℕ)
    (p : ℕ→ℝ→Plane) (V : Plane→ℝ) (l : ℝ) :
    retainedFixedRadiusStoppedExpression (ρ:=ρ) T U f w d r h N p V l-
      retainedFixedRadiusContinuousStoppedExpression T U f w r N p V l-
      retainedFixedRadiusMultiplierGap (ρ:=ρ) T U f w d r h N p V l=
      outward w*retainedCubicQuadratureError T U f w r h p N l := by
  unfold retainedFixedRadiusStoppedExpression retainedFixedRadiusContinuousStoppedExpression
    retainedFixedRadiusMultiplierGap retainedCubicQuadratureError
  dsimp only
  simp_rw [sub_mul,Finset.sum_sub_distrib]
  ring

structure FixedRadiusStoppedQuadratureReadback {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (d r h L C : ℝ) (N : ℕ) (p : ℕ→ℝ→Plane) (V : Plane→ℝ) (cn : ℝ→ℝ) : Prop where
  continuousColumn : let I := Icc U.Llo U.Lhi
    let Fc := retainedFixedRadiusContinuousStoppedExpression T U f w r N p V
    HasDerivWithinAt Fc (derivWithin Fc I L) I L
  multiplierGapColumn : let I := Icc U.Llo U.Lhi
    let R := retainedFixedRadiusMultiplierGap (ρ:=ρ) T U f w d r h N p V
    HasDerivWithinAt R (derivWithin R I L) I L
  errorColumn : let I := Icc U.Llo U.Lhi
    let Fc := retainedFixedRadiusContinuousStoppedExpression T U f w r N p V
    let R := retainedFixedRadiusMultiplierGap (ρ:=ρ) T U f w d r h N p V
    HasDerivWithinAt (fun l=>cn l-Fc l-R l) (derivWithin cn I L-derivWithin Fc I L-derivWithin R I L) I L
  value : let Fc := retainedFixedRadiusContinuousStoppedExpression T U f w r N p V
    let R := retainedFixedRadiusMultiplierGap (ρ:=ρ) T U f w d r h N p V
    |cn L-Fc L-R L|≤C*h
  derivative : let I := Icc U.Llo U.Lhi
    let Fc := retainedFixedRadiusContinuousStoppedExpression T U f w r N p V
    let R := retainedFixedRadiusMultiplierGap (ρ:=ρ) T U f w d r h N p V
    |derivWithin cn I L-derivWithin Fc I L-derivWithin R I L|≤C*h

/-- The full actual normalized center comparison, modulo the *literal*
actual numerical multiplier-product gap. Neither a product limit nor
cancellation of the moving terminal is assumed in the estimate. -/
theorem actual_fixed_radius_continuous_stopped_readback {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h L C Ccenter : ℝ} {N : ℕ}
    {p : ℕ→ℝ→Plane} {V : Plane→ℝ} {cn : ℝ→ℝ} (valid : U.valid)
    (hl : L∈Icc U.Llo U.Lhi)
    (quad : ActualRetainedFixedRadiusQuadrature T U f w r h L C N p)
    (corr : HasDerivWithinAt (retainedHermiteCorrection V w (p N))
      (derivWithin (retainedHermiteCorrection V w (p N)) (Icc U.Llo U.Lhi) L) (Icc U.Llo U.Lhi) L)
    (centerColumn : HasDerivWithinAt cn (derivWithin cn (Icc U.Llo U.Lhi) L) (Icc U.Llo U.Lhi) L)
    (fD : let I := Icc U.Llo U.Lhi
      let F0 := retainedFixedRadiusStoppedExpression (ρ:=ρ) T U f w d r h N p V
      HasDerivWithinAt F0 (derivWithin F0 I L) I L)
    (fV : |cn L-retainedFixedRadiusStoppedExpression (ρ:=ρ) T U f w d r h N p V L|≤Ccenter*h)
    (fRate : let I := Icc U.Llo U.Lhi
      let F0 := retainedFixedRadiusStoppedExpression (ρ:=ρ) T U f w d r h N p V
      |derivWithin cn I L-derivWithin F0 I L|≤Ccenter*h) :
    FixedRadiusStoppedQuadratureReadback (ρ:=ρ) T U f w d r h L (Ccenter+C*r) N p V cn := by
  let I := Icc U.Llo U.Lhi
  let F0 := retainedFixedRadiusStoppedExpression (ρ:=ρ) T U f w d r h N p V
  let Fc := retainedFixedRadiusContinuousStoppedExpression T U f w r N p V
  let R := retainedFixedRadiusMultiplierGap (ρ:=ρ) T U f w d r h N p V
  let E := retainedCubicQuadratureError T U f w r h p N
  let s := outward w
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have ea : ∀ l,F0 l-Fc l-R l=s*E l := retained_fixed_radius_continuous_stopped_identity T U f w d r h N p V
  have Fcd : HasDerivWithinAt Fc (derivWithin Fc I L) I L := by
    have d := ((quad.kernelColumn N le_rfl).mul (corr.sub_const (heightShift T))).sub
      ((quad.sourceColumn N le_rfl).const_mul s)
    exact d.differentiableWithinAt.hasDerivWithinAt
  have eq : R=fun l=>F0 l-Fc l-s*E l := by funext l; linarith only [ea l]
  have Ed : HasDerivWithinAt E (derivWithin E I L) I L := (quad.source N le_rfl).column
  change HasDerivWithinAt F0 (derivWithin F0 I L) I L at fD
  have Rd : HasDerivWithinAt R (derivWithin F0 I L-derivWithin Fc I L-s*derivWithin E I L) I L := by
    rw [eq]
    exact (fD.sub Fcd).sub (Ed.const_mul s)
  have Rdiff : HasDerivWithinAt R (derivWithin R I L) I L := Rd.differentiableWithinAt.hasDerivWithinAt
  refine ⟨Fcd,Rdiff,(centerColumn.sub Fcd).sub Rdiff,?_,?_⟩
  · change |cn L-Fc L-R L|≤_
    rw [show cn L-Fc L-R L=(cn L-F0 L)+s*E L by linarith only [ea L]]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,outward_abs,one_mul]
    nlinarith only [fV,(quad.source N le_rfl).value]
  · change |derivWithin cn I L-derivWithin Fc I L-derivWithin R I L|≤_
    rw [Rd.derivWithin uid]
    rw [show derivWithin cn I L-derivWithin Fc I L-(derivWithin F0 I L-derivWithin Fc I L-s*derivWithin E I L)=
      (derivWithin cn I L-derivWithin F0 I L)+s*derivWithin E I L by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,outward_abs,one_mul]
    nlinarith only [fRate,(quad.source N le_rfl).rate]


/-- Extend the *unchanged* R35 proposition and its very same local
chart with the two accumulated quadratures and centered readback. -/
def SameCompletedFixedRadiusQuadrature {ρ : Radii} {n : ℕ} (T : Table n)
    (φ : ℝ→ℝ) (U : Uniform) (w : Wing)
    (d r h C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax : ℝ)
    (f : Selection) (S V : Plane→ℝ) (Couter : ℝ) (a : ℝ→ℝ) (N : ℝ→ℕ)
    (Cstar Ccenter G A M Cquad : ℝ) (b : Rates) : Prop :=
  SameCompletedFixedRadiusMesh (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
    B Bmix Mv K C Γ Qmax f S V Couter a N Cstar Ccenter G A M b ∧
  let I := Icc U.Llo U.Lhi
  let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
  let Cl := C27*(1+Kflow)
  let Cmult := movingMultiplierBudget U C27 Cjet Kmesh Cl Kflow (numericalMovingBudget U Csection Cpar Kseed)
  ∀ L∈I, ∃ t∈Icc (3*U.δ/4) (a L),
    (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0 ∧
    let q := phaseImage T (canonicalDatum ρ) φ w d r h S
    ∃ g : TargetChart (q (N L+1)) (t,L),
      (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0=ᶠ[𝓝[I] L] fun l=>g.height (0,l)) ∧
      let p := fun k=>retainedMovingPoint q g (N L+1-k)
      let center := sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0
      let cn := normalizedHermiteCenter T f w r h center
      let F0 := retainedFixedRadiusStoppedExpression (ρ:=ρ) T U f w d r h (N L+1) p V
      ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L (N L+1) p ∧
      ActualRetainedHermiteCenterDerivative (ρ:=ρ) T U f w d r h L B Bmix K C Kflow Kmesh Cl Cmult
        ((1+Kmesh*U.δ)*Couter) Mv Γ Qmax b (N L+1) p V center
        (movingCorrectedLaunchError q g w r h (f.m w) V) ∧
      ActualRetainedFixedRadiusResidual (ρ:=ρ) T U f w d r h L Cstar (N L+1) p ∧
      HasDerivWithinAt F0 (derivWithin F0 I L) I L ∧
      |cn L-F0 L|≤Ccenter*h ∧
      |derivWithin cn I L-derivWithin F0 I L|≤Ccenter*h ∧
      FixedRadiusRetainedNodeMotion (ρ:=ρ) T U f w d r h Kmesh L (N L+1) p ∧
      RetainedFixedRadiusJointGap (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p) I L (h*r) G (N L+1) ∧
      (∀ k<N L+1,
        FixedRadiusAlignedSourceGap (ρ:=ρ) T U f w d r h L A G (p (k+1)) (p k) ∧
        FixedRadiusMeshExpansion U f w r h L M (p (k+1)) (p k) ∧
        FixedRadiusMeshTimeExpansion U f w r h L
          (fixedRadiusMeshLengthBudget U r Kflow Kmesh M)
          (fixedRadiusTargetMeshBudget U r Kflow Kmesh M)
          (fixedRadiusMeshTimeBudget U r Kflow Kmesh M) (p (k+1)) (p k)) ∧
      ActualRetainedFixedRadiusQuadrature T U f w r h L Cquad (N L+1) p ∧
      FixedRadiusStoppedQuadratureReadback (ρ:=ρ) T U f w d r h L (Ccenter+Cquad*r) (N L+1) p V cn

set_option maxHeartbeats 3500000 in
/-- On the fixed-positive-radius R35 same-completion family, the
continuous rate and full cubic-source quadratures converge with the
actual moving endpoint in value and total detuning derivative.
The actual multiplier-product discrepancy is expressly retained.
Constants depend only on the fixed radius and inherited uniform
budgets, before h, wing, comparator, L and the local count. -/
theorem same_completed_fixed_radius_quadrature {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform}
    {d r h0 C27 Cjet Kflow Csection Cpar Kseed B Bmix Mv K C Γ Qmax Couter η Ccell M : ℝ}
    (valid : U.valid) (Bm1 : 1≤Bmix) (ord : orderTwo T)
    (rows : RowBound T.1 Bmix) (inv : RowBound (inverseTable T).1 Bmix)
    (Kf0 : 0≤Kflow) (Cs0 : 0≤Csection) (Cp0 : 0≤Cpar) (Ks0 : 0≤Kseed) (M0 : 0≤M)
    (upper : HermiteMixedFaces T U d r h0 Bmix) :
    ∃ Cquad≥0, ∀ (w : Wing) (h : ℝ) (f : Selection) (Pmap : State→State)
      (S V : Plane→ℝ) (σ : Plane→Plane) (a : ℝ→ℝ) (N : ℝ→ℕ) (Cstar Ccenter G A : ℝ) (b : Rates),
      HermiteMixedFaces T U d r h Bmix →
      SameCompletedAlignedFlow (ρ:=ρ) T φ U w d r h C27 Kflow Csection Cpar Kseed f S V Couter a N →
      SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K Ccell Csection Pmap S σ a N →
      SameCompletedFixedRadiusMesh (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
        B Bmix Mv K C Γ Qmax f S V Couter a N Cstar Ccenter G A M b →
      SameCompletedFixedRadiusQuadrature (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed
        B Bmix Mv K C Γ Qmax f S V Couter a N Cstar Ccenter G A M Cquad b := by
  let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
  let Dtime := fixedRadiusMeshLengthBudget U r Kflow Kmesh M
  let Btime := fixedRadiusTargetMeshBudget U r Kflow Kmesh M
  let Ctime := fixedRadiusMeshTimeBudget U r Kflow Kmesh M
  have rp := upper.radius.1
  have δp := valid.1
  have Km0 : 0≤Kmesh := by unfold Kmesh retainedDetuningBudget retainedPhysicalSlopeBudget; positivity
  have D0 : 0≤Dtime := by unfold Dtime fixedRadiusMeshLengthBudget fixedRadiusFlowBudget; positivity
  have B0 : 0≤Btime := by unfold Btime fixedRadiusTargetMeshBudget fixedRadiusMeshLengthBudget fixedRadiusFlowBudget; dsimp only; positivity
  have Ct0 : 0≤Ctime := by
    change 0≤16*Btime+256*Btime*fixedRadiusFlowBudget U Kflow r*(3*(Kmesh*U.δ)+1)
    have e : 0≤fixedRadiusFlowBudget U Kflow r := by unfold fixedRadiusFlowBudget; positivity
    positivity
  obtain ⟨Kq,Kq1,integrands⟩ := actual_fixed_radius_quadrature_integrands valid Bm1 ord rows inv upper Kf0
  let Cquad := 8*(U.δ/r)*fixedRadiusQuadratureCellBudget Kq (Kmesh*U.δ) Dtime Ctime
  have cq0 : 0≤Cquad := by unfold Cquad fixedRadiusQuadratureCellBudget; positivity
  refine ⟨Cquad,cq0,?_⟩
  intro w h f Pmap S V σ a N Cstar Ccenter G A b faces aligned ad data
  have hp := faces.step.1
  obtain ⟨normal,kernel,source,speed⟩ := integrands f w aligned.geometry aligned.parameterColumn
  refine ⟨data,?_⟩
  dsimp only
  intro L hl
  obtain ⟨t,ht,zero,g,germ,chart,actual,each,fD,fV,fRate,motion,gap,edges⟩ := data.2 L hl
  let J := N L+1
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let p := fun k=>retainedMovingPoint q g (J-k)
  let I := Icc U.Llo U.Lhi
  let center := sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0
  let cn := normalizedHermiteCenter T f w r h center
  obtain ⟨near,z0⟩ := actual_fixed_radius_quadrature_phase_room valid rp faces.launch hl ht zero ad g chart motion
  have time (k : ℕ) (hk : k<J) : FixedRadiusMeshTimeExpansion U f w r h L Dtime Btime Ctime (p (k+1)) (p k) :=
    (edges k hk).2.2
  have quad := actual_fixed_radius_retained_quadratures valid rp hp hl Km0 Kq1 D0 Ct0 aligned.geometry
    normal kernel source speed chart motion near z0 time
  have endData := actual.2.2.2.1
  have centData := actual.2.2.1
  have cnD : HasDerivWithinAt cn (derivWithin cn I L) I L := centData.column.differentiableWithinAt.hasDerivWithinAt
  have read := actual_fixed_radius_continuous_stopped_readback valid hl quad endData.correction cnD fD fV fRate
  exact ⟨t,ht,zero,g,germ,chart,actual,each,fD,fV,fRate,motion,gap,edges,quad,read⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
