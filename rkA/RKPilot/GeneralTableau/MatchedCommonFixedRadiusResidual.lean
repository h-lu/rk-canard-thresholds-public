module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusInputComparison
public import RKPilot.GeneralTableau.MatchedCommonRetainedHermiteCenterDerivative

/-! R34. Fixed-positive-radius limit of the actual common-target
cubic quotient, in value and total first detuning derivative.
The constant is chosen on a true compact stage domain before the
positive step, target germ, stopping count, and wing are chosen. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit
open A06 FoldResidual NumericRoot.Sharp
open scoped ContDiff Topology BigOperators
noncomputable section

structure FixedRadiusRateControl {n : ℕ} (T : Table n) (w : Wing)
    (U : Uniform) (r h0 K D : ℝ) : Prop where
  jet : ∀ p∈fixedRadiusRateBox U r h0 K,
    FiniteJetBound 2 D (fixedRadiusResidualRate (oriented T w)) p
  value : ∀ p∈fixedRadiusRateBox U r h0 K, ∀ q∈fixedRadiusRateBox U r h0 K,
    |fixedRadiusResidualRate (oriented T w) p-fixedRadiusResidualRate (oriented T w) q|≤D*‖p-q‖
  derivative : ∀ p∈fixedRadiusRateBox U r h0 K, ∀ q∈fixedRadiusRateBox U r h0 K,
    ‖fderiv ℝ (fixedRadiusResidualRate (oriented T w)) p-
      fderiv ℝ (fixedRadiusResidualRate (oriented T w)) q‖≤D*‖p-q‖

theorem fixed_radius_rate_control {n : ℕ} {T : Table n} {U : Uniform}
    {d r h0 B K : ℝ} (B1 : 1≤B) (ord : orderTwo T)
    (rows : RowBound T.1 B) (inv : RowBound (inverseTable T).1 B)
    (faces : HermiteMixedFaces T U d r h0 B) (w : Wing) :
    ∃ D≥1, FixedRadiusRateControl T w U r h0 K D := by
  let box := fixedRadiusRateBox U r h0 K
  let F := fixedRadiusResidualRate (oriented T w)
  have cp : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) |>.prod isCompact_Icc
  have cv : Convex ℝ box := (convex_Icc ..).prod ((convex_Icc ..).prod ((convex_Icc ..).prod (convex_Icc ..))) |>.prod (convex_Icc ..)
  have rd : RowBound (oriented T w).1 B := by cases w <;> assumption
  have reg (p : FixedRadiusStageInput×ℝ) (hp : p∈box) : ContDiffAt ℝ ∞ F p := by
    obtain ⟨dom,an⟩ := fixed_radius_rate_box_regular (w:=w) B1 ord faces p hp
    exact (fixed_radius_residual_rate_regular (zero_le_one.trans B1) rd dom an).of_le (by simp)
  obtain ⟨D,D1,j⟩ := compact_finite_jet_bound cp reg 2
  refine ⟨D,D1,j,?_,?_⟩
  · intro p hp q hq
    have e := cv.norm_image_sub_le_of_norm_fderiv_le (f:=F)
      (fun x hx=>(reg x hx).differentiableAt (by simp))
      (fun x hx=>by rw [←norm_iteratedFDeriv_one]; exact (j x hx).bound 1 (by decide)) hq hp
    simpa only [Real.norm_eq_abs] using e
  · intro p hp q hq
    exact cv.norm_image_sub_le_of_norm_fderiv_le (f:=fderiv ℝ F)
      (fun x hx=>((j x hx).regular.fderiv_right (m:=1) (by decide)).differentiableAt (by decide))
      (fun x hx=>by rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]; exact (j x hx).bound 2 le_rfl)
      hq hp

theorem fixed_radius_rate_control_mono {n : ℕ} {T : Table n} {w : Wing}
    {U : Uniform} {r h0 K D D' : ℝ} (ctl : FixedRadiusRateControl T w U r h0 K D)
    (dd : D≤D') : FixedRadiusRateControl T w U r h0 K D' := by
  refine ⟨fun p hp=>⟨(ctl.jet p hp).regular,fun k hk=>((ctl.jet p hp).bound k hk).trans dd⟩,?_,?_⟩
  · intro p hp q hq
    exact (ctl.value p hp q hq).trans (mul_le_mul_of_nonneg_right dd (norm_nonneg _))
  · intro p hp q hq
    exact (ctl.derivative p hp q hq).trans (mul_le_mul_of_nonneg_right dd (norm_nonneg _))

theorem fixed_radius_rate_control_both {n : ℕ} {T : Table n} {U : Uniform}
    {d r h0 B K : ℝ} (B1 : 1≤B) (ord : orderTwo T)
    (rows : RowBound T.1 B) (inv : RowBound (inverseTable T).1 B)
    (faces : HermiteMixedFaces T U d r h0 B) :
    ∃ D≥1, ∀ w, FixedRadiusRateControl T w U r h0 K D := by
  obtain ⟨D,D1,ca⟩ := fixed_radius_rate_control (K:=K) B1 ord rows inv faces Wing.attracting
  obtain ⟨E,_,cr⟩ := fixed_radius_rate_control (K:=K) B1 ord rows inv faces Wing.repelling
  exact ⟨max D E,D1.trans (le_max_left ..),fun w=>by
    cases w
    · exact fixed_radius_rate_control_mono ca (le_max_left ..)
    · exact fixed_radius_rate_control_mono cr (le_max_right ..)⟩

/-- Full quotient of the actual R27 residual. Its sign convention is
rho = - outward(w) H^3 Q. It is not divided by any power of r
in addition to the already divided height in R27. -/
def actualFixedRadiusQuotient {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h : ℝ) (target : ℝ→ℝ) : ℝ→ℝ :=
  fun l=>-outward w*actualHermiteAlignedResidual (ρ:=ρ) T U f w d r h target l/(h*r)^3

def actualFixedRadiusQuotientColumn {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h L : ℝ) (target : ℝ→ℝ) : ℝ :=
  -outward w*actualHermiteResidualColumn (ρ:=ρ) T U f w d r h L target/(h*r)^3

/-- This certificate compares the full quotient and its literal
R27 column, not the derivative of the R29 scalar inequality. -/
structure FixedRadiusResidualComparison {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h L C : ℝ) (target : ℝ→ℝ) : Prop where
  actualColumn : HasDerivWithinAt
    (actualFixedRadiusQuotient (ρ:=ρ) T U f w d r h target)
    (actualFixedRadiusQuotientColumn (ρ:=ρ) T U f w d r h L target) (Icc U.Llo U.Lhi) L
  limitColumn : HasDerivWithinAt
    (fun l=>fixedRadiusActualCoefficient T U f w r (target l/r) l)
    (derivWithin (fun l=>fixedRadiusActualCoefficient T U f w r (target l/r) l) (Icc U.Llo U.Lhi) L)
    (Icc U.Llo U.Lhi) L
  value : |actualFixedRadiusQuotient (ρ:=ρ) T U f w d r h target L-
    fixedRadiusActualCoefficient T U f w r (target L/r) L|≤C*(h*r)
  derivative : |actualFixedRadiusQuotientColumn (ρ:=ρ) T U f w d r h L target-
    derivWithin (fun l=>fixedRadiusActualCoefficient T U f w r (target l/r) l) (Icc U.Llo U.Lhi) L|≤C*(h*r)

set_option maxHeartbeats 2500000 in
theorem actual_fixed_radius_comparison_of_controls {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h h0 B C Cx Cl Kmesh Kflow D L : ℝ}
    {p q : Plane} {target : ℝ→ℝ}
    (valid : U.valid) (region : U.stageRegion=ball 0 d) (B1 : 1≤B)
    (ord : orderTwo T) (rows : RowBound (oriented T w).1 B)
    (faces : HermiteMixedFaces T U d r h B)
    (geom : ActualFlowComparatorGeometry U f w r)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target)
    (D1 : 1≤D) (ctl : FixedRadiusRateControl T w U r h0 (11*fixedRadiusFlowBudget U Kflow r) D)
    (inputs : FixedRadiusInputComparison U r h0 (fixedRadiusFlowBudget U Kflow r)
      (fixedRadiusMotionBudget U B Kflow Cl Kmesh r) (h*r) L
      (fixedRadiusAlignedInput (ρ:=ρ) T U f w d r h target)
      (fun l=>fixedRadiusLimitInput U f w r (target l/r) l)) :
    let M := 100*fixedRadiusFlowBudget U Kflow r*(fixedRadiusMotionBudget U B Kflow Cl Kmesh r+1)
    FixedRadiusResidualComparison (ρ:=ρ) T U f w d r h L (D*M*(M+1)) target := by
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let M := 100*fixedRadiusFlowBudget U Kflow r*(fixedRadiusMotionBudget U B Kflow Cl Kmesh r+1)
  let F := fixedRadiusResidualRate (oriented T w)
  let P := fixedRadiusAlignedInput (ρ:=ρ) T U f w d r h target
  let Q := fun l=>fixedRadiusLimitInput U f w r (target l/r) l
  let R := actualFixedRadiusQuotient (ρ:=ρ) T U f w d r h target
  let R0 := fun l=>fixedRadiusActualCoefficient T U f w r (target l/r) l
  let dc := actualFixedRadiusQuotientColumn (ρ:=ρ) T U f w d r h L target
  let s := outward w
  have Hp := mul_pos faces.step.1 faces.radius.1
  have Hn : H≠0 := ne_of_gt Hp
  have sa : |s|=1 := outward_abs w
  have uid := uniqueDiffOn_Icc valid.2.1 L edge.targetRoom.2
  have D0 := zero_le_one.trans D1
  obtain ⟨K1,A1⟩ := inputs.budget
  have K0 := zero_le_one.trans K1
  have A0 := zero_le_one.trans A1
  have M0 : 0≤M := by unfold M; positivity
  obtain ⟨v,u,Pd,Qd,vB,uB,vu⟩ := inputs.velocities
  have jP := ctl.jet _ inputs.sourceRoom
  have jQ := ctl.jet _ inputs.targetRoom
  have pd := (jP.regular.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivWithinAt L Pd
  have qd := (jQ.regular.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivWithinAt L (f:=Q) Qd
  have g := actual_fixed_radius_residual_factor_germ valid region B1 ord rows faces geom cells inverse edge
  have ge : R=ᶠ[𝓝[I] L] fun l=>s*F (P l) := by
    filter_upwards [g] with l eq
    change -s*actualHermiteAlignedResidual (ρ:=ρ) T U f w d r h target l/H^3=s*F (P l)
    change actualHermiteAlignedResidual (ρ:=ρ) T U f w d r h target l=-(H^3)*F (P l) at eq
    rw [eq]
    field_simp [Hn]
  have atL := ge.eq_of_nhdsWithin (by exact edge.targetRoom.2)
  have ad := (actual_hermite_residual_column_derivative geom cells inverse edge).const_mul (-s) |>.div_const (H^3)
  have rd : HasDerivWithinAt R dc I L := ad
  have pd' : HasDerivWithinAt R (s*(fderiv ℝ F (P L) v)) I L :=
    (pd.const_mul s).congr_of_eventuallyEq ge atL
  have qd' : HasDerivWithinAt R0 (s*(fderiv ℝ F (Q L) u)) I L := qd.const_mul s
  have dcEq := (rd.derivWithin uid).symm.trans (pd'.derivWithin uid)
  have qEq := qd'.derivWithin uid
  refine ⟨rd,qEq.symm ▸ qd',?_,?_⟩
  · change |R L-s*F (Q L)|≤_
    rw [atL,←mul_sub,abs_mul,sa,one_mul]
    have e := (ctl.value _ inputs.sourceRoom _ inputs.targetRoom).trans
      (mul_le_mul_of_nonneg_left inputs.valueGap D0)
    change |F (P L)-F (Q L)|≤D*M*(M+1)*H
    refine e.trans ?_
    nlinarith only [mul_nonneg (mul_nonneg D0 (sq_nonneg M)) Hp.le]
  · change |dc-derivWithin R0 I L|≤_
    rw [dcEq,qEq,←mul_sub,abs_mul,sa,one_mul]
    let A := fderiv ℝ F (P L)
    let B := fderiv ℝ F (Q L)
    change |A v-B u|≤D*M*(M+1)*H
    rw [show A v-B u=(A-B) v+B (v-u) by simp only [sub_apply,map_sub]; ring]
    refine (abs_add_le ..).trans ?_
    have b : ‖B‖≤D := by
      unfold B
      rw [←norm_iteratedFDeriv_one]
      exact jQ.bound 1 (by decide)
    have a : ‖A-B‖≤D*‖P L-Q L‖ := ctl.derivative _ inputs.sourceRoom _ inputs.targetRoom
    have av : |(A-B) v|≤D*(M*H)*M := by
      rw [←Real.norm_eq_abs]
      refine ((A-B).le_opNorm v).trans ?_
      gcongr
      exact a.trans (mul_le_mul_of_nonneg_left inputs.valueGap D0)
    have bv : |B (v-u)|≤D*(M*H) := by
      rw [←Real.norm_eq_abs]
      exact (B.le_opNorm (v-u)).trans (mul_le_mul b vu (norm_nonneg _) D0)
    linarith only [av,bv]

/-- Uniform full fixed-r quotient estimate over every admitted moving
common-target edge, on either wing. The step upper face is fixed
before the constant; the step h and all actual comparison data are
quantified afterwards. -/
theorem actual_fixed_radius_residual_comparison {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {d r h0 B Cl Kmesh Kflow : ℝ}
    (valid : U.valid) (region : U.stageRegion=ball 0 d) (B1 : 1≤B)
    (ord : orderTwo T) (rows : RowBound T.1 B) (inv : RowBound (inverseTable T).1 B)
    (weights : ∑ i,|T.2.1 i|≤B)
    (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow)
    (upper : HermiteMixedFaces T U d r h0 B) :
    ∃ Cstar>0, ∀ (f : Selection) (w : Wing) (h L C Cx : ℝ)
      (p q : Plane) (target : ℝ→ℝ),
      HermiteMixedFaces T U d r h B → h≤h0 →
      ActualFlowComparatorGeometry U f w r →
      (∀ z∈comparatorRectangle U, |comparatorFlowDetuning U f w z|≤Kflow*r^3) →
      ComparatorPhysicalCells (ρ:=ρ) T U d r h C →
      ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl →
      AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target →
      FixedRadiusResidualComparison (ρ:=ρ) T U f w d r h L Cstar target := by
  let K := fixedRadiusFlowBudget U Kflow r
  let A := fixedRadiusMotionBudget U B Kflow Cl Kmesh r
  let M := 100*K*(A+1)
  obtain ⟨D,D1,ctl⟩ := fixed_radius_rate_control_both (K:=11*K) B1 ord rows inv upper
  have Kp : 0<K := by
    unfold K fixedRadiusFlowBudget mixedFlowColumnBudget
    have := upper.radius.1
    have := valid.1
    have := detuningWidth_nonneg U
    positivity
  have Ap : 0<A := by
    unfold A fixedRadiusMotionBudget fixedRadiusMotionWeight hermiteMotionConstant mixedFlowColumnBudget
    have := upper.radius.1
    have := valid.1
    have := detuningWidth_nonneg U
    have := zero_le_one.trans B1
    positivity
  have Mp : 0<M := by unfold M; positivity
  refine ⟨D*M*(M+1),by positivity,?_⟩
  intro f w h L C Cx p q target faces hmax geom param cells inverse edge
  have inp := actual_fixed_radius_input_comparison valid region B1 ord rows inv weights Cl0 Km0 Kf0 faces hmax geom param cells inverse edge
  have rd : RowBound (oriented T w).1 B := by cases w <;> assumption
  exact actual_fixed_radius_comparison_of_controls valid region B1 ord rd faces geom cells inverse edge D1 (ctl w) inp

/-- On the actual reference the complete zero-step coefficient is
the normal contraction of the order-three RK state defect plus
the q-shift of the vector field (frozen third-defect-operator).
In the outward coordinates the field is (x^2-Y, x-ell).
This exact identity retains the whole positive-radius excess. -/
theorem fixed_radius_actual_cubic_contraction {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {r L z B : ℝ} (valid : U.valid) (rp : 0<r)
    (ord : orderTwo T) (B0 : 0≤B) (rows : RowBound (oriented T w).1 B)
    (hl : L∈Icc U.Llo U.Lhi) (hz : z∈Icc 0 (U.δ/r))
    (geom : ActualFlowComparatorGeometry U f w r)
    (dom : fixedRadiusStageDomain (oriented T w) B (fixedRadiusFlowInput f w r 0 z L)) :
    let j := innerComparatorColumns U f w r L
    let a := j.a z
    let p := j.p z
    let d := outward w*r*L-2*z*actualFlowExcess f w r L z
    fixedRadiusActualCoefficient T U f w r z L=
      outward w*(Cubic.beta T*d-p*(2*Cubic.alpha T*a^2+Cubic.beta T*(2*z*d-a)-heightShift T)) := by
  let j := innerComparatorColumns U f w r L
  let a := j.a z
  let p := j.p z
  let b := j.b z
  let c := j.c z
  let e := fixedRadiusFlowInput f w r 0 z L
  let d := outward w*r*L-2*z*actualFlowExcess f w r L z
  let s := outward w
  let TT := oriented T w
  have ord' : orderTwo TT := by cases w <;> first | exact ord | exact (Cubic.inverse_coordinates ord).1
  have al : Cubic.alpha TT=Cubic.alpha T := by cases w <;> first | rfl | exact (Cubic.inverse_coordinates ord).2.1
  have be : Cubic.beta TT=Cubic.beta T := by cases w <;> first | rfl | exact (Cubic.inverse_coordinates ord).2.2
  obtain ⟨ae,pe,beq,ce,_⟩ := fixed_radius_flow_input_columns U f w r 0 z L
  obtain ⟨tan,balB,balC,_,_⟩ := (actual_inner_comparator_derivatives valid rp hl geom).identities z hz
  have av : a=1/2-actualFlowExcess f w r L z := ae.symm
  have da : d=a*(2*z-p) := by
    change a*p=z-outward w*r*L at tan
    unfold d
    rw [←show 1/2-a=actualFlowExcess f w r L z by linarith only [av]]
    linear_combination tan
  have formula := fixed_radius_cubic_formula ord' B0 rows (p:=e) dom
  change fixedRadiusCubic TT e=
    d*(Cubic.beta TT+1/6)-fixedRadiusSlope e*((2*z*d+actualFlowExcess f w r L z)*(Cubic.beta TT+1/6)+
      (fixedRadiusFast e^2-1/4)*(2*Cubic.alpha TT+1/3))-
      fixedRadiusCurvature e*d*fixedRadiusFast e/2-fixedRadiusThird e*fixedRadiusFast e^3/6 at formula
  rw [ae,pe,beq,ce,al,be] at formula
  change fixedRadiusActualCoefficient T U f w r z L=s*(Cubic.beta T*d-p*(2*Cubic.alpha T*a^2+Cubic.beta T*(2*z*d-a)-heightShift T))
  rw [fixed_radius_actual_coefficient_formula,show fixedRadiusFlowInput f w r 0 z L=e by rfl,formula]
  apply congrArg (s*·)
  change a*b+(2*z-p)*p=1 at balB
  change a*c+(2-b)*p+2*(2*z-p)*b=0 at balC
  change d*(Cubic.beta T+1/6)-p*((2*z*d+actualFlowExcess f w r L z)*(Cubic.beta T+1/6)+
      (a^2-1/4)*(2*Cubic.alpha T+1/3))-b*d*a/2-c*a^3/6=_
  rw [da,←show 1/2-a=actualFlowExcess f w r L z by linarith only [av]]
  unfold heightShift
  linear_combination -(a*(2*z)/6)*balB-(a^2/6)*balC

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
