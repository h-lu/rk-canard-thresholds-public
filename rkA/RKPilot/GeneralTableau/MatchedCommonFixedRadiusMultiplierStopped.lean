module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusMultiplierPrefix

/-! R37. Use the actual prefix comparison in the R36 stopped
readback, retaining the moving terminal and the original V.
This compares to the continuous stopped expression at that
same numerical terminal; it is NOT terminal independence. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot.Sharp A06 FoldResidual Finset
open scoped Topology ContDiff BigOperators
noncomputable section

theorem DetuningJetBound.range_sum {I : Set ℝ} {L B : ℝ} {N : ℕ} {f : ℕ→ℝ→ℝ}
    (uid : UniqueDiffWithinAt ℝ I L) (b : ∀ k<N,DetuningJetBound I L B (f k)) :
    DetuningJetBound I L ((N:ℝ)*B) (fun l=>∑ k∈range N,f k l) := by
  have d : HasDerivWithinAt (fun l=>∑ k∈range N,f k l)
      (∑ k∈range N,derivWithin (f k) I L) I L :=
    HasDerivWithinAt.fun_sum (fun k hk=>(b k (mem_range.mp hk)).column)
  refine ⟨d.differentiableWithinAt.hasDerivWithinAt,?_,?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (sum_le_sum (fun k hk=>(b k (mem_range.mp hk)).value)).trans_eq (by simp)
  · rw [d.derivWithin uid]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (sum_le_sum (fun k hk=>(b k (mem_range.mp hk)).rate)).trans_eq (by simp)

set_option maxHeartbeats 1600000 in
/-- The unweighted full zero-step coefficient, recovered from its
literal density on the positive-speed buffer, in both moving
value and column. No small-radius coefficient truncation. -/
theorem actual_retained_fixed_radius_coefficient_bound {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h Kmesh K L : ℝ} {N : ℕ} {p : ℕ→ℝ→Plane}
    (valid : U.valid) (rp : 0<r) (K1 : 1≤K) (Km0 : 0≤Kmesh) (hl : L∈Icc U.Llo U.Lhi)
    (geom : ActualFlowComparatorGeometry U f w r)
    (density : QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fixedRadiusSourceDensity T U f w r)
      (quadratureSourceColumn T U f w r) K)
    (speed : QuadratureSpatialJet (fixedRadiusQuadratureRect U r)
      (fun p=>fixedRadiusFlowSpeed U f w r p.1 p.2) (quadratureSpeedColumn U f w r) K)
    (motion : FixedRadiusRetainedNodeMotion (ρ:=ρ) T U f w d r h Kmesh L N p)
    (near : ∀ i≤N,∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,((p i l).1/r,l)∈fixedRadiusQuadratureRect U r) :
    ∀ k≤N,DetuningJetBound (Icc U.Llo U.Lhi) L (4*K^2*(Kmesh*U.δ+1))
      (retainedFixedRadiusCoefficient T U f w r p k) := by
  let D := fixedRadiusQuadratureRect U r
  let I := Icc U.Llo U.Lhi
  let F := fun q : Plane=>fixedRadiusActualCoefficient T U f w r q.1 q.2
  let A := quadratureProductColumn (fun q=>fixedRadiusFlowSpeed U f w r q.1 q.2)
    (fixedRadiusSourceDensity T U f w r) (quadratureSpeedColumn U f w r) (quadratureSourceColumn T U f w r)
  let V := Kmesh*U.δ
  have V0 : 0≤V := mul_nonneg Km0 valid.1.le
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have j : QuadratureSpatialJet D F A (4*K^2) := by
    apply (speed.mul K1 density).congr
    intro q hq
    have ap : 0<fixedRadiusFlowSpeed U f w r q.1 q.2 :=
      (by norm_num : (0:ℝ)<1/16).trans_le
        ((actual_inner_comparator_derivatives valid rp hq.2 geom).physical q.1 (quadrature_rect_subset valid rp hq).1).2.2.1
    change F q=fixedRadiusFlowSpeed U f w r q.1 q.2*(F q/fixedRadiusFlowSpeed U f w r q.1 q.2)
    field_simp [ap.ne']
  intro k hk
  let y := fun l=>(p k l).1/r
  let vy := deriv (fun l=>(p k l).1) L/r
  have ny : ∀ᶠ l in 𝓝[I] L,(y l,l)∈D := near k hk
  have atL : (y L,L)∈D := by
    have e : L∈{l | (y l,l)∈D} := mem_of_mem_nhdsWithin hl ny
    exact e
  have yd : HasDerivWithinAt y vy I L := ((motion.base k hk).1.div_const r).hasDerivWithinAt
  have vyB : |vy|≤V := by
    unfold vy V
    rw [abs_div,abs_of_pos rp,div_le_iff₀ rp]
    exact (((motion.base k hk).2).trans (mul_le_mul_of_nonneg_left (motion.room k hk).1.2
      (mul_nonneg Km0 rp.le))).trans_eq (by ring)
  have vB : ‖((vy,1):Plane)‖≤V+1 := by
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_one]
    exact ⟨vyB.trans (by linarith),by linarith⟩
  let Q := retainedFixedRadiusCoefficient T U f w r p k
  have d : HasDerivWithinAt Q (A (y L,L) (vy,1)) I L := quadrature_moving_column j.regular atL ny yd
  refine ⟨d.differentiableWithinAt.hasDerivWithinAt,?_,?_⟩
  · change |F (y L,L)|≤4*K^2*(V+1)
    exact (j.value _ atL).trans (by nlinarith only [mul_nonneg (show 0≤4*K^2 by positivity) V0])
  · change |derivWithin Q I L|≤_
    rw [d.derivWithin uid]
    exact ((A (y L,L)).le_of_opNorm_le (j.column _ atL) (vy,1)).trans (mul_le_mul_of_nonneg_left vB (by positivity))

def fixedRadiusMultiplierGapBudget (U : Uniform) (r Cprefix Vterm Q : ℝ) : ℝ :=
  2*Cprefix*Vterm+16*(U.δ/r)*Cprefix*Q

set_option maxHeartbeats 1800000 in
/-- Bound the literal R36 missing product discrepancy, not an
isolated forced sum. The terminal multiplier correction and
every forced prefix term carry their true L columns. -/
theorem actual_fixed_radius_multiplier_gap_bound {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h L Cl Kmesh Cmult Cprefix Vterm Q : ℝ}
    {N : ℕ} {p : ℕ→ℝ→Plane} {V : Plane→ℝ}
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (hl : L∈Icc U.Llo U.Lhi)
    (Cp0 : 0≤Cprefix) (Q0 : 0≤Q)
    (chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N p)
    (pre : ∀ j≤N,DetuningJetBound (Icc U.Llo U.Lhi) L (Cprefix*(h*r))
      (fun l=>retainedHermitePrefix (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p) j l-
        fixedRadiusNormalKernel U f w r ((p j l).1/r,l)))
    (coef : ∀ k<N,DetuningJetBound (Icc U.Llo U.Lhi) L Q (retainedFixedRadiusCoefficient T U f w r p k))
    (term : DetuningJetBound (Icc U.Llo U.Lhi) L Vterm
      (fun l=>retainedHermiteCorrection V w (p N) l-heightShift T)) :
    DetuningJetBound (Icc U.Llo U.Lhi) L (fixedRadiusMultiplierGapBudget U r Cprefix Vterm Q*(h*r))
      (retainedFixedRadiusMultiplierGap (ρ:=ρ) T U f w d r h N p V) := by
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let E := fun j l=>retainedHermitePrefix (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p) j l-
    fixedRadiusNormalKernel U f w r ((p j l).1/r,l)
  let F := fun l=>retainedHermiteCorrection V w (p N) l-heightShift T
  let c := retainedFixedRadiusCoefficient T U f w r p
  let s := outward w
  have Hp := mul_pos hp rp
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have bound (k : ℕ) (hk : k<N) : DetuningJetBound I L (2*(Cprefix*H)*Q)
      (fun l=>E k l*c k l) := (pre k hk.le).mul uid (coef k hk)
  have sums := DetuningJetBound.range_sum uid bound
  have sumH := sums.const_mul uid (s*H)
  rw [abs_mul,outward_abs,one_mul,abs_of_pos Hp] at sumH
  have count := retained_hermite_mesh_count (z:=fun j=>(p j L).1/r) (H:=H) (N:=N) chart.1 chart.2.2.1 N le_rfl
  have countB : H*(N:ℝ)≤8*(U.δ/r) := count.trans
    (mul_le_mul_of_nonneg_left (fixed_radius_retained_node_room valid rp chart N le_rfl).2 (by norm_num))
  have stop := ((pre N le_rfl).mul uid term).sub uid sumH
  apply stop.mono
  unfold fixedRadiusMultiplierGapBudget
  have e := mul_le_mul_of_nonneg_right countB (show 0≤2*Cprefix*H*Q by positivity)
  nlinarith only [e]

structure FixedRadiusSameTerminalReadback {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h L Cgap Ccenter : ℝ)
    (N : ℕ) (p : ℕ→ℝ→Plane) (V : Plane→ℝ) (cn : ℝ→ℝ) : Prop where
  gap : DetuningJetBound (Icc U.Llo U.Lhi) L (Cgap*(h*r))
    (retainedFixedRadiusMultiplierGap (ρ:=ρ) T U f w d r h N p V)
  center : DetuningJetBound (Icc U.Llo U.Lhi) L ((Ccenter+Cgap*r)*h)
    (fun l=>cn l-retainedFixedRadiusContinuousStoppedExpression T U f w r N p V l)

/-- Actual stopped center comparison at the SAME moving numerical
terminal. It controls the complete R36 discrepancy; it does not
claim that the continuous stopped expression is independent of
that terminal. -/
theorem actual_fixed_radius_same_terminal_readback {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h L Cgap Ccenter : ℝ}
    {N : ℕ} {p : ℕ→ℝ→Plane} {V : Plane→ℝ} {cn : ℝ→ℝ}
    (valid : U.valid) (hl : L∈Icc U.Llo U.Lhi)
    (old : FixedRadiusStoppedQuadratureReadback (ρ:=ρ) T U f w d r h L Ccenter N p V cn)
    (gap : DetuningJetBound (Icc U.Llo U.Lhi) L (Cgap*(h*r))
      (retainedFixedRadiusMultiplierGap (ρ:=ρ) T U f w d r h N p V)) :
    FixedRadiusSameTerminalReadback (ρ:=ρ) T U f w d r h L Cgap Ccenter N p V cn := by
  let I := Icc U.Llo U.Lhi
  let Fc := retainedFixedRadiusContinuousStoppedExpression T U f w r N p V
  let R := retainedFixedRadiusMultiplierGap (ρ:=ρ) T U f w d r h N p V
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have old' : DetuningJetBound I L (Ccenter*h) (fun l=>cn l-Fc l-R l) := by
    have d := old.errorColumn
    refine ⟨d.differentiableWithinAt.hasDerivWithinAt,old.value,?_⟩
    rw [d.derivWithin uid]
    exact old.derivative
  have both := old'.add uid gap
  rw [show (fun l=>cn l-Fc l-R l+R l)=fun l=>cn l-Fc l by funext l; ring] at both
  exact ⟨gap,both.mono (by ring_nf; rfl)⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
