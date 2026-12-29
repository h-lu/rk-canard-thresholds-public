module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusRetained

/-! R35. Fixed-positive-radius value and total detuning gap on the
entire actual retained chain. The forcing is the whole R34 factored
residual, not its leading small-radius approximation. The segment
weights and the terminal datum are the accepted R28/R33 ones. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport Finset
open A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

structure FixedRadiusRawResidualBound (I : Set ℝ) (L H R : ℝ) (F : ℝ→ℝ) : Prop where
  column : HasDerivWithinAt F (derivWithin F I L) I L
  value : |F L|≤R*H^3
  derivative : |derivWithin F I L|≤R*H^3

set_option maxHeartbeats 2000000 in
/-- The actual entire divided residual and its actual column have a
fixed-radius cubic upper bound, uniformly before the step and target
are chosen. This uses the unchanged R34 cubic division and actual
input velocities. It does not redo the zero-step coefficient. -/
theorem actual_fixed_radius_raw_residual_bound {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {d r h0 B Cl Kmesh Kflow : ℝ}
    (valid : U.valid) (region : U.stageRegion=ball 0 d) (B1 : 1≤B)
    (ord : orderTwo T) (rows : RowBound T.1 B) (inv : RowBound (inverseTable T).1 B)
    (weights : ∑ i,|T.2.1 i|≤B)
    (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow)
    (upper : HermiteMixedFaces T U d r h0 B) :
    ∃ R≥1, ∀ (f : Selection) (w : Wing) (h L C Cx : ℝ) (p q : Plane) (target : ℝ→ℝ),
      HermiteMixedFaces T U d r h B → h≤h0 →
      ActualFlowComparatorGeometry U f w r →
      (∀ z∈comparatorRectangle U, |comparatorFlowDetuning U f w z|≤Kflow*r^3) →
      ComparatorPhysicalCells (ρ:=ρ) T U d r h C →
      ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl →
      AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target →
      FixedRadiusRawResidualBound (Icc U.Llo U.Lhi) L (h*r) R
        (actualHermiteAlignedResidual (ρ:=ρ) T U f w d r h target) := by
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
  have M0 : 0≤M := by unfold M; positivity
  have R1 : 1≤D*(M+1) := by
    nlinarith only [D1,mul_nonneg (zero_le_one.trans D1) M0]
  refine ⟨D*(M+1),R1,?_⟩
  intro f w h L C Cx p q target faces hmax geom param cells inverse edge
  let H := h*r
  let I := Icc U.Llo U.Lhi
  let P := fixedRadiusAlignedInput (ρ:=ρ) T U f w d r h target
  let F := fixedRadiusResidualRate (oriented T w)
  let res := actualHermiteAlignedResidual (ρ:=ρ) T U f w d r h target
  have Hp : 0<H := mul_pos faces.step.1 faces.radius.1
  have uid := uniqueDiffOn_Icc valid.2.1 L edge.targetRoom.2
  have inp := actual_fixed_radius_input_comparison valid region B1 ord rows inv weights Cl0 Km0 Kf0 faces hmax geom param cells inverse edge
  obtain ⟨v,u,Pd,Qd,vB,uB,vu⟩ := inp.velocities
  have jP := (ctl w).jet _ inp.sourceRoom
  have pd := (jP.regular.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivWithinAt L (f:=P) Pd
  have rd : RowBound (oriented T w).1 B := by cases w <;> assumption
  have g := actual_fixed_radius_residual_factor_germ valid region B1 ord rd faces geom cells inverse edge
  have ge : res=ᶠ[𝓝[I] L] fun l=>-(H^3)*F (P l) := g
  have atL := ge.eq_of_nhdsWithin edge.targetRoom.2
  have col : HasDerivWithinAt res (-(H^3)*fderiv ℝ F (P L) v) I L :=
    (pd.const_mul (-(H^3))).congr_of_eventuallyEq ge atL
  have fv : |F (P L)|≤D := by
    have e := jP.bound 0 (by decide)
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using e
  have fd : ‖fderiv ℝ F (P L)‖≤D := by
    rw [←norm_iteratedFDeriv_one]
    exact jP.bound 1 (by decide)
  have vb : |fderiv ℝ F (P L) v|≤D*M := by
    rw [←Real.norm_eq_abs]
    exact ((fderiv ℝ F (P L)).le_opNorm v).trans (mul_le_mul fd vB (norm_nonneg _) (zero_le_one.trans D1))
  refine ⟨col.differentiableWithinAt.hasDerivWithinAt,?_,?_⟩
  · change |res L|≤_
    rw [atL,abs_mul,abs_neg,abs_of_pos (pow_pos Hp 3)]
    have a := mul_le_mul_of_nonneg_left fv (pow_nonneg Hp.le 3)
    nlinarith only [a,mul_nonneg (mul_nonneg (zero_le_one.trans D1) M0) (pow_nonneg Hp.le 3)]
  · change |derivWithin res I L|≤_
    rw [col.derivWithin uid,abs_mul,abs_neg,abs_of_pos (pow_pos Hp 3)]
    have a := mul_le_mul_of_nonneg_left vb (pow_nonneg Hp.le 3)
    nlinarith only [a,mul_nonneg (zero_le_one.trans D1) (pow_nonneg Hp.le 3)]

/-- Every backward retained node, including the true terminal,
is in the original closed physical comparator interval. -/
theorem fixed_radius_retained_node_room {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h Cl Kmesh Cmult L : ℝ} {N : ℕ} {p : ℕ→ℝ→Plane}
    (valid : U.valid) (rp : 0<r)
    (chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N p) :
    ∀ k≤N, (p k L).1/r∈Icc 0 (U.δ/r) := by
  intro k hk
  cases k with
  | zero =>
    have e : (p 0 L).1/r=0 := chart.1
    rw [e]
    exact ⟨le_rfl,div_nonneg valid.1.le rp.le⟩
  | succ k =>
    have e := (chart.2.2.2 k (by omega)).1.numericalSource
    exact ⟨div_nonneg e.1 rp.le,div_le_div_of_nonneg_right e.2 rp.le⟩

/-- Bound a suffix of the exact finite recurrence at fixed radius.
This is used for both the true gap and its differentiated
recurrence, with the same positive segment weights. -/
theorem fixed_radius_suffix_bound {N : ℕ} {m e ρe : ℕ→ℝ} {H Z Amp R T0 : ℝ}
    (Hp : 0<H) (Amp0 : 0≤Amp) (R0 : 0≤R)
    (count : H*(N:ℝ)≤8*Z)
    (seg : ∀ i≤N, ∀ j∈Set.Icc i N, 0≤segmentWeight m i j ∧ segmentWeight m i j≤Amp)
    (cell : ∀ k<N,e k=m k*e (k+1)+ρe k)
    (res : ∀ k<N,|ρe k|≤R*H^3) (term : |e N|≤T0*H^2) :
    ∀ i≤N, |e i|≤Amp*(T0+8*Z*R)*H^2 := by
  intro i hi
  have sN := seg i hi N ⟨hi,le_rfl⟩
  have term0 : 0≤T0*H^2 := (abs_nonneg _).trans term
  have endB : |segmentWeight m i N*e N|≤Amp*(T0*H^2) := by
    rw [abs_mul,abs_of_nonneg sN.1]
    exact mul_le_mul sN.2 term (abs_nonneg _) Amp0
  have bd (k : ℕ) (hk : k∈Finset.Ico i N) : |segmentWeight m i k*ρe k|≤Amp*(R*H^3) := by
    have h := Finset.mem_Ico.mp hk
    have s := seg i hi k ⟨h.1,h.2.le⟩
    rw [abs_mul,abs_of_nonneg s.1]
    exact mul_le_mul s.2 (res k h.2) (abs_nonneg _) Amp0
  have sum := (abs_sum_le_sum_abs (fun k=>segmentWeight m i k*ρe k) (Finset.Ico i N)).trans (sum_le_sum bd)
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul] at sum
  have count' : H*((N-i:ℕ):ℝ)≤8*Z := (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le N i) Hp.le).trans count
  have bulk := sum.trans (by
    calc
      _=(Amp*R*H^2)*(H*((N-i:ℕ):ℝ)) := by ring
      _≤(Amp*R*H^2)*(8*Z) := mul_le_mul_of_nonneg_left count' (by positivity))
  rw [suffix_green hi cell]
  have v := abs_add_le (segmentWeight m i N*e N) (∑ j∈Finset.Ico i N,segmentWeight m i j*ρe j)
  linarith only [v,endB,bulk]

def fixedRadiusGapValueBudget (U : Uniform) (r R T0 : ℝ) (b : Rates) : ℝ :=
  transportAmplitude b*(T0+8*(U.δ/r)*R)

def fixedRadiusGapDerivativeBudget (U : Uniform) (r R T0 T1 Cm : ℝ) (b : Rates) : ℝ :=
  transportAmplitude b*(T1+8*(U.δ/r)*(R+Cm*r*(6+U.δ/r)^3*fixedRadiusGapValueBudget U r R T0 b))

def fixedRadiusJointGapBudget (U : Uniform) (r R T0 T1 Cm : ℝ) (b : Rates) : ℝ :=
  1+fixedRadiusGapValueBudget U r R T0 b+fixedRadiusGapDerivativeBudget U r R T0 T1 Cm b

structure RetainedFixedRadiusJointGap (A : RetainedHermiteMotion) (I : Set ℝ)
    (L H G : ℝ) (N : ℕ) : Prop where
  column : ∀ k≤N, HasDerivWithinAt (A.e k) (derivWithin (A.e k) I L) I L
  value : ∀ k≤N, |A.e k L|≤G*H^2
  derivative : ∀ k≤N, |derivWithin (A.e k) I L|≤G*H^2

set_option maxHeartbeats 2000000 in
/-- The genuine R28 differentiated two-source recurrence, with its
true multiplier-gap forcing, gives the full fixed-r chain gap.
The two terminal bounds come from the same R33 moving V and launch,
not from an assumed graph matching. -/
theorem actual_retained_fixed_radius_joint_gap {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h L Cl Kmesh Cmult Claunch Mv Qmax R Cρ Tterm : ℝ}
    {b : Rates} {N : ℕ} {p : ℕ→ℝ→Plane} {V : Plane→ℝ} {E : ℝ→ℝ}
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (h1 : h≤1)
    (hl : L∈Icc U.Llo U.Lhi) (R0 : 0≤R) (Cm0 : 0≤Cmult)
    (Km0 : 0≤Kmesh) (Ce0 : 0≤Claunch) (Mv0 : 0≤Mv)
    (qB : |heightShift T|≤Qmax)
    (chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N p)
    (finite : ActualRetainedFiniteComparison (ρ:=ρ) T U f w d r h Cmult L b N p)
    (loc : RetainedHermitePartialGap (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p) L (h*r) Cρ Tterm b N)
    (endData : HermiteTerminalReadback (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p)
      (Icc U.Llo U.Lhi) L (h*r) r (heightShift T) Claunch h Mv Kmesh U.δ N
      (retainedHermiteCorrection V w (p N)) E)
    (raw : ∀ k<N, FixedRadiusRawResidualBound (Icc U.Llo U.Lhi) L (h*r) R
      (movingFiniteResidual (ρ:=ρ) T U f w d r h (p k)))
    (columns : ∀ k≤N, HasDerivWithinAt (movingFiniteError T f w r h (p k))
      (derivWithin (movingFiniteError T f w r h (p k)) (Icc U.Llo U.Lhi) L) (Icc U.Llo U.Lhi) L) :
    let T0 := Mv+Qmax+Claunch
    let T1 := Mv*(1+Kmesh*U.δ)+Claunch
    RetainedFixedRadiusJointGap (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p)
      (Icc U.Llo U.Lhi) L (h*r) (fixedRadiusJointGapBudget U r R T0 T1 Cmult b) N := by
  let A := actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let Z := U.δ/r
  let Amp := transportAmplitude b
  let T0 := Mv+Qmax+Claunch
  let T1 := Mv*(1+Kmesh*U.δ)+Claunch
  let G0 := fixedRadiusGapValueBudget U r R T0 b
  let G1 := fixedRadiusGapDerivativeBudget U r R T0 T1 Cmult b
  let G := fixedRadiusJointGapBudget U r R T0 T1 Cmult b
  let z := fun k=>A.z k L
  let e := fun k=>A.e k L
  let D := fun k=>derivWithin (A.e k) I L
  let m := fun k=>A.m k L
  let dm := fun k=>derivWithin (A.m k) I L
  let dR := fun k=>derivWithin (A.rho k) I L
  let S := retainedHermiteSegment A L
  have Hp : 0<H := mul_pos hp rp
  have δp := valid.1
  have Z0 : 0≤Z := div_nonneg δp.le rp.le
  have Amp0 : 0≤Amp := (Real.exp_pos _).le
  have Q0 := (abs_nonneg _).trans qB
  have T00 : 0≤T0 := by unfold T0; positivity
  have T10 : 0≤T1 := by unfold T1; positivity
  have G00 : 0≤G0 := by unfold G0 fixedRadiusGapValueBudget; positivity
  have G10 : 0≤G1 := by unfold G1 fixedRadiusGapDerivativeBudget; positivity
  have G0G : G0≤G := by change G0≤1+G0+G1; linarith only [G10]
  have G1G : G1≤G := by change G1≤1+G0+G1; linarith only [G00]
  have nodes (k : ℕ) (hk : k≤N) : z k∈Icc 0 Z := fixed_radius_retained_node_room valid rp chart k hk
  have mesh : ∀ k<N,z (k+1)-z k∈Icc (H/8) (3*H) := chart.2.2.1
  have count : H*(N:ℝ)≤8*Z := (retained_hermite_mesh_count (z:=z) chart.1 mesh N le_rfl).trans
    (mul_le_mul_of_nonneg_left (nodes N le_rfl).2 (by norm_num))
  have seg (i : ℕ) (hi : i≤N) (j : ℕ) (hj : j∈Set.Icc i N) : 0≤S i j ∧ S i j≤Amp := by
    obtain ⟨s0,sb⟩ := loc.segment i hi j hj
    have ap : 0<b.exponent := div_pos b.decay_pos (mul_pos (by norm_num) b.upper_pos)
    have mono := mesh_mono (z:=z) Hp mesh hj.1 hj.2
    have exp0 : -b.exponent*(z j^2-z i^2)≤0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ap.le)
        (sub_nonneg.mpr (pow_le_pow_left₀ (nodes i hi).1 mono 2))
    exact ⟨s0.le,sb.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr exp0) Amp0).trans_eq (mul_one _))⟩
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have endV : |e N|≤T0*H^2 := by
    change |A.e N L|≤_
    rw [endData.value]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg H),abs_div,abs_of_pos (sq_pos_of_pos rp)]
    have a := (abs_sub ..).trans (add_le_add endData.correctionValue qB)
    have b := div_le_div_of_nonneg_right endData.launchValue (sq_nonneg r)
    have er : Claunch*h^3*r^4/r^2=Claunch*h*H^2 := by unfold H; field_simp [rp.ne']
    rw [er] at b
    unfold T0
    nlinarith only [mul_le_mul_of_nonneg_left a (sq_nonneg H),b,
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right Ce0 h1) (sq_nonneg H)]
  have endD : |D N|≤T1*H^2 := by
    change |derivWithin (A.e N) I L|≤_
    rw [endData.column.derivWithin uid]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg H),abs_div,abs_of_pos (sq_pos_of_pos rp)]
    have b := div_le_div_of_nonneg_right endData.launchRate (sq_nonneg r)
    have er : Claunch*h^3*r^4/r^2=Claunch*h*H^2 := by unfold H; field_simp [rp.ne']
    rw [er] at b
    unfold T1
    nlinarith only [mul_le_mul_of_nonneg_left endData.correctionRate (sq_nonneg H),b,
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right Ce0 h1) (sq_nonneg H)]
  have eB : ∀ i≤N,|e i|≤G0*H^2 :=
    fixed_radius_suffix_bound (m:=m) (ρe:=fun k=>A.rho k L) Hp Amp0 R0 count seg
      (fun k hk=>(finite.1 k hk).1) (fun k hk=>(raw k hk).value) endV
  let M := Cmult*r*(6+Z)^3
  have M0 : 0≤M := by unfold M; positivity
  have dmB (k : ℕ) (hk : k<N) : |dm k|≤M*H := by
    have e := (finite.2.1 k hk).2.2
    change |dm k|≤Cmult*H*r*(6+z (k+1))^3 at e
    refine e.trans ?_
    have a := pow_le_pow_left₀ (show 0≤6+z (k+1) by have := (nodes (k+1) (by omega)).1; positivity)
      (show 6+z (k+1)≤6+Z by linarith only [(nodes (k+1) (by omega)).2]) 3
    exact (mul_le_mul_of_nonneg_left a (show 0≤Cmult*H*r by positivity)).trans_eq (by unfold M; ring)
  have forceB (k : ℕ) (hk : k<N) : |dm k*e (k+1)+dR k|≤(R+M*G0)*H^3 := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    have e := mul_le_mul (dmB k hk) (eB (k+1) (by omega)) (abs_nonneg _) (mul_nonneg M0 Hp.le)
    have b : |dR k|≤R*H^3 := (raw k hk).derivative
    nlinarith only [e,b]
  have Dcell (k : ℕ) (hk : k<N) : D k=m k*D (k+1)+(dm k*e (k+1)+dR k) := by
    have eq := (finite.1 k hk).2
    change D k=m k*D (k+1)+dm k*e (k+1)+dR k at eq
    linarith only [eq]
  have DB : ∀ i≤N,|D i|≤G1*H^2 :=
    fixed_radius_suffix_bound (m:=m) (ρe:=fun k=>dm k*e (k+1)+dR k) Hp Amp0
      (show 0≤R+M*G0 by positivity) count seg Dcell forceB endD
  exact ⟨columns,fun k hk=>(eB k hk).trans (mul_le_mul_of_nonneg_right G0G (sq_nonneg H)),
    fun k hk=>(DB k hk).trans (mul_le_mul_of_nonneg_right G1G (sq_nonneg H))⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
