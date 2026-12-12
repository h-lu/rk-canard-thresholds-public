module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusContinuousRatio

/-! R37. Physical columns of the literal finite multiplier. The
horizontal derivative uses the same two moving sources and weighted
velocity budget as the R36 vertical derivative, with the ordinary
R28 physical Hessian. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot.Sharp A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

def movingRetainedComparatorInput {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h : ℝ) (q : ℝ→Plane) (l : ℝ) : Plane :=
  shiftedFlowInput T f w r h (movingAlignedSource (ρ:=ρ) T U f w d r h q l,l)

def retainedPhysicalHorizontalColumn {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h : ℝ) (p q : ℝ→Plane) (proj : Plane→L[ℝ] ℝ) (l : ℝ) : ℝ :=
  averagedPhysicalColumn (cell T (canonicalDatum ρ) w d (r^2) h) proj (p l)
    (movingRetainedComparatorInput (ρ:=ρ) T U f w d r h q l) l (1,0)

structure RetainedPhysicalChordMotion (U : Uniform) (r L M d : ℝ) (p c : ℝ→Plane) : Prop where
  numerical : HasDerivAt p (deriv p L) L
  comparator : HasDerivWithinAt c (derivWithin c (Icc U.Llo U.Lhi) L) (Icc U.Llo U.Lhi) L
  numericalWeight : chordDirectionWeight (r^2) (deriv p L,1)≤M*r^2
  comparatorWeight : chordDirectionWeight (r^2) (derivWithin c (Icc U.Llo U.Lhi) L,1)≤M*r^2
  numericalRoom : ‖p L‖<d/2
  comparatorRoom : ‖c L‖<d/2
  germ : ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,‖p l‖≤d/2 ∧ ‖c l‖≤d/2

set_option maxHeartbeats 3000000 in
/-- Read the actual R36 velocity estimates as a joint chord-motion
certificate, needed here for the *horizontal* derivative columns.
No bound on a moving velocity is added as a hypothesis. -/
theorem actual_retained_fixed_radius_chord_motion {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h Cx Cl Kmesh Kflow Cmult G L : ℝ}
    {N : ℕ} {p : ℕ→ℝ→Plane}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1)
    (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow) (G0 : 0≤G)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N p)
    (motion : FixedRadiusRetainedNodeMotion (ρ:=ρ) T U f w d r h Kmesh L N p)
    (gap : RetainedFixedRadiusJointGap (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p)
      (Icc U.Llo U.Lhi) L (h*r) G N)
    {k : ℕ} (hk : k<N) :
    RetainedPhysicalChordMotion U r L (fixedRadiusFibreVelocityBudget U r Kmesh Cl Kflow G) d
      (p (k+1)) (movingRetainedComparatorInput (ρ:=ρ) T U f w d r h (p k)) := by
  let I := Icc U.Llo U.Lhi
  let D := comparatorRectangle U
  let ζ := fun l=>(p (k+1) l).1
  let t := fun l=>(p k l).1
  let ξ := movingAlignedSource (ρ:=ρ) T U f w d r h (p k)
  let c := fun l=>shiftedFlowInput T f w r h (ξ l,l)
  let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) D (ξ L,L)
  let v := (deriv t L-A (0,1))/A (1,0)
  let vc := (v,comparatorFlowSlope f w r (ξ L,L)*v+comparatorFlowDetuning U f w (ξ L,L))
  let S := comparatorSpatialBudget U
  let M := fixedRadiusFibreVelocityBudget U r Kmesh Cl Kflow G
  let X := Kmesh*(U.δ/r)
  let Y := (2*Kmesh+2*Cl)*(1+U.δ/r)
  let dp := deriv (p (k+1)) L
  have hks : k+1≤N := by omega
  have edge := (chart.2.2.2 k hk).1
  have hl := edge.targetRoom.2
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have pd := motion.points (k+1) hks
  have Sp : 0≤S := by unfold S comparatorSpatialBudget; have := valid.1; have := detuningWidth_nonneg U; positivity
  have X0 : 0≤X := by unfold X; have := valid.1; positivity
  have Y0 : 0≤Y := by unfold Y; have := valid.1; positivity
  have M1 : 1≤M := by
    unfold M fixedRadiusFibreVelocityBudget
    have a : 0≤(1+S)*(X+Y) := by positivity
    change 1≤1+(1+S)*(X+Y)+Kflow*r+G
    linarith only [a,mul_nonneg Kf0 rp.le,G0]
  have M0 := zero_le_one.trans M1
  have dξ : HasDerivWithinAt ξ v I L := edge.derivative.1
  have ξmem : (ξ L,L)∈D := ⟨⟨edge.source.1.1.le,edge.source.1.2.le⟩,hl⟩
  have ξnear : ∀ᶠ l in 𝓝[I] L,(ξ l,l)∈D := by
    filter_upwards [edge.targetGerm] with l hl
    have a := (inverse.source (t l,l) hl).1
    exact ⟨⟨a.1.le,a.2.le⟩,hl.2⟩
  have cD : HasDerivWithinAt c vc I L := dξ.prodMk (moving_shifted_flow_height_derivative geom ξmem ξnear dξ)
  have vB0 := aligned_comparator_source_motion valid rp r1 hp h1 Cl0 Km0 edge
  have vB : |v|≤Y*r^2 := by
    change |v|≤(2*Kmesh+2*Cl)*r^2*(1+ξ L/r) at vB0
    refine vB0.trans ?_
    unfold Y
    have e := div_le_div_of_nonneg_right ξmem.1.2 rp.le
    nlinarith only [mul_le_mul_of_nonneg_left e (show 0≤(2*Kmesh+2*Cl)*r^2 by positivity)]
  have Cbound : ‖vc‖≤M*r^2 := by
    have s := comparator_flow_slope_bound valid rp r1 geom ξmem
    have q := param (ξ L,L) ξmem
    apply norm_prod_le_iff.mpr
    constructor
    · exact vB.trans (mul_le_mul_of_nonneg_right (by
        change Y≤1+(1+S)*(X+Y)+Kflow*r+G
        nlinarith only [X0,Y0,Sp,G0,mul_nonneg Sp (add_nonneg X0 Y0),mul_nonneg Kf0 rp.le]) (sq_nonneg r))
    · change |comparatorFlowSlope f w r (ξ L,L)*v+comparatorFlowDetuning U f w (ξ L,L)|≤M*r^2
      refine (abs_add_le ..).trans ?_
      rw [abs_mul]
      have e := mul_le_mul s vB (abs_nonneg _) Sp
      have b : S*Y+Kflow*r≤M := by
        change S*Y+Kflow*r≤1+(1+S)*(X+Y)+Kflow*r+G
        nlinarith only [X0,Y0,G0,mul_nonneg Sp X0]
      nlinarith only [e,q,mul_le_mul_of_nonneg_right b (sq_nonneg r)]
  have baseD : HasDerivAt ζ dp.1 L := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt L pd
  have baseB : |dp.1|≤X*r^2 := by
    rw [←baseD.deriv]
    have e := (motion.base (k+1) hks).2
    change |deriv ζ L|≤Kmesh*r*ζ L at e
    refine e.trans ((mul_le_mul_of_nonneg_left (motion.room (k+1) hks).1.2 (mul_nonneg Km0 rp.le)).trans_eq ?_)
    unfold X
    field_simp [rp.ne']
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt L pd
  have yd : HasDerivWithinAt (fun l=>(p (k+1) l).2) dp.2 I L := dy.hasDerivWithinAt
  have hd := moving_shifted_flow_height_derivative (T:=T) (h:=h) geom (motion.room (k+1) hks)
    (motion.germ (k+1) hks) baseD.hasDerivWithinAt
  have ed := (yd.sub hd).div_const (r^2)
  let err := movingFiniteError T f w r h (p (k+1))
  have eD : HasDerivWithinAt err ((dp.2-(comparatorFlowSlope f w r (ζ L,L)*dp.1+
      comparatorFlowDetuning U f w (ζ L,L)))/r^2) I L := ed
  have erB : |derivWithin err I L|≤G := by
    have e : |derivWithin err I L|≤G*(h*r)^2 := gap.derivative (k+1) hks
    have H1 : h*r≤1 := (mul_le_mul h1 r1 rp.le zero_le_one).trans_eq (one_mul 1)
    exact e.trans (by nlinarith only [mul_le_mul_of_nonneg_left (pow_le_one₀ (mul_nonneg hp.le rp.le) H1 (n:=2)) G0])
  have yEq : dp.2=comparatorFlowSlope f w r (ζ L,L)*dp.1+comparatorFlowDetuning U f w (ζ L,L)+r^2*derivWithin err I L := by
    rw [eD.derivWithin uid]
    field_simp [rp.ne']
    ring
  have Pbound : ‖dp‖≤M*r^2 := by
    apply norm_prod_le_iff.mpr
    constructor
    · exact baseB.trans (mul_le_mul_of_nonneg_right (by
        change X≤1+(1+S)*(X+Y)+Kflow*r+G
        nlinarith only [X0,Y0,G0,mul_nonneg Sp (add_nonneg X0 Y0),mul_nonneg Kf0 rp.le]) (sq_nonneg r))
    · rw [Real.norm_eq_abs,yEq]
      refine ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg r)]
      have a := mul_le_mul (comparator_flow_slope_bound valid rp r1 geom (motion.room (k+1) hks)) baseB (abs_nonneg _) Sp
      have b := param _ (motion.room (k+1) hks)
      have c := mul_le_mul_of_nonneg_left erB (sq_nonneg r)
      have mb : S*X+Kflow*r+G≤M := by
        change S*X+Kflow*r+G≤1+(1+S)*(X+Y)+Kflow*r+G
        nlinarith only [X0,Y0,mul_nonneg Sp Y0]
      change |comparatorFlowSlope f w r (ζ L,L)| * |dp.1|+|comparatorFlowDetuning U f w (ζ L,L)|+
        r^2*|derivWithin err I L|≤_
      nlinarith only [a,b,c,mul_le_mul_of_nonneg_right mb (sq_nonneg r)]
  have pb : chordDirectionWeight (r^2) (dp,1)≤M*r^2 := by
    apply max_le Pbound
    simp only [mul_one,abs_of_nonneg (sq_nonneg r)]
    exact le_mul_of_one_le_left (sq_nonneg r) M1
  have cb : chordDirectionWeight (r^2) (vc,1)≤M*r^2 := by
    apply max_le Cbound
    simp only [mul_one,abs_of_nonneg (sq_nonneg r)]
    exact le_mul_of_one_le_left (sq_nonneg r) M1
  have pr := edge.numericalRoom
  have cr : ‖c L‖<d/2 := edge.source.2.2.2.1
  have pn : ∀ᶠ l in 𝓝[I] L,‖p (k+1) l‖<d/2 :=
    (pd.continuousAt.norm.eventually_lt continuousAt_const pr).filter_mono nhdsWithin_le_nhds
  have cn : ∀ᶠ l in 𝓝[I] L,‖c l‖<d/2 := ξnear.mono fun l hl=>inverse.projected.room _ hl
  have near : ∀ᶠ l in 𝓝[I] L,‖p (k+1) l‖≤d/2 ∧ ‖c l‖≤d/2 := (pn.and cn).mono fun _ h=>⟨h.1.le,h.2.le⟩
  have compD : HasDerivWithinAt c (derivWithin c I L) I L := cD.differentiableWithinAt.hasDerivWithinAt
  have cb' : chordDirectionWeight (r^2) (derivWithin c I L,1)≤M*r^2 := by
    rw [cD.derivWithin uid]
    exact cb
  exact ⟨pd,compD,pb,cb',pr,cr,near⟩

theorem retained_actual_multiplier_column_readback {ρ : Radii} {n : ℕ} (T : Table n)
    (U : Uniform) (f : Selection) (w : Wing) (d r h : ℝ)
    (p q : ℝ→Plane) (l : ℝ) :
    movingFiniteMultiplier (ρ:=ρ) T U f w d r h p q l=
      finiteComparatorMultiplier
        (retainedPhysicalHorizontalColumn (ρ:=ρ) T U f w d r h p q (.fst ℝ ℝ ℝ) l)
        (retainedPhysicalFibreColumn (ρ:=ρ) T U f w d r h p q (.fst ℝ ℝ ℝ) l)
        (retainedPhysicalHorizontalColumn (ρ:=ρ) T U f w d r h p q (.snd ℝ ℝ ℝ) l)
        (retainedPhysicalFibreColumn (ρ:=ρ) T U f w d r h p q (.snd ℝ ℝ ℝ) l)
        (retainedAveragedComparatorSlope (ρ:=ρ) T U f w d r h p q l) := rfl

structure RetainedFixedRadiusPhysicalColumns {ρ : Radii} {n : ℕ} (T : Table n)
    (U : Uniform) (f : Selection) (w : Wing) (d r h L B : ℝ) (p q : ℝ→Plane) : Prop where
  tx : DetuningJetBound (Icc U.Llo U.Lhi) L (B*h)
    (fun l=>retainedPhysicalHorizontalColumn (ρ:=ρ) T U f w d r h p q (.fst ℝ ℝ ℝ) l-1)
  ty : DetuningJetBound (Icc U.Llo U.Lhi) L (B*h^2)
    (fun l=>retainedPhysicalFibreColumn (ρ:=ρ) T U f w d r h p q (.fst ℝ ℝ ℝ) l-h)
  vx : DetuningJetBound (Icc U.Llo U.Lhi) L (B*h)
    (retainedPhysicalHorizontalColumn (ρ:=ρ) T U f w d r h p q (.snd ℝ ℝ ℝ))
  vy : DetuningJetBound (Icc U.Llo U.Lhi) L (B*h^2)
    (fun l=>retainedPhysicalFibreColumn (ρ:=ρ) T U f w d r h p q (.snd ℝ ℝ ℝ) l-1)

def fixedRadiusPhysicalColumnBudget (C27 Cjet Cfib M : ℝ) : ℝ :=
  1+C27+Cjet+Cfib+Cjet*M

set_option maxHeartbeats 2300000 in
/-- All four actual columns, with the leading vertical coefficients
subtracted before taking their genuine total L derivatives. The
sharp vertical derivative is the accepted R36 theorem; the
horizontal derivative is evaluated on precisely the same chord. -/
theorem actual_retained_fixed_radius_physical_columns {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h C27 Cjet Cfib Cx Cl Kmesh Kflow Cmult G L : ℝ}
    {N : ℕ} {p : ℕ→ℝ→Plane}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1)
    (C270 : 0≤C27) (Cj0 : 0≤Cjet) (Cf0 : 0≤Cfib)
    (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow) (G0 : 0≤G)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C27)
    (jets : ActualFiniteChordJets (ρ:=ρ) T U d r h Cjet)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N p)
    (motion : FixedRadiusRetainedNodeMotion (ρ:=ρ) T U f w d r h Kmesh L N p)
    (gap : RetainedFixedRadiusJointGap (actualRetainedHermiteMotion (ρ:=ρ) T U f w d r h p)
      (Icc U.Llo U.Lhi) L (h*r) G N)
    {k : ℕ} (hk : k<N)
    (fibre : ∀ proj : Plane→L[ℝ] ℝ, (∀ v,|proj v|≤‖v‖) →
      let I := Icc U.Llo U.Lhi
      let F := retainedPhysicalFibreColumn (ρ:=ρ) T U f w d r h (p (k+1)) (p k) proj
      HasDerivWithinAt F (derivWithin F I L) I L ∧ |derivWithin F I L|≤Cfib*h^2*r^2) :
    RetainedFixedRadiusPhysicalColumns (ρ:=ρ) T U f w d r h L
      (fixedRadiusPhysicalColumnBudget C27 Cjet Cfib (fixedRadiusFibreVelocityBudget U r Kmesh Cl Kflow G))
      (p (k+1)) (p k) := by
  let I := Icc U.Llo U.Lhi
  let P := p (k+1)
  let c := movingRetainedComparatorInput (ρ:=ρ) T U f w d r h (p k)
  let F := cell T (canonicalDatum ρ) w d (r^2) h
  let Tx := retainedPhysicalHorizontalColumn (ρ:=ρ) T U f w d r h P (p k) (.fst ℝ ℝ ℝ)
  let Ty := retainedPhysicalFibreColumn (ρ:=ρ) T U f w d r h P (p k) (.fst ℝ ℝ ℝ)
  let Vx := retainedPhysicalHorizontalColumn (ρ:=ρ) T U f w d r h P (p k) (.snd ℝ ℝ ℝ)
  let Vy := retainedPhysicalFibreColumn (ρ:=ρ) T U f w d r h P (p k) (.snd ℝ ℝ ℝ)
  let M := fixedRadiusFibreVelocityBudget U r Kmesh Cl Kflow G
  let B := fixedRadiusPhysicalColumnBudget C27 Cjet Cfib M
  have edge := (chart.2.2.2 k hk).1
  have hl := edge.targetRoom.2
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have cm := actual_retained_fixed_radius_chord_motion valid rp r1 hp h1 Cl0 Km0 Kf0 G0 geom param inverse chart motion gap hk
  have M0 : 0≤M := by
    have S0 : 0≤comparatorSpatialBudget U := by unfold comparatorSpatialBudget; have := valid.1; have := detuningWidth_nonneg U; positivity
    unfold M fixedRadiusFibreVelocityBudget
    have := valid.1
    positivity
  have b0 : 0≤B := by unfold B fixedRadiusPhysicalColumnBudget; positivity
  have r2 : r^2≤1 := pow_le_one₀ rp.le r1
  have pr : ‖P L‖<d/2 := cm.numericalRoom
  have cr : ‖c L‖<d/2 := cm.comparatorRoom
  have reg (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ContDiffAt ℝ 2 F (comparatorChord (P L) (c L) s,L) :=
    jets.regular w L hl _ (comparator_chord_room pr cr hs).le
  have cb (s : ℝ) (hs : s∈Icc (0:ℝ) 1) := jets.columns w L hl _ (comparator_chord_room pr cr hs).le
  have txB : |Tx L-1|≤C27*h := by
    have b := comparator_averaged_column_bound (w:=w) hp.le C270 cells hl pr cr
      (.fst ℝ ℝ ℝ) (fun z=>norm_fst_le z) (1,0)
    simpa [Tx,retainedPhysicalHorizontalColumn,c,Prod.norm_def] using b
  have tyB : |Ty L-h|≤Cjet*h^2 := averaged_physical_column_from_bound reg (.fst ℝ ℝ ℝ) (0,1) (fun s hs=>(cb s hs).1)
  have vxB : |Vx L|≤Cjet*h*r^2 := by
    change |averagedPhysicalColumn F (.snd ℝ ℝ ℝ) (P L) (c L) L (1,0)|≤_
    simpa only [sub_zero] using averaged_physical_column_from_bound reg (.snd ℝ ℝ ℝ) (1,0) (base:=0)
      (fun s hs=>by rw [sub_zero]; exact (cb s hs).2.2)
  have vyB : |Vy L-1|≤Cjet*h^2*r^2 := averaged_physical_column_from_bound reg (.snd ℝ ℝ ℝ) (0,1) (fun s hs=>(cb s hs).2.1)
  have horiz := moving_physical_chord_column (w:=w) hp.le Cj0 (mul_nonneg M0 (sq_nonneg r)) jets hl
    pr.le cr.le cm.germ cm.numerical.hasDerivWithinAt cm.comparator cm.numericalWeight cm.comparatorWeight
  have txd := horiz (.fst ℝ ℝ ℝ) (fun z=>norm_fst_le z) (1,0)
  have vxd := horiz (.snd ℝ ℝ ℝ) (fun z=>norm_snd_le z) (1,0)
  have norm1 : ‖((1,0):Plane)‖=1 := by norm_num [Prod.norm_def]
  rw [norm1,mul_one] at txd vxd
  have txD : HasDerivWithinAt Tx (derivWithin Tx I L) I L := txd.1.differentiableWithinAt.hasDerivWithinAt
  have vxD : HasDerivWithinAt Vx (derivWithin Vx I L) I L := vxd.1.differentiableWithinAt.hasDerivWithinAt
  have txRate : |derivWithin Tx I L|≤B*h := by
    have d : HasDerivWithinAt Tx _ I L := txd.1
    rw [d.derivWithin uid]
    refine txd.2.trans ?_
    have e := mul_le_of_le_one_right (show 0≤Cjet*h*M by positivity) r2
    have b : Cjet*M≤B := by unfold B fixedRadiusPhysicalColumnBudget; linarith only [C270,Cj0,Cf0]
    nlinarith only [e,mul_le_mul_of_nonneg_right b hp.le]
  have vxRate : |derivWithin Vx I L|≤B*h := by
    have d : HasDerivWithinAt Vx _ I L := vxd.1
    rw [d.derivWithin uid]
    refine vxd.2.trans ?_
    have e := mul_le_of_le_one_right (show 0≤Cjet*h*M by positivity) r2
    have b : Cjet*M≤B := by unfold B fixedRadiusPhysicalColumnBudget; linarith only [C270,Cj0,Cf0]
    nlinarith only [e,mul_le_mul_of_nonneg_right b hp.le]
  have tyd : HasDerivWithinAt Ty (derivWithin Ty I L) I L ∧ |derivWithin Ty I L|≤Cfib*h^2*r^2 :=
    fibre (.fst ℝ ℝ ℝ) (fun z=>norm_fst_le z)
  have vyd : HasDerivWithinAt Vy (derivWithin Vy I L) I L ∧ |derivWithin Vy I L|≤Cfib*h^2*r^2 :=
    fibre (.snd ℝ ℝ ℝ) (fun z=>norm_snd_le z)
  have b27 : C27≤B := by unfold B fixedRadiusPhysicalColumnBudget; nlinarith only [Cj0,Cf0,mul_nonneg Cj0 M0]
  have bj : Cjet≤B := by unfold B fixedRadiusPhysicalColumnBudget; nlinarith only [C270,Cf0,mul_nonneg Cj0 M0]
  have bf : Cfib≤B := by unfold B fixedRadiusPhysicalColumnBudget; nlinarith only [C270,Cj0,mul_nonneg Cj0 M0]
  have shift {F : ℝ→ℝ} {base C : ℝ} (d : HasDerivWithinAt F (derivWithin F I L) I L)
      (v : |F L-base|≤C) (r : |derivWithin F I L|≤C) :
      DetuningJetBound I L C (fun l=>F l-base) := by
    have dc := d.sub_const base
    exact ⟨dc.differentiableWithinAt.hasDerivWithinAt,v,by rw [dc.derivWithin uid]; exact r⟩
  refine ⟨shift txD (txB.trans (mul_le_mul_of_nonneg_right b27 hp.le)) txRate,?_,?_,?_⟩
  · exact shift tyd.1 (tyB.trans (mul_le_mul_of_nonneg_right bj (sq_nonneg h)))
      ((tyd.2.trans (mul_le_of_le_one_right (by positivity) r2)).trans (mul_le_mul_of_nonneg_right bf (sq_nonneg h)))
  · exact ⟨vxD,(vxB.trans (mul_le_of_le_one_right (by positivity) r2)).trans (mul_le_mul_of_nonneg_right bj hp.le),vxRate⟩
  · exact shift vyd.1 ((vyB.trans (mul_le_of_le_one_right (by positivity) r2)).trans (mul_le_mul_of_nonneg_right bj (sq_nonneg h)))
      ((vyd.2.trans (mul_le_of_le_one_right (by positivity) r2)).trans (mul_le_mul_of_nonneg_right bf (sq_nonneg h)))

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
