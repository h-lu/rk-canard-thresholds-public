module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusQuadratureColumns
public import RKPilot.GeneralTableau.FlowResponseGreen

/-! R36. Continuous normal rate and exact cubic source for the same
canonical physical comparator. The compact buffer includes all retained
endpoints, but does not require the small-excess bound at the exterior
edge of the larger physical comparator rectangle. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit A06 FoldResidual NumericRoot.Sharp
open scoped Topology ContDiff BigOperators
noncomputable section

def fixedRadiusQuadratureEnd (U : Uniform) (r : ℝ) : ℝ := 15*(U.δ/r)/16

def fixedRadiusQuadratureRect (U : Uniform) (r : ℝ) : Set Plane :=
  Icc 0 (fixedRadiusQuadratureEnd U r) ×ˢ Icc U.Llo U.Lhi

def fixedRadiusNormalRate (U : Uniform) (f : Selection) (w : Wing) (r : ℝ) (p : Plane) : ℝ :=
  let j := innerComparatorColumns U f w r p.2
  j.p p.1/j.a p.1

def fixedRadiusNormalKernel (U : Uniform) (f : Selection) (w : Wing) (r : ℝ) (p : Plane) : ℝ :=
  responseKernel (fun z=>fixedRadiusNormalRate U f w r (z,p.2)) p.1

def fixedRadiusSourceDensity {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (r : ℝ) (p : Plane) : ℝ :=
  fixedRadiusActualCoefficient T U f w r p.1 p.2/fixedRadiusFlowSpeed U f w r p.1 p.2

/-- The true continuous spatial normal coefficient of the canonical
fold, in the outward coordinate and divided height. -/
theorem fixed_radius_normal_rate_linearization {U : Uniform} {f : Selection}
    {w : Wing} {r L z : ℝ} (valid : U.valid) (rp : 0<r)
    (geom : ActualFlowComparatorGeometry U f w r)
    (hl : L∈Icc U.Llo U.Lhi) (hz : z∈Icc 0 (U.δ/r)) :
    let j := innerComparatorColumns U f w r L
    HasDerivAt (fun Y=>(z-outward w*r*L)/(z^2-Y))
      (fixedRadiusNormalRate U f w r (z,L)) (j.Y z) := by
  let j := innerComparatorColumns U f w r L
  have a : 0<j.a z := (by norm_num : (0:ℝ)<1/16).trans_le
    ((actual_inner_comparator_derivatives valid rp hl geom).physical z hz).2.2.1
  have h := (hasDerivAt_const (j.Y z) (z-outward w*r*L)).div
    ((hasDerivAt_const (j.Y z) (z^2)).sub (hasDerivAt_id' (j.Y z))) (show z^2-j.Y z≠0 from a.ne')
  convert h using 1
  change j.p z/j.a z=_
  change ((z-outward w*r*L)/j.a z)/j.a z=(0*j.a z-(z-outward w*r*L)*(0-1))/(j.a z)^2
  field_simp [a.ne']
  ring

def quadratureSpeedColumn (U : Uniform) (f : Selection) (w : Wing) (r : ℝ) (p : Plane) :
    Plane→L[ℝ] ℝ :=
  let j := innerComparatorColumns U f w r p.2
  comparatorColumns (2*p.1-j.p p.1) (-j.Q p.1)

def quadratureSpeedBudget (U : Uniform) (r Kflow : ℝ) : ℝ :=
  5*(1+|fixedRadiusFlowBudget U Kflow r|)+detuningWidth U

theorem quadrature_rect_compact (U : Uniform) (r : ℝ) :
    IsCompact (fixedRadiusQuadratureRect U r) := isCompact_Icc.prod isCompact_Icc

theorem quadrature_rect_convex (U : Uniform) (r : ℝ) :
    Convex ℝ (fixedRadiusQuadratureRect U r) := (convex_Icc ..).prod (convex_Icc ..)

theorem quadrature_rect_subset {U : Uniform} (valid : U.valid) {r : ℝ} (rp : 0<r) :
    fixedRadiusQuadratureRect U r⊆Icc 0 (U.δ/r) ×ˢ Icc U.Llo U.Lhi := by
  intro p hp
  exact ⟨⟨hp.1.1, hp.1.2.trans (by unfold fixedRadiusQuadratureEnd; linarith only [div_nonneg valid.1.le rp.le])⟩,hp.2⟩

set_option maxHeartbeats 1600000 in
theorem actual_fixed_radius_quadrature_speed {U : Uniform} {f : Selection} {w : Wing}
    {r Kflow : ℝ} (valid : U.valid) (rp : 0<r) (r1 : r≤1) (Kf0 : 0≤Kflow)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3) :
    QuadratureSpatialJet (fixedRadiusQuadratureRect U r)
      (fun p=>fixedRadiusFlowSpeed U f w r p.1 p.2) (quadratureSpeedColumn U f w r)
      (quadratureSpeedBudget U r Kflow) := by
  let D := fixedRadiusQuadratureRect U r
  let K := 1+|fixedRadiusFlowBudget U Kflow r|
  let B := quadratureSpeedBudget U r Kflow
  let j := fun p : Plane=>innerComparatorColumns U f w r p.2
  let a := fun p : Plane=> (j p).a p.1
  let b := fun p : Plane=>2*p.1-(j p).p p.1
  let Q := fun p : Plane=> (j p).Q p.1
  have K1 : 1≤K := by unfold K; linarith only [abs_nonneg (fixedRadiusFlowBudget U Kflow r)]
  have K0 := zero_le_one.trans K1
  have kB : fixedRadiusFlowBudget U Kflow r≤K := by unfold K; linarith only [le_abs_self (fixedRadiusFlowBudget U Kflow r)]
  have B1 : 5*K≤B := by unfold B quadratureSpeedBudget K; linarith only [detuningWidth_nonneg U]
  have room (p : Plane) (hp : p∈D) : p∈Icc 0 (U.δ/r) ×ˢ Icc U.Llo U.Lhi :=
    quadrature_rect_subset valid rp hp
  have map (p : Plane) (hp : p∈D) : (r*p.1,p.2)∈comparatorRectangle U :=
    ⟨⟨mul_nonneg rp.le hp.1.1,by
      have e := (le_div_iff₀ rp).mp (room p hp).1.2
      linarith only [e]⟩,hp.2⟩
  have an (p : Plane) (hp : p∈D) : a p∈Icc (1/16:ℝ) 3 :=
    ((actual_inner_comparator_derivatives valid rp hp.2 geom).physical p.1 (room p hp).1).2.2
  have ac : ContinuousOn a D := by
    have Yc := geom.continuous.comp (f:=fun p : Plane=>(r*p.1,p.2))
      (by fun_prop : ContinuousOn (fun p : Plane=>(r*p.1,p.2)) D) map
    exact (continuousOn_fst.pow 2).sub (Yc.div_const (r^2))
  have pc : ContinuousOn (fun p : Plane=>(j p).p p.1) D := by
    exact (continuousOn_fst.sub (continuousOn_const.mul continuousOn_snd)).div ac
      (fun p hp=>ne_of_gt ((by norm_num : (0:ℝ)<1/16).trans_le (an p hp).1))
  have bc : ContinuousOn b D := (continuousOn_const.mul continuousOn_fst).sub pc
  have Qc : ContinuousOn Q D := by
    exact (geom.detuningCont.comp (f:=fun p : Plane=>(r*p.1,p.2))
      (by fun_prop : ContinuousOn (fun p : Plane=>(r*p.1,p.2)) D) map).div_const (r^2)
  have ad (p : Plane) (hp : p∈D) :
      HasFDerivWithinAt a (comparatorColumns (b p) (-Q p)) D p := by
    apply rectangle_joint_columns hp ?_ ?_ bc Qc.neg
    · intro q hq
      have dy := (actual_inner_comparator_derivatives valid rp hq.2 geom).spatial q.1 (room q hq).1
      have e := ((hasDerivAt_id' q.1).pow 2).hasDerivWithinAt.sub dy.1
      have sub : Icc 0 (fixedRadiusQuadratureEnd U r)⊆Icc 0 (U.δ/r) :=
        Icc_subset_Icc le_rfl (by unfold fixedRadiusQuadratureEnd; linarith only [div_nonneg valid.1.le rp.le])
      convert e.mono sub using 1 <;> norm_num <;> rfl
    · intro q hq
      exact (hasDerivWithinAt_const q.2 (Icc U.Llo U.Lhi) (q.1^2)).sub
        ((geom.detuning (r*q.1,q.2) (map q hq)).div_const (r^2)) |>.congr_deriv (by
          simp [Q,j,innerComparatorColumns,sub_eq_add_neg])
  refine ⟨ad,quadrature_columns_continuous bc Qc.neg,?_,?_,?_,?_⟩
  · intro p hp
    change |a p|≤B
    rw [abs_of_nonneg ((by norm_num : (0:ℝ)≤1/16).trans (an p hp).1)]
    exact (an p hp).2.trans (by linarith only [K1,B1])
  · intro p hp
    have fB := actual_fixed_radius_flow_bounds valid rp r1 Kf0 hp.2 (room p hp).1 geom param
    refine (quadrature_columns_norm _ _).trans ?_
    rw [abs_neg]
    have bp : |b p|≤3*K := by
      unfold b j
      refine (abs_sub ..).trans ?_
      rw [abs_of_nonneg (by linarith only [hp.1.1] : 0≤2*p.1)]
      linarith only [fB.radius.2.trans kB,fB.slope.trans kB]
    linarith only [bp,fB.detuning.trans kB,B1,K0]
  · intro p hp q hq eq
    rw [Real.norm_eq_abs,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,eq,sub_self,norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs]
    have hq' : q.1∈Icc 0 (U.δ/r) := (room q hq).1
    have hp' : p.1∈Icc 0 (U.δ/r) := (room p hp).1
    have fB := actual_fixed_radius_flow_bounds valid rp r1 Kf0 hp.2 hp' geom param
    have gB := actual_fixed_radius_flow_bounds valid rp r1 Kf0 hp.2 hq' geom param
    obtain ⟨dy,dp,dQ⟩ := actual_fixed_radius_speed_columns_lipschitz valid rp r1 Kf0 hp.2 hp' hq' geom param
    have gap := (fixed_radius_speed_pair_bounds fB gB rfl rfl dy dp dQ (vx:=0) (vz:=0)).1
    rw [←eq]
    exact gap.trans (mul_le_mul_of_nonneg_right (by linarith only [B1,kB,K0]) (abs_nonneg _))
  · intro p hp q hq eq
    rw [quadratureSpeedColumn,quadratureSpeedColumn,quadrature_columns_sub]
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,eq,sub_self,norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs]
    have hp' := (room p hp).1
    have hq' := (room q hq).1
    obtain ⟨dy,dp,dQ⟩ := actual_fixed_radius_speed_columns_lipschitz valid rp r1 Kf0 hp.2 hp' hq' geom param
    refine (quadrature_columns_norm _ _).trans ?_
    rw [←eq]
    change |2*p.1-(j p).p p.1-(2*q.1-(j p).p q.1)|+|-(j p).Q p.1-(-(j p).Q q.1)|≤_
    rw [show 2*p.1-(j p).p p.1-(2*q.1-(j p).p q.1)=2*(p.1-q.1)-((j p).p p.1-(j p).p q.1) by ring,
      show -(j p).Q p.1-(-(j p).Q q.1)=-((j p).Q p.1-(j p).Q q.1) by ring,abs_neg]
    have v := abs_sub (2*(p.1-q.1)) ((j p).p p.1-(j p).p q.1)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at v
    have c : 2+2*fixedRadiusFlowBudget U Kflow r≤B := by linarith only [B1,K1,kB,K0]
    nlinarith only [v,dp,dQ,mul_le_mul_of_nonneg_right c (abs_nonneg (p.1-q.1))]

/-- Input to the literal zero-step source and spatial normal rate:
outward coordinate, detuning, and the true positive flow speed. -/
def quadratureFlowInput (U : Uniform) (f : Selection) (w : Wing) (r : ℝ) (p : Plane) : Plane×ℝ :=
  (p,fixedRadiusFlowSpeed U f w r p.1 p.2)

def quadratureFlowInputColumn (U : Uniform) (f : Selection) (w : Wing) (r : ℝ) (p : Plane) :
    Plane→L[ℝ] (Plane×ℝ) :=
  (ContinuousLinearMap.id ℝ Plane).prod (quadratureSpeedColumn U f w r p)

def quadratureFlowBox (U : Uniform) (r : ℝ) : Set (Plane×ℝ) :=
  fixedRadiusQuadratureRect U r ×ˢ Icc (1/16) 3

def quadratureAmbientRate (w : Wing) (r : ℝ) (p : Plane×ℝ) : ℝ :=
  (p.1.1-outward w*r*p.1.2)/p.2^2

def quadratureAmbientCubic {n : ℕ} (T : Table n) (w : Wing) (r : ℝ) (p : Plane×ℝ) : ℝ :=
  let z := p.1.1
  let a := p.2
  let ell := outward w*r*p.1.2
  let d := ell-2*z*(1/2-a)
  outward w*(Cubic.beta T*d-((z-ell)/a)*(2*Cubic.alpha T*a^2+Cubic.beta T*(2*z*d-a)-heightShift T))

def quadratureAmbientDensity {n : ℕ} (T : Table n) (w : Wing) (r : ℝ) (p : Plane×ℝ) : ℝ :=
  quadratureAmbientCubic T w r p/p.2

theorem fixed_radius_normal_rate_input (U : Uniform) (f : Selection) (w : Wing) (r : ℝ)
    (p : Plane) :
    fixedRadiusNormalRate U f w r p=quadratureAmbientRate w r (quadratureFlowInput U f w r p) := by
  unfold fixedRadiusNormalRate quadratureAmbientRate quadratureFlowInput fixedRadiusFlowSpeed
  dsimp only
  change ((p.1-outward w*r*p.2)/(innerComparatorColumns U f w r p.2).a p.1)/(innerComparatorColumns U f w r p.2).a p.1=_
  rw [div_div,←pow_two]

theorem fixed_radius_cubic_input {n : ℕ} {T : Table n} {U : Uniform} {f : Selection}
    {w : Wing} {d r h0 B : ℝ} (valid : U.valid) (B1 : 1≤B) (ord : orderTwo T)
    (rows : RowBound (oriented T w).1 B) (faces : HermiteMixedFaces T U d r h0 B)
    (geom : ActualFlowComparatorGeometry U f w r) {p : Plane} (hp : p∈fixedRadiusQuadratureRect U r) :
    fixedRadiusActualCoefficient T U f w r p.1 p.2=
      quadratureAmbientCubic T w r (quadratureFlowInput U f w r p) := by
  have rp := faces.radius.1
  have e := actual_excess_buffer_bound valid rp hp.2 geom hp.1.1 hp.1.2
  have b := mul_le_mul_of_nonneg_left (show r^2+r*|p.2|≤r^2+r*detuningWidth U by
    linarith only [mul_le_mul_of_nonneg_left (detuning_le_width hp.2) rp.le]) (actual_excess_budget_pos valid).le
  have v : |actualFlowExcess f w r p.2 p.1|≤1/8 := by
    linarith only [e,b,faces.envelope,abs_nonneg (outward w*r*p.2)]
  have ell : |outward w*r*p.2|≤r*detuningWidth U := by
    rw [abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos rp]
    exact mul_le_mul_of_nonneg_left (detuning_le_width hp.2) rp.le
  have hz := (quadrature_rect_subset valid rp hp).1
  have mem : (fixedRadiusFlowInput f w r 0 p.1 p.2,(0:ℝ))∈fixedRadiusRateBox U r h0 1 := by
    unfold fixedRadiusFlowInput fixedRadiusRateBox
    exact ⟨⟨abs_le.mp ell,⟨abs_le.mp (by simpa using mul_nonneg faces.step.1.le rp.le : |(0:ℝ)|≤h0*r),
      hz,abs_le.mp v⟩⟩,by norm_num⟩
  have dom := (fixed_radius_rate_box_regular (w:=w) B1 ord faces _ mem).1
  have identity := fixed_radius_actual_cubic_contraction valid rp ord (zero_le_one.trans B1) rows hp.2 hz geom dom
  rw [identity]
  unfold quadratureAmbientCubic quadratureFlowInput fixedRadiusFlowSpeed
  dsimp only
  have a := (fixed_radius_flow_input_columns U f w r 0 p.1 p.2).1
  change 1/2-actualFlowExcess f w r p.2 p.1=(innerComparatorColumns U f w r p.2).a p.1 at a
  rw [show 1/2-(innerComparatorColumns U f w r p.2).a p.1=actualFlowExcess f w r p.2 p.1 by linarith only [a]]
  rfl

theorem actual_quadrature_flow_input {U : Uniform} {f : Selection} {w : Wing}
    {r Kflow : ℝ} (valid : U.valid) (rp : 0<r) (r1 : r≤1) (Kf0 : 0≤Kflow)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3) :
    MapsTo (quadratureFlowInput U f w r) (fixedRadiusQuadratureRect U r) (quadratureFlowBox U r) ∧
    QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (quadratureFlowInput U f w r)
      (quadratureFlowInputColumn U f w r) (quadratureSpeedBudget U r Kflow) := by
  let D := fixedRadiusQuadratureRect U r
  let B := quadratureSpeedBudget U r Kflow
  have b1 : 1≤B := by unfold B quadratureSpeedBudget; linarith only [abs_nonneg (fixedRadiusFlowBudget U Kflow r),detuningWidth_nonneg U]
  have b0 := zero_le_one.trans b1
  have idj : QuadratureSpatialJet D (fun p=>p) (fun _=>ContinuousLinearMap.id ℝ Plane) B := by
    refine ⟨fun _ _=>(ContinuousLinearMap.id ℝ Plane).hasFDerivAt.hasFDerivWithinAt,
       continuousOn_const,?_,?_,?_,?_⟩
    · intro p hp
      have hr := quadrature_rect_subset valid rp hp
      have fB := actual_fixed_radius_flow_bounds valid rp r1 Kf0 hp.2 hr.1 geom param
      rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp.1.1]
      unfold B quadratureSpeedBudget
      constructor
      · apply fB.radius.2.trans
        linarith only [le_abs_self (fixedRadiusFlowBudget U Kflow r),abs_nonneg (fixedRadiusFlowBudget U Kflow r),detuningWidth_nonneg U]
      · apply (detuning_le_width hp.2).trans
        linarith only [abs_nonneg (fixedRadiusFlowBudget U Kflow r)]
    · intro p hp
      apply ContinuousLinearMap.opNorm_le_bound _ b0
      intro v
      exact le_mul_of_one_le_left (norm_nonneg _) b1
    · intro p hp q hq _
      exact le_mul_of_one_le_left (norm_nonneg _) b1
    · intro p hp q hq _
      simp only [sub_self,norm_zero]
      positivity
  refine ⟨?_,idj.prod (actual_fixed_radius_quadrature_speed valid rp r1 Kf0 geom param)⟩
  intro p hp
  exact ⟨hp,((actual_inner_comparator_derivatives valid rp hp.2 geom).physical p.1 (quadrature_rect_subset valid rp hp).1).2.2⟩

def quadratureRateColumn (U : Uniform) (f : Selection) (w : Wing) (r : ℝ) (p : Plane) :
    Plane→L[ℝ] ℝ :=
  (fderiv ℝ (quadratureAmbientRate w r) (quadratureFlowInput U f w r p)).comp (quadratureFlowInputColumn U f w r p)

def quadratureSourceColumn {n : ℕ} (T : Table n) (U : Uniform) (f : Selection) (w : Wing) (r : ℝ)
    (p : Plane) : Plane→L[ℝ] ℝ :=
  (fderiv ℝ (quadratureAmbientDensity T w r) (quadratureFlowInput U f w r p)).comp (quadratureFlowInputColumn U f w r p)

theorem quadrature_ambient_rate_regular (U : Uniform) (r : ℝ) (w : Wing)
    {p : Plane×ℝ} (hp : p∈quadratureFlowBox U r) :
    ContDiffAt ℝ ∞ (quadratureAmbientRate w r) p := by
  have nz : p.2≠0 := ne_of_gt ((by norm_num : (0:ℝ)<1/16).trans_le hp.2.1)
  have nz2 : p.2^2≠0 := pow_ne_zero _ nz
  unfold quadratureAmbientRate
  fun_prop

theorem quadrature_ambient_density_regular {n : ℕ} (T : Table n) (U : Uniform) (r : ℝ) (w : Wing)
    {p : Plane×ℝ} (hp : p∈quadratureFlowBox U r) :
    ContDiffAt ℝ ∞ (quadratureAmbientDensity T w r) p := by
  have nz : p.2≠0 := ne_of_gt ((by norm_num : (0:ℝ)<1/16).trans_le hp.2.1)
  unfold quadratureAmbientDensity quadratureAmbientCubic
  dsimp only
  fun_prop

/-- Simultaneous uniform joint first columns for the genuine spatial
normal rate and the ENTIRE zero-step cubic coefficient divided by
the actual flow speed. Constants are selected before the comparator
and wing, for a fixed positive radius. -/
theorem actual_fixed_radius_normal_source_jets {n : ℕ} {T : Table n} {U : Uniform}
    {d r h0 B Kflow : ℝ} (valid : U.valid) (B1 : 1≤B) (ord : orderTwo T)
    (rows : RowBound T.1 B) (inv : RowBound (inverseTable T).1 B)
    (faces : HermiteMixedFaces T U d r h0 B) (Kf0 : 0≤Kflow) :
    ∃ K≥1, ∀ (f : Selection) (w : Wing),
      ActualFlowComparatorGeometry U f w r →
      (∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3) →
      QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fixedRadiusNormalRate U f w r)
        (quadratureRateColumn U f w r) K ∧
      QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fixedRadiusSourceDensity T U f w r)
        (quadratureSourceColumn T U f w r) K := by
  let box := quadratureFlowBox U r
  let K := quadratureSpeedBudget U r Kflow
  have k1 : 1≤K := by unfold K quadratureSpeedBudget; linarith only [abs_nonneg (fixedRadiusFlowBudget U Kflow r),detuningWidth_nonneg U]
  have cp : IsCompact box := (quadrature_rect_compact U r).prod isCompact_Icc
  have cv : Convex ℝ box := (quadrature_rect_convex U r).prod (convex_Icc ..)
  have one (w : Wing) : ∃ C≥1, ∀ f,
      ActualFlowComparatorGeometry U f w r →
      (∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3) →
      QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fixedRadiusNormalRate U f w r)
        (quadratureRateColumn U f w r) C ∧
      QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fixedRadiusSourceDensity T U f w r)
        (quadratureSourceColumn T U f w r) C := by
    obtain ⟨A,A1,ar⟩ := quadrature_spatial_pullback cp cv
      (fun p hp=>quadrature_ambient_rate_regular U r w hp) k1
    obtain ⟨C,_,ac⟩ := quadrature_spatial_pullback cp cv
      (fun p hp=>quadrature_ambient_density_regular T U r w hp) k1
    refine ⟨max A C,A1.trans (le_max_left ..),?_⟩
    intro f geom param
    obtain ⟨maps,j⟩ := actual_quadrature_flow_input valid faces.radius.1 faces.radius.2 Kf0 geom param
    have row : RowBound (oriented T w).1 B := by cases w <;> assumption
    have rate : QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fixedRadiusNormalRate U f w r)
          (quadratureRateColumn U f w r) A := (ar maps j).congr (fun p _=>fixed_radius_normal_rate_input U f w r p)
    have source : QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fixedRadiusSourceDensity T U f w r)
          (quadratureSourceColumn T U f w r) C := by
      apply (ac maps j).congr
      intro p hp
      unfold fixedRadiusSourceDensity quadratureAmbientDensity
      change fixedRadiusActualCoefficient T U f w r p.1 p.2 / fixedRadiusFlowSpeed U f w r p.1 p.2 =
        quadratureAmbientCubic T w r (quadratureFlowInput U f w r p)/fixedRadiusFlowSpeed U f w r p.1 p.2
      rw [fixed_radius_cubic_input valid B1 ord row faces geom hp]
    exact ⟨rate.mono Subset.rfl (le_max_left ..), source.mono Subset.rfl (le_max_right ..)⟩
  obtain ⟨A,A1,aa⟩ := one Wing.attracting
  obtain ⟨C,_,cc⟩ := one Wing.repelling
  refine ⟨max A C,A1.trans (le_max_left ..),?_⟩
  intro f w geom param
  cases w
  · obtain ⟨a,b⟩ := aa f geom param
    exact ⟨a.mono Subset.rfl (le_max_left ..),b.mono Subset.rfl (le_max_left ..)⟩
  · obtain ⟨a,b⟩ := cc f geom param
    exact ⟨a.mono Subset.rfl (le_max_right ..),b.mono Subset.rfl (le_max_right ..)⟩

/-- The same reference in the physical-height convention of
FlowLimit.responseRate (not a different graph or a divided-height proxy). -/
def fixedRadiusPhysicalReference (f : Selection) (w : Wing) (r : ℝ) (p : Plane) : ℝ :=
  orientedFlowHeight f w (r*p.1,p.2)

theorem canonical_physical_height_rate_column {ρ : Radii} (u : Plane×Plane) :
    fderiv ℝ (physicalRates (canonicalDatum ρ)) u (((0,1),0):Plane×Plane)=(-1,0) := by
  let F := physicalRates (canonicalDatum ρ)
  let v := (((0,1),0):Plane×Plane)
  have pol : F=fun z=>(z.1.1^2-z.1.2,z.1.1-z.2.2) := by
    funext z
    exact canonical_parts _ _ _
  have reg : DifferentiableAt ℝ F u := by rw [pol]; fun_prop
  have line : HasDerivAt (fun t : ℝ=>u+t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u
  have a : HasFDerivAt F (fderiv ℝ F u) (u+(0:ℝ) • v) := by simpa using reg.hasFDerivAt
  have e := a.comp_hasDerivAt (f:=fun t : ℝ=>u+t • v) 0 line
  have h : HasDerivAt (fun t : ℝ=>F (u+t • v)) ((-1,0):Plane) 0 := by
    have eq : (fun t : ℝ=>F (u+t • v))=fun t=>((u.1.1^2-u.1.2)-t,u.1.1-u.2.2) := by
      funext t
      rw [pol]
      apply Prod.ext <;> simp [v]; ring
    rw [eq]
    have B := ((hasDerivAt_const (0:ℝ) (u.1.1^2-u.1.2)).sub (hasDerivAt_id' 0)).prodMk
      (hasDerivAt_const (0:ℝ) (u.1.1-u.2.2))
    convert B using 1; norm_num
  exact e.unique h

/-- Exact identification with the existing physical-flow normal
coefficient. No model Gaussian or cutoff normal equation is used. -/
theorem fixed_radius_normal_rate_physical_readback {ρ : Radii} (U : Uniform)
    (f : Selection) (w : Wing) {r : ℝ} (rp : 0<r) (p : Plane) :
    responseRate (canonicalDatum ρ) w r (fixedRadiusPhysicalReference f w r) p=
      fixedRadiusNormalRate U f w r p := by
  let a := fixedRadiusFlowSpeed U f w r p.1 p.2
  let s := outward w
  have ss : s^2=1 := by cases w <;> norm_num [s,outward]
  have c : heightRateColumn (canonicalDatum ρ) w r (fixedRadiusPhysicalReference f w r) p=(-1,0) :=
    canonical_physical_height_rate_column _
  have rates : flowRates (canonicalDatum ρ) w r (fixedRadiusPhysicalReference f w r) p=
      ((s*(r*p.1))^2-orientedFlowHeight f w (r*p.1,p.2),s*(r*p.1)-r^2*p.2) := by
    unfold flowRates flowState physicalRates innerPoint fixedRadiusPhysicalReference
    exact canonical_parts _ _ _
  have aeq : dividedFast (canonicalDatum ρ) w r (fixedRadiusPhysicalReference f w r) p=a := by
    unfold dividedFast
    rw [rates]
    change ((s*(r*p.1))^2-orientedFlowHeight f w (r*p.1,p.2))/r^2=
      p.1^2-orientedFlowHeight f w (r*p.1,p.2)/r^2
    rw [show (s*(r*p.1))^2=r^2*p.1^2 by rw [mul_pow,mul_pow,ss,one_mul]]
    field_simp [rp.ne']
  unfold responseRate
  rw [aeq,c,rates,fixed_radius_normal_rate_input]
  change s*(r*0/a-((s*(r*p.1)-r^2*p.2)/r)*(-1)/a^2)=(p.1-s*r*p.2)/a^2
  have g : (s*(r*p.1)-r^2*p.2)/r=s*p.1-r*p.2 := by field_simp [rp.ne']
  rw [g]
  have e : s*(s*p.1-r*p.2)=p.1-s*r*p.2 := by
    calc
      _=s^2*p.1-s*r*p.2 := by ring
      _=_ := by rw [ss,one_mul]
  simp only [mul_zero,zero_div,mul_neg,mul_one,zero_sub,neg_div,neg_neg]
  rw [←mul_div_assoc,e]

theorem fixed_radius_normal_kernel_physical_readback {ρ : Radii} (U : Uniform)
    (f : Selection) (w : Wing) {r : ℝ} (rp : 0<r) (z L : ℝ) :
    wingKernel (canonicalDatum ρ) w r (fixedRadiusPhysicalReference f w r) L z=
      fixedRadiusNormalKernel U f w r (z,L) := by
  unfold wingKernel fixedRadiusNormalKernel
  congr 1
  funext t
  exact fixed_radius_normal_rate_physical_readback U f w rp (t,L)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
