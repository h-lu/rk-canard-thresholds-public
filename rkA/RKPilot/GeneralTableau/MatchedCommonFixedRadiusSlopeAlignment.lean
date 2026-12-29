module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusMultiplierCalculus

/-! R37. Compare the actual averaged physical comparator slope
to the unshifted flow slope at the common numerical target.
The two incoming abscissae are the R27/R35 aligned sources,
not the target radius of a surrogate continuous trajectory. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot.Sharp A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

def fixedRadiusFlowSlope (U : Uniform) (f : Selection) (w : Wing) (r : ℝ) (p : Plane) : ℝ :=
  (innerComparatorColumns U f w r p.2).p p.1

def fixedRadiusSlopeColumn (U : Uniform) (f : Selection) (w : Wing) (r : ℝ) :=
  quadratureProductColumn (fun p=>fixedRadiusFlowSpeed U f w r p.1 p.2) (fixedRadiusNormalRate U f w r)
    (quadratureSpeedColumn U f w r) (quadratureRateColumn U f w r)

theorem actual_fixed_radius_slope_jet {U : Uniform} {f : Selection} {w : Wing}
    {r K : ℝ} (valid : U.valid) (rp : 0<r) (K1 : 1≤K)
    (geom : ActualFlowComparatorGeometry U f w r)
    (normal : QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fixedRadiusNormalRate U f w r)
      (quadratureRateColumn U f w r) K)
    (speed : QuadratureSpatialJet (fixedRadiusQuadratureRect U r)
      (fun p=>fixedRadiusFlowSpeed U f w r p.1 p.2) (quadratureSpeedColumn U f w r) K) :
    QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fixedRadiusFlowSlope U f w r)
      (fixedRadiusSlopeColumn U f w r) (4*K^2) := by
  apply (speed.mul K1 normal).congr
  intro p hp
  let j := innerComparatorColumns U f w r p.2
  have a : 0<j.a p.1 := (by norm_num : (0:ℝ)<1/16).trans_le
    ((actual_inner_comparator_derivatives valid rp hp.2 geom).physical p.1 (quadrature_rect_subset valid rp hp).1).2.2.1
  change j.p p.1=j.a p.1*(j.p p.1/j.a p.1)
  field_simp [a.ne']

def retainedAveragedComparatorSlope {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (d r h : ℝ) (p q : ℝ→Plane) (l : ℝ) : ℝ :=
  averagedComparatorSlope f w r (p l).1 (movingAlignedSource (ρ:=ρ) T U f w d r h q l) l

def retainedFixedRadiusFlowSlope (U : Uniform) (f : Selection) (w : Wing) (r : ℝ)
    (q : ℝ→Plane) (l : ℝ) : ℝ :=
  fixedRadiusFlowSlope U f w r ((q l).1/r,l)

def fixedRadiusSlopeAlignmentBudget (K V A G D : ℝ) : ℝ :=
  K*(D+2*A*G+(3+A*G)*(V+1))

/-- All three moving abscissae are in the same buffer, including
the true shifted inverse. This uses the old target and launch
faces, not an additional extension of the flow rectangle. -/
theorem fixed_radius_aligned_inverse_buffer {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h Cx Cl Kmesh L : ℝ}
    {p q : ℝ→Plane} (_valid : U.valid) (rp : 0<r) (room : 5*(h*r^2)≤U.δ/16)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L (p L) (q L) (fun l=>(q l).1)) :
    ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,
      (movingAlignedSource (ρ:=ρ) T U f w d r h q l/r,l)∈fixedRadiusQuadratureRect U r := by
  filter_upwards [edge.targetGerm] with l hl
  have e := inverse.source ((q l).1,l) hl
  let ξ := movingAlignedSource (ρ:=ρ) T U f w d r h q l
  have low : 0≤ξ := e.1.1.le
  have up : ξ≤15*U.δ/16 := by
    have a : ξ-(q l).1≤5*(h*r^2) := e.2.2.1.2
    have b : (q l).1≤7*U.δ/8 := hl.1.2
    linarith only [a,b,room]
  refine ⟨⟨div_nonneg low rp.le,?_⟩,hl.2⟩
  apply (div_le_iff₀ rp).mpr
  rw [show fixedRadiusQuadratureEnd U r*r=15*U.δ/16 by unfold fixedRadiusQuadratureEnd; field_simp [rp.ne']]
  exact up

set_option maxHeartbeats 2900000 in
/-- Actual aligned slope comparison with the moving numerical target.
Both spatial and velocity gaps come from R35 (horizontal alignment
and mesh-time column). The derivative of the average integrates the
actual joint slope differential on the moving secant. -/
theorem actual_fixed_radius_aligned_slope {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h Cx Cl Kmesh Cmult L K A G Dtime Btime Ctime : ℝ}
    {N : ℕ} {p : ℕ→ℝ→Plane}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1) (hl : L∈Icc U.Llo U.Lhi)
    (Km0 : 0≤Kmesh) (K1 : 1≤K) (A0 : 0≤A) (G0 : 0≤G) (D0 : 0≤Dtime)
    (room : 5*(h*r^2)≤U.δ/16) (geom : ActualFlowComparatorGeometry U f w r)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (jet : QuadratureSpatialJet (fixedRadiusQuadratureRect U r) (fixedRadiusFlowSlope U f w r)
      (fixedRadiusSlopeColumn U f w r) K)
    (chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N p)
    (motion : FixedRadiusRetainedNodeMotion (ρ:=ρ) T U f w d r h Kmesh L N p)
    (near : ∀ i≤N,∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,((p i l).1/r,l)∈fixedRadiusQuadratureRect U r)
    {k : ℕ} (hk : k<N)
    (align : FixedRadiusAlignedSourceGap (ρ:=ρ) T U f w d r h L A G (p (k+1)) (p k))
    (time : FixedRadiusMeshTimeExpansion U f w r h L Dtime Btime Ctime (p (k+1)) (p k)) :
    let I := Icc U.Llo U.Lhi
    let x := fun l=>(p (k+1) l).1/r
    let y := fun l=>(p k l).1/r
    let u := fun l=>movingAlignedSource (ρ:=ρ) T U f w d r h (p k) l/r
    let vx := deriv (fun l=>(p (k+1) l).1) L/r
    let vy := deriv (fun l=>(p k l).1) L/r
    let vu := derivWithin u I L
    let j := innerComparatorColumns U f w r L
    let e := retainedAveragedComparatorSlope (ρ:=ρ) T U f w d r h (p (k+1)) (p k)
    let s := retainedFixedRadiusFlowSlope U f w r (p k)
    HasDerivWithinAt u vu I L ∧
    HasDerivWithinAt e (r*(∫ t in (0:ℝ)..1,(fixedRadiusSlopeColumn U f w r
      (finiteChord (x L,L) (u L,L) t)) (finiteChord (vx,1) (vu,1) t))) I L ∧
    HasDerivWithinAt s (j.b (y L)*vy+j.Q₁ (y L)) I L ∧
    DetuningJetBound I L (K*(Kmesh*U.δ+1)) s ∧
    DetuningJetBound I L (r*fixedRadiusSlopeAlignmentBudget K (Kmesh*U.δ) A G Dtime*(h*r))
      (fun l=>e l-r*s l) := by
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let D := fixedRadiusQuadratureRect U r
  let F := fixedRadiusFlowSlope U f w r
  let B := fixedRadiusSlopeColumn U f w r
  let x := fun l=>(p (k+1) l).1/r
  let y := fun l=>(p k l).1/r
  let ξ := movingAlignedSource (ρ:=ρ) T U f w d r h (p k)
  let u := fun l=>ξ l/r
  let vx := deriv (fun l=>(p (k+1) l).1) L/r
  let vy := deriv (fun l=>(p k l).1) L/r
  let vu := derivWithin u I L
  let a := fun l=>(x l,l)
  let b := fun l=>(u l,l)
  let c := fun l=>(y l,l)
  let V := Kmesh*U.δ
  let P := 3+A*G
  let W := Dtime+2*A*G
  let avg := fun l=>∫ t in (0:ℝ)..1,F (finiteChord (a l) (b l) t)
  let davg := ∫ t in (0:ℝ)..1,B (finiteChord (a L) (b L) t) (finiteChord (vx,1) (vu,1) t)
  let e := retainedAveragedComparatorSlope (ρ:=ρ) T U f w d r h (p (k+1)) (p k)
  let s := retainedFixedRadiusFlowSlope U f w r (p k)
  let ds := B (c L) (vy,1)
  have Hp := mul_pos hp rp
  have H1 : H≤1 := (mul_le_mul h1 r1 rp.le zero_le_one).trans_eq (one_mul 1)
  have H3 : H^3≤H := by nlinarith only [mul_le_mul_of_nonneg_right H1 Hp.le, mul_le_mul_of_nonneg_right H1 (sq_nonneg H)]
  have K0 := zero_le_one.trans K1
  have V0 : 0≤V := mul_nonneg Km0 valid.1.le
  have P0 : 0≤P := by unfold P; positivity
  have W0 : 0≤W := by unfold W; positivity
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have edge := (chart.2.2.2 k hk).1
  have nx : ∀ᶠ l in 𝓝[I] L,a l∈D := near (k+1) (by omega)
  have ny : ∀ᶠ l in 𝓝[I] L,c l∈D := near k hk.le
  have nu : ∀ᶠ l in 𝓝[I] L,b l∈D := fixed_radius_aligned_inverse_buffer valid rp room inverse edge
  have atx : a L∈D := by
    have m : L∈{l | a l∈D} := mem_of_mem_nhdsWithin hl nx
    exact m
  have atu : b L∈D := by
    have m : L∈{l | b l∈D} := mem_of_mem_nhdsWithin hl nu
    exact m
  have aty : c L∈D := by
    have m : L∈{l | c l∈D} := mem_of_mem_nhdsWithin hl ny
    exact m
  have xd : HasDerivWithinAt x vx I L := ((motion.base (k+1) (by omega)).1.div_const r).hasDerivWithinAt
  have yd : HasDerivWithinAt y vy I L := ((motion.base k hk.le).1.div_const r).hasDerivWithinAt
  have ud : HasDerivWithinAt u vu I L := (edge.derivative.1.div_const r).differentiableWithinAt.hasDerivWithinAt
  have ad : HasDerivWithinAt a (vx,1) I L := xd.prodMk (hasDerivAt_id' L).hasDerivWithinAt
  have bd : HasDerivWithinAt b (vu,1) I L := ud.prodMk (hasDerivAt_id' L).hasDerivWithinAt
  have dAvg : HasDerivWithinAt avg davg I L :=
    finite_chord_average_derivative (quadrature_rect_compact U r) (quadrature_rect_convex U r)
      jet.regular jet.continuous atx atu (nx.and nu) ad bd
  have sd : HasDerivWithinAt s ds I L := quadrature_moving_column jet.regular aty ny yd
  have vxy : |vx-vy|≤Dtime*H := by rw [←time.lengthColumn.derivWithin uid]; exact time.lengthRate
  have vxu : |vx-vu|≤2*A*G*H^3 := by
    have d : HasDerivWithinAt (fun l=>x l-u l) (vx-vu) I L := xd.sub ud
    rw [←d.derivWithin uid]
    exact align.rate
  have xy : |x L-y L|≤3*H := by
    have e : x L-y L∈Icc (H/8) (3*H) := chart.2.2.1 k hk
    rw [abs_of_nonneg ((show 0≤H/8 by positivity).trans e.1)]
    exact e.2
  have xu : |x L-u L|≤A*G*H^3 := align.value
  have uy : |u L-y L|≤P*H := by
    rw [show u L-y L=-(x L-u L)+(x L-y L) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg]
    unfold P
    nlinarith only [xu,xy,mul_le_mul_of_nonneg_left H3 (mul_nonneg A0 G0)]
  have vuy : |vu-vy|≤W*H := by
    rw [show vu-vy=-(vx-vu)+(vx-vy) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg]
    unfold W
    nlinarith only [vxu,vxy,mul_le_mul_of_nonneg_left H3 (show 0≤2*A*G by positivity)]
  have vyB : |vy|≤V := by
    unfold vy V
    rw [abs_div,abs_of_pos rp,div_le_iff₀ rp]
    exact (((motion.base k hk.le).2).trans (mul_le_mul_of_nonneg_left (motion.room k hk.le).1.2
      (mul_nonneg Km0 rp.le))).trans_eq (by ring)
  have velB : ‖((vy,1):Plane)‖≤V+1 := by
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_one]
    exact ⟨vyB.trans (by linarith),by linarith⟩
  let ch := finiteChord (a L) (b L)
  let vel := finiteChord ((vx,1):Plane) (vu,1)
  have cm (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ch t∈D :=
    finiteChord_mem (quadrature_rect_convex U r) atx atu ht
  have ch2 (t : ℝ) : (ch t).2=(c L).2 := by unfold ch a b c; rw [finiteChord_real_same_parameter]
  have axB : ‖a L-c L‖≤P*H := by
    have eq : ‖a L-c L‖=|x L-y L| := by simp [a,c,Prod.norm_def,Real.norm_eq_abs]
    rw [eq]
    exact xy.trans (by unfold P; nlinarith only [mul_nonneg (mul_nonneg A0 G0) Hp.le])
  have buB : ‖b L-c L‖≤P*H := by
    simpa [b,c,Prod.norm_def,Real.norm_eq_abs] using uy
  have chB (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖ch t-c L‖≤P*H := by
    have eq : ch t-c L=(1-t) • (b L-c L)+t • (a L-c L) := by unfold ch finiteChord; module
    rw [eq]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left buB (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left axB ht.1)).trans_eq (by ring)
  have velGap (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖vel t-(vy,1)‖≤W*H := by
    have eq : vel t-(vy,1)=(1-t) • (((vu,1):Plane)-(vy,1))+t • (((vx,1):Plane)-(vy,1)) := by unfold vel finiteChord; module
    rw [eq]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
    have b : ‖((vu,1):Plane)-(vy,1)‖≤W*H := by simpa [Prod.norm_def,Real.norm_eq_abs] using vuy
    have a : ‖((vx,1):Plane)-(vy,1)‖≤W*H := by
      have e : |vx-vy|≤W*H := vxy.trans (by unfold W; nlinarith only [mul_nonneg (mul_nonneg A0 G0) Hp.le])
      simpa [Prod.norm_def,Real.norm_eq_abs] using e
    exact (add_le_add (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left a ht.1)).trans_eq (by ring)
  have fc : ContinuousOn F D := fun q hq=>(jet.regular q hq).continuousWithinAt
  have cc : ContinuousOn (fun t=>F (ch t)) (Icc 0 1) :=
    fc.comp (finiteChord_continuous _ _).continuousOn cm
  have dc : ContinuousOn (fun t=>B (ch t) (vel t)) (Icc 0 1) :=
    (jet.continuous.comp (finiteChord_continuous _ _).continuousOn cm).clm_apply (finiteChord_continuous _ _).continuousOn
  have vi : |avg L-s L|≤K*P*H := by
    have i : IntervalIntegrable (fun t=>F (ch t)) volume 0 1 :=
      (cc.mono (by rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)])).intervalIntegrable
    change |(∫ t in (0:ℝ)..1,F (ch t))-F (c L)|≤_
    rw [←show (∫ _ in (0:ℝ)..1,F (c L))=F (c L) by simp,←intervalIntegral.integral_sub i intervalIntegrable_const]
    apply chord_average_abs_bound (cc.sub continuousOn_const)
    intro t ht
    exact (jet.spatial _ (cm t ht) _ aty (ch2 t)).trans ((mul_le_mul_of_nonneg_left (chB t ht) K0).trans_eq (by ring))
  have di : |davg-ds|≤K*(W+P*(V+1))*H := by
    have i : IntervalIntegrable (fun t=>B (ch t) (vel t)) volume 0 1 :=
      (dc.mono (by rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)])).intervalIntegrable
    change |(∫ t in (0:ℝ)..1,B (ch t) (vel t))-ds|≤_
    rw [←show (∫ _ in (0:ℝ)..1,ds)=ds by simp,←intervalIntegral.integral_sub i intervalIntegrable_const]
    apply chord_average_abs_bound (dc.sub continuousOn_const)
    intro t ht
    change |B (ch t) (vel t)-ds|≤_
    rw [show B (ch t) (vel t)-ds=B (ch t) (vel t-(vy,1))+(B (ch t)-B (c L)) (vy,1) by
      unfold ds; simp only [map_sub,sub_apply]; ring]
    refine (abs_add_le ..).trans ?_
    have b := ((B (ch t)).le_of_opNorm_le (jet.column _ (cm t ht)) (vel t-(vy,1))).trans
      (mul_le_mul_of_nonneg_left (velGap t ht) K0)
    have c := ((B (ch t)-B (c L)).le_of_opNorm_le (jet.spatialColumn _ (cm t ht) _ aty (ch2 t)) (vy,1)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (chB t ht) K0) velB (norm_nonneg _) (mul_nonneg K0 (mul_nonneg P0 Hp.le)))
    rw [Real.norm_eq_abs] at b c
    nlinarith only [b,c]
  have smem : y L∈Icc 0 (U.δ/r) := (quadrature_rect_subset valid rp aty).1
  have snear : ∀ᶠ l in 𝓝[I] L,y l∈Icc 0 (U.δ/r) := ny.mono fun l hl=>(quadrature_rect_subset valid rp hl).1
  have targetD := (actual_fixed_radius_moving_flow_columns valid rp geom hl smem snear yd).slope
  have sb : DetuningJetBound I L (K*(V+1)) s := by
    refine ⟨sd.differentiableWithinAt.hasDerivWithinAt,(jet.value _ aty).trans (by nlinarith only [mul_nonneg K0 V0]),?_⟩
    rw [sd.derivWithin uid]
    exact ((B (c L)).le_of_opNorm_le (jet.column _ aty) (vy,1)).trans (mul_le_mul_of_nonneg_left velB K0)
  have eq : e=ᶠ[𝓝[I] L] fun l=>r*avg l := by
    filter_upwards [nx,nu] with l hx hu
    unfold e retainedAveragedComparatorSlope averagedComparatorSlope avg
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
    have hc := finiteChord_mem (quadrature_rect_convex U r) hx hu ht
    have hr := quadrature_rect_subset valid rp hc
    have pp := ((actual_inner_comparator_derivatives valid rp hr.2 geom).physical _ hr.1).2.1
    change comparatorFlowSlope f w r (ξ l+t*((p (k+1) l).1-ξ l),l)=
      r*((innerComparatorColumns U f w r (finiteChord (a l) (b l) t).2).p (finiteChord (a l) (b l) t).1)
    rw [pp]
    have xy : (r*(finiteChord (a l) (b l) t).1,(finiteChord (a l) (b l) t).2)=
        (ξ l+t*((p (k+1) l).1-ξ l),l) := by
      unfold a b x u
      rw [finiteChord_real_same_parameter]
      apply Prod.ext
      · dsimp only; field_simp [rp.ne']; ring
      · rfl
    rw [xy]
    field_simp [rp.ne']
  have ed := (dAvg.const_mul r).congr_of_eventuallyEq_of_mem eq hl
  have errD : DetuningJetBound I L (K*(W+P*(V+1))*H) (fun l=>avg l-s l) := by
    have d : HasDerivWithinAt (fun l=>avg l-s l) (davg-ds) I L := dAvg.sub sd
    refine ⟨d.differentiableWithinAt.hasDerivWithinAt,?_,?_⟩
    · exact vi.trans (by nlinarith only [mul_nonneg (mul_nonneg K0 W0) Hp.le,mul_nonneg (mul_nonneg (mul_nonneg K0 P0) V0) Hp.le])
    · rw [d.derivWithin uid]; exact di
  have err := errD.const_mul uid r
  rw [abs_of_pos rp] at err
  have err' := err.congr hl (show (fun l=>e l-r*s l)=ᶠ[𝓝[I] L] fun l=>r*(avg l-s l) by
    filter_upwards [eq] with l h
    rw [h]; ring)
  refine ⟨ud,ed,targetD,sb,?_⟩
  apply err'.mono
  unfold fixedRadiusSlopeAlignmentBudget P W V H
  ring_nf
  rfl

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
