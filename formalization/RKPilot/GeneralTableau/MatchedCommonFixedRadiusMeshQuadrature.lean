module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusKernelColumns

/-! R36. Actual moving numerical-cell quadrature. The local time
ratio is precisely the R35 ratio, including its total derivative.
The rectangle error is differentiated through its moving chord,
not by differentiating its numerical value bound. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot.Sharp A06 FoldResidual Finset
open scoped Topology ContDiff BigOperators
noncomputable section

theorem quadrature_moving_column {D : Set Plane} {I : Set ℝ} {L v : ℝ} {u : ℝ→ℝ}
    {F : Plane→ℝ} {A : Plane→Plane→L[ℝ] ℝ}
    (reg : ∀ p∈D,HasFDerivWithinAt F (A p) D p)
    (atL : (u L,L)∈D) (near : ∀ᶠ l in 𝓝[I] L,(u l,l)∈D)
    (du : HasDerivWithinAt u v I L) :
    HasDerivWithinAt (fun l=>F (u l,l)) (A (u L,L) (v,1)) I L := by
  let s := I∩{l | (u l,l)∈D}
  have d := (reg _ atL).comp_hasDerivWithinAt (f:=fun l : ℝ=>(u l,l)) L
    ((du.mono inter_subset_left).prodMk (hasDerivAt_id' L).hasDerivWithinAt)
    (show MapsTo (fun l=>(u l,l)) s D from fun l hl=>hl.2)
  have same : s=ᶠ[𝓝 L] I := by
    filter_upwards [eventually_nhdsWithin_iff.mp near] with l hyp
    change (l∈I∧(u l,l)∈D)↔l∈I
    exact ⟨fun h=>h.1,fun h=>⟨h,hyp h⟩⟩
  exact d.congr_set same

def fixedRadiusMovingQuadratureCell (U : Uniform) (f : Selection) (w : Wing) (r h : ℝ)
    (F : Plane→ℝ) (p q : ℝ→Plane) (l : ℝ) : ℝ :=
  (∫ z in (q l).1/r..(p l).1/r,F (z,l))-
    (h*r)*((fixedRadiusFlowSpeed U f w r ((q l).1/r) l)*F ((q l).1/r,l))

structure FixedRadiusMovingQuadratureBound (I : Set ℝ) (L H C : ℝ) (E : ℝ→ℝ) : Prop where
  column : HasDerivWithinAt E (derivWithin E I L) I L
  value : |E L|≤C*H^2
  rate : |derivWithin E I L|≤C*H^2

def fixedRadiusQuadratureCellBudget (K V D C : ℝ) : ℝ :=
  9*K*(1+V)+6*K*D+C*K^2*(3+2*V)

set_option maxHeartbeats 2800000 in
/-- Genuine per-cell O(H²) quadrature in value and total detuning
derivative. The two abscissae and velocities are the actual R35
retained points. Both the endpoint-difference velocity and the
state-dependent moving target speed occur in the proof. -/
theorem actual_fixed_radius_moving_cell_quadrature {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h Cl Kmesh Cmult L K Dtime Btime Ctime : ℝ}
    {N : ℕ} {p : ℕ→ℝ→Plane} {F : Plane→ℝ} {A : Plane→Plane→L[ℝ] ℝ}
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (hl : L∈Icc U.Llo U.Lhi)
    (Km0 : 0≤Kmesh) (K1 : 1≤K) (D0 : 0≤Dtime) (C0 : 0≤Ctime)
    (geom : ActualFlowComparatorGeometry U f w r)
    (j : QuadratureSpatialJet (fixedRadiusQuadratureRect U r) F A K)
    (speed : QuadratureSpatialJet (fixedRadiusQuadratureRect U r)
      (fun p=>fixedRadiusFlowSpeed U f w r p.1 p.2) (quadratureSpeedColumn U f w r) K)
    (chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N p)
    (motion : FixedRadiusRetainedNodeMotion (ρ:=ρ) T U f w d r h Kmesh L N p)
    {k : ℕ} (hk : k<N)
    (near : ∀ i≤N,∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,((p i l).1/r,l)∈fixedRadiusQuadratureRect U r)
    (time : FixedRadiusMeshTimeExpansion U f w r h L Dtime Btime Ctime (p (k+1)) (p k)) :
    FixedRadiusMovingQuadratureBound (Icc U.Llo U.Lhi) L (h*r)
      (fixedRadiusQuadratureCellBudget K (Kmesh*U.δ) Dtime Ctime)
      (fixedRadiusMovingQuadratureCell U f w r h F (p (k+1)) (p k)) := by
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let D := fixedRadiusQuadratureRect U r
  let x := fun l=>(p (k+1) l).1/r
  let y := fun l=>(p k l).1/r
  let vx := deriv (fun l=>(p (k+1) l).1) L/r
  let vy := deriv (fun l=>(p k l).1) L/r
  let a := fun l=>(x l,l)
  let b := fun l=>(y l,l)
  let Δ := fixedRadiusMeshLength r (p (k+1)) (p k)
  let Etime := fixedRadiusMeshTimeResidual U f w r h (p (k+1)) (p k)
  let avg := fun l=>∫ s in (0:ℝ)..1,F (finiteChord (a l) (b l) s)
  let vavg := ∫ s in (0:ℝ)..1,(A (finiteChord (a L) (b L) s)) (finiteChord (vx,1) (vy,1) s)
  let Fy := fun l=>F (b l)
  let dy := A (b L) (vy,1)
  let ay := fun l=>fixedRadiusFlowSpeed U f w r (y l) l
  let day := quadratureSpeedColumn U f w r (b L) (vy,1)
  let Nval := fun l=>ay l*Fy l
  let DN := day*Fy L+ay L*dy
  let V := Kmesh*U.δ
  let C := fixedRadiusQuadratureCellBudget K V Dtime Ctime
  have V0 : 0≤V := mul_nonneg Km0 valid.1.le
  have Hp := mul_pos hp rp
  have K0 := zero_le_one.trans K1
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have nx : ∀ᶠ l in 𝓝[I] L,a l∈D := near (k+1) (by omega)
  have ny : ∀ᶠ l in 𝓝[I] L,b l∈D := near k hk.le
  have ax : a L∈D := by
    have e : L∈{l | a l∈D} := mem_of_mem_nhdsWithin hl nx
    exact e
  have by' : b L∈D := by
    have e : L∈{l | b l∈D} := mem_of_mem_nhdsWithin hl ny
    exact e
  have xd : HasDerivWithinAt x vx I L := ((motion.base (k+1) (by omega)).1.div_const r).hasDerivWithinAt
  have yd : HasDerivWithinAt y vy I L := ((motion.base k hk.le).1.div_const r).hasDerivWithinAt
  have ad : HasDerivWithinAt a (vx,1) I L := xd.prodMk (hasDerivAt_id' L).hasDerivWithinAt
  have bd : HasDerivWithinAt b (vy,1) I L := yd.prodMk (hasDerivAt_id' L).hasDerivWithinAt
  have avd : HasDerivWithinAt avg vavg I L :=
    finite_chord_average_derivative (quadrature_rect_compact U r) (quadrature_rect_convex U r)
      j.regular j.continuous ax by' (nx.and ny) ad bd
  have Fyd : HasDerivWithinAt Fy dy I L := quadrature_moving_column j.regular by' ny yd
  have ayd : HasDerivWithinAt ay day I L := quadrature_moving_column speed.regular by' ny yd
  have nd : HasDerivWithinAt Nval DN I L := (ayd.mul Fyd)
  have Δd : HasDerivWithinAt Δ (vx-vy) I L := time.lengthColumn
  have ΔB : |vx-vy|≤Dtime*H := by rw [←Δd.derivWithin uid]; exact time.lengthRate
  have Δroom : Δ L∈Icc (H/8) (3*H) := chart.2.2.1 k hk
  have Δval : |Δ L|≤3*H := by rw [abs_of_nonneg ((by positivity : 0≤H/8).trans Δroom.1)]; exact Δroom.2
  have vyB : |vy|≤V := by
    unfold vy V
    rw [abs_div,abs_of_pos rp,div_le_iff₀ rp]
    exact (((motion.base k hk.le).2).trans (mul_le_mul_of_nonneg_left (motion.room k hk.le).1.2
      (mul_nonneg Km0 rp.le))).trans_eq (by ring)
  have vb : ‖((vy,1):Plane)‖≤V+1 := by
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_one]
    exact ⟨vyB.trans (by linarith),by linarith⟩
  let c := finiteChord (a L) (b L)
  let v := finiteChord ((vx,1):Plane) (vy,1)
  have cm (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : c s∈D :=
    finiteChord_mem (quadrature_rect_convex U r) ax by' hs
  have c2 (s : ℝ) : (c s).2=(b L).2 := by
    unfold c a b
    rw [finiteChord_real_same_parameter]
  have cdist (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖c s-b L‖≤3*H := by
    have e : c s-b L=s • (a L-b L) := by unfold c finiteChord; module
    rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    have ab : ‖a L-b L‖=|Δ L| := by
      simp [a,b,Δ,x,y,fixedRadiusMeshLength,Prod.norm_def,Real.norm_eq_abs]
    rw [ab]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans Δval
  have vdist (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖v s-(vy,1)‖≤Dtime*H := by
    have e : v s-(vy,1)=s • (((vx,1):Plane)-(vy,1)) := by unfold v finiteChord; module
    rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    have e' : ‖((vx,1):Plane)-(vy,1)‖=|vx-vy| := by simp [Prod.norm_def,Real.norm_eq_abs]
    rw [e']
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans ΔB
  have fc : ContinuousOn F D := fun z hz=>(j.regular z hz).continuousWithinAt
  have Fcc : ContinuousOn (fun s=>F (c s)) (Icc 0 1) :=
    fc.comp (finiteChord_continuous _ _).continuousOn cm
  have Acc : ContinuousOn (fun s=>A (c s) (v s)) (Icc 0 1) :=
    (j.continuous.comp (finiteChord_continuous _ _).continuousOn cm).clm_apply (finiteChord_continuous _ _).continuousOn
  have valAvg : |avg L-Fy L|≤3*K*H := by
    have ii : IntervalIntegrable (fun s=>F (c s)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
      exact Fcc
    change |(∫ s in (0:ℝ)..1,F (c s))-F (b L)|≤_
    rw [←show (∫ _ in (0:ℝ)..1,F (b L))=F (b L) by simp,←intervalIntegral.integral_sub ii intervalIntegrable_const]
    apply chord_average_abs_bound (Fcc.sub continuousOn_const)
    intro s hs
    have e := j.spatial _ (cm s hs) _ by' (c2 s)
    exact e.trans ((mul_le_mul_of_nonneg_left (cdist s hs) K0).trans_eq (by ring))
  have rateAvg : |vavg-dy|≤K*(Dtime+3*(V+1))*H := by
    have ii : IntervalIntegrable (fun s=>A (c s) (v s)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
      exact Acc
    change |(∫ s in (0:ℝ)..1,A (c s) (v s))-dy|≤_
    rw [←show (∫ _ in (0:ℝ)..1,dy)=dy by simp,←intervalIntegral.integral_sub ii intervalIntegrable_const]
    apply chord_average_abs_bound (Acc.sub continuousOn_const)
    intro s hs
    have eq : (A (c s)) (v s)-dy=(A (c s)) (v s-(vy,1))+(A (c s)-A (b L)) (vy,1) := by
      unfold dy
      simp only [map_sub,sub_apply]
      ring
    change |(A (c s)) (v s)-dy|≤_
    rw [eq]
    refine (abs_add_le ..).trans ?_
    have e := ((A (c s)).le_of_opNorm_le (j.column _ (cm s hs)) (v s-(vy,1))).trans
      (mul_le_mul_of_nonneg_left (vdist s hs) K0)
    have e' := ((A (c s)-A (b L)).le_of_opNorm_le (j.spatialColumn _ (cm s hs) _ by' (c2 s)) (vy,1)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (cdist s hs) K0) vb (norm_nonneg _) (by positivity))
    rw [Real.norm_eq_abs] at e e'
    nlinarith only [e,e']
  have NB : |Nval L|≤K^2 := by
    unfold Nval
    rw [abs_mul,pow_two]
    exact mul_le_mul (speed.value _ by') (j.value _ by') (abs_nonneg _) K0
  have dyB : |dy|≤K*(V+1) :=
    ((A (b L)).le_of_opNorm_le (j.column _ by') (vy,1)).trans (mul_le_mul_of_nonneg_left vb K0)
  have daB : |day|≤K*(V+1) :=
    ((quadratureSpeedColumn U f w r (b L)).le_of_opNorm_le (speed.column _ by') (vy,1)).trans (mul_le_mul_of_nonneg_left vb K0)
  have DNB : |DN|≤2*K^2*(V+1) := by
    unfold DN
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    have e := mul_le_mul daB (j.value _ by') (abs_nonneg _) (by positivity)
    have e' := mul_le_mul (speed.value _ by') dyB (abs_nonneg _) K0
    change |day| * |Fy L|≤K*(V+1)*K at e
    change |ay L| * |dy|≤K*(K*(V+1)) at e'
    nlinarith only [e,e']
  have timed := time.timeColumn.differentiableWithinAt.hasDerivWithinAt
  change HasDerivWithinAt Etime (derivWithin Etime I L) I L at timed
  let R := fun l=>Δ l*(avg l-Fy l)+Etime l*Nval l
  have rd : HasDerivWithinAt R ((vx-vy)*(avg L-Fy L)+Δ L*(vavg-dy)+
      (derivWithin Etime I L*Nval L+Etime L*DN)) I L :=
    (Δd.mul (avd.sub Fyd)).add (timed.mul nd)
  have same : fixedRadiusMovingQuadratureCell U f w r h F (p (k+1)) (p k)=ᶠ[𝓝[I] L] R := by
    filter_upwards [ny] with l hy
    have ar : ay l≠0 := ne_of_gt ((by norm_num : (0:ℝ)<1/16).trans_le
      ((actual_inner_comparator_derivatives valid rp hy.2 geom).physical (y l) (quadrature_rect_subset valid rp hy).1).2.2.1)
    unfold fixedRadiusMovingQuadratureCell R Etime fixedRadiusMeshTimeResidual Nval
    rw [quadrature_chord_integral]
    change Δ l*avg l-H*(ay l*Fy l)=Δ l*(avg l-Fy l)+(Δ l/ay l-H)*(ay l*Fy l)
    field_simp [ar]
    ring
  have atL := same.eq_of_nhdsWithin hl
  have ed := rd.congr_of_eventuallyEq same atL
  have valR : |R L|≤C*H^2 := by
    unfold R
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    have e := mul_le_mul Δval valAvg (abs_nonneg _) (by positivity)
    have e' := mul_le_mul (show |Etime L|≤Ctime*H^2 from time.timeValue) NB (abs_nonneg _) (by positivity)
    have non : 0≤(9*K*V+6*K*Dtime+Ctime*K^2*(2+2*V))*H^2 := by positivity
    unfold C fixedRadiusQuadratureCellBudget
    nlinarith only [e,e',non]
  have rateR : |(vx-vy)*(avg L-Fy L)+Δ L*(vavg-dy)+
      (derivWithin Etime I L*Nval L+Etime L*DN)|≤C*H^2 := by
    refine ((abs_add_le ..).trans (add_le_add (abs_add_le ..) (abs_add_le ..))).trans ?_
    simp only [abs_mul]
    have e₁ := mul_le_mul ΔB valAvg (abs_nonneg _) (by positivity)
    have e₂ := mul_le_mul Δval rateAvg (abs_nonneg _) (by positivity)
    have e₃ := mul_le_mul (show |derivWithin Etime I L|≤Ctime*H^2 from time.timeRate) NB (abs_nonneg _) (by positivity)
    have e₄ := mul_le_mul (show |Etime L|≤Ctime*H^2 from time.timeValue) DNB (abs_nonneg _) (by positivity)
    unfold C fixedRadiusQuadratureCellBudget
    nlinarith only [e₁,e₂,e₃,e₄]
  exact ⟨ed.differentiableWithinAt.hasDerivWithinAt,by rw [atL]; exact valR,by rw [ed.derivWithin uid]; exact rateR⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
