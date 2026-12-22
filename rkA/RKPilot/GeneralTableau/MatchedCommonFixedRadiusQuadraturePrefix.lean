module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusMeshQuadrature

/-! R36. Accumulate the genuine cell quadrature up to each retained
numerical prefix, including the moving terminal. The phase chart
fixes the first abscissa on an actual germ, so there is no erased
initial endpoint derivative. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit NumericRoot.Sharp A06 FoldResidual Finset
open scoped Topology ContDiff BigOperators
noncomputable section

def retainedQuadratureError (U : Uniform) (f : Selection) (w : Wing) (r h : ℝ)
    (F : Plane→ℝ) (p : ℕ→ℝ→Plane) (j : ℕ) (l : ℝ) : ℝ :=
  quadraturePrimitive F ((p j l).1/r,l)-(h*r)*∑ k∈range j,
    fixedRadiusFlowSpeed U f w r ((p k l).1/r) l*F ((p k l).1/r,l)

structure FixedRadiusMovingQuadraturePrefixBound (I : Set ℝ) (L H C : ℝ) (E : ℝ→ℝ) : Prop where
  column : HasDerivWithinAt E (derivWithin E I L) I L
  value : |E L|≤C*H
  rate : |derivWithin E I L|≤C*H

theorem FixedRadiusMovingQuadraturePrefixBound.congr {I : Set ℝ} {L H C : ℝ} {E F : ℝ→ℝ}
    (hl : L∈I) (uid : UniqueDiffWithinAt ℝ I L) (b : FixedRadiusMovingQuadraturePrefixBound I L H C E)
    (same : F=ᶠ[𝓝[I] L] E) :
    FixedRadiusMovingQuadraturePrefixBound I L H C F := by
  have fd := b.column.congr_of_eventuallyEq_of_mem same hl
  rw [←fd.derivWithin uid] at fd
  exact ⟨fd,by rw [same.eq_of_nhdsWithin hl]; exact b.value,
    by rw [same.derivWithin_eq (same.eq_of_nhdsWithin hl)]; exact b.rate⟩

set_option maxHeartbeats 2200000 in
theorem actual_fixed_radius_retained_quadrature_prefix {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h Cl Kmesh Cmult L K Dtime Btime Ctime : ℝ}
    {N : ℕ} {p : ℕ→ℝ→Plane} {F : Plane→ℝ} {A : Plane→Plane→L[ℝ] ℝ}
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (hl : L∈Icc U.Llo U.Lhi)
    (Km0 : 0≤Kmesh) (K1 : 1≤K) (D0 : 0≤Dtime) (C0 : 0≤Ctime)
    (geom : ActualFlowComparatorGeometry U f w r)
    (jets : QuadratureSpatialJet (fixedRadiusQuadratureRect U r) F A K)
    (speed : QuadratureSpatialJet (fixedRadiusQuadratureRect U r)
      (fun p=>fixedRadiusFlowSpeed U f w r p.1 p.2) (quadratureSpeedColumn U f w r) K)
    (chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L N p)
    (motion : FixedRadiusRetainedNodeMotion (ρ:=ρ) T U f w d r h Kmesh L N p)
    (near : ∀ i≤N,∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,((p i l).1/r,l)∈fixedRadiusQuadratureRect U r)
    (zero : (fun l=>(p 0 l).1/r)=ᶠ[𝓝[Icc U.Llo U.Lhi] L] fun _=>0)
    (time : ∀ k<N,FixedRadiusMeshTimeExpansion U f w r h L Dtime Btime Ctime (p (k+1)) (p k)) :
    ∀ j≤N,FixedRadiusMovingQuadraturePrefixBound (Icc U.Llo U.Lhi) L (h*r)
      (8*(U.δ/r)*fixedRadiusQuadratureCellBudget K (Kmesh*U.δ) Dtime Ctime)
      (retainedQuadratureError U f w r h F p j) := by
  let I := Icc U.Llo U.Lhi
  let H := h*r
  let C := fixedRadiusQuadratureCellBudget K (Kmesh*U.δ) Dtime Ctime
  let z := fun k l=>(p k l).1/r
  let E := fun k=>fixedRadiusMovingQuadratureCell U f w r h F (p (k+1)) (p k)
  let P := retainedQuadratureError U f w r h F p
  have Hp := mul_pos hp rp
  have Cn : 0≤C := by unfold C fixedRadiusQuadratureCellBudget; have := valid.1; positivity
  have uid := uniqueDiffOn_Icc valid.2.1 L hl
  have fc : ContinuousOn F (fixedRadiusQuadratureRect U r) := fun u hu=>(jets.regular u hu).continuousWithinAt
  have Z0 : 0≤fixedRadiusQuadratureEnd U r := by unfold fixedRadiusQuadratureEnd; have := valid.1; positivity
  have localCell (k : ℕ) (hk : k<N) : FixedRadiusMovingQuadratureBound I L H C (E k) :=
    actual_fixed_radius_moving_cell_quadrature valid rp hp hl Km0 K1 D0 C0 geom jets speed chart motion hk near (time k hk)
  have exactSum (j : ℕ) (hj : j≤N) : P j=ᶠ[𝓝[I] L] fun l=>∑ k∈range j,E k l := by
    induction j with
    | zero =>
      filter_upwards [zero] with l hzero
      unfold P retainedQuadratureError quadraturePrimitive
      change (∫ t in (0:ℝ)..z 0 l,F (t,l))-H*∑ k∈range 0,_=_
      rw [show z 0 l=0 from hzero]
      simp
    | succ j ih =>
      have hj' : j≤N := by omega
      filter_upwards [ih hj',near j hj',near (j+1) hj] with l e h1 h2
      have i := intervalIntegral.integral_add_adjacent_intervals
        (quadrature_slice_integrable fc h1.2 ⟨le_rfl,Z0⟩ h1.1)
        (quadrature_slice_integrable fc h1.2 h1.1 h2.1)
      change (∫ t in (0:ℝ)..z j l,F (t,l))+(∫ t in z j l..z (j+1) l,F (t,l))=
        ∫ t in (0:ℝ)..z (j+1) l,F (t,l) at i
      change (∫ t in (0:ℝ)..z j l,F (t,l))-H*∑ k∈range j,
        fixedRadiusFlowSpeed U f w r (z k l) l*F (z k l,l)=_ at e
      unfold P retainedQuadratureError quadraturePrimitive
      rw [sum_range_succ,sum_range_succ,←i,←e]
      unfold E fixedRadiusMovingQuadratureCell
      dsimp only [z]
      ring
  intro j hj
  let sumE := fun l=>∑ k∈range j,E k l
  have sumD : HasDerivWithinAt sumE (∑ k∈range j,derivWithin (E k) I L) I L :=
    HasDerivWithinAt.fun_sum (fun k hk=>(localCell k (lt_of_lt_of_le (mem_range.mp hk) hj)).column)
  have diff := sumD.congr_of_eventuallyEq_of_mem (exactSum j hj) hl
  have count := retained_hermite_mesh_count (z:=fun k=>z k L) (H:=H) (N:=N) chart.1 chart.2.2.1 j hj
  have ub := (fixed_radius_retained_node_room valid rp chart j hj).2
  have nh : H*(j:ℝ)≤8*(U.δ/r) := count.trans (mul_le_mul_of_nonneg_left ub (by norm_num))
  have mass : (j:ℝ)*(C*H^2)≤8*(U.δ/r)*C*H := by
    have e := mul_le_mul_of_nonneg_right nh (mul_nonneg Cn Hp.le)
    nlinarith only [e]
  refine ⟨diff.differentiableWithinAt.hasDerivWithinAt,?_,?_⟩
  · change |P j L|≤8*(U.δ/r)*C*H
    rw [(exactSum j hj).eq_of_nhdsWithin hl]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑ k∈range j,C*H^2 := sum_le_sum (fun k hk=>(localCell k (lt_of_lt_of_le (mem_range.mp hk) hj)).value)
      _=(j:ℝ)*(C*H^2) := by simp
      _≤_ := mass
  · rw [diff.derivWithin uid]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑ k∈range j,C*H^2 := sum_le_sum (fun k hk=>(localCell k (lt_of_lt_of_le (mem_range.mp hk) hj)).rate)
      _=(j:ℝ)*(C*H^2) := by simp
      _≤_ := mass

/-- The actual retained inverse phase remains in the cubic buffer,
including its terminal where the target rectangle alone is insufficient.
The center abscissa is identically zero on the *germ*, not just at L. -/
theorem actual_fixed_radius_quadrature_phase_room {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {f : Selection} {w : Wing}
    {d r h Cl Kmesh Cmult L t η K C Csection : ℝ}
    {Pmap : State→State} {S : Plane→ℝ} {σ : Plane→Plane} {a : ℝ→ℝ} {N : ℝ→ℕ}
    (valid : U.valid) (rp : 0<r) (room : 5*(h*r^2)≤U.δ/16)
    (hl : L∈Icc U.Llo U.Lhi) (ht : t∈Icc (3*U.δ/4) (a L))
    (zero : (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0)
    (ad : SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K C Csection Pmap S σ a N)
    (g : TargetChart (phaseImage T (canonicalDatum ρ) φ w d r h S (N L+1)) (t,L))
    (chart : ActualHermiteChartData (ρ:=ρ) T U f w d r h Cl Kmesh Cmult L (N L+1)
      (fun k=>retainedMovingPoint (phaseImage T (canonicalDatum ρ) φ w d r h S) g (N L+1-k)))
    (motion : FixedRadiusRetainedNodeMotion (ρ:=ρ) T U f w d r h Kmesh L (N L+1)
      (fun k=>retainedMovingPoint (phaseImage T (canonicalDatum ρ) φ w d r h S) g (N L+1-k))) :
    let q := phaseImage T (canonicalDatum ρ) φ w d r h S
    let J := N L+1
    let p := fun k=>retainedMovingPoint q g (J-k)
    let I := Icc U.Llo U.Lhi
    (∀ i≤J,∀ᶠ l in 𝓝[I] L,((p i l).1/r,l)∈fixedRadiusQuadratureRect U r) ∧
    ((fun l=>(p 0 l).1/r)=ᶠ[𝓝[I] L] fun _=>0) := by
  let J := N L+1
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let p := fun k=>retainedMovingPoint q g (J-k)
  let I := Icc U.Llo U.Lhi
  have δp := valid.1
  have center : (q J (t,L)).1=0 := by
    change outward w*(arcPoint T (canonicalDatum ρ) φ w d r h L S J t).1=0
    rw [zero,mul_zero]
  have z0 : (fun l=>(p 0 l).1/r)=ᶠ[𝓝[I] L] fun _=>0 := by
    have c : ContinuousAt (fun l : ℝ=>((q J (t,L)).1,l)) L := continuousAt_const.prodMk continuousAt_id
    have e := c.tendsto.eventually g.right
    filter_upwards [e.filter_mono (nhdsWithin_le_nhds (s:=I) (a:=L))] with l h
    change (q J (g.phase ((q J (t,L)).1,l),l)).1=(q J (t,L)).1 at h
    change (retainedMovingPoint q g (J-0) l).1/r=0
    rw [Nat.sub_zero,retainedMovingPoint,h,center,zero_div]
  refine ⟨?_,z0⟩
  intro i hi
  by_cases e : i=J
  · subst i
    have term : (p J L).1=t := by
      unfold p
      rw [Nat.sub_self,retained_moving_point_at g]
      exact radius_base w L t
    have up : (p J L).1<15*U.δ/16 := by
      rw [term]
      linarith only [ht.2,(ad.arcs L hl).range.2,room,δp]
    have cont := ((motion.base J le_rfl).1.continuousAt.eventually_lt continuousAt_const up)
    filter_upwards [motion.germ J le_rfl,cont.filter_mono nhdsWithin_le_nhds] with l hn hu
    refine ⟨⟨div_nonneg hn.1.1 rp.le,?_⟩,hn.2⟩
    apply (div_le_iff₀ rp).mpr
    rw [show fixedRadiusQuadratureEnd U r*r=15*U.δ/16 by unfold fixedRadiusQuadratureEnd; field_simp [rp.ne']]
    exact hu.le
  · have k : i<J := lt_of_le_of_ne hi e
    filter_upwards [(chart.2.2.2 i k).1.targetGerm] with l hl'
    refine ⟨⟨div_nonneg hl'.1.1 rp.le,?_⟩,hl'.2⟩
    apply (div_le_iff₀ rp).mpr
    rw [show fixedRadiusQuadratureEnd U r*r=15*U.δ/16 by unfold fixedRadiusQuadratureEnd; field_simp [rp.ne']]
    linarith only [hl'.1.2,δp]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
