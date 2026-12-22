module
public import RKPilot.GeneralTableau.MatchedCommonFiniteSecantDetuning

/-! R28. The exact finite common-target comparison along a
fixed-count retained parameter germ. All averages refer to the
R27 two-input multiplier, not the numerical tangent. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing BridgeDetuning
open FlowLimit NumericRoot.Sharp
open scoped Topology ContDiff BigOperators
noncomputable section

theorem moving_shifted_flow_height_derivative {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {r h L v : ℝ} {u : ℝ→ℝ}
    (geom : ActualFlowComparatorGeometry U f w r)
    (atL : (u L,L)∈comparatorRectangle U)
    (near : ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,(u l,l)∈comparatorRectangle U)
    (du : HasDerivWithinAt u v (Icc U.Llo U.Lhi) L) :
    HasDerivWithinAt (fun l=>shiftedFlowHeight T f w r h (u l,l))
      (comparatorFlowSlope f w r (u L,L)*v+comparatorFlowDetuning U f w (u L,L))
      (Icc U.Llo U.Lhi) L := by
  let I := Icc U.Llo U.Lhi
  let D := comparatorRectangle U
  let s := I∩{l | (u l,l)∈D}
  have d := (actual_flow_comparator_joint geom atL).comp_hasDerivWithinAt (f:=fun l : ℝ=>(u l,l)) L
    ((du.mono inter_subset_left).prodMk (hasDerivAt_id' L).hasDerivWithinAt)
    (show MapsTo (fun l=>(u l,l)) s D from fun l hl=>hl.2)
  rw [comparatorColumns_apply,mul_one] at d
  have d' : HasDerivWithinAt (fun l=>orientedFlowHeight f w (u l,l))
      (comparatorFlowSlope f w r (u L,L)*v+comparatorFlowDetuning U f w (u L,L)) s L := d
  have same : s=ᶠ[𝓝 L] I := by
    filter_upwards [eventually_nhdsWithin_iff.mp near] with l hyp
    change (l∈I∧(u l,l)∈D)↔l∈I
    exact ⟨fun h=>h.1,fun h=>⟨h,hyp h⟩⟩
  exact (d'.add_const (heightShift T*h^2*r^4)).congr_set same

def movingAlignedSource {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (d r h : ℝ) (q : ℝ→Plane) (l : ℝ) : ℝ :=
  shiftedFlowSource (ρ:=ρ) T U f w d r h ((q l).1,l)

def movingFiniteMultiplier {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (d r h : ℝ) (p q : ℝ→Plane) (l : ℝ) : ℝ :=
  finiteShiftedFlowMultiplier (ρ:=ρ) T f w d r h l (p l) (movingAlignedSource (ρ:=ρ) T U f w d r h q l)

def movingFiniteResidual {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (d r h : ℝ) (q : ℝ→Plane) (l : ℝ) : ℝ :=
  dividedAlignedResidual (ρ:=ρ) T f w d r h l (movingAlignedSource (ρ:=ρ) T U f w d r h q l) (q l).1

def movingFiniteError {n : ℕ} (T : Table n) (f : Selection) (w : Wing)
    (r h : ℝ) (p : ℝ→Plane) (l : ℝ) : ℝ :=
  dividedComparatorError T f w r h l (p l)

def movingEndpointBudget (U : Uniform) (Kmesh Cl Kflow Nvel : ℝ) : ℝ :=
  1+Nvel+(1+comparatorSpatialBudget U)*(2*Kmesh+2*Cl)+Kflow

def movingMultiplierBudget (U : Uniform) (C Cjet Kmesh Cl Kflow Nvel : ℝ) : ℝ :=
  finiteMultiplierDerivativeBudget C (comparatorSpatialBudget U)
    (Cjet*movingEndpointBudget U Kmesh Cl Kflow Nvel)
    (movingComparatorSlopeBudget U (2*Kmesh+2*Cl) Kflow)

structure MovingFiniteRecurrence {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (d r h Cmult L : ℝ) (p q : ℝ→Plane) : Prop where
  germ : ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L,
    movingFiniteError T f w r h q l=movingFiniteMultiplier (ρ:=ρ) T U f w d r h p q l*movingFiniteError T f w r h p l+
      movingFiniteResidual (ρ:=ρ) T U f w d r h q l
  multiplier : let I := Icc U.Llo U.Lhi
    let M := movingFiniteMultiplier (ρ:=ρ) T U f w d r h p q
    HasDerivWithinAt M (derivWithin M I L) I L ∧
      |derivWithin M I L|≤Cmult*h*r^2*(6+(p L).1/r)^3
  source : DifferentiableWithinAt ℝ (movingFiniteError T f w r h p) (Icc U.Llo U.Lhi) L
  target : DifferentiableWithinAt ℝ (movingFiniteError T f w r h q) (Icc U.Llo U.Lhi) L
  residual : AlignedResidualDerivative (ρ:=ρ) T U f w d r h L (fun l=>(q l).1)
  differentiated : let I := Icc U.Llo U.Lhi
    let M := movingFiniteMultiplier (ρ:=ρ) T U f w d r h p q
    let ρe := movingFiniteResidual (ρ:=ρ) T U f w d r h q
    let dp := movingFiniteError T f w r h p
    let dq := movingFiniteError T f w r h q
    derivWithin dq I L=M L*derivWithin dp I L+derivWithin M I L*dp L+derivWithin ρe I L

set_option maxHeartbeats 4500000 in
/-- Actual germ-level comparison, the full derivative of its
finite multiplier, and the exact differentiated recurrence.
The numerical endpoint velocity is estimated on the actual R26
chart below. No regularity of a variable stopping index is used. -/
theorem moving_aligned_finite_recurrence {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h C Cjet Cx Cl Kmesh Kflow Nvel L : ℝ} {p q : ℝ→Plane}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1)
    (C0 : 0≤C) (Cj0 : 0≤Cjet) (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow) (Nv0 : 0≤Nvel)
    (small : C*h*(1+comparatorSpatialBudget U)≤1/16)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (jets : ActualFiniteChordJets (ρ:=ρ) T U d r h Cjet)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L (p L) (q L) (fun l=>(q l).1))
    (pD : HasDerivAt p (deriv p L) L)
    (pMotion : |(deriv p L).1|≤Kmesh*r*(p L).1)
    (pVel : ‖deriv p L‖≤Nvel*r^2*(1+(p L).1/r))
    (pGerm : ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L, ((p l).1,l)∈comparatorRectangle U)
    (step : ∀ l,q l=cell T (canonicalDatum ρ) w d (r^2) h (p l,l)) :
    MovingFiniteRecurrence (ρ:=ρ) T U f w d r h (movingMultiplierBudget U C Cjet Kmesh Cl Kflow Nvel) L p q := by
  let I := Icc U.Llo U.Lhi
  let D := comparatorRectangle U
  let ζ := fun l=>(p l).1
  let t := fun l=>(q l).1
  let ξ := movingAlignedSource (ρ:=ρ) T U f w d r h q
  let c := fun l=>shiftedFlowInput T f w r h (ξ l,l)
  let F := cell T (canonicalDatum ρ) w d (r^2) h
  let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) D (ξ L,L)
  let v := (deriv t L-A (0,1))/A (1,0)
  let vc := (v,comparatorFlowSlope f w r (ξ L,L)*v+comparatorFlowDetuning U f w (ξ L,L))
  let K := 2*Kmesh+2*Cl
  let S := comparatorSpatialBudget U
  let B := movingEndpointBudget U Kmesh Cl Kflow Nvel
  let W := r^2*(6+(p L).1/r)^3
  let J := Cjet*B
  let E := movingComparatorSlopeBudget U K Kflow
  have hl : L∈I := edge.targetRoom.2
  have p0 : 0≤(p L).1 := edge.numericalSource.1
  have z0 : 0≤(p L).1/r := div_nonneg p0 rp.le
  have Sp : 0≤S := by unfold S comparatorSpatialBudget; have := valid.1; have := detuningWidth_nonneg U; positivity
  have K0 : 0≤K := by unfold K; positivity
  have B1 : 1≤B := by
    unfold B movingEndpointBudget
    have a : 0≤(1+S)*K := by positivity
    linarith only [a,Nv0,Kf0]
  have B0 := zero_le_one.trans B1
  have W0 : 0≤W := by unfold W; positivity
  have Pge : 1+(p L).1/r≤(6+(p L).1/r)^3 := by nlinarith only [z0,sq_nonneg ((p L).1/r),pow_nonneg z0 3]
  have Pge' : 6+(p L).1/r≤(6+(p L).1/r)^3 := by nlinarith only [z0,sq_nonneg ((p L).1/r),pow_nonneg z0 3]
  have rW : r^2≤W := by
    unfold W
    exact le_mul_of_one_le_right (sq_nonneg r) (by linarith only [Pge,z0])
  have r3 : r^3≤r^2 := by nlinarith only [mul_le_mul_of_nonneg_left r1 (sq_nonneg r)]
  have E0 : 0≤E := by unfold E movingComparatorSlopeBudget; have := detuningWidth_nonneg U; positivity
  have pB : chordDirectionWeight (r^2) (deriv p L,1)≤B*W := by
    refine max_le (pVel.trans ?_) ?_
    · have a := mul_le_mul_of_nonneg_left Pge (show 0≤Nvel*r^2 by positivity)
      have b : Nvel≤B := by
        change Nvel≤1+Nvel+(1+S)*K+Kflow
        have t : 0≤(1+S)*K := by positivity
        linarith only [t,Kf0]
      exact a.trans (by
        rw [show Nvel*r^2*(6+(p L).1/r)^3=Nvel*W by unfold W; ring]
        exact mul_le_mul_of_nonneg_right b W0)
    · simp only [mul_one,abs_of_nonneg (sq_nonneg r)]
      exact rW.trans (le_mul_of_one_le_left W0 B1)
  have dξ : HasDerivWithinAt ξ v I L := edge.derivative.1
  have ξmem : (ξ L,L)∈D := ⟨⟨edge.source.1.1.le,edge.source.1.2.le⟩,hl⟩
  have ξnear : ∀ᶠ l in 𝓝[I] L,(ξ l,l)∈D := by
    filter_upwards [edge.targetGerm] with l hl
    have a := (inverse.source (t l,l) hl).1
    exact ⟨⟨a.1.le,a.2.le⟩,hl.2⟩
  have cD : HasDerivWithinAt c vc I L := dξ.prodMk (moving_shifted_flow_height_derivative geom ξmem ξnear dξ)
  have vB := aligned_comparator_source_motion valid rp r1 hp h1 Cl0 Km0 edge
  change |v|≤K*r^2*(1+ξ L/r) at vB
  have ξup : ξ L≤(p L).1+5*r := by
    have gap := (abs_le.mp edge.source.2.1).2
    change ξ L-(p L).1≤5*(h*r^2) at gap
    have k : h*r^2≤r := (mul_le_of_le_one_left (sq_nonneg r) h1).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le])
    linarith only [gap,k]
  have ξW : 1+ξ L/r≤(6+(p L).1/r)^3 := by
    have k := (div_le_div_iff_of_pos_right rp).mpr ξup
    rw [show ((p L).1+5*r)/r=(p L).1/r+5 by field_simp [rp.ne']] at k
    linarith only [k,Pge']
  have vW : |v|≤K*W := vB.trans (by unfold W; nlinarith only [mul_le_mul_of_nonneg_left ξW (show 0≤K*r^2 by positivity)])
  have vcW : ‖vc‖≤((1+S)*K+Kflow)*W := by
    have s := comparator_flow_slope_bound valid rp r1 geom ξmem
    have l := param (ξ L,L) ξmem
    apply norm_prod_le_iff.mpr
    refine ⟨vW.trans ?_,?_⟩
    · nlinarith only [mul_nonneg (mul_nonneg Sp K0) W0,mul_nonneg Kf0 W0]
    · change |comparatorFlowSlope f w r (ξ L,L)*v+comparatorFlowDetuning U f w (ξ L,L)|≤_
      refine (abs_add_le ..).trans ?_
      rw [abs_mul]
      have a := mul_le_mul s vW (abs_nonneg _) Sp
      have b := mul_le_mul_of_nonneg_left (r3.trans rW) Kf0
      nlinarith only [a,b,l,mul_nonneg K0 W0]
  have cB : chordDirectionWeight (r^2) (vc,1)≤B*W := by
    refine max_le (vcW.trans ?_) ?_
    · have b : (1+S)*K+Kflow≤B := by unfold B movingEndpointBudget; linarith only [Nv0]
      exact mul_le_mul_of_nonneg_right b W0
    · simp only [mul_one,abs_of_nonneg (sq_nonneg r)]
      exact rW.trans (le_mul_of_one_le_left W0 B1)
  have pr := edge.numericalRoom
  have cr : ‖c L‖<d/2 := edge.source.2.2.2.1
  have pn : ∀ᶠ l in 𝓝[I] L,‖p l‖<d/2 :=
    (pD.continuousAt.norm.eventually_lt continuousAt_const pr).filter_mono nhdsWithin_le_nhds
  have cn : ∀ᶠ l in 𝓝[I] L,‖c l‖<d/2 := ξnear.mono fun l hl=>inverse.projected.room _ hl
  have near : ∀ᶠ l in 𝓝[I] L,‖p l‖≤d/2 ∧ ‖c l‖≤d/2 := (pn.and cn).mono fun _ h=>⟨h.1.le,h.2.le⟩
  let Tx := fun l=>averagedPhysicalColumn F (.fst ℝ ℝ ℝ) (p l) (c l) l (1,0)
  let Ty := fun l=>averagedPhysicalColumn F (.fst ℝ ℝ ℝ) (p l) (c l) l (0,1)
  let Vx := fun l=>averagedPhysicalColumn F (.snd ℝ ℝ ℝ) (p l) (c l) l (1,0)
  let Vy := fun l=>averagedPhysicalColumn F (.snd ℝ ℝ ℝ) (p l) (c l) l (0,1)
  let e := fun l=>averagedComparatorSlope f w r (ζ l) (ξ l) l
  have cols := moving_physical_chord_column (w:=w) hp.le Cj0 (show 0≤B*W by positivity) jets hl pr.le cr.le near pD.hasDerivWithinAt cD pB cB
  have dx := cols (.fst ℝ ℝ ℝ) (fun a=>norm_fst_le a) (1,0)
  have dy := cols (.fst ℝ ℝ ℝ) (fun a=>norm_fst_le a) (0,1)
  have vx := cols (.snd ℝ ℝ ℝ) (fun a=>norm_snd_le a) (1,0)
  have vy := cols (.snd ℝ ℝ ℝ) (fun a=>norm_snd_le a) (0,1)
  have norm1 : ‖((1,0):Plane)‖=1 := by norm_num [Prod.norm_def]
  have norm2 : ‖((0,1):Plane)‖=1 := by norm_num [Prod.norm_def]
  rw [norm1,mul_one] at dx vx
  rw [norm2,mul_one] at dy vy
  have dζ : HasDerivAt ζ (deriv ζ L) L := by
    have a := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt L pD
    change HasDerivAt ζ (deriv p L).1 L at a
    rw [a.deriv]; exact a
  have motion : |deriv ζ L|≤Kmesh*r*(p L).1 := by
    have a := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt L pD
    change HasDerivAt ζ (deriv p L).1 L at a
    rw [a.deriv]; exact pMotion
  have de := moving_aligned_comparator_slope_average valid rp r1 hp h1 Cl0 Km0 Kf0 geom param inverse edge rfl dζ motion pGerm
  have bound := comparator_averaged_column_bound (w:=w) hp.le C0 cells hl pr cr
  have txB : |Tx L-1|≤C*h := by simpa [Tx,Prod.norm_def] using bound (.fst ℝ ℝ ℝ) (fun a=>norm_fst_le a) (1,0)
  have tyB : |Ty L|≤C*h := by simpa [Ty,Prod.norm_def] using bound (.fst ℝ ℝ ℝ) (fun a=>norm_fst_le a) (0,1)
  have vxB : |Vx L|≤C*h := by simpa [Vx,Prod.norm_def] using bound (.snd ℝ ℝ ℝ) (fun a=>norm_snd_le a) (1,0)
  have vyB : |Vy L-1|≤C*h := by simpa [Vy,Prod.norm_def] using bound (.snd ℝ ℝ ℝ) (fun a=>norm_snd_le a) (0,1)
  have eb : |e L|≤S := (comparator_slope_chord valid rp r1 geom edge.numericalSource ξmem.1 hl).1
  have mulEq : Cjet*h*(B*W)=J*h*W := by unfold J; ring
  have mm := finite_multiplier_differentiation C0 hp.le Sp (show 0≤J by unfold J; positivity) E0 W0 small
    txB tyB vxB vyB eb dx.1 dy.1 vx.1 vy.1 de.1
    (dx.2.trans_eq mulEq) (dy.2.trans_eq mulEq) (vx.2.trans_eq mulEq) (vy.2.trans_eq mulEq)
    (de.2.trans_eq (by unfold E W; ring))
  let M := movingFiniteMultiplier (ρ:=ρ) T U f w d r h p q
  let ρe := movingFiniteResidual (ρ:=ρ) T U f w d r h q
  let ep := movingFiniteError T f w r h p
  let eq := movingFiniteError T f w r h q
  have unique := uniqueDiffOn_Icc valid.2.1 L hl
  have md : HasDerivWithinAt M (derivWithin M I L) I L := by
    have r := mm.1
    exact (r.derivWithin unique).symm ▸ r
  have mB : |derivWithin M I L|≤movingMultiplierBudget U C Cjet Kmesh Cl Kflow Nvel*h*r^2*(6+(p L).1/r)^3 := by
    change |derivWithin (fun l=>finiteComparatorMultiplier (Tx l) (Ty l) (Vx l) (Vy l) (e l)) I L|≤_
    rw [mm.1.derivWithin unique]
    exact mm.2.trans_eq (by unfold movingMultiplierBudget J E B W K S; ring)
  have rD := actual_aligned_residual_derivative geom cells inverse edge
  have re : HasDerivWithinAt ρe (derivWithin ρe I L) I L := by
    unfold AlignedResidualDerivative at rD
    exact (rD.derivWithin unique).symm ▸ rD
  have pe := moving_shifted_flow_height_derivative (T:=T) (h:=h) geom (show (ζ L,L)∈D from ⟨edge.numericalSource,hl⟩)
    pGerm dζ.hasDerivWithinAt
  have epD : HasDerivWithinAt ep (((deriv p L).2-
      (comparatorFlowSlope f w r (ζ L,L)*deriv ζ L+comparatorFlowDetuning U f w (ζ L,L)))/r^2) I L :=
    ((((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt L pD).hasDerivWithinAt).sub pe).div_const _
  have ed : HasDerivWithinAt ep (derivWithin ep I L) I L := (epD.derivWithin unique).symm ▸ epD
  have germ : ∀ᶠ l in 𝓝[I] L,eq l=M l*ep l+ρe l := by
    filter_upwards [pn,cn,pGerm,ξnear,edge.targetGerm,self_mem_nhdsWithin] with l pR cR pS cS tar hl
    exact (finite_shifted_comparator_value_on_pair valid rp r1 hp.le C0 small geom cells hl pR pS.1 cS.1 cR
      (step l) (inverse.source (t l,l) tar).2.1).2.2.2
  have prod := (md.mul ed).add re
  have germEq : eq=ᶠ[𝓝[I] L] fun l=>M l*ep l+ρe l := germ
  have qd := prod.congr_of_eventuallyEq germEq (germEq.eq_of_nhdsWithin hl)
  refine ⟨germ,⟨md,mB⟩,ed.differentiableWithinAt,qd.differentiableWithinAt,rD,?_⟩
  change derivWithin eq I L=M L*derivWithin ep I L+derivWithin M I L*ep L+derivWithin ρe I L
  rw [qd.derivWithin unique]
  ring

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
