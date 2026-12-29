module
public import RKPilot.GeneralTableau.MatchedCommonShiftedFlowAlignedSource
import all RKPilot.GeneralTableau.MatchedCommonBridgeDetuningColumns

/-! R27: a finite two-input secant of the genuine physical RK
cell. Both inputs have the same actual target. Unlike the R26
single-graph tangent multiplier, the coefficients are integrals
over the full segment between the numerical and shifted-flow
sources, in the original stage geometry. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit IndependentWings
open NumericRoot.Sharp
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def comparatorChord (p q : Plane) (s : ℝ) : Plane := q+s • (p-q)

theorem comparator_chord_room {d : ℝ} {p q : Plane} (pr : ‖p‖<d/2) (qr : ‖q‖<d/2)
    {s : ℝ} (hs : s∈Icc (0:ℝ) 1) : ‖comparatorChord p q s‖<d/2 := by
  have eq : comparatorChord p q s=(1-s) • q+s • p := by
    unfold comparatorChord
    module
  rw [eq,←dist_zero_right]
  have b := (convex_ball (0:Plane) (d/2)) (show q∈ball 0 (d/2) from mem_ball_zero_iff.mpr qr)
    (show p∈ball 0 (d/2) from mem_ball_zero_iff.mpr pr) (sub_nonneg.mpr hs.2) hs.1 (by ring)
  exact b

def averagedPhysicalColumn (F : Plane×ℝ→Plane) (proj : Plane→L[ℝ] ℝ)
    (p q : Plane) (L : ℝ) (v : Plane) : ℝ :=
  ∫ s in (0:ℝ)..1, proj (fderiv ℝ F (comparatorChord p q s,L) (v,0))

private theorem comparator_column_continuous {F : Plane×ℝ→Plane} {p q : Plane} {L : ℝ}
    (reg : ∀ s∈Icc (0:ℝ) 1,ContDiffAt ℝ 2 F (comparatorChord p q s,L))
    (proj : Plane→L[ℝ] ℝ) (v : Plane) :
    ContinuousOn (fun s=>proj (fderiv ℝ F (comparatorChord p q s,L) (v,0))) (Icc (0:ℝ) 1) := by
  have c : Continuous (fun s : ℝ=>(comparatorChord p q s,L)) := by unfold comparatorChord; fun_prop
  have d : ContinuousOn (fun s=>fderiv ℝ F (comparatorChord p q s,L)) (Icc (0:ℝ) 1) :=
    fun s hs=>((reg s hs).fderiv_right (m:=1) (by decide)).continuousAt.comp_continuousWithinAt
      (f:=fun t : ℝ=>(comparatorChord p q t,L)) c.continuousWithinAt
  exact proj.continuous.comp_continuousOn (d.clm_apply continuousOn_const)

/-- Exact fundamental theorem of calculus on the finite segment,
including coincident vertices. -/
theorem physical_column_chord_identity {F : Plane×ℝ→Plane} {p q : Plane} {L : ℝ}
    (reg : ∀ s∈Icc (0:ℝ) 1,ContDiffAt ℝ 2 F (comparatorChord p q s,L))
    (proj : Plane→L[ℝ] ℝ) :
    proj (F (p,L))-proj (F (q,L))=
      averagedPhysicalColumn F proj p q L (1,0)*(p.1-q.1)+
        averagedPhysicalColumn F proj p q L (0,1)*(p.2-q.2) := by
  let z := fun s : ℝ=>(comparatorChord p q s,L)
  let G := fun s=>proj (F (z s))
  let u := fun s=>proj (fderiv ℝ F (z s) (((1,0),0):Plane×ℝ))
  let v := fun s=>proj (fderiv ℝ F (z s) (((0,1),0):Plane×ℝ))
  let du := p.1-q.1
  let dv := p.2-q.2
  have c : Continuous z := by unfold z comparatorChord; fun_prop
  have gc : ContinuousOn G (Icc 0 1) := proj.continuous.comp_continuousOn
    (fun s hs=>(reg s hs).continuousAt.comp_continuousWithinAt (f:=z) c.continuousWithinAt)
  have uc : ContinuousOn u (Icc 0 1) := comparator_column_continuous reg proj (1,0)
  have vc : ContinuousOn v (Icc 0 1) := comparator_column_continuous reg proj (0,1)
  have D (s : ℝ) (hs : s∈Icc 0 1) : HasDerivAt G (du*u s+dv*v s) s := by
    have line : HasDerivAt z (p-q,0) s := by
      simpa [z,comparatorChord] using ((((hasDerivAt_id' s).smul_const (p-q)).const_add q)).prodMk (hasDerivAt_const s L)
    have d := proj.hasFDerivAt.comp_hasDerivAt s
      (((reg s hs).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s line)
    have eq : ((p-q,0):Plane×ℝ)=du • (((1,0),0):Plane×ℝ)+dv • (((0,1),0):Plane×ℝ) := by
      ext <;> simp [du,dv]
    rw [eq,map_add,map_smul,map_smul,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at d
    exact d
  have uc' : IntervalIntegrable u volume 0 1 := (by
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] ; exact uc : ContinuousOn u (uIcc 0 1)).intervalIntegrable
  have vc' : IntervalIntegrable v volume 0 1 := (by
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] ; exact vc : ContinuousOn v (uIcc 0 1)).intervalIntegrable
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ)≤1) gc
    (fun s hs=>D s ⟨hs.1.le,hs.2.le⟩) ((uc'.const_mul du).add (vc'.const_mul dv))
  rw [intervalIntegral.integral_add (uc'.const_mul du) (vc'.const_mul dv),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at ft
  have end0 : z 0=(q,L) := by simp [z,comparatorChord]
  have end1 : z 1=(p,L) := by simp [z,comparatorChord]
  change du*(∫ s in (0:ℝ)..1,u s)+dv*(∫ s in (0:ℝ)..1,v s)=proj (F (z 1))-proj (F (z 0)) at ft
  rw [end0,end1] at ft
  exact ft.symm.trans (by unfold averagedPhysicalColumn u v z du dv; ring)

/-- Actual physical state columns of the RK increment have its
order-h bound on the open half-ball, not merely at the two
ends of the chord. -/
theorem comparator_cell_increment_column {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {w : Wing} {d r h C L : ℝ} {p : Plane}
    (h0 : 0≤h) (C0 : 0≤C)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (hl : L∈Icc U.Llo U.Lhi) (room : ‖p‖<d/2) (v : Plane) :
    ‖fderiv ℝ (cell T (canonicalDatum ρ) w d (r^2) h) (p,L) (v,0)-v‖≤C*h*‖v‖ := by
  let F := cell T (canonicalDatum ρ) w d (r^2) h
  let B := closedBall (0:Plane) (d/2)
  let G := fun z : Plane=>F (z,L)-z
  let K : NNReal := ⟨C*h,mul_nonneg C0 h0⟩
  have lip : LipschitzOnWith K G B := LipschitzOnWith.of_dist_le_mul (by
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact cells.increment w L hl x y (by simpa [B] using hx) (by simpa [B] using hy))
  have near : B∈𝓝 p := mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr room)) ball_subset_closedBall
  have norm := norm_fderiv_le_of_lipschitzOn ℝ near lip
  have reg := (cells.regular w L hl p room.le).differentiableAt (by decide)
  have lin : HasDerivAt (fun t : ℝ=>p+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have tr : HasDerivAt (fun t : ℝ=>F (p+t • v,L)) (fderiv ℝ F (p,L) (v,0)) 0 :=
    reg.hasFDerivAt.comp_hasDerivAt_of_eq 0 (lin.prodMk (hasDerivAt_const 0 L)) (by simp)
  have gr : DifferentiableAt ℝ G p := (reg.comp p (f:=fun z : Plane=>(z,L))
    (differentiableAt_id.prodMk (differentiableAt_const L))).sub differentiableAt_id
  have dg := gr.hasFDerivAt.comp_hasDerivAt_of_eq 0 lin (by simp)
  have eq := dg.unique (tr.sub lin)
  have e := (ContinuousLinearMap.le_opNorm (fderiv ℝ G p) v).trans
    (mul_le_mul_of_nonneg_right norm (norm_nonneg v))
  rw [eq] at e
  exact e

theorem comparator_averaged_column_bound {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {w : Wing} {d r h C L : ℝ} {p q : Plane}
    (h0 : 0≤h) (C0 : 0≤C) (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (hl : L∈Icc U.Llo U.Lhi) (pr : ‖p‖<d/2) (qr : ‖q‖<d/2)
    (proj : Plane→L[ℝ] ℝ) (projB : ∀ z, |proj z|≤‖z‖) (v : Plane) :
    |averagedPhysicalColumn (cell T (canonicalDatum ρ) w d (r^2) h) proj p q L v-proj v|≤C*h*‖v‖ := by
  let F := cell T (canonicalDatum ρ) w d (r^2) h
  let G := fun s : ℝ=>proj (fderiv ℝ F (comparatorChord p q s,L) (v,0))
  have reg (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ContDiffAt ℝ 2 F (comparatorChord p q s,L) :=
    cells.regular w L hl _ (comparator_chord_room pr qr hs).le
  have gc : ContinuousOn G (Icc 0 1) := comparator_column_continuous reg proj v
  have gc' : ContinuousOn G (uIcc 0 1) := by rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]; exact gc
  have gInt := gc'.intervalIntegrable (μ:=volume)
  have eq : averagedPhysicalColumn F proj p q L v-proj v=∫ s in (0:ℝ)..1,G s-proj v := by
    rw [intervalIntegral.integral_sub gInt intervalIntegrable_const]
    simp [averagedPhysicalColumn,G]
  have ab (s : ℝ) (hs : s∈Icc 0 1) : |G s-proj v|≤C*h*‖v‖ := by
    unfold G
    rw [←map_sub]
    exact (projB _).trans (comparator_cell_increment_column h0 C0 cells hl
      (comparator_chord_room pr qr hs) v)
  rw [eq]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (0:ℝ)≤1)).trans ?_
  have e := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    (gc'.sub continuousOn_const |>.abs |>.intervalIntegrable (μ:=volume))
    (intervalIntegrable_const (c:=C*h*‖v‖)) ab
  simpa using e

def averagedComparatorSlope (f : Selection) (w : Wing) (r : ℝ) (ζ ξ L : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..1, comparatorFlowSlope f w r (ξ+s*(ζ-ξ),L)

theorem comparator_slope_chord {U : Uniform} {f : Selection} {w : Wing} {r ζ ξ L : ℝ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (geom : ActualFlowComparatorGeometry U f w r)
    (hζ : ζ∈Icc 0 U.δ) (hξ : ξ∈Icc 0 U.δ) (hl : L∈Icc U.Llo U.Lhi) :
    |averagedComparatorSlope f w r ζ ξ L|≤comparatorSpatialBudget U ∧
      orientedFlowHeight f w (ζ,L)-orientedFlowHeight f w (ξ,L)=averagedComparatorSlope f w r ζ ξ L*(ζ-ξ) := by
  let u := fun s : ℝ=>ξ+s*(ζ-ξ)
  let Y := orientedFlowHeight f w
  let v := fun s=>comparatorFlowSlope f w r (u s,L)
  have maps (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : u s∈Icc 0 U.δ := by
    have e := (convex_Icc 0 U.δ) hξ hζ (sub_nonneg.mpr hs.2) hs.1 (by ring)
    convert e using 1; unfold u; ring
  have uc : Continuous u := by unfold u; fun_prop
  have ac : ContinuousOn (comparatorFlowSlope f w r) (comparatorRectangle U) := by
    unfold comparatorFlowSlope
    exact (continuousOn_fst.sub (continuousOn_const.mul continuousOn_snd)).div
      ((continuousOn_fst.pow 2 |>.sub geom.continuous).div_const _) (fun q hq=>
        ne_of_gt ((by norm_num : (0:ℝ)<1/16).trans_le (geom.fast q hq).1))
  have vc : ContinuousOn v (Icc 0 1) := ac.comp (uc.prodMk continuous_const).continuousOn
    (fun s hs=>⟨maps s hs,hl⟩)
  have vc' : ContinuousOn v (uIcc 0 1) := by rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]; exact vc
  have i := vc'.intervalIntegrable (μ:=volume)
  have b : |averagedComparatorSlope f w r ζ ξ L|≤comparatorSpatialBudget U := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (0:ℝ)≤1)).trans ?_
    have e := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
      (vc'.abs.intervalIntegrable (μ:=volume)) (intervalIntegrable_const (c:=comparatorSpatialBudget U))
      (fun s hs=>comparator_flow_slope_bound valid rp r1 geom (p:=(u s,L)) ⟨maps s hs,hl⟩)
    simpa using e
  have Gc : ContinuousOn (fun s=>Y (u s,L)) (Icc 0 1) :=
    geom.continuous.comp (uc.prodMk continuous_const).continuousOn (fun s hs=>⟨maps s hs,hl⟩)
  have der (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) : HasDerivAt (fun s=>Y (u s,L)) (v s*(ζ-ξ)) s := by
    have d : HasDerivAt u (ζ-ξ) s := by simpa [u] using (((hasDerivAt_id' s).mul_const (ζ-ξ)).const_add ξ)
    exact ((geom.spatial (u s,L) ⟨maps s ⟨hs.1.le,hs.2.le⟩,hl⟩).comp s d.hasDerivWithinAt maps).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ)≤1) Gc der (i.mul_const (ζ-ξ))
  rw [intervalIntegral.integral_mul_const] at e
  have e0 : u 0=ξ := by simp [u]
  have e1 : u 1=ζ := by simp [u]
  change _=Y (u 1,L)-Y (u 0,L) at e
  rw [e0,e1] at e
  exact ⟨b,e.symm⟩

/-- The finite common-target quotient written in physical outward
abscissa and ordinate. Its coefficient is unchanged by the
diagonal rescaling to the manuscript's inner coordinates. -/
def finiteComparatorMultiplier (Tx Ty Vx Vy e : ℝ) : ℝ :=
  let a := -Ty/Tx
  (Vy+a*Vx)/(1-a*e)

theorem finite_comparator_secant_margins {Tx Ty Vx Vy e C h S : ℝ}
    (C0 : 0≤C) (h0 : 0≤h) (S0 : 0≤S) (small : C*h*(1+S)≤1/16)
    (tx : |Tx-1|≤C*h) (ty : |Ty|≤C*h) (vx : |Vx|≤C*h) (vy : |Vy-1|≤C*h) (es : |e|≤S) :
    Tx≥3/4 ∧ 1-(-Ty/Tx)*e≥3/4 ∧ finiteComparatorMultiplier Tx Ty Vx Vy e∈Icc (1/2:ℝ) 2 := by
  let a := -Ty/Tx
  have ch : C*h≤1/16 := by nlinarith only [small,mul_nonneg (mul_nonneg C0 h0) S0]
  have tlo : Tx≥3/4 := by linarith only [(abs_le.mp tx).1,ch]
  have tp : 0<Tx := by linarith
  have aB : |a|≤2*C*h := by
    unfold a
    rw [abs_div,abs_neg,abs_of_pos tp,div_le_iff₀ tp]
    nlinarith only [ty,mul_le_mul_of_nonneg_left tlo (show 0≤2*C*h by positivity),mul_nonneg C0 h0]
  have eB : |a*e|≤1/8 := by
    rw [abs_mul]
    have b := mul_le_mul aB es (abs_nonneg _) (show 0≤2*C*h by positivity)
    nlinarith only [b,small,mul_nonneg C0 h0]
  have vB : |a*Vx|≤1/8 := by
    rw [abs_mul]
    have b := mul_le_mul aB vx (abs_nonneg _) (show 0≤2*C*h by positivity)
    have c := mul_le_mul_of_nonneg_left ch (show 0≤2*C*h by positivity)
    nlinarith only [b,c,ch]
  have den : 1-a*e≥3/4 := by linarith only [(abs_le.mp eB).2]
  have dp : 0<1-a*e := by linarith
  have numLo : 3/4≤Vy+a*Vx := by linarith only [(abs_le.mp vy).1,(abs_le.mp vB).1,ch]
  have numHi : Vy+a*Vx≤5/4 := by linarith only [(abs_le.mp vy).2,(abs_le.mp vB).2,ch]
  refine ⟨tlo,den,?_⟩
  change (Vy+a*Vx)/(1-a*e)∈Icc _ _
  refine ⟨(le_div_iff₀ dp).mpr ?_,(div_le_iff₀ dp).mpr ?_⟩
  · linarith only [numLo,(abs_le.mp eB).1]
  · linarith only [numHi,den]

theorem finite_comparator_algebra {Tx Ty Vx Vy e du dy ds dt ρ : ℝ}
    (tx : Tx≠0) (den : 1-(-Ty/Tx)*e≠0)
    (horizontal : Tx*du+Ty*dy=0) (height : dy=ds+e*du)
    (vertical : dt-ρ=Vx*du+Vy*dy) :
    dt=finiteComparatorMultiplier Tx Ty Vx Vy e*ds+ρ := by
  let a := -Ty/Tx
  have dx : du=a*dy := by
    unfold a; rw [div_mul_eq_mul_div,eq_div_iff tx]
    linarith only [horizontal]
  have hd : (1-a*e)*dy=ds := by rw [dx] at height; linear_combination height
  have dn : 1-a*e≠0 := den
  have val : dy=ds/(1-a*e) := (eq_div_iff dn).mpr (by linarith only [hd])
  rw [dx] at vertical
  change dt=(Vy+a*Vx)/(1-a*e)*ds+ρ
  rw [←hd]
  field_simp [dn]
  linear_combination vertical

def finiteShiftedFlowMultiplier {ρ : Radii} {n : ℕ} (T : Table n) (f : Selection) (w : Wing)
    (d r h L : ℝ) (p : Plane) (ξ : ℝ) : ℝ :=
  let F := cell T (canonicalDatum ρ) w d (r^2) h
  let q := shiftedFlowInput T f w r h (ξ,L)
  finiteComparatorMultiplier
    (averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p q L (1,0))
    (averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p q L (0,1))
    (averagedPhysicalColumn F (.snd ℝ ℝ ℝ) p q L (1,0))
    (averagedPhysicalColumn F (.snd ℝ ℝ ℝ) p q L (0,1))
    (averagedComparatorSlope f w r p.1 ξ L)

def dividedComparatorError {n : ℕ} (T : Table n) (f : Selection) (w : Wing)
    (r h L : ℝ) (p : Plane) : ℝ :=
  (p.2-shiftedFlowHeight T f w r h (p.1,L))/r^2

def dividedAlignedResidual {ρ : Radii} {n : ℕ} (T : Table n) (f : Selection) (w : Wing)
    (d r h L ξ t : ℝ) : ℝ :=
  ((cell T (canonicalDatum ρ) w d (r^2) h (shiftedFlowInput T f w r h (ξ,L),L)).2-
    shiftedFlowHeight T f w r h (t,L))/r^2

set_option maxHeartbeats 2000000 in
/-- Literal value recurrence on an aligned actual center-chain
edge. This is the finite secant with both denominators certified.
The estimate of M here is only positive boundedness, not the
stronger Gaussian damping or a detuning-derivative estimate. -/
theorem actual_finite_comparator_secant {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h C Cl Kmesh L : ℝ} {p q : Plane} {target : ℝ→ℝ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (h0 : 0≤h) (C0 : 0≤C)
    (small : C*h*(1+comparatorSpatialBudget U)≤1/16)
    (geom : ActualFlowComparatorGeometry U f w r)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target) :
    let ξ := shiftedFlowSource (ρ:=ρ) T U f w d r h (target L,L)
    let c := shiftedFlowInput T f w r h (ξ,L)
    let F := cell T (canonicalDatum ρ) w d (r^2) h
    let A := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p c L (1,0)
    let B := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p c L (0,1)
    let e := averagedComparatorSlope f w r p.1 ξ L
    let M := finiteShiftedFlowMultiplier (ρ:=ρ) T f w d r h L p ξ
    A≥3/4 ∧ 1-(-B/A)*e≥3/4 ∧ M∈Icc (1/2:ℝ) 2 ∧
      dividedComparatorError T f w r h L q=M*dividedComparatorError T f w r h L p+
        dividedAlignedResidual (ρ:=ρ) T f w d r h L ξ q.1 := by
  let ξ := shiftedFlowSource (ρ:=ρ) T U f w d r h (target L,L)
  let c := shiftedFlowInput T f w r h (ξ,L)
  let F := cell T (canonicalDatum ρ) w d (r^2) h
  let A := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p c L (1,0)
  let B := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p c L (0,1)
  let Vx := averagedPhysicalColumn F (.snd ℝ ℝ ℝ) p c L (1,0)
  let Vy := averagedPhysicalColumn F (.snd ℝ ℝ ℝ) p c L (0,1)
  let e := averagedComparatorSlope f w r p.1 ξ L
  let M := finiteShiftedFlowMultiplier (ρ:=ρ) T f w d r h L p ξ
  have hl := edge.targetRoom.2
  have pr := edge.numericalRoom
  have cr : ‖c‖<d/2 := edge.source.2.2.2.1
  have reg (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ContDiffAt ℝ 2 F (comparatorChord p c s,L) :=
    cells.regular w L hl _ (comparator_chord_room pr cr hs).le
  have bound := comparator_averaged_column_bound (w:=w) h0 C0 cells hl pr cr
  have tx : |A-1|≤C*h := by
    simpa [A,Prod.norm_def] using bound (.fst ℝ ℝ ℝ) (fun z=>norm_fst_le z) (1,0)
  have ty : |B|≤C*h := by
    simpa [B,Prod.norm_def] using bound (.fst ℝ ℝ ℝ) (fun z=>norm_fst_le z) (0,1)
  have vx : |Vx|≤C*h := by
    simpa [Vx,Prod.norm_def] using bound (.snd ℝ ℝ ℝ) (fun z=>norm_snd_le z) (1,0)
  have vy : |Vy-1|≤C*h := by
    simpa [Vy,Prod.norm_def] using bound (.snd ℝ ℝ ℝ) (fun z=>norm_snd_le z) (0,1)
  have es := comparator_slope_chord valid rp r1 geom edge.numericalSource
    (show ξ∈Icc 0 U.δ from ⟨edge.source.1.1.le,edge.source.1.2.le⟩) hl
  have S0 : 0≤comparatorSpatialBudget U := (abs_nonneg _).trans es.1
  have margins := finite_comparator_secant_margins C0 h0 S0 small tx ty vx vy es.1
  have core := physical_column_chord_identity reg (.fst ℝ ℝ ℝ)
  have vert := physical_column_chord_identity reg (.snd ℝ ℝ ℝ)
  have xeq : (F (c,L)).1=q.1 := edge.source.2.2.2.2.1
  have step : q=F (p,L) := edge.numericalStep
  have eqn : A*(p.1-ξ)+B*(p.2-c.2)=0 := by
    change (F (p,L)).1-(F (c,L)).1=A*(p.1-ξ)+B*(p.2-c.2) at core
    rw [←step,xeq,sub_self] at core
    exact core.symm
  have hgt : p.2-c.2=(p.2-shiftedFlowHeight T f w r h (p.1,L))+e*(p.1-ξ) := by
    have er : shiftedFlowHeight T f w r h (p.1,L)-c.2=e*(p.1-ξ) := by
      unfold c shiftedFlowInput shiftedFlowHeight e
      change orientedFlowHeight f w (p.1,L)+_-(orientedFlowHeight f w (ξ,L)+_)=_
      rw [add_sub_add_right_eq_sub]
      exact es.2
    linarith only [er]
  have vz : (q.2-shiftedFlowHeight T f w r h (q.1,L))-
      ((F (c,L)).2-shiftedFlowHeight T f w r h (q.1,L))=Vx*(p.1-ξ)+Vy*(p.2-c.2) := by
    change (F (p,L)).2-(F (c,L)).2=Vx*(p.1-ξ)+Vy*(p.2-c.2) at vert
    rw [←step] at vert
    linarith only [vert]
  have law := finite_comparator_algebra (ne_of_gt (lt_of_lt_of_le (by norm_num) margins.1))
    (ne_of_gt (lt_of_lt_of_le (by norm_num) margins.2.1)) eqn hgt vz
  change _=M*(p.2-shiftedFlowHeight T f w r h (p.1,L))+_ at law
  refine ⟨margins.1,margins.2.1,margins.2.2,?_⟩
  unfold dividedComparatorError dividedAlignedResidual
  change (q.2-shiftedFlowHeight T f w r h (q.1,L))/r^2=
    M*((p.2-shiftedFlowHeight T f w r h (p.1,L))/r^2)+((F (c,L)).2-shiftedFlowHeight T f w r h (q.1,L))/r^2
  rw [law,add_div,mul_div_assoc]


/-- The exact derivative of the forcing in the finite secant,
at its moving common target. Both the inverse-source shift and
the endpoint motion occur before the division by r². No
smallness of their cancellation is built into this proposition. -/
def AlignedResidualDerivative {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h L : ℝ) (target : ℝ→ℝ) : Prop :=
  let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (target l,l)
  let I := Icc U.Llo U.Lhi
  let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) (comparatorRectangle U) (ξ L,L)
  let v := (deriv target L-A (0,1))/A (1,0)
  let ds := comparatorFlowSlope f w r (ξ L,L)*v+comparatorFlowDetuning U f w (ξ L,L)
  let dt := comparatorFlowSlope f w r (target L,L)*deriv target L+comparatorFlowDetuning U f w (target L,L)
  let F := cell T (canonicalDatum ρ) w d (r^2) h
  let src := shiftedFlowInput T f w r h (ξ L,L)
  HasDerivWithinAt (fun l=>dividedAlignedResidual (ρ:=ρ) T f w d r h l (ξ l) (target l))
    (((fderiv ℝ F (src,L) ((v,ds),1)).2-dt)/r^2) I L

set_option maxHeartbeats 2000000 in
theorem actual_aligned_residual_derivative {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h C Cx Cl Kmesh L : ℝ} {p q : Plane} {target : ℝ→ℝ}
    (geom : ActualFlowComparatorGeometry U f w r)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target) :
    AlignedResidualDerivative (ρ:=ρ) T U f w d r h L target := by
  unfold AlignedResidualDerivative
  let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (target l,l)
  let I := Icc U.Llo U.Lhi
  let D := comparatorRectangle U
  let E := comparatorTargetRectangle U
  let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) D (ξ L,L)
  let v := (deriv target L-A (0,1))/A (1,0)
  let ds := comparatorFlowSlope f w r (ξ L,L)*v+comparatorFlowDetuning U f w (ξ L,L)
  let dt := comparatorFlowSlope f w r (target L,L)*deriv target L+comparatorFlowDetuning U f w (target L,L)
  let F := cell T (canonicalDatum ρ) w d (r^2) h
  let src := fun l=>shiftedFlowInput T f w r h (ξ l,l)
  let s := I∩{l | (target l,l)∈E}
  have hl : L∈I := edge.targetRoom.2
  have tar : (target L,L)∈E := by rw [edge.targetAt]; exact edge.targetRoom
  have hL : L∈s := ⟨hl,tar⟩
  have maps (l : ℝ) (hs : l∈s) : (ξ l,l)∈D := by
    have b := (inverse.source (target l,l) hs.2).1
    exact ⟨⟨b.1.le,b.2.le⟩,hs.1⟩
  have tarMaps : MapsTo (fun l=>(target l,l)) s D := fun l hs=>
    ⟨⟨hs.2.1.1,by linarith only [hs.2.1.1,hs.2.1.2]⟩,hs.1⟩
  have dx : HasDerivWithinAt ξ v s L := (edge.derivative.1).mono (inter_subset_left)
  have idl := (hasDerivAt_id' L).hasDerivWithinAt (s:=s)
  have ys := (actual_flow_comparator_joint geom (maps L hL)).comp_hasDerivWithinAt
    (f:=fun l : ℝ=>(ξ l,l)) L (dx.prodMk idl) (fun l hl=>maps l hl)
  have ysd : HasDerivWithinAt (fun l=>shiftedFlowHeight T f w r h (ξ l,l)) ds s L := by
    have ys' : HasDerivWithinAt (fun l=>orientedFlowHeight f w (ξ l,l)) ds s L := by
      rw [comparatorColumns_apply,mul_one] at ys
      exact ys
    exact ys'.add_const (heightShift T*h^2*r^4)
  have tx := edge.targetDerivative.1.hasDerivWithinAt (s:=s)
  have yt := (actual_flow_comparator_joint geom (tarMaps hL)).comp_hasDerivWithinAt
    (f:=fun l : ℝ=>(target l,l)) L (tx.prodMk idl) tarMaps
  have ytd : HasDerivWithinAt (fun l=>shiftedFlowHeight T f w r h (target l,l)) dt s L := by
    have yt' : HasDerivWithinAt (fun l=>orientedFlowHeight f w (target l,l)) dt s L := by
      rw [comparatorColumns_apply,mul_one] at yt
      exact yt
    exact yt'.add_const (heightShift T*h^2*r^4)
  have cd : HasDerivWithinAt src (v,ds) s L := dx.prodMk ysd
  have fd := ((cells.regular w L hl (src L) edge.source.2.2.2.1.le).differentiableAt (by decide)).hasFDerivAt
  have step := fd.comp_hasDerivWithinAt (f:=fun l : ℝ=>(src l,l)) L (cd.prodMk idl)
  have stepY := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt L step
  have law := (stepY.sub ytd).div_const (r^2)
  have same : s=ᶠ[𝓝 L] I := by
    have e := eventually_nhdsWithin_iff.mp edge.targetGerm
    filter_upwards [e] with l hyp
    change (l∈I ∧ (target l,l)∈E) ↔ l∈I
    exact ⟨fun h=>h.1,fun h=>⟨h,hyp h⟩⟩
  exact law.congr_set same


/-- In inner variables z=u/r, Y=y/r², the actual physical secant
has matrix entries Tx, r*Ty, Vx/r, Vy and comparator slope e/r.
The common-target quotient and its second denominator are
unchanged by that diagonal rescaling. -/
theorem finite_comparator_inner_rescaling {r Tx Ty Vx Vy e : ℝ} (rp : 0<r) :
    let a := -Ty/Tx
    let a' := -(r*Ty)/Tx
    1-a'*(e/r)=1-a*e ∧
      finiteComparatorMultiplier Tx (r*Ty) (Vx/r) Vy (e/r)=finiteComparatorMultiplier Tx Ty Vx Vy e := by
  have a : -(r*Ty)/Tx=r*(-Ty/Tx) := by ring
  have b : r*(-Ty/Tx)*(e/r)=(-Ty/Tx)*e := by field_simp [rp.ne']
  have c : r*(-Ty/Tx)*(Vx/r)=(-Ty/Tx)*Vx := by field_simp [rp.ne']
  exact ⟨by rw [a,b],by unfold finiteComparatorMultiplier; dsimp only; rw [a,b,c]⟩

/-- Same-chart center comparison data: this bundles the exact
two-input value identity and the forcing derivative with the
already accepted R26 moving launch on the very same phase germ. -/
structure SameCompletedAlignedFlow {ρ : Radii} {n : ℕ} (T : Table n)
    (φ : ℝ→ℝ) (U : Uniform) (w : Wing) (d r h C27 Kflow Csection Cpar Kseed : ℝ)
    (f : Selection) (S V : Plane→ℝ) (Couter : ℝ) (a : ℝ→ℝ) (N : ℝ→ℕ) : Prop where
  geometry : ActualFlowComparatorGeometry U f w r
  parameterSecant : ∀ u∈Icc 0 U.δ, ∀ l∈Icc U.Llo U.Lhi, ∀ k∈Icc U.Llo U.Lhi,
    |orientedFlowHeight f w (u,l)-orientedFlowHeight f w (u,k)|≤Kflow*r^3*|l-k|
  parameterColumn : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3
  cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C27
  inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h
    (C27*(1+comparatorSpatialBudget U)) (C27*(1+Kflow))
  center :
    let I := Icc U.Llo U.Lhi
    let center := sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0
    let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
    ∀ L∈I, ∃ t∈Icc (3*U.δ/4) (a L),
      (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0 ∧
      let q := phaseImage T (canonicalDatum ρ) φ w d r h S
      ∃ g : TargetChart (q (N L+1)) (t,L),
        (center=ᶠ[𝓝[I] L] fun l=>g.height (0,l)) ∧
        HasDerivWithinAt center (fderiv ℝ g.height (0,L) (0,1)) I L ∧
        (∀ i≤N L+1, |deriv (fun l=>retainedBackwardRadius q g i l/r) L|≤Kmesh*r*((q i (t,L)).1/r)) ∧
        FiniteJetBound 1 ((1+Kmesh*U.δ)*Couter*h^3*r^4)
          (movingCorrectedLaunchError q g w r h (f.m w) V) L ∧
        ∀ i<N L+1,
          let p := q i (t,L)
          let u := q (i+1) (t,L)
          let target := retainedBackwardRadius q g (i+1)
          let ξ := shiftedFlowSource (ρ:=ρ) T U f w d r h (target L,L)
          let c := shiftedFlowInput T f w r h (ξ,L)
          let F := cell T (canonicalDatum ρ) w d (r^2) h
          let A := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p c L (1,0)
          let B := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p c L (0,1)
          let e := averagedComparatorSlope f w r p.1 ξ L
          let M := finiteShiftedFlowMultiplier (ρ:=ρ) T f w d r h L p ξ
          AlignedComparatorEdge (ρ:=ρ) T U f w d r h (C27*(1+Kflow)) Kmesh L p u target ∧
          (A≥3/4 ∧ 1-(-B/A)*e≥3/4 ∧ M∈Icc (1/2:ℝ) 2 ∧
            dividedComparatorError T f w r h L u=M*dividedComparatorError T f w r h L p+
              dividedAlignedResidual (ρ:=ρ) T f w d r h L ξ u.1) ∧
          AlignedResidualDerivative (ρ:=ρ) T U f w d r h L target

set_option maxHeartbeats 3000000 in
theorem same_completed_aligned_flow {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing} {d r h C27 Kflow Csection Cpar Kseed Couter η K C : ℝ}
    {f : Selection} {P : State→State} {S V : Plane→ℝ} {σ : Plane→Plane} {a : ℝ→ℝ} {N : ℝ→ℕ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h)
    (C270 : 0≤C27) (Kf0 : 0≤Kflow) (Csec0 : 0≤Csection) (Cp0 : 0≤Cpar) (Ks0 : 0≤Kseed) (η0 : 0≤η)
    (small : C27*h*(1+comparatorSpatialBudget U)≤1/16) (room : 5*(h*r^2)≤U.δ/16)
    (graph : U.graphRegion=ball 0 (d/2))
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ u∈Icc 0 U.δ, ∀ l∈Icc U.Llo U.Lhi, ∀ k∈Icc U.Llo U.Lhi,
      |orientedFlowHeight f w (u,l)-orientedFlowHeight f w (u,k)|≤Kflow*r^3*|l-k|)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C27)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h
      (C27*(1+comparatorSpatialBudget U)) (C27*(1+Kflow)))
    (ad : SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K C Csection P S σ a N)
    (detuning : SameCompletedBridgeDetuning (ρ:=ρ) T φ U w d r h C Csection Kseed Cpar S (f.m w) V Couter a N)
    (reg : ∀ L∈Icc U.Llo U.Lhi, ∀ i≤N L+1, ∀ t∈Icc (3*U.δ/4) (a L),
      ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L)) :
    SameCompletedAlignedFlow (ρ:=ρ) T φ U w d r h C27 Kflow Csection Cpar Kseed f S V Couter a N := by
  refine ⟨geom,param,fun p hp=>comparator_flow_detuning_column valid rp Kf0 geom param hp,cells,inverse,?_⟩
  let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
  have δp := valid.1
  have km : 0≤Kmesh := by unfold Kmesh retainedDetuningBudget retainedPhysicalSlopeBudget; positivity
  dsimp only
  intro L hl
  obtain ⟨_,t,ht,zero,g,near,dd,mesh,launch⟩ := detuning.center L hl
  refine ⟨t,ht,zero,g,near,dd,mesh,launch,?_⟩
  intro i hi
  have edge := same_completed_center_aligned_edge rp hp valid η0 km room graph ad cells inverse
    hl ht zero (fun j hj=>reg L hl j hj t ht) g mesh i hi
  exact ⟨edge,actual_finite_comparator_secant valid rp r1 hp.le C270 small geom cells edge,
    actual_aligned_residual_derivative geom cells inverse edge⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
