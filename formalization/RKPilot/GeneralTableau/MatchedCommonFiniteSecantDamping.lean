module
public import RKPilot.GeneralTableau.MatchedCommonActualFiniteDetuning
public import RKPilot.GeneralTableau.NumericTransport
import all RKPilot.GeneralTableau.MatchedCommonFiniteComparatorSecant

/-! R28. Actual finite-secant damping on the same contained
physical chord. The sign of the fast fibre column and the
slow-column nu factors are essential: positivity of the
quotient by itself does not give this result. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric MeasureTheory Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing BridgeDetuning
open FlowLimit
open scoped Topology ContDiff BigOperators
noncomputable section

theorem averaged_physical_column_from_bound {F : Plane×ℝ→Plane} {p q : Plane} {L base K : ℝ}
    (reg : ∀ s∈Icc (0:ℝ) 1,ContDiffAt ℝ 2 F (comparatorChord p q s,L))
    (proj : Plane→L[ℝ] ℝ) (v : Plane)
    (bd : ∀ s∈Icc (0:ℝ) 1,|proj (fderiv ℝ F (comparatorChord p q s,L) (v,0))-base|≤K) :
    |averagedPhysicalColumn F proj p q L v-base|≤K := by
  let G := fun s : ℝ=>proj (fderiv ℝ F (comparatorChord p q s,L) (v,0))
  have gc : ContinuousOn G (Icc 0 1) := comparator_column_continuous reg proj v
  have gc' : ContinuousOn G (uIcc 0 1) := by rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]; exact gc
  have i := gc'.intervalIntegrable (μ:=volume)
  have e := chord_average_abs_bound (gc.sub continuousOn_const) bd
  change |∫ s in (0:ℝ)..1,G s-base|≤K at e
  rw [intervalIntegral.integral_sub i intervalIntegrable_const] at e
  simpa [averagedPhysicalColumn,G] using e

def finiteSlopeLoss (U : Uniform) : ℝ := 16*detuningWidth U+5/3
def finiteDampingRate (U : Uniform) : ℝ := 1/(12*(1+2*comparatorSpatialBudget U))
def finiteDampingLoss (U : Uniform) (Cjet : ℝ) : ℝ := 2*(3*Cjet+2*finiteSlopeLoss U)

theorem comparator_spatial_slope_lower {U : Uniform} {f : Selection} {w : Wing} {r : ℝ}
    (geom : ActualFlowComparatorGeometry U f w r) {p : Plane} (hp : p∈comparatorRectangle U) :
    p.1/3-16*detuningWidth U*r^2≤comparatorFlowSlope f w r p := by
  let A := comparatorFast f w r p
  let W := detuningWidth U
  have A3 : A≤3 := (geom.fast p hp).2
  have A1 : 1/16≤A := (geom.fast p hp).1
  have Ap : 0<A := (by norm_num : (0:ℝ)<1/16).trans_le A1
  have W0 := detuningWidth_nonneg U
  have Lb : |p.2|≤W := by
    unfold W detuningWidth
    exact abs_le.mpr ⟨by linarith only [hp.2.1,neg_abs_le U.Llo,abs_nonneg U.Lhi],
      by linarith only [hp.2.2,le_abs_self U.Lhi,abs_nonneg U.Llo]⟩
  have s : |outward w*r^2*p.2|≤W*r^2 := by
    rw [abs_mul,abs_mul,show |outward w|=1 by cases w <;> norm_num [outward],
      one_mul,abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left Lb (sq_nonneg r)).trans_eq (mul_comm ..)
  have n : p.1/3≤p.1/A := (le_div_iff₀ Ap).mpr (by
    have nn : 0≤p.1/3 := div_nonneg hp.1.1 (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right A3 nn])
  have l : outward w*r^2*p.2/A≤16*W*r^2 := (div_le_iff₀ Ap).mpr (by
    have e := mul_le_mul_of_nonneg_right A1 (show 0≤16*W*r^2 by positivity)
    nlinarith only [(le_abs_self (outward w*r^2*p.2)).trans s,e])
  change _≤(p.1-outward w*r^2*p.2)/A
  rw [sub_div]
  linarith only [n,l]

theorem aligned_comparator_average_lower {U : Uniform} {f : Selection} {w : Wing} {r h ζ ξ L : ℝ}
    (_valid : U.valid) (hp : 0≤h) (h1 : h≤1) (geom : ActualFlowComparatorGeometry U f w r)
    (hz : ζ∈Icc 0 U.δ) (hx : ξ∈Icc 0 U.δ) (hl : L∈Icc U.Llo U.Lhi)
    (gap : |ξ-ζ|≤5*(h*r^2)) :
    ζ/3-finiteSlopeLoss U*r^2≤averagedComparatorSlope f w r ζ ξ L := by
  let u := fun s : ℝ=>ξ+s*(ζ-ξ)
  let G := fun s=>comparatorFlowSlope f w r (u s,L)
  have maps (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : (u s,L)∈comparatorRectangle U := by
    have e := (convex_Icc 0 U.δ) hx hz (sub_nonneg.mpr hs.2) hs.1 (by ring)
    exact ⟨by convert e using 1; unfold u; ring,hl⟩
  have cont : ContinuousOn G (uIcc 0 1) := by
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact (comparator_slope_continuousOn geom).comp
      (show Continuous (fun s=>(u s,L)) by unfold u; fun_prop).continuousOn (fun s hs=>maps s hs)
  have bd (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ζ/3-finiteSlopeLoss U*r^2≤G s := by
    have e := comparator_spatial_slope_lower geom (maps s hs)
    have g := (abs_le.mp gap).1
    have le : ζ-5*r^2≤u s := by
      unfold u
      have a := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr hs.2)
      have b := mul_le_mul_of_nonneg_left h1 (show 0≤5*r^2 by positivity)
      nlinarith only [a,b,mul_nonneg hs.1 (mul_nonneg hp (sq_nonneg r))]
    unfold finiteSlopeLoss
    change _≤G s
    linarith only [e,le]
  have e := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    (intervalIntegrable_const (c:=ζ/3-finiteSlopeLoss U*r^2)) (cont.intervalIntegrable (μ:=volume)) bd
  simpa [averagedComparatorSlope,G,u] using e

set_option maxHeartbeats 3200000 in
/-- Actual signed log loss of the finite R27 common-target
quotient, on its own two-input chord. This estimate supplies
Gaussian transport weights; it uses the slow RK column bounds
and the true real-flow comparator slope, not a tangent multiplier. -/
theorem actual_finite_comparator_damping {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h C Cjet Cl Kmesh L : ℝ} {p q : Plane} {target : ℝ→ℝ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1)
    (C0 : 0≤C) (Cj0 : 0≤Cjet) (small : C*h*(1+comparatorSpatialBudget U)≤1/16)
    (jSmall : Cjet*h≤1/2)
    (geom : ActualFlowComparatorGeometry U f w r)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h C)
    (jets : ActualFiniteChordJets (ρ:=ρ) T U d r h Cjet)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target) :
    let ξ := shiftedFlowSource (ρ:=ρ) T U f w d r h (target L,L)
    let M := finiteShiftedFlowMultiplier (ρ:=ρ) T f w d r h L p ξ
    0<M ∧ Real.log M≤ -finiteDampingRate U*h*p.1+finiteDampingLoss U Cjet*h*r^2 := by
  let ξ := shiftedFlowSource (ρ:=ρ) T U f w d r h (target L,L)
  let c := shiftedFlowInput T f w r h (ξ,L)
  let F := cell T (canonicalDatum ρ) w d (r^2) h
  let X := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p c L (1,0)
  let Y := averagedPhysicalColumn F (.fst ℝ ℝ ℝ) p c L (0,1)
  let Vx := averagedPhysicalColumn F (.snd ℝ ℝ ℝ) p c L (1,0)
  let Vy := averagedPhysicalColumn F (.snd ℝ ℝ ℝ) p c L (0,1)
  let e := averagedComparatorSlope f w r p.1 ξ L
  let M := finiteShiftedFlowMultiplier (ρ:=ρ) T f w d r h L p ξ
  let S := comparatorSpatialBudget U
  let G := finiteSlopeLoss U
  let B := Y/X
  let D := 1+B*e
  let N := Vy-B*Vx
  let Dmax := 1+2*S
  let A := (3*Cjet+2*G)*h*r^2
  have Sp : 0≤S := by unfold S comparatorSpatialBudget; have := valid.1; have := detuningWidth_nonneg U; positivity
  have G0 : 0≤G := by unfold G finiteSlopeLoss; have := detuningWidth_nonneg U; positivity
  have A0 : 0≤A := by unfold A; positivity
  have p0 := edge.numericalSource.1
  have ch : C*h≤1/16 := by nlinarith only [small,mul_nonneg (mul_nonneg C0 hp.le) Sp]
  have hl := edge.targetRoom.2
  have pr := edge.numericalRoom
  have cr : ‖c‖<d/2 := edge.source.2.2.2.1
  have ξs : ξ∈Icc 0 U.δ := ⟨edge.source.1.1.le,edge.source.1.2.le⟩
  have reg (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ContDiffAt ℝ 2 F (comparatorChord p c s,L) :=
    jets.regular w L hl _ (comparator_chord_room pr cr hs).le
  have bdx : |X-1|≤C*h := by
    simpa [X,Prod.norm_def] using comparator_averaged_column_bound (w:=w) hp.le C0 cells hl pr cr
      (.fst ℝ ℝ ℝ) (fun z=>norm_fst_le z) (1,0)
  have cb (s : ℝ) (hs : s∈Icc (0:ℝ) 1) := jets.columns w L hl _ (comparator_chord_room pr cr hs).le
  have ty : |Y-h|≤Cjet*h^2 := averaged_physical_column_from_bound reg (.fst ℝ ℝ ℝ) (0,1) (fun s hs=>(cb s hs).1)
  have vy : |Vy-1|≤Cjet*h^2*r^2 := averaged_physical_column_from_bound reg (.snd ℝ ℝ ℝ) (0,1) (fun s hs=>(cb s hs).2.1)
  have vx : |Vx|≤Cjet*h*r^2 := by
    simpa only [sub_zero] using averaged_physical_column_from_bound reg (.snd ℝ ℝ ℝ) (1,0) (base:=0)
      (fun s hs=>by rw [sub_zero]; exact (cb s hs).2.2)
  have es : |e|≤S := (comparator_slope_chord valid rp r1 geom edge.numericalSource ξs hl).1
  have elo : p.1/3-G*r^2≤e := aligned_comparator_average_lower valid hp.le h1 geom edge.numericalSource ξs hl edge.source.2.1
  obtain ⟨xlo,dlo,mp,_⟩ := actual_finite_comparator_secant valid rp r1 hp.le C0 small geom cells edge
  have xhi : X≤2 := by linarith only [(abs_le.mp bdx).2,ch]
  have xp : 0<X := lt_of_lt_of_le (by norm_num) xlo
  have ylo : h/2≤Y := by nlinarith only [(abs_le.mp ty).1,mul_le_mul_of_nonneg_right jSmall hp.le]
  have yhi : Y≤3*h/2 := by nlinarith only [(abs_le.mp ty).2,mul_le_mul_of_nonneg_right jSmall hp.le]
  have blo : h/4≤B := (le_div_iff₀ xp).mpr (by
    nlinarith only [ylo,mul_le_mul_of_nonneg_right xhi (show 0≤h/4 by positivity)])
  have bhi : B≤2*h := (div_le_iff₀ xp).mpr (by
    nlinarith only [yhi,mul_le_mul_of_nonneg_right xlo (show 0≤2*h by positivity)])
  have B0 : 0≤B := (by positivity : 0≤h/4).trans blo
  have dl : 3/4≤D := by
    change 3/4≤1+Y/X*e
    have d : 3/4≤1-(-Y/X)*e := dlo
    simp only [neg_div,neg_mul,sub_neg_eq_add] at d
    exact d
  have dp : 0<D := lt_of_lt_of_le (by norm_num) dl
  have Dmp : 0<Dmax := by unfold Dmax; positivity
  have dh : D≤Dmax := by
    have b := mul_le_mul_of_nonneg_left (le_of_abs_le es) B0
    have a := mul_le_mul_of_nonneg_right bhi Sp
    have c := mul_le_mul_of_nonneg_right h1 Sp
    unfold D Dmax
    nlinarith only [a,b,c]
  have den : 1+h*p.1/12-2*G*h*r^2≤D := by
    have a := mul_le_mul_of_nonneg_left elo B0
    have b := mul_le_mul_of_nonneg_right blo (show 0≤p.1/3 by positivity)
    have c := mul_le_mul_of_nonneg_right bhi (show 0≤G*r^2 by positivity)
    unfold D
    nlinarith only [a,b,c]
  have num : N≤1+3*Cjet*h*r^2 := by
    have a := (abs_le.mp vy).2
    have b := (abs_le.mp vx).1
    have c := mul_le_mul_of_nonneg_left b B0
    have e := mul_le_mul_of_nonneg_right bhi (show 0≤Cjet*h*r^2 by positivity)
    have f := mul_le_mul_of_nonneg_right h1 (show 0≤3*Cjet*h*r^2 by positivity)
    unfold N
    nlinarith only [a,c,e,f]
  have gap : N-D≤A-h*p.1/12 := by unfold A; nlinarith only [num,den]
  have mEq : M=N/D := by
    unfold M finiteShiftedFlowMultiplier finiteComparatorMultiplier N D B
    change (Vy+-Y/X*Vx)/(1- -Y/X*e)=_
    simp only [neg_div,neg_mul,←sub_eq_add_neg,sub_neg_eq_add]
  have mp' : 0<M := lt_of_lt_of_le (by norm_num) mp.1
  have e₁ : (h*p.1/12)/Dmax≤(h*p.1/12)/D :=
    div_le_div_of_nonneg_left (by positivity) dp dh
  have e₂ : A/D≤2*A := (div_le_iff₀ dp).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right dl (show 0≤2*A by positivity),A0])
  have m : M-1≤2*A-(h*p.1/12)/Dmax := by
    rw [mEq, show N/D-1=(N-D)/D by field_simp [dp.ne']]
    apply (div_le_div_of_nonneg_right gap dp.le).trans
    rw [sub_div]
    linarith only [e₁,e₂]
  refine ⟨mp', (Real.log_le_sub_one_of_pos mp').trans (m.trans_eq ?_)⟩
  rw [div_div]
  unfold A Dmax finiteDampingRate finiteDampingLoss S G
  ring

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
