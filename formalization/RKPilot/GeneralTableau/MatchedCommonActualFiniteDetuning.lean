module
public import RKPilot.GeneralTableau.MatchedCommonMovingFiniteRecurrence
import all RKPilot.GeneralTableau.MatchedCommonBridgeStack
import all RKPilot.GeneralTableau.MatchedCommonBridgeInverseMesh

/-! R28. Instantiate the differentiated finite recurrence on the
same R27 graph, retained phase, and center-defined chart. In
particular the moving numerical *height* column is obtained
from the actual fixed-target chart and R26 transport data. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit
open scoped Topology ContDiff BigOperators
noncomputable section

def retainedMovingPoint (q : ℕ→Plane→Plane) {b : Plane} {j : ℕ}
    (g : TargetChart (q j) b) (i : ℕ) (l : ℝ) : Plane :=
  q i (g.phase ((q j b).1,l),l)

theorem retained_moving_point_at {q : ℕ→Plane→Plane} {b : Plane} {j : ℕ}
    (g : TargetChart (q j) b) (i : ℕ) :
    retainedMovingPoint q g i b.2=q i b := by
  unfold retainedMovingPoint
  rw [show ((q j b).1,b.2)=target (q j) b from rfl,g.atTarget]

theorem retained_moving_point_chart_derivative {q : ℕ→Plane→Plane} {b : Plane} {j i : ℕ}
    (g : TargetChart (q j) b) (k : TargetChart (q i) b) (reg : ContDiffAt ℝ 2 (q i) b) :
    let u := retainedBackwardRadius q g i
    HasDerivAt (retainedMovingPoint q g i)
      (deriv u b.2,fderiv ℝ k.height (target (q i) b) (deriv u b.2,1)) b.2 := by
  let line := fun l=>(g.phase ((q j b).1,l),l)
  let u := retainedBackwardRadius q g i
  have atB : line b.2=b := Prod.ext g.atTarget rfl
  have dl := fixed_target_phase_line g
  have du := retained_backward_radius_regular g reg
  have dx : HasDerivAt u (deriv u b.2) b.2 := by rw [du.deriv]; exact du
  have near := dl.continuousAt.tendsto
  change Tendsto line (𝓝 b.2) (𝓝 (line b.2)) at near
  rw [atB] at near
  have eq : (fun l=>k.height (u l,l))=ᶠ[𝓝 b.2] fun l=>(retainedMovingPoint q g i l).2 :=
    near.eventually k.on_image
  have tar : (u b.2,b.2)=target (q i) b := Prod.ext (retained_backward_radius_at g i) rfl
  have d := ((k.height_smooth reg).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq b.2
    (dx.prodMk (hasDerivAt_id' b.2)) tar.symm
  exact (dx.prodMk (d.congr_of_eventuallyEq eq.symm)).congr_of_eventuallyEq (Eventually.of_forall fun l=>rfl)

def numericalMovingBudget (U : Uniform) (Csection Cpar Kseed : ℝ) : ℝ :=
  let Kdet := retainedDetuningBudget U.δ Csection Cpar Kseed
  let Kmesh := 8*Cpar*(1+Kdet)*Real.exp (16*Csection*U.δ)
  (1+retainedPhysicalSlopeBudget U.δ Csection)*Kmesh+Kdet

/-- No new graph or phase selection appears in this package.
The full R27 center germ and moving corrected launch are retained,
and the differentiated finite recurrence refers to every edge of
that fixed-count continuation. -/
structure SameCompletedFiniteDetuning {ρ : Radii} {n : ℕ} (T : Table n)
    (φ : ℝ→ℝ) (U : Uniform) (w : Wing) (d r h C27 Cjet Kflow Csection Cpar Kseed : ℝ)
    (f : Selection) (S V : Plane→ℝ) (Couter : ℝ) (a : ℝ→ℝ) (N : ℝ→ℕ) : Prop where
  center :
    let I := Icc U.Llo U.Lhi
    let center := sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0
    let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
    let Cl := C27*(1+Kflow)
    let Cmult := movingMultiplierBudget U C27 Cjet Kmesh Cl Kflow (numericalMovingBudget U Csection Cpar Kseed)
    ∀ L∈I, ∃ t∈Icc (3*U.δ/4) (a L),
      (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0 ∧
      let q := phaseImage T (canonicalDatum ρ) φ w d r h S
      ∃ g : TargetChart (q (N L+1)) (t,L),
        (center=ᶠ[𝓝[I] L] fun l=>g.height (0,l)) ∧
        HasDerivWithinAt center (fderiv ℝ g.height (0,L) (0,1)) I L ∧
        FiniteJetBound 1 ((1+Kmesh*U.δ)*Couter*h^3*r^4)
          (movingCorrectedLaunchError q g w r h (f.m w) V) L ∧
        (∀ i≤N L+1, 0≤(q i (t,L)).1) ∧
        (q (N L+1) (t,L)).1=0 ∧
        (∀ i<N L+1, (q i (t,L)).1/r-(q (i+1) (t,L)).1/r∈Icc (h*r/8) (3*(h*r))) ∧
        ∀ i<N L+1,
          let p := retainedMovingPoint q g i
          let u := retainedMovingPoint q g (i+1)
          AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L (p L) (u L) (fun l=>(u l).1) ∧
          MovingFiniteRecurrence (ρ:=ρ) T U f w d r h Cmult L p u

set_option maxHeartbeats 4500000 in
theorem same_completed_finite_detuning {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing} {d r h C27 Cjet Kflow Csection Cpar Kseed Couter η K C : ℝ}
    {f : Selection} {P : State→State} {S V : Plane→ℝ} {σ : Plane→Plane} {a : ℝ→ℝ} {N : ℝ→ℕ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1)
    (C270 : 0≤C27) (Cj0 : 0≤Cjet) (Kf0 : 0≤Kflow) (Csec0 : 0≤Csection) (Cp0 : 0≤Cpar) (Ks0 : 0≤Kseed)
    (room : 5*(h*r^2)≤U.δ/16) (small : C27*h*(1+comparatorSpatialBudget U)≤1/16)
    (curve : ∀ x, |x|≤3*U.δ→φ x=x^2)
    (ad : SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K C Csection P S σ a N)
    (det : SameCompletedBridgeDetuning (ρ:=ρ) T φ U w d r h C Csection Kseed Cpar S (f.m w) V Couter a N)
    (data : SameCompletedAlignedFlow (ρ:=ρ) T φ U w d r h C27 Kflow Csection Cpar Kseed f S V Couter a N)
    (jets : ActualFiniteChordJets (ρ:=ρ) T U d r h Cjet)
    (reg : ∀ L∈Icc U.Llo U.Lhi, ∀ i≤N L+1, ∀ t∈Icc (3*U.δ/4) (a L),
      ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L)) :
    SameCompletedFiniteDetuning (ρ:=ρ) T φ U w d r h C27 Cjet Kflow Csection Cpar Kseed f S V Couter a N := by
  let I := Icc U.Llo U.Lhi
  let Cdet := retainedDetuningBudget U.δ Csection Cpar Kseed
  let Kmesh := 8*Cpar*(1+Cdet)*Real.exp (16*Csection*U.δ)
  let Cl := C27*(1+Kflow)
  let Q := retainedPhysicalSlopeBudget U.δ Csection
  let Nvel := numericalMovingBudget U Csection Cpar Kseed
  have δp := valid.1
  have Q0 : 0≤Q := by unfold Q retainedPhysicalSlopeBudget; positivity
  have Cd0 : 0≤Cdet := by unfold Cdet retainedDetuningBudget retainedPhysicalSlopeBudget; positivity
  have Km0 : 0≤Kmesh := by unfold Kmesh; positivity
  have Cl0 : 0≤Cl := by unfold Cl; positivity
  have Nv0 : 0≤Nvel := by change 0≤(1+Q)*Kmesh+Cdet; positivity
  refine ⟨?_⟩
  dsimp only
  intro L hl
  obtain ⟨t,ht,zero,g,near,dd,mesh,launch,edges⟩ := data.center L hl
  let j := N L+1
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let b : Plane := (t,L)
  let u := fun i=>(q i b).1
  let arc := ad.arcs L hl
  have uz : u j=0 := by change outward w * _=0; rw [zero,mul_zero]
  have pos (i : ℕ) (hi : i<j) : 0<u i := arc.arc.positive i (by dsimp [j] at hi; omega) t ht
  have low (i : ℕ) (hi : i≤j) : 0≤u i := by
    by_cases eq : i=j
    · rw [eq,uz]
    · exact (pos i (lt_of_le_of_ne hi eq)).le
  have upper (i : ℕ) (hi : i≤j) : u i<U.δ := by
    have st := same_completed_stack rp hp arc
    have e := st.earlier (i:=0) (j:=i) (Nat.zero_le _) hi ht
    change u i≤u 0 at e
    rw [show u 0=t from radius_base w L t] at e
    linarith only [e,ht.2,arc.range.2,room,δp]
  obtain ⟨k,live,keep⟩ := arc.retained t ht
  have drift (i : ℕ) (hi : i<j) : u i/r-u (i+1)/r∈Icc (h*r/8) (3*(h*r)) :=
    (keep.edge i (by dsimp [j] at hi; omega)).2
  refine ⟨t,ht,zero,g,near,dd,launch,low,uz,drift,?_⟩
  intro i hi
  let p := retainedMovingPoint q g i
  let y := retainedMovingPoint q g (i+1)
  let ζ := retainedBackwardRadius q g i
  have pAt : p L=q i b := retained_moving_point_at g i
  have yAt : y L=q (i+1) b := retained_moving_point_at g (i+1)
  have edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L (p L) (y L) (fun l=>(y l).1) := by
    rw [pAt,yAt]
    exact (edges i hi).1
  have posProj := projection_positive arc.arc (show i≤j by omega) ht (reg L hl i (by omega) t ht)
  obtain ⟨chart⟩ := target_chart (reg L hl i (by omega) t ht) posProj
  let A := fderiv ℝ chart.height (target (q i) b)
  have pd := retained_moving_point_chart_derivative g chart (reg L hl i (by omega) t ht)
  change HasDerivAt p (deriv ζ L,A (deriv ζ L,1)) L at pd
  have pD : HasDerivAt p (deriv p L) L := by rw [pd.deriv]; exact pd
  have mb : |deriv ζ L|≤Kmesh*r*u i := by
    have a := mesh i (by omega)
    change |deriv (fun l=>ζ l/r) L|≤Kmesh*r*(u i/r) at a
    have d := retained_backward_radius_regular g (reg L hl i (by omega) t ht)
    have d' : HasDerivAt ζ (deriv ζ L) L := by
      change HasDerivAt ζ (deriv ζ b.2) b.2
      rw [d.deriv]; exact d
    rw [(d'.div_const r).deriv,abs_div,abs_of_pos rp,div_le_iff₀ rp] at a
    exact a.trans_eq (by field_simp [rp.ne'])
  have pMotion : |(deriv p L).1|≤Kmesh*r*(p L).1 := by rw [pd.deriv,pAt]; exact mb
  have heightL : |A (0,1)|≤Cdet*r^3 := (det.retained L hl t ht).height i (by omega) chart
  have x : (point T (canonicalDatum ρ) φ w d r h S i (t,L)).1=outward w*u i :=
    (signed_distance w (arcPoint T (canonicalDatum ρ) φ w d r h L S i t)).symm
  have ab : |outward w*u i|<3*U.δ := by
    rw [abs_mul,show |outward w|=1 by cases w <;> norm_num [outward],one_mul,abs_of_pos (pos i hi)]
    linarith only [upper i (by omega),δp]
  have curveD : HasDerivAt φ (2*(outward w*u i)) (outward w*u i) := by
    have e : φ=ᶠ[𝓝 (outward w*u i)] fun x=>x^2 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ab] with x hx using curve x hx.le
    simpa using ((hasDerivAt_id (outward w*u i)).pow 2).congr_of_eventuallyEq e
  have ac : 3*U.δ/4<a L := by linarith only [arc.range.1,mul_pos hp (sq_pos_of_pos rp)]
  have slope := dividedSlope_bound rp ac ht arc.arc (show i≤N L+1 by omega) chart
    (reg L hl i (by omega) t ht) (x ▸ curveD.differentiableAt)
  unfold dividedSlope at slope
  change |(A (1,0)-deriv φ (outward w*u i)*outward w)/r^2|≤Csection at slope
  rw [curveD.deriv,abs_div,abs_of_pos (sq_pos_of_pos rp),div_le_iff₀ (sq_pos_of_pos rp)] at slope
  change |A (1,0)-2*(outward w*u i)*outward w|≤Csection*r^2 at slope
  have sx : |2*(outward w*u i)*outward w|=2*u i := by
    rw [abs_mul,abs_mul,abs_mul,show |outward w|=1 by cases w <;> norm_num [outward],one_mul,mul_one,
      show |(2:ℝ)|=2 by norm_num,abs_of_pos (pos i hi)]
  have slopeB : |A (1,0)|≤Q := by
    have e := abs_sub_le (A (1,0)) (2*(outward w*u i)*outward w) 0
    rw [sub_zero,sub_zero,sx] at e
    unfold Q retainedPhysicalSlopeBudget
    linarith only [e,slope,upper i (by omega),mul_le_of_le_one_right Csec0 (show r^2≤1 from pow_le_one₀ rp.le r1),δp]
  have hB : |A (deriv ζ L,1)|≤Q*(Kmesh*r*u i)+Cdet*r^3 := by
    have e : ((deriv ζ L,1):Plane)=deriv ζ L • ((1,0):Plane)+(0,1) := by ext <;> simp
    rw [e,map_add,map_smul,smul_eq_mul]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    have b := mul_le_mul mb slopeB (abs_nonneg _) (mul_nonneg (mul_nonneg Km0 rp.le) (pos i hi).le)
    nlinarith only [b,heightL]
  have pVel : ‖deriv p L‖≤Nvel*r^2*(1+(p L).1/r) := by
    rw [pd.deriv,pAt]
    change ‖((deriv ζ L,A (deriv ζ L,1)):Plane)‖≤Nvel*r^2*(1+u i/r)
    apply norm_prod_le_iff.mpr
    have r3 : r^3≤r^2 := by nlinarith only [mul_le_mul_of_nonneg_left r1 (sq_nonneg r)]
    have eq : Nvel*r^2*(1+u i/r)=Nvel*r^2+Nvel*r*u i := by field_simp [rp.ne']
    have nv : Nvel=(1+Q)*Kmesh+Cdet := rfl
    rw [eq,nv]
    have ru0 : 0≤r*u i := mul_nonneg rp.le (pos i hi).le
    have e : 0≤((1+Q)*Kmesh+Cdet)*r^2 := mul_nonneg (nv ▸ Nv0) (sq_nonneg r)
    refine ⟨?_,?_⟩
    · apply mb.trans
      nlinarith only [mul_nonneg (mul_nonneg Q0 Km0) ru0,mul_nonneg Cd0 ru0,e]
    · apply hB.trans
      nlinarith only [mul_le_mul_of_nonneg_left r3 Cd0,mul_nonneg Km0 ru0,mul_nonneg Cd0 ru0,
        mul_nonneg (mul_nonneg Q0 Km0) (sq_nonneg r),mul_nonneg Km0 (sq_nonneg r)]
  have pGerm : ∀ᶠ l in 𝓝[I] L,((p l).1,l)∈comparatorRectangle U := by
    have lo := continuousAt_const.eventually_lt pD.continuousAt.fst (show 0<(p L).1 by rw [pAt]; exact pos i hi)
    have up := pD.continuousAt.fst.eventually_lt continuousAt_const (show (p L).1<U.δ by rw [pAt]; exact upper i (by omega))
    filter_upwards [self_mem_nhdsWithin,lo.filter_mono nhdsWithin_le_nhds,up.filter_mono nhdsWithin_le_nhds] with l hl low hi
    exact ⟨⟨low.le,hi.le⟩,hl⟩
  have step (l : ℝ) : y l=cell T (canonicalDatum ρ) w d (r^2) h (p l,l) :=
    image_succ i (g.phase ((q j b).1,l),l)
  exact ⟨edge,moving_aligned_finite_recurrence valid rp r1 hp h1 C270 Cj0 Cl0 Km0 Kf0 Nv0 small
    data.geometry data.parameterColumn data.cells jets data.inverse edge pD pMotion pVel pGerm step⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
