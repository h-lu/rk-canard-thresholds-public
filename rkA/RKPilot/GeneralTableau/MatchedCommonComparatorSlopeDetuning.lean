module
public import RKPilot.GeneralTableau.MatchedCommonFiniteComparatorSecant
import all RKPilot.GeneralTableau.MatchedCommonBridgeStack

/-! R27. The exact moving detuning derivative of the real-flow
comparator's physical slope. This supplies the r² weight needed
in the slope-average part of the differentiated finite multiplier,
without differentiating a slope bound. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def movingComparatorSlopeBudget (U : Uniform) (K Kflow : ℝ) : ℝ :=
  16*(K+1)+256*(1+detuningWidth U)*((18+16*detuningWidth U)*K+Kflow)

set_option maxHeartbeats 2000000 in
/-- The total L derivative of the *actual* slope, at a moving
physical abscissa with order-r² polynomial velocity in the inner
coordinate. The formula and bound hold within the closed detuning
interval, so they apply on the faces as well as in its interior. -/
theorem actual_moving_comparator_slope_derivative {U : Uniform} {f : Selection}
    {w : Wing} {r L K Kflow v : ℝ} {u : ℝ→ℝ}
    (_valid : U.valid) (rp : 0<r) (r1 : r≤1) (K0 : 0≤K) (Kf0 : 0≤Kflow)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3)
    (atL : (u L,L)∈comparatorRectangle U)
    (near : ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L, (u l,l)∈comparatorRectangle U)
    (du : HasDerivWithinAt u v (Icc U.Llo U.Lhi) L)
    (motion : |v|≤K*r^2*(1+u L/r)) :
    let A := comparatorFast f w r (u L,L)
    let Yx := comparatorFlowSlope f w r (u L,L)
    let YL := comparatorFlowDetuning U f w (u L,L)
    let dA := ((2*u L-Yx)*v-YL)/r^2
    let dS := (v-outward w*r^2)/A-(u L-outward w*r^2*L)*dA/A^2
    HasDerivWithinAt (fun l=>comparatorFlowSlope f w r (u l,l)) dS (Icc U.Llo U.Lhi) L ∧
    |dS|≤movingComparatorSlopeBudget U K Kflow*r^2*(1+u L/r)^3 := by
  let I := Icc U.Llo U.Lhi
  let D := comparatorRectangle U
  let s := I∩{l | (u l,l)∈D}
  let A := comparatorFast f w r (u L,L)
  let Yx := comparatorFlowSlope f w r (u L,L)
  let YL := comparatorFlowDetuning U f w (u L,L)
  let dA := ((2*u L-Yx)*v-YL)/r^2
  let dS := (v-outward w*r^2)/A-(u L-outward w*r^2*L)*dA/A^2
  let W := detuningWidth U
  let P := 1+u L/r
  let N := u L-outward w*r^2*L
  let B := (18+16*W)*K+Kflow
  have W0 := detuningWidth_nonneg U
  have B0 : 0≤B := by unfold B W; positivity
  have νp := sq_pos_of_pos rp
  have aLo : 1/16≤A := (geom.fast (u L,L) atL).1
  have ap : 0<A := (by norm_num : (0:ℝ)<1/16).trans_le aLo
  have P1 : 1≤P := by unfold P; have := div_nonneg atL.1.1 rp.le; linarith
  have P0 : 0≤P := zero_le_one.trans P1
  have u0 : 0≤u L := atL.1.1
  have eqU : u L+r=r*P := by unfold P; field_simp [rp.ne']; ring
  have uB : u L≤r*P := by linarith only [eqU,rp]
  have r2r : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have r2B : r^2≤r*P := r2r.trans (by linarith only [eqU,u0])
  have Lb : |L|≤W := by
    unfold W detuningWidth
    exact abs_le.mpr ⟨by linarith only [atL.2.1,neg_abs_le U.Llo,abs_nonneg U.Lhi],
      by linarith only [atL.2.2,le_abs_self U.Lhi,abs_nonneg U.Llo]⟩
  have sign : |outward w|=1 := by cases w <;> norm_num [outward]
  have nB : |N|≤(1+W)*r*P := by
    unfold N
    refine (abs_sub ..).trans ?_
    rw [abs_of_nonneg u0,abs_mul,abs_mul,sign,one_mul,abs_of_nonneg (sq_nonneg r)]
    have e := mul_le_mul r2B Lb (abs_nonneg L) (by positivity : 0≤r*P)
    nlinarith only [uB,e]
  have yxB : |Yx|≤16*(1+W)*r*P := by
    change |N/A|≤_
    rw [abs_div,abs_of_pos ap,div_le_iff₀ ap]
    have a := mul_le_mul_of_nonneg_right aLo (show 0≤16*(1+W)*r*P by positivity)
    linarith only [a,nB]
  have diffB : |2*u L-Yx|≤(18+16*W)*r*P := by
    refine (abs_sub ..).trans ?_
    rw [abs_of_nonneg (by positivity : 0≤2*u L)]
    linarith only [uB,yxB]
  have aB : |dA|≤r*B*P^2 := by
    unfold dA
    rw [abs_div,abs_of_pos νp,div_le_iff₀ νp]
    refine (abs_sub ..).trans ?_
    rw [abs_mul]
    have a := mul_le_mul diffB motion (abs_nonneg v) (by positivity : 0≤(18+16*W)*r*P)
    have b := param (u L,L) atL
    have c : Kflow*r^3≤Kflow*r^3*P^2 := by
      have p2 : 1≤P^2 := by nlinarith only [P1,sq_nonneg (P-1)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left p2 (mul_nonneg Kf0 (pow_nonneg rp.le 3))
    unfold B
    nlinarith only [a,b,c]
  have vB : |v-outward w*r^2|≤(K+1)*r^2*P := by
    refine (abs_sub ..).trans ?_
    rw [abs_mul,sign,one_mul,abs_of_nonneg (sq_nonneg r)]
    nlinarith only [motion,mul_le_mul_of_nonneg_left P1 (sq_nonneg r)]
  have dc : HasDerivWithinAt u v s L := du.mono inter_subset_left
  have di := (hasDerivAt_id' L).hasDerivWithinAt (s:=s)
  have dy := (actual_flow_comparator_joint geom atL).comp_hasDerivWithinAt
    (f:=fun l : ℝ=>(u l,l)) L (dc.prodMk di) (fun l hl=>hl.2)
  have dY : HasDerivWithinAt (fun l=>orientedFlowHeight f w (u l,l)) (Yx*v+YL) s L := by
    rw [comparatorColumns_apply,mul_one] at dy
    exact dy
  have df : HasDerivWithinAt (fun l=>comparatorFast f w r (u l,l)) dA s L := by
    have e := (((dc.pow 2).sub dY).div_const (r^2))
    convert e using 1
    · rfl
    · unfold dA
      ring
  have dn : HasDerivWithinAt (fun l=>u l-outward w*r^2*l) (v-outward w*r^2) s L := by
    have e := dc.sub (di.const_mul (outward w*r^2))
    rw [mul_one] at e
    exact e
  have q := dn.div df ap.ne'
  have deriv : HasDerivWithinAt (fun l=>comparatorFlowSlope f w r (u l,l)) dS s L := by
    convert q using 1
    · rfl
    · unfold dS A
      field_simp [show comparatorFast f w r (u L,L)≠0 from ap.ne']
  have same : s=ᶠ[𝓝 L] I := by
    have e := eventually_nhdsWithin_iff.mp near
    filter_upwards [e] with l hyp
    change (l∈I ∧ (u l,l)∈D) ↔ l∈I
    exact ⟨fun h=>h.1,fun h=>⟨h,hyp h⟩⟩
  refine ⟨deriv.congr_set same,?_⟩
  change |dS|≤_
  have b1 : |(v-outward w*r^2)/A|≤16*(K+1)*r^2*P := by
    rw [abs_div,abs_of_pos ap,div_le_iff₀ ap]
    have e := mul_le_mul_of_nonneg_right aLo (show 0≤16*(K+1)*r^2*P by positivity)
    linarith only [e,vB]
  have b2 : |N*dA/A^2|≤256*(1+W)*B*r^2*P^3 := by
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg A),div_le_iff₀ (sq_pos_of_pos ap)]
    have e := mul_le_mul nB aB (abs_nonneg dA) (show 0≤(1+W)*r*P by positivity)
    have s : (1:ℝ)/256≤A^2 := by nlinarith only [mul_le_mul aLo aLo (by norm_num : 0≤(1:ℝ)/16) ap.le]
    have b := mul_le_mul_of_nonneg_right s (show 0≤256*(1+W)*B*r^2*P^3 by positivity)
    linarith only [e,b]
  have pn : P≤P^3 := by nlinarith only [mul_le_mul_of_nonneg_left (show 1≤P^2 by nlinarith only [P1,sq_nonneg (P-1)]) P0]
  refine (abs_sub ..).trans (add_le_add b1 b2) |>.trans ?_
  have e := mul_le_mul_of_nonneg_left pn (show 0≤16*(K+1)*r^2 by positivity)
  unfold movingComparatorSlopeBudget
  change 16*(K+1)*r^2*P+256*(1+W)*B*r^2*P^3≤(16*(K+1)+256*(1+W)*B)*r^2*P^3
  linarith only [e]


/-- Physical source velocity of the actual aligned comparator,
in the polynomial scale needed for the moving chord. -/
theorem aligned_comparator_source_motion {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h Cl Kmesh L : ℝ}
    {p q : Plane} {target : ℝ→ℝ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1)
    (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target) :
    let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (target l,l)
    let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) (comparatorRectangle U) (ξ L,L)
    let v := (deriv target L-A (0,1))/A (1,0)
    |v|≤(2*Kmesh+2*Cl)*r^2*(1+ξ L/r) := by
  let I := Icc U.Llo U.Lhi
  let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (target l,l)
  let D := comparatorRectangle U
  let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) D (ξ L,L)
  let v := (deriv target L-A (0,1))/A (1,0)
  let K := 2*Kmesh+2*Cl
  have hl : L∈I := edge.targetRoom.2
  have hξ : (ξ L,L)∈D := ⟨⟨edge.source.1.1.le,edge.source.1.2.le⟩,hl⟩
  have dv : HasDerivWithinAt ξ v I L := edge.derivative.1
  have est := edge.derivative.2
  change |derivWithin (fun l=>ξ l/r) I L|≤2*Kmesh*r*(q.1/r)+2*Cl*h*r^2 at est
  rw [(dv.div_const r).derivWithin (uniqueDiffOn_Icc valid.2.1 L hl),abs_div,abs_of_pos rp,div_le_iff₀ rp] at est
  have qle : q.1≤ξ L := by have b := edge.source.2.2.1.1; linarith only [b,mul_pos hp (sq_pos_of_pos rp)]
  have hrr : h*r^3≤r^2 := by
    have r3r2 := mul_le_mul_of_nonneg_left r1 (sq_nonneg r)
    calc
      h*r^3≤r^3 := mul_le_of_le_one_left (pow_nonneg rp.le 3) h1
      _≤r^2 := by nlinarith only [r3r2]
  have prod : (2*Kmesh*r*(q.1/r)+2*Cl*h*r^2)*r =
      2*Kmesh*r*q.1+2*Cl*h*r^3 := by field_simp [rp.ne']
  rw [prod] at est
  have b := mul_le_mul_of_nonneg_left qle (show 0≤2*Kmesh*r by positivity)
  have c := mul_le_mul_of_nonneg_left hrr (show 0≤2*Cl by positivity)
  have x0 : 0≤ξ L := hξ.1.1
  change |v|≤K*r^2*(1+ξ L/r)
  have eq : K*r^2*(1+ξ L/r)=K*r^2+K*r*ξ L := by field_simp [rp.ne']
  rw [eq]
  unfold K
  nlinarith only [est,b,c,mul_nonneg (show 0≤2*Kmesh by positivity) (sq_nonneg r),
      mul_nonneg (show 0≤2*Cl*r by positivity) x0]

/-- On any point of the actual moving two-input chord, the physical
comparator slope has a uniform order-r² total detuning derivative.
The actual numerical endpoint motion is supplied by the R26 inverse mesh;
the comparator endpoint motion is the aligned inverse, not the same
numerical endpoint. -/
theorem actual_aligned_chord_slope_derivative {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {f : Selection} {w : Wing} {d r h Cx Cl Kmesh Kflow L : ℝ}
    {p q : Plane} {target ζ : ℝ→ℝ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1)
    (Cl0 : 0≤Cl) (Km0 : 0≤Kmesh) (Kf0 : 0≤Kflow)
    (geom : ActualFlowComparatorGeometry U f w r)
    (param : ∀ p∈comparatorRectangle U, |comparatorFlowDetuning U f w p|≤Kflow*r^3)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (edge : AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L p q target)
    (atζ : ζ L=p.1)
    (dζ : HasDerivAt ζ (deriv ζ L) L)
    (motionζ : |deriv ζ L|≤Kmesh*r*p.1)
    (nearζ : ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L, (ζ l,l)∈comparatorRectangle U) :
    let I := Icc U.Llo U.Lhi
    let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (target l,l)
    let K := 2*Kmesh+2*Cl
    ∀ s∈Icc (0:ℝ) 1,
      let u := fun l=>(1-s)*ξ l+s*ζ l
      ∃ v, HasDerivWithinAt (fun l=>comparatorFlowSlope f w r (u l,l)) v I L ∧
        |v|≤movingComparatorSlopeBudget U K Kflow*r^2*(1+u L/r)^3 := by
  let I := Icc U.Llo U.Lhi
  let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (target l,l)
  let D := comparatorRectangle U
  let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) D (ξ L,L)
  let v := (deriv target L-A (0,1))/A (1,0)
  let K := 2*Kmesh+2*Cl
  have hl : L∈I := edge.targetRoom.2
  have hξ : (ξ L,L)∈D := ⟨⟨edge.source.1.1.le,edge.source.1.2.le⟩,hl⟩
  have hζ : (ζ L,L)∈D := by rw [atζ]; exact ⟨edge.numericalSource,hl⟩
  have nearξ : ∀ᶠ l in 𝓝[I] L, (ξ l,l)∈D := by
    filter_upwards [edge.targetGerm] with l hl
    have b := (inverse.source (target l,l) hl).1
    exact ⟨⟨b.1.le,b.2.le⟩,hl.2⟩
  have dv : HasDerivWithinAt ξ v I L := edge.derivative.1
  have motionξ : |v|≤K*r^2*(1+ξ L/r) :=
    aligned_comparator_source_motion valid rp r1 hp h1 Cl0 Km0 edge
  have K0 : 0≤K := by unfold K; positivity
  have mζ : |deriv ζ L|≤K*r^2*(1+ζ L/r) := by
    have e : K*r^2*(1+ζ L/r)=K*r^2+K*r*ζ L := by field_simp [rp.ne']
    rw [e,atζ]
    have c := mul_nonneg (show 0≤(K-Kmesh)*r by unfold K; exact mul_nonneg (by linarith only [Km0,Cl0]) rp.le) edge.numericalSource.1
    nlinarith only [motionζ,c,mul_nonneg K0 (sq_nonneg r)]
  dsimp only
  intro s hs
  let u := fun l=>(1-s)*ξ l+s*ζ l
  let u' := (1-s)*v+s*deriv ζ L
  have c1 : 0≤1-s := sub_nonneg.mpr hs.2
  have mix (l : ℝ) (a : (ξ l,l)∈D) (b : (ζ l,l)∈D) : (u l,l)∈D := by
    refine ⟨?_,a.2⟩
    have e := (convex_Icc 0 U.δ) a.1 b.1 c1 hs.1 (by ring)
    exact e
  have near : ∀ᶠ l in 𝓝[I] L, (u l,l)∈D := by
    filter_upwards [nearξ,nearζ] with l a b
    exact mix l a b
  have du : HasDerivWithinAt u u' I L := (dv.const_mul (1-s)).add (dζ.hasDerivWithinAt.const_mul s)
  have m : |u'|≤K*r^2*(1+u L/r) := by
    have a := mul_le_mul_of_nonneg_left motionξ c1
    have b := mul_le_mul_of_nonneg_left mζ hs.1
    unfold u'
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg c1,abs_of_nonneg hs.1]
    calc
      _≤ (1-s)*(K*r^2*(1+ξ L/r))+s*(K*r^2*(1+ζ L/r)) := add_le_add a b
      _=_ := by unfold u; ring
  have e := actual_moving_comparator_slope_derivative valid rp r1 K0 Kf0 geom param (mix L hξ hζ) near du m
  exact ⟨_,e⟩


set_option maxHeartbeats 3000000 in
/-- The moving-chord slope estimate on the very same
center-defined chart of the R27 comparison data. The numerical
abscissa is the retained backward radius; its germ remains
inside the original bridge, and its derivative is the R26 mesh
derivative. The result is pointwise along every averaging
segment, not yet differentiation of the full multiplier. -/
theorem same_completed_center_chord_slope {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing} {d r h C27 Kflow Csection Cpar Kseed Couter η K C : ℝ}
    {f : Selection} {P : State→State} {S V : Plane→ℝ} {σ : Plane→Plane} {a : ℝ→ℝ} {N : ℝ→ℕ}
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1)
    (C270 : 0≤C27) (Kf0 : 0≤Kflow) (Csec0 : 0≤Csection) (Cp0 : 0≤Cpar) (Ks0 : 0≤Kseed)
    (room : 5*(h*r^2)≤U.δ/16)
    (ad : SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K C Csection P S σ a N)
    (data : SameCompletedAlignedFlow (ρ:=ρ) T φ U w d r h C27 Kflow Csection Cpar Kseed f S V Couter a N)
    (reg : ∀ L∈Icc U.Llo U.Lhi, ∀ i≤N L+1, ∀ t∈Icc (3*U.δ/4) (a L),
      ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L)) :
    let I := Icc U.Llo U.Lhi
    let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
    let Cl := C27*(1+Kflow)
    ∀ L∈I, ∃ t∈Icc (3*U.δ/4) (a L),
      (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0 ∧
      let q := phaseImage T (canonicalDatum ρ) φ w d r h S
      ∃ g : TargetChart (q (N L+1)) (t,L),
        (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N 0=ᶠ[𝓝[I] L] fun l=>g.height (0,l)) ∧
        ∀ i<N L+1, ∀ s∈Icc (0:ℝ) 1,
          let ζ := retainedBackwardRadius q g i
          let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (retainedBackwardRadius q g (i+1) l,l)
          let u := fun l=>(1-s)*ξ l+s*ζ l
          ∃ v, HasDerivWithinAt (fun l=>comparatorFlowSlope f w r (u l,l)) v I L ∧
            |v|≤movingComparatorSlopeBudget U (2*Kmesh+2*Cl) Kflow*r^2*(1+u L/r)^3 := by
  let I := Icc U.Llo U.Lhi
  let Kmesh := 8*Cpar*(1+retainedDetuningBudget U.δ Csection Cpar Kseed)*Real.exp (16*Csection*U.δ)
  let Cl := C27*(1+Kflow)
  have δp := valid.1
  have Km0 : 0≤Kmesh := by unfold Kmesh retainedDetuningBudget retainedPhysicalSlopeBudget; positivity
  have Cl0 : 0≤Cl := by unfold Cl; positivity
  dsimp only
  intro L hl
  obtain ⟨t,ht,zero,g,near,_dd,mesh,_launch,edges⟩ := data.center L hl
  refine ⟨t,ht,zero,g,near,?_⟩
  intro i hi
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let b : Plane := (t,L)
  let ζ := retainedBackwardRadius q g i
  have atζ : ζ L=(q i b).1 := retained_backward_radius_at g i
  have rζ := retained_backward_radius_regular g (reg L hl i (by omega) t ht)
  have dζ : HasDerivAt ζ (deriv ζ L) L := by
    change HasDerivAt ζ (deriv ζ b.2) b.2
    rw [rζ.deriv]; exact rζ
  have motionζ : |deriv ζ L|≤Kmesh*r*(q i b).1 := by
    have e := mesh i (by omega)
    change |deriv (fun l=>ζ l/r) L|≤Kmesh*r*((q i b).1/r) at e
    rw [(dζ.div_const r).deriv,abs_div,abs_of_pos rp,div_le_iff₀ rp] at e
    exact e.trans_eq (by field_simp [rp.ne'])
  have arc := ad.arcs L hl
  have pos : 0<(q i b).1 := arc.arc.positive i (by omega) t ht
  have up : (q i b).1<U.δ := by
    have st := same_completed_stack rp hp arc
    have e := st.earlier (i:=0) (j:=i) (Nat.zero_le _) (by omega) ht
    change (q i b).1≤(q 0 b).1 at e
    rw [show (q 0 b).1=t from radius_base w L t] at e
    linarith only [e,ht.2,arc.range.2,room,δp]
  have nearζ : ∀ᶠ l in 𝓝[I] L, (ζ l,l)∈comparatorRectangle U := by
    have low := continuousAt_const.eventually_lt dζ.continuousAt (atζ ▸ pos)
    have high := dζ.continuousAt.eventually_lt continuousAt_const (atζ ▸ up)
    filter_upwards [self_mem_nhdsWithin,low.filter_mono nhdsWithin_le_nhds,high.filter_mono nhdsWithin_le_nhds] with l hl a b
    exact ⟨⟨a.le,b.le⟩,hl⟩
  exact actual_aligned_chord_slope_derivative valid rp r1 hp h1 Cl0 Km0 Kf0
    data.geometry data.parameterColumn data.inverse (edges i hi).1 atζ dζ motionζ nearζ

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
