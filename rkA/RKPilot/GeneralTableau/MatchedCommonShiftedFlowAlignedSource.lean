module
public import RKPilot.GeneralTableau.MatchedCommonShiftedFlowProjection
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import all RKPilot.GeneralTableau.MatchedCommonBridgeStack
import all RKPilot.GeneralTableau.MatchedCommonBridgeDetuningColumns

/-! R27. The actual shifted-flow inverse on the common target
rectangle, including the center and the detuning faces. The
inverse derivative follows from the exact triangular joint
projection and the genuine monotone inverse, not a fixed-phase
or continuous-reference transport substitute. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def comparatorTargetRectangle (U : Uniform) : Set Plane :=
  Icc 0 (7*U.δ/8) ×ˢ Icc U.Llo U.Lhi

def shiftedFlowSource {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (d r h : ℝ) (p : Plane) : ℝ := by
  classical
  exact if e : ∃ u∈Icc 0 U.δ, shiftedFlowBase (ρ:=ρ) T f w d r h (u,p.2)=p.1 then e.choose else 0

def shiftedFlowInverse {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform) (f : Selection)
    (w : Wing) (d r h : ℝ) (p : Plane) : Plane :=
  (shiftedFlowSource (ρ:=ρ) T U f w d r h p,p.2)

def comparatorInverseLinear (A : Plane→L[ℝ] ℝ) : Plane→L[ℝ] Plane :=
  (comparatorColumns (1/A (1,0)) (-(A (0,1))/A (1,0))).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem comparator_inverse_linear {A : Plane→L[ℝ] ℝ} (a : A (1,0)≠0) :
    Function.LeftInverse (comparatorInverseLinear A) (A.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  intro v
  have eq : A v=v.1*A (1,0)+v.2*A (0,1) := by
    conv_lhs => rw [show v=v.1 • ((1,0):Plane)+v.2 • (0,1) by ext <;> simp,map_add,map_smul,map_smul]
    rfl
  refine Prod.ext ?_ rfl
  change (1/A (1,0))*A v+ (-(A (0,1))/A (1,0))*v.2=v.1
  rw [eq]
  field_simp [a]
  ring

structure ActualShiftedFlowInverse {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h Cx Cl : ℝ) : Prop where
  projected : ActualShiftedFlowProjection (ρ:=ρ) T U f w d r h Cx Cl
  source : ∀ p∈comparatorTargetRectangle U,
    let ξ := shiftedFlowSource (ρ:=ρ) T U f w d r h p
    ξ∈Ioo 0 U.δ ∧ shiftedFlowBase (ρ:=ρ) T f w d r h (ξ,p.2)=p.1 ∧
      ξ-p.1∈Icc (h*r^2/64) (5*(h*r^2)) ∧
      ∀ u∈Icc 0 U.δ, shiftedFlowBase (ρ:=ρ) T f w d r h (u,p.2)=p.1 → u=ξ
  continuous : ContinuousOn (shiftedFlowInverse (ρ:=ρ) T U f w d r h) (comparatorTargetRectangle U)
  joint : ∀ p∈comparatorTargetRectangle U,
    let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) (comparatorRectangle U)
      (shiftedFlowInverse (ρ:=ρ) T U f w d r h p)
    HasFDerivWithinAt (shiftedFlowInverse (ρ:=ρ) T U f w d r h) (comparatorInverseLinear A)
      (comparatorTargetRectangle U) p
  margins : ∀ p∈comparatorTargetRectangle U,
    let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) (comparatorRectangle U)
      (shiftedFlowInverse (ρ:=ρ) T U f w d r h p)
    A (1,0)∈Icc (1/2:ℝ) (3/2) ∧ |A (0,1)|≤Cl*h*r^3

set_option maxHeartbeats 3000000 in
/-- A common target in the original zero-to-launch radius range
has a unique actual shifted-flow source strictly inside the
bridge. The inverse is differentiable within the whole original
closed detuning rectangle. -/
theorem actual_shifted_flow_inverse {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h Cx Cl : ℝ}
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (Cl0 : 0≤Cl)
    (small : Cx*h≤1/2) (room : 5*(h*r^2)≤U.δ/16)
    (proj : ActualShiftedFlowProjection (ρ:=ρ) T U f w d r h Cx Cl) :
    ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl := by
  classical
  let I := Icc 0 U.δ
  let J := Icc U.Llo U.Lhi
  let D := comparatorRectangle U
  let E := comparatorTargetRectangle U
  let F := shiftedFlowBase (ρ:=ρ) T f w d r h
  let ξ := shiftedFlowSource (ρ:=ρ) T U f w d r h
  let inv := shiftedFlowInverse (ρ:=ρ) T U f w d r h
  have δp := valid.1
  have scale : 0<h*r^2 := mul_pos hp (sq_pos_of_pos rp)
  have lower (L : ℝ) (hl : L∈J) (u : ℝ) (hu : u∈I) (v : ℝ) (hv : v∈I) :
      |u-v|/2≤|F (u,L)-F (v,L)| := by
    have b := proj.spatialSecant L hl u hu v hv
    dsimp only at b
    have eq : (F (u,L)-u)-(F (v,L)-v)=(F (u,L)-F (v,L))-(u-v) := by ring
    rw [eq] at b
    have tri := abs_sub_le (u-v) (F (u,L)-F (v,L)) 0
    rw [sub_zero,sub_zero,abs_sub_comm (u-v)] at tri
    linarith only [b,tri,mul_le_mul_of_nonneg_right small (abs_nonneg (u-v))]
  have mono (L : ℝ) (hl : L∈J) : StrictMonoOn (fun u=>F (u,L)) I := by
    intro u hu v hv uv
    have a := proj.spatialSecant L hl v hv u hu
    change |(F (v,L)-v)-(F (u,L)-u)|≤_ at a
    rw [abs_of_pos (sub_pos.mpr uv)] at a
    nlinarith only [(abs_le.mp a).1,mul_le_mul_of_nonneg_right small (sub_nonneg.mpr uv.le),sub_pos.mpr uv]
  have spec (p : Plane) (hp : p∈E) :
      ξ p∈Ioo 0 U.δ ∧ F (ξ p,p.2)=p.1 ∧ ξ p-p.1∈Icc (h*r^2/64) (5*(h*r^2)) ∧
      ∀ u∈I,F (u,p.2)=p.1 → u=ξ p := by
    have low := proj.drift (0,p.2) ⟨⟨le_rfl,δp.le⟩,hp.2⟩
    have high := proj.drift (U.δ,p.2) ⟨⟨δp.le,le_rfl⟩,hp.2⟩
    have lo : F (0,p.2)<p.1 := by
      have lo := low.1
      change h*r^2/64≤0-F (0,p.2) at lo
      linarith only [lo,hp.1.1,scale]
    have hi : p.1<F (U.δ,p.2) := by
      have e := high.2
      change U.δ-F (U.δ,p.2)≤5*(h*r^2) at e
      linarith only [e,room,hp.1.2,δp]
    have cont : ContinuousOn (fun u=>F (u,p.2)) I :=
      proj.continuous.comp (continuous_id.prodMk continuous_const).continuousOn (fun u hu=>⟨hu,hp.2⟩)
    have ex : ∃ u∈I,F (u,p.2)=p.1 := intermediate_value_Icc δp.le cont ⟨lo.le,hi.le⟩
    have chosen : ξ p∈I ∧ F (ξ p,p.2)=p.1 := by unfold ξ shiftedFlowSource; rw [dite_eq_left ex]; exact ex.choose_spec
    have pos : 0<ξ p := by
      apply lt_of_le_of_ne chosen.1.1
      intro e; rw [e,chosen.2] at lo; exact lt_irrefl _ lo
    have upper : ξ p<U.δ := by
      apply lt_of_le_of_ne chosen.1.2
      intro e; rw [←e,chosen.2] at hi; exact lt_irrefl _ hi
    have step := proj.drift (ξ p,p.2) ⟨chosen.1,hp.2⟩
    change ξ p-F (ξ p,p.2)∈_ at step
    rw [chosen.2] at step
    exact ⟨⟨pos,upper⟩,chosen.2,step,fun u hu eq=>(mono p.2 hp.2).injOn hu chosen.1 (eq.trans chosen.2.symm)⟩
  have maps : MapsTo inv E D := fun p hp=>⟨⟨(spec p hp).1.1.le,(spec p hp).1.2.le⟩,hp.2⟩
  have li (p : Plane) (hp : p∈E) (q : Plane) (hq : q∈E) :
      |ξ p-ξ q|≤2*(|p.1-q.1|+Cl*h*r^3*|p.2-q.2|) := by
    have bp := maps hp
    have bq := maps hq
    have b := lower p.2 hp.2 (ξ p) bp.1 (ξ q) bq.1
    have d := proj.parameterSecant (ξ q) bq.1 p.2 hp.2 q.2 hq.2
    change |F (ξ q,p.2)-F (ξ q,q.2)|≤_ at d
    rw [(spec p hp).2.1] at b
    rw [(spec q hq).2.1] at d
    have tri := abs_sub_le p.1 q.1 (F (ξ q,p.2))
    rw [abs_sub_comm q.1] at tri
    linarith only [b,d,tri]
  let L : NNReal := ⟨2*(1+Cl*h*r^3),by positivity⟩
  have lips : LipschitzOnWith L ξ E := LipschitzOnWith.of_dist_le_mul (by
    intro p hp q hq
    rw [Real.dist_eq,dist_eq_norm]
    have b := mul_le_mul_of_nonneg_left (norm_snd_le (p-q)) (show 0≤Cl*h*r^3 by positivity)
    have a : |p.1-q.1|≤‖p-q‖ := norm_fst_le (p-q)
    change Cl*h*r^3*|p.2-q.2|≤Cl*h*r^3*‖p-q‖ at b
    exact (li p hp q hq).trans (by change _≤2*(1+Cl*h*r^3)*‖p-q‖; nlinarith only [a,b]))
  have cont : ContinuousOn inv E := lips.continuousOn.prodMk continuousOn_snd
  have margins (p : Plane) (hp : p∈E) :
      let A := fderivWithin ℝ F D (inv p)
      A (1,0)∈Icc (1/2:ℝ) (3/2) ∧ |A (0,1)|≤Cl*h*r^3 := by
    obtain ⟨b,c⟩ := proj.columns (inv p) (maps hp)
    exact ⟨⟨by linarith only [(abs_le.mp b).1,small],by linarith only [(abs_le.mp b).2,small]⟩,c⟩
  refine ⟨proj,spec,cont,?_,margins⟩
  intro p hp
  dsimp only
  let A := fderivWithin ℝ F D (inv p)
  let G := fun z : Plane=>(F z,z.2)
  have hF : HasFDerivWithinAt G (A.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) D (inv p) :=
    (proj.joint (inv p) (maps hp)).prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt
  have left := comparator_inverse_linear (A:=A) (ne_of_gt (lt_of_lt_of_le (by norm_num) (margins p hp).1.1))
  have law : (G ∘ inv)=ᶠ[𝓝[E] p] id := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact Prod.ext (spec q hq).2.1 rfl
  have res := hF.of_comp_of_leftInverse ((cont p hp).tendsto_nhdsWithin maps)
    (hasFDerivWithinAt_id p E) law left hp
  simpa only [ContinuousLinearMap.comp_id] using res

/-- Differentiate the actual comparator inverse along a moving
numerical target, locally within the original detuning interval.
The same target is used in both maps, including at the faces. -/
theorem aligned_comparator_moving_derivative {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {f : Selection} {w : Wing} {d r h Cx Cl L v : ℝ} {t : ℝ→ℝ}
    (hi : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (_hl : L∈Icc U.Llo U.Lhi) (ht : (t L,L)∈comparatorTargetRectangle U)
    (target : HasDerivAt t v L)
    (near : ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L, (t l,l)∈comparatorTargetRectangle U) :
    let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (t l,l)
    let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) (comparatorRectangle U) (ξ L,L)
    HasDerivWithinAt ξ ((v-A (0,1))/A (1,0)) (Icc U.Llo U.Lhi) L ∧
      |(v-A (0,1))/A (1,0)|≤2*(|v|+Cl*h*r^3) := by
  let I := Icc U.Llo U.Lhi
  let D := comparatorRectangle U
  let E := comparatorTargetRectangle U
  let inv := shiftedFlowInverse (ρ:=ρ) T U f w d r h
  let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (t l,l)
  let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) D (ξ L,L)
  let s := I∩{l | (t l,l)∈E}
  have maps : MapsTo (fun l=>(t l,l)) s E := fun l hl=>hl.2
  have lin := (target.prodMk (hasDerivAt_id' L)).hasDerivWithinAt (s:=s)
  have d := (hi.joint (t L,L) ht).comp_hasDerivWithinAt (l:=inv) (f:=fun l : ℝ=>(t l,l)) L lin maps
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt L d
  have a := hi.margins (t L,L) ht
  change A (1,0)∈Icc (1/2:ℝ) (3/2) ∧ |A (0,1)|≤Cl*h*r^3 at a
  have ap : 0<A (1,0) := (by norm_num : (0:ℝ)<1/2).trans_le a.1.1
  have expr : (comparatorInverseLinear A (v,1)).1=(v-A (0,1))/A (1,0) := by
    change (1/A (1,0))*v+(-(A (0,1))/A (1,0))*1=_
    field_simp [ap.ne']; ring
  change HasDerivWithinAt ξ (comparatorInverseLinear A (v,1)).1 s L at dx
  rw [expr] at dx
  have same : s=ᶠ[𝓝 L] I := by
    have e := eventually_nhdsWithin_iff.mp near
    filter_upwards [e] with l hyp
    change (l∈I ∧ (t l,l)∈E) ↔ l∈I
    exact ⟨fun h=>h.1,fun h=>⟨h,hyp h⟩⟩
  refine ⟨dx.congr_set same,?_⟩
  have b := abs_sub v (A (0,1))
  rw [abs_div,abs_of_pos ap,div_le_iff₀ ap]
  have c := mul_le_mul_of_nonneg_left a.1.1 (show 0≤2*(|v|+Cl*h*r^3) from by
    have := (abs_nonneg _).trans a.2; linarith only [this,abs_nonneg v])
  nlinarith only [b,a.2,c]

/-- One actual aligned pair of RK inputs and the moving target
which they share. The numeric points are in physical outward
coordinates, and the comparator source is a genuine inverse
of the shifted-flow graph base, not the numerical source. -/
structure AlignedComparatorEdge {ρ : Radii} {n : ℕ} (T : Table n) (U : Uniform)
    (f : Selection) (w : Wing) (d r h Cl Kmesh L : ℝ)
    (p q : Plane) (target : ℝ→ℝ) : Prop where
  numericalStep : q=cell T (canonicalDatum ρ) w d (r^2) h (p,L)
  numericalRoom : ‖p‖<d/2
  numericalSource : p.1∈Icc 0 U.δ
  targetRoom : (q.1,L)∈comparatorTargetRectangle U
  targetAt : target L=q.1
  targetDerivative : HasDerivAt target (deriv target L) L ∧
    |deriv target L|≤Kmesh*r*q.1
  targetGerm : ∀ᶠ l in 𝓝[Icc U.Llo U.Lhi] L, (target l,l)∈comparatorTargetRectangle U
  source : let ξ := shiftedFlowSource (ρ:=ρ) T U f w d r h (target L,L)
    ξ∈Ioo 0 U.δ ∧ |ξ-p.1|≤5*(h*r^2) ∧
      ξ-q.1∈Icc (h*r^2/64) (5*(h*r^2)) ∧
      ‖shiftedFlowInput T f w r h (ξ,L)‖<d/2 ∧
      shiftedFlowBase (ρ:=ρ) T f w d r h (ξ,L)=q.1 ∧
      ∀ y, branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*L)) U.stageRegion w.sign h
        (frame w (shiftedFlowInput T f w r h (ξ,L))) y ↔
        y=frame w (cell T (canonicalDatum ρ) w d (r^2) h (shiftedFlowInput T f w r h (ξ,L),L))
  derivative : let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (target l,l)
    let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) (comparatorRectangle U) (ξ L,L)
    HasDerivWithinAt ξ ((deriv target L-A (0,1))/A (1,0)) (Icc U.Llo U.Lhi) L ∧
      |derivWithin (fun l=>ξ l/r) (Icc U.Llo U.Lhi) L|≤
        2*Kmesh*r*(q.1/r)+2*Cl*h*r^2

set_option maxHeartbeats 3000000 in
/-- Instantiate the shifted-flow inverse at every actual retained
edge of the *center-defined* R26 chain. All precenter sources
are positive, and the terminal target is exactly zero throughout
its local inverse-phase germ. -/
theorem same_completed_center_aligned_edge {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {f : Selection} {w : Wing}
    {d r h η K C Csection Cx Cl Kmesh Cmap L t : ℝ}
    {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane} {a : ℝ→ℝ} {N : ℝ→ℕ}
    (rp : 0<r) (hp : 0<h) (valid : U.valid) (η0 : 0≤η) (_Kmesh0 : 0≤Kmesh)
    (room : 5*(h*r^2)≤U.δ/16) (graph : U.graphRegion=ball 0 (d/2))
    (ad : SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K C Csection P S σ a N)
    (cells : ComparatorPhysicalCells (ρ:=ρ) T U d r h Cmap)
    (inverse : ActualShiftedFlowInverse (ρ:=ρ) T U f w d r h Cx Cl)
    (hl : L∈Icc U.Llo U.Lhi) (ht : t∈Icc (3*U.δ/4) (a L))
    (zero : (arcPoint T (canonicalDatum ρ) φ w d r h L S (N L+1) t).1=0)
    (reg : ∀ i≤N L+1, ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L))
    (g : TargetChart (phaseImage T (canonicalDatum ρ) φ w d r h S (N L+1)) (t,L))
    (mesh : ∀ i≤N L+1,
      let q := phaseImage T (canonicalDatum ρ) φ w d r h S
      |deriv (fun l=>retainedBackwardRadius q g i l/r) L|≤Kmesh*r*((q i (t,L)).1/r)) :
    ∀ i<N L+1,
      let q := phaseImage T (canonicalDatum ρ) φ w d r h S
      AlignedComparatorEdge (ρ:=ρ) T U f w d r h Cl Kmesh L (q i (t,L)) (q (i+1) (t,L))
        (retainedBackwardRadius q g (i+1)) := by
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let b : Plane := (t,L)
  let j := N L+1
  let u := fun i=>(q i b).1
  let J := Icc U.Llo U.Lhi
  have νp := sq_pos_of_pos rp
  have δp := valid.1
  have smallRoom : 3*(h*r^2)≤U.δ/8 := by linarith only [room,mul_pos hp νp]
  have arc := ad.arcs L hl
  have st := same_completed_stack rp hp arc
  have uz : u j=0 := by change outward w * _=0; rw [zero,mul_zero]
  have upper (i : ℕ) (hi : i≤j) : u i<7*U.δ/8 := by
    have e := st.earlier (i:=0) (j:=i) (Nat.zero_le i) hi ht
    change u i≤u 0 at e
    rw [show u 0=t from radius_base w L t] at e
    linarith only [e,ht.2,arc.range.2,room,δp]
  have pos (i : ℕ) (hi : i<j) : 0<u i := arc.arc.positive i (by dsimp [j] at hi; omega) t ht
  have low (i : ℕ) (hi : i≤j) : 0≤u i := by
    by_cases e : i=j
    · rw [e,uz]
    · exact (pos i (lt_of_le_of_ne hi e)).le
  have source_room (i : ℕ) (hi : i<j) : ‖q i b‖<d/2 := by
    have eq := same_completed_glued_point rp hp δp η0 smallRoom arc ad.collarLaw hl (i:=i) (by omega) ht
    have x : outward w*u i∈bridge U.δ w :=
      comparator_flow_spatial_mem w ⟨(pos i hi).le,(upper i (by omega)).le.trans (by linarith)⟩
    have reach := ad.room (outward w*u i) (Or.inr x) L hl
    let p := arcPoint T (canonicalDatum ρ) φ w d r h L S i t
    have flip : outward w*(outward w*u i)=u i := by cases w <;> simp [outward]
    have same : p=(outward w*u i,sameGluedGraph (ρ:=ρ) T φ U w d r h S a N (outward w*u i) L) := by
      unfold sameGluedGraph; rw [flip]; exact eq
    rw [←same,graph,mem_ball_zero_iff] at reach
    change ‖frame w p‖<d/2
    rw [frame_norm_single]
    exact reach
  obtain ⟨m,live,keep⟩ := arc.retained t ht
  have drift (i : ℕ) (hi : i<j) : u i-u (i+1)∈Icc (h*r^2/8) (3*(h*r^2)) := by
    have e := (keep.edge i (by dsimp [j] at hi; omega)).2
    change u i/r-u (i+1)/r∈Icc _ _ at e
    rw [←sub_div] at e
    obtain ⟨a,b⟩ := e
    exact ⟨by nlinarith only [(le_div_iff₀ rp).mp a],by nlinarith only [(div_le_iff₀ rp).mp b]⟩
  intro i hi
  let target := retainedBackwardRadius q g (i+1)
  let ξ := fun l=>shiftedFlowSource (ρ:=ρ) T U f w d r h (target l,l)
  have atL : target L=u (i+1) := retained_backward_radius_at g _
  have sourceD := retained_backward_radius_regular g (reg (i+1) (by omega))
  have hd : HasDerivAt target (deriv target L) L := by
    change HasDerivAt target (deriv target b.2) b.2
    rw [sourceD.deriv]; exact sourceD
  have mb : |deriv target L|≤Kmesh*r*u (i+1) := by
    have e := mesh (i+1) (by omega)
    change |deriv (fun l=>target l/r) L|≤Kmesh*r*(u (i+1)/r) at e
    rw [(hd.div_const r).deriv,abs_div,abs_of_pos rp,div_le_iff₀ rp] at e
    have eq : Kmesh*r*(u (i+1)/r)*r=Kmesh*r*u (i+1) := by field_simp [rp.ne']
    exact e.trans_eq eq
  have tar : (target L,L)∈comparatorTargetRectangle U := by
    rw [show (target L,L)=(u (i+1),L) from Prod.ext atL rfl]
    exact ⟨⟨low (i+1) (by omega),(upper (i+1) (by omega)).le⟩,hl⟩
  have near : ∀ᶠ l in 𝓝[J] L, (target l,l)∈comparatorTargetRectangle U := by
    have top := hd.continuousAt.eventually_lt continuousAt_const (atL ▸ upper (i+1) (by omega))
    by_cases eq : i+1=j
    · have c : target=ᶠ[𝓝 L] fun _=>0 := by
        rw [show target=retainedBackwardRadius q g j by unfold target; rw [eq]]
        have cn : ContinuousAt (fun l : ℝ=>(u j,l)) L := continuousAt_const.prodMk continuousAt_id
        have ev := cn.tendsto.eventually g.right
        filter_upwards [ev] with l hh
        change (q j (g.phase (u j,l),l)).1= u j at hh
        exact hh.trans uz
      filter_upwards [self_mem_nhdsWithin,top.filter_mono nhdsWithin_le_nhds,c.filter_mono nhdsWithin_le_nhds] with l hl htop hbot
      exact ⟨⟨by rw [hbot],htop.le⟩,hl⟩
    · have bot := continuousAt_const.eventually_lt hd.continuousAt (atL ▸ pos (i+1) (by omega))
      filter_upwards [self_mem_nhdsWithin,top.filter_mono nhdsWithin_le_nhds,bot.filter_mono nhdsWithin_le_nhds] with l hl htop hbot
      exact ⟨⟨hbot.le,htop.le⟩,hl⟩
  have so := inverse.source (target L,L) tar
  change ξ L∈Ioo 0 U.δ ∧ shiftedFlowBase (ρ:=ρ) T f w d r h (ξ L,L)=target L ∧
    ξ L-target L∈Icc (h*r^2/64) (5*(h*r^2)) ∧ _ at so
  have inD : (ξ L,L)∈comparatorRectangle U := ⟨⟨so.1.1.le,so.1.2.le⟩,hl⟩
  have croom := inverse.projected.room (ξ L,L) inD
  have gap : |ξ L-u i|≤5*(h*r^2) := by
    have a := so.2.2.1
    rw [atL] at a
    have b := drift i hi
    exact abs_le.mpr ⟨by linarith only [a.1,b.2,mul_nonneg hp.le (sq_nonneg r)],
      by linarith only [a.2,b.1,mul_nonneg hp.le (sq_nonneg r)]⟩
  have derivResult := aligned_comparator_moving_derivative inverse hl tar hd near
  let A := fderivWithin ℝ (shiftedFlowBase (ρ:=ρ) T f w d r h) (comparatorRectangle U) (ξ L,L)
  let v := (deriv target L-A (0,1))/A (1,0)
  have dd : HasDerivWithinAt ξ v J L := derivResult.1
  have dv : |v|≤2*(Kmesh*r*u (i+1)+Cl*h*r^3) :=
    derivResult.2.trans (by linarith only [mb])
  have rb : |derivWithin (fun l=>ξ l/r) J L|≤2*Kmesh*r*(u (i+1)/r)+2*Cl*h*r^2 := by
    rw [(dd.div_const r).derivWithin (uniqueDiffOn_Icc valid.2.1 L hl),abs_div,abs_of_pos rp,div_le_iff₀ rp]
    exact dv.trans_eq (by field_simp [rp.ne'])
  have tar' : (u (i+1),L)∈comparatorTargetRectangle U := by rw [←atL]; exact tar
  have sd : ξ L-u (i+1)∈Icc (h*r^2/64) (5*(h*r^2)) := by rw [←atL]; exact so.2.2.1
  refine ⟨image_succ i b,source_room i hi,⟨(pos i hi).le,(upper i (by omega)).le.trans (by linarith)⟩,
    tar', atL,⟨hd,mb⟩,near,?_,⟨dd,rb⟩⟩
  dsimp only
  refine ⟨so.1,gap,?_,croom,?_,cells.branchLaw w L hl _ croom.le⟩
  · exact sd
  · exact so.2.1.trans atL

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
