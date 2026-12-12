module
public import RKPilot.GeneralTableau.MatchedCommonBridgeCollarGerm
import all RKPilot.GeneralTableau.BridgeGlueGerm
import all RKPilot.GeneralTableau.BridgeGlueOrder
import all RKPilot.GeneralTableau.ActualZeroSection

/-! R21. The actual R20 ordered stack has unique full-point
readings on its entire covered interval. Keep those readings
and the literal, already defined gluedHeight cutoff at δ/2. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing BridgeDetuning ActualDetuningReadback
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

variable {ρ : Radii} {n : ℕ} {T : Table n} {φ : ℝ→ℝ} {U : Uniform} {w : Wing}
  {d r h K C Csection η : ℝ} {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane}

/-- The chosen R20 stack, with its actual inverse launch,
entry chains and R19 retention at every one of its phases. -/
structure SameCompletedArc {ρ : Radii} {n : ℕ} (T : Table n) (φ : ℝ→ℝ) (U : Uniform)
    (w : Wing) (d r h K C Csection L : ℝ) (P : State→State) (S : Plane→ℝ) (σ : Plane→Plane)
    (a : ℝ) (N : ℕ) : Prop where
  range : a∈Icc (3*U.δ/4+h*r^2/8) (3*U.δ/4+3*(h*r^2))
  inverseLaunch : a=completedOutwardRadius σ w L (3*U.δ/4)
  endpoint : completedInwardRadius P S w L a=3*U.δ/4
  jets : JetTube T (canonicalDatum ρ) φ U w d r h L K C
  positiveLength : 0<N
  arc : SectionArc T (canonicalDatum ρ) φ U w d r h L Csection S a N
  retained : ∀ t∈Icc (3*U.δ/4) a, ∃ M, N≤M ∧
    Retained T (canonicalDatum ρ) φ U w d r h L K (collarGraphPoint φ (r^2) S (base w L t)) M
  entries : ∀ t∈Icc (3*U.δ/4) a,
    ∃ M : ℕ, let u := fun i=>(completedOutwardRadius σ w L)^[i] t
    let p := fun s=>collarGraphPoint φ (r^2) S (base w L s)
    (base w L (u M)).1∈collarFirstEntry U w r h ∧
    2*U.δ<u (M+1) ∧
    (∀ i≤M, u i∈Icc (U.δ/2) (2*U.δ)) ∧
    orbit T (canonicalDatum ρ) d r h L w (p (u M)) M=p t ∧
    (∀ i<M, ∀ y,
      branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*L)) U.stageRegion w.sign h (p (u (i+1))) y ↔
        y=p (u i)) ∧
    ∀ i≤N+1, orbit T (canonicalDatum ρ) d r h L w (p (u M)) (M+i)=
      arcPoint T (canonicalDatum ρ) φ w d r h L S i t

theorem same_completed_arc_family (rp : 0<r)
    (left : Function.LeftInverse σ (numericalGraphBase P S))
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (frozen : ∀ z,(numericalGraphBase P S z).2=z.2)
    (bridgeData : SameCompletedBridgeData (ρ:=ρ) T φ U w d r h K P S σ)
    (sectionData : SameCompletedSectionData (ρ:=ρ) T φ U w d r h K C Csection P S σ) :
    ∃ (a : ℝ→ℝ) (N : ℝ→ℕ), ∀ L∈Icc U.Llo U.Lhi,
      SameCompletedArc (ρ:=ρ) T φ U w d r h K C Csection L P S σ (a L) (N L) := by
  classical
  have selection (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) : ∃ a N,
      SameCompletedArc (ρ:=ρ) T φ U w d r h K C Csection L P S σ a N := by
    obtain ⟨a,range,inv,ea,jets,N,Np,arc,entries⟩ := sectionData L hl
    obtain ⟨b,band,eb,seam,old⟩ := bridgeData L hl
    have li := (actual_radial_inverse (w:=w) (L:=L) left right frozen).1
    have same : b=a := by
      have e := congrArg (completedOutwardRadius σ w L) (eb.trans ea.symm)
      rw [li,li] at e; exact e
    subst b
    refine ⟨a,N,range,inv,ea,jets,Np,arc,?_,entries⟩
    intro t ht
    obtain ⟨Q,first,exit,inside,chain,edges,M,Mp,kept,last,concat⟩ := old t ht
    have live : N≤M := by
      by_contra! bad
      exact (not_lt_of_ge kept.crossing.2) (div_pos (arc.positive (M+1) (by omega) t ht) rp)
    exact ⟨M,live,kept⟩
  choose a N cert using selection
  refine ⟨fun l=>if hl:l∈Icc U.Llo U.Lhi then a l hl else 0,
    fun l=>if hl:l∈Icc U.Llo U.Lhi then N l hl else 0,?_⟩
  intro l hl
  simpa [hl] using cert l hl

variable {a : ℝ→ℝ} {N : ℝ→ℕ} {L : ℝ}

theorem same_completed_stack (rp : 0<r) (hp : 0<h)
    (g : SameCompletedArc (ρ:=ρ) T φ U w d r h K C Csection L P S σ (a L) (N L)) :
    ArcStack (fun i t=>phaseImage T (canonicalDatum ρ) φ w d r h S i (t,L)) (3*U.δ/4) (a L) (N L) where
  length := (by linarith only [g.range.1,mul_pos hp (sq_pos_of_pos rp)])
  ordered i hi t ht s hs ts := (div_lt_div_iff_of_pos_right rp).mp (g.arc.ordered i hi ht hs ts)
  seam i hi := congrArg (fun p : Plane=>(radius w p,p.2)) (g.arc.seam i hi)

/-- Cover every nonnegative target up to the outer endpoint using
only the R20 differentiable spatial projection (the final cell
already has its literal interval coverage). No detuning jet assumed. -/
theorem same_completed_stack_cover (rp : 0<r) (hp : 0<h)
    (g : SameCompletedArc (ρ:=ρ) T φ U w d r h K C Csection L P S σ (a L) (N L)) :
    ∀ u∈Icc 0 (a L), ∃ i≤N L+1, ∃ t∈Icc (3*U.δ/4) (a L),
      radius w (arcPoint T (canonicalDatum ρ) φ w d r h L S i t)=u := by
  let lo := 3*U.δ/4
  let x := fun i t=>radius w (arcPoint T (canonicalDatum ρ) φ w d r h L S i t)
  have la := (same_completed_stack rp hp g).length.le
  have reads (i : ℕ) (hi : i≤N L+1) (u : ℝ) (hu : u∈Icc (x i lo) (x i (a L))) :
      ∃ t∈Icc lo (a L), x i t=u := by
    by_cases early : i≤N L
    · have cont : ContinuousOn (x i) (Icc lo (a L)) := by
        intro t ht
        have d := (g.arc.distortion i early t ht).1
        change 0<deriv (x i) t at d
        exact (differentiableAt_of_deriv_ne_zero d.ne').continuousAt.continuousWithinAt
      exact intermediate_value_Icc la cont hu
    · have last : i=N L+1 := by omega
      subst i
      have cover := g.arc.cover.1
      change (fun t=>x (N L+1) t/r) '' Icc lo (a L)=Icc (x (N L+1) lo/r) (x (N L+1) (a L)/r) at cover
      have h : u/r∈(fun t=>x (N L+1) t/r) '' Icc lo (a L) := by
        rw [cover]
        exact ⟨div_le_div_of_nonneg_right hu.1 rp.le,div_le_div_of_nonneg_right hu.2 rp.le⟩
      obtain ⟨t,ht,eq⟩ := h
      change x (N L+1) t/r=u/r at eq
      exact ⟨t,ht,by field_simp [rp.ne'] at eq; exact eq⟩
  have cover (j : ℕ) (hj : j≤N L+1) :
      ∀ u∈Icc (x j lo) (a L), ∃ i≤j, ∃ t∈Icc lo (a L), x i t=u := by
    induction j with
    | zero =>
      intro u hu
      have initial : x 0 (a L)=a L := radius_base w L _
      exact ⟨0,le_rfl,reads 0 hj u ⟨hu.1,by rw [initial]; exact hu.2⟩⟩
    | succ j ih =>
      intro u hu
      by_cases high : x j lo≤u
      · obtain ⟨i,hi,t,ht,eq⟩ := ih (by omega) u ⟨high,hu.2⟩
        exact ⟨i,by omega,t,ht,eq⟩
      · have seam : x (j+1) (a L)=x j lo := congrArg (radius w) (g.arc.seam j (by omega))
        exact ⟨j+1,le_rfl,reads _ hj u ⟨hu.1,by rw [seam]; exact le_of_not_ge high⟩⟩
  have low := g.arc.cover.2.1
  change x (N L+1) lo/r≤0 at low
  intro u hu
  have b : x (N L+1) lo≤0 := by simpa using (div_le_iff₀ rp).mp low
  exact cover (N L+1) le_rfl u ⟨b.trans hu.1,hu.2⟩

theorem same_completed_stack_reading_unique (rp : 0<r) (hp : 0<h)
    (g : SameCompletedArc (ρ:=ρ) T φ U w d r h K C Csection L P S σ (a L) (N L))
    {u v v' : ℝ}
    (read : ArcReading T (canonicalDatum ρ) φ U w d r h S a N (u,L) v)
    (read' : ArcReading T (canonicalDatum ρ) φ U w d r h S a N (u,L) v') :
    v=v' := by
  obtain ⟨i,hi,t,ht,eq⟩ := read
  obtain ⟨j,hj,s,hs,eq'⟩ := read'
  have same := (same_completed_stack rp hp g).fibre hi hj ht hs
    ((congrArg Prod.fst eq).trans (congrArg Prod.fst eq').symm)
  exact congrArg Prod.snd (eq.symm.trans (same.trans eq'))

theorem same_completed_retained_eq (rp : 0<r) (hp : 0<h)
    (g : SameCompletedArc (ρ:=ρ) T φ U w d r h K C Csection L P S σ (a L) (N L))
    {u v : ℝ} (read : ArcReading T (canonicalDatum ρ) φ U w d r h S a N (u,L) v) :
    retainedHeight T (canonicalDatum ρ) φ U w d r h S a N (u,L)=v := by
  have ex : ∃ v, ArcReading T (canonicalDatum ρ) φ U w d r h S a N (u,L) v := ⟨v,read⟩
  rw [retainedHeight,dite_eq_left ex]
  exact same_completed_stack_reading_unique rp hp g ex.choose_spec read

/-- Every retained image in the original collar and its inner
agreement margin is literally a point on the R20 fixed graph. -/
theorem same_completed_stack_overlap (rp : 0<r) (hp : 0<h)
    (δp : 0<U.δ) (room : 3*(h*r^2)≤U.δ/8)
    (g : SameCompletedArc (ρ:=ρ) T φ U w d r h K C Csection L P S σ (a L) (N L))
    (collarLaw : SameCompletedCollarBand (ρ:=ρ) T φ U w d r h η P S)
    (hl : L∈Icc U.Llo U.Lhi) {t : ℝ} (ht : t∈Icc (3*U.δ/4) (a L))
    {i : ℕ} (hi : i≤N L+1) (outer : U.δ/2-η≤radius w (arcPoint T (canonicalDatum ρ) φ w d r h L S i t)) :
    let p := arcPoint T (canonicalDatum ρ) φ w d r h L S i t
    p=collarGraphPoint φ (r^2) S (base w L (radius w p)) := by
  let p := fun i=>arcPoint T (canonicalDatum ρ) φ w d r h L S i t
  let u := fun j=>radius w (p j)
  let pt := fun v=>collarGraphPoint φ (r^2) S (base w L v)
  have st := same_completed_stack rp hp g
  have start : u 0=t := radius_base w L t
  have band (j : ℕ) (hj : j ≤ i) : u j∈Icc (U.δ/2-η) (2*U.δ) := by
    refine ⟨outer.trans (st.earlier hj hi ht),?_⟩
    have b := st.earlier (i:=0) (j:=j) (by omega) (hj.trans hi) ht
    change u j≤u 0 at b
    rw [start] at b
    linarith only [b,ht.2,g.range.2,room,δp]
  have step (j : ℕ) : p (j+1)=advance T (canonicalDatum ρ) d (r^2) h L w (p j) := Function.iterate_succ_apply' ..
  have all (j : ℕ) (hj : j ≤ i) : p j=pt (u j) := by
    induction j with
    | zero => rw [start]; rfl
    | succ j ih =>
      have law := (collarLaw L hl (u j) (band j (by omega))).2.2.1
      have eq : p (j+1)=pt (completedInwardRadius P S w L (u j)) := by
        rw [step,ih (by omega)]
        exact law
      have rad : u (j+1)=completedInwardRadius P S w L (u j) :=
        (congrArg (radius w) eq).trans (radius_base w L _)
      rw [rad]
      exact eq
  exact all i le_rfl

/-- The exact original glued height reads every actual image,
including images in the collar overlap. -/
theorem same_completed_glued_point (rp : 0<r) (hp : 0<h) (δp : 0<U.δ)
    (η0 : 0≤η) (room : 3*(h*r^2)≤U.δ/8)
    (g : SameCompletedArc (ρ:=ρ) T φ U w d r h K C Csection L P S σ (a L) (N L))
    (collarLaw : SameCompletedCollarBand (ρ:=ρ) T φ U w d r h η P S)
    (hl : L∈Icc U.Llo U.Lhi) {i : ℕ} (hi : i≤N L+1) {t : ℝ} (ht : t∈Icc (3*U.δ/4) (a L)) :
    let p := arcPoint T (canonicalDatum ρ) φ w d r h L S i t
    p=(outward w*radius w p,gluedHeight T (canonicalDatum ρ) φ U w d r h S a N (radius w p,L)) := by
  let p := arcPoint T (canonicalDatum ρ) φ w d r h L S i t
  let u := radius w p
  refine Prod.ext ?_ ?_
  · change p.1=outward w*radius w p
    cases w <;> simp [outward,OverlapOrbit.radius]
  · change p.2=gluedHeight T (canonicalDatum ρ) φ U w d r h S a N (u,L)
    unfold gluedHeight
    split_ifs with inner
    · exact (same_completed_retained_eq rp hp g ⟨i,hi,t,ht,rfl⟩).symm
    · have eq := same_completed_stack_overlap rp hp δp room g collarLaw hl ht hi (by
        change U.δ/2-η≤u
        linarith only [le_of_not_gt inner,η0])
      exact congrArg Prod.snd eq

/-- Exact extended agreement of the actual glued height with S,
not just equality forced by the definition above the cutoff. -/
theorem same_completed_glued_inner_margin (rp : 0<r) (hp : 0<h) (δp : 0<U.δ)
    (ηδ : η≤U.δ/8) (room : 3*(h*r^2)≤U.δ/8)
    (g : SameCompletedArc (ρ:=ρ) T φ U w d r h K C Csection L P S σ (a L) (N L))
    (collarLaw : SameCompletedCollarBand (ρ:=ρ) T φ U w d r h η P S)
    (hl : L∈Icc U.Llo U.Lhi) {u : ℝ} (hu : u∈Icc (U.δ/2-η) (2*U.δ)) :
    gluedHeight T (canonicalDatum ρ) φ U w d r h S a N (u,L)=collarHeight φ w r S (u,L) := by
  unfold gluedHeight
  split_ifs with inner
  · obtain ⟨i,hi,t,ht,hit⟩ := same_completed_stack_cover rp hp g u
      ⟨by linarith only [hu.1,ηδ,δp],by linarith only [inner,g.range.1,mul_pos hp (sq_pos_of_pos rp),δp]⟩
    let p := arcPoint T (canonicalDatum ρ) φ w d r h L S i t
    have read : ArcReading T (canonicalDatum ρ) φ U w d r h S a N (u,L) p.2 :=
      ⟨i,hi,t,ht,Prod.ext hit rfl⟩
    rw [same_completed_retained_eq rp hp g read]
    have eq := same_completed_stack_overlap rp hp δp room g collarLaw hl ht hi (hit.symm ▸ hu.1)
    change p=collarGraphPoint φ (r^2) S (base w L (radius w p)) at eq
    rw [show radius w p=u from hit] at eq
    exact congrArg Prod.snd eq
  · rfl

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
