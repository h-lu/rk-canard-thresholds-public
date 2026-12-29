module
public import RKPilot.GeneralTableau.MatchedCommonBridgeContainment
import all RKPilot.GeneralTableau.ActualGluedWing
import all RKPilot.GeneralTableau.AdmissionBridgeFlowStep

/-! Exactly the value and physical branch clauses of StatementA,
for the same R20 graph and original glued-height construction.
High mixed jets and split-root matching are deliberately separate. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing BridgeDetuning ActualDetuningReadback
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

/-- All the physical branch clauses of mapOK on a given wing;
there is no hidden high-jet premise or conclusion here. -/
def WingMapValueLaws {ρ : Radii} {n : ℕ} (U : Uniform) (J : Data ρ)
    (T : Table n) (r h : ℝ) (w : Wing) (G : Graph) : Prop :=
  let I := collar U.δ w ∪ bridge U.δ w
  ∀ x ∈ I, ∀ L ∈ Icc U.Llo U.Lhi,
    let z := fun v => (v,G v L)
    let field := vector J (r^2) (r^2*L)
    let step := branch T field U.stageRegion 1 h
    let back := branch (inverseTable T) field U.stageRegion (-1) h
    (∃! out, step (z x) out) ∧ (∃! pre, back (z x) pre) ∧
    (∀ out, step (z x) out → U.driftLo*h*r^2 ≤ out.1-x ∧ out.1-x ≤ U.driftHi*h*r^2 ∧
      (out.1 ∈ I → out = z out.1)) ∧
    (∀ pre, back (z x) pre → pre.1 ∈ I → pre = z pre.1)

def sameGluedGraph {ρ : Radii} {n : ℕ} (T : Table n) (φ : ℝ→ℝ)
    (U : Uniform) (w : Wing) (d r h : ℝ) (S : Plane→ℝ) (a : ℝ→ℝ) (N : ℝ→ℕ) : Graph :=
  fun x L=>gluedHeight T (canonicalDatum ρ) φ U w d r h S a N (outward w*x,L)

structure SameCompletedWingAdmission {ρ : Radii} {n : ℕ} (T : Table n) (φ : ℝ→ℝ)
    (U : Uniform) (w : Wing) (d r h η K C Csection : ℝ)
    (P : State→State) (S : Plane→ℝ) (σ : Plane→Plane) (a : ℝ→ℝ) (N : ℝ→ℕ) : Prop where
  arcs : ∀ L∈Icc U.Llo U.Lhi, SameCompletedArc (ρ:=ρ) T φ U w d r h K C Csection L P S σ (a L) (N L)
  collarLaw : SameCompletedCollarBand (ρ:=ρ) T φ U w d r h η P S
  innerAgreement : ∀ L∈Icc U.Llo U.Lhi, ∀ u∈Icc (U.δ/2-η) (2*U.δ),
    gluedHeight T (canonicalDatum ρ) φ U w d r h S a N (u,L)=collarHeight φ w r S (u,L)
  overlap : ∀ x∈collar U.δ w∩bridge U.δ w, ∀ L∈Icc U.Llo U.Lhi,
    sameGluedGraph (ρ:=ρ) T φ U w d r h S a N x L=φ x+r^2*S (x,L)
  overlapGerm : ∀ z∈(collar U.δ w∩bridge U.δ w)×ˢ Icc U.Llo U.Lhi,
    Function.uncurry (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N)
      =ᶠ[𝓝[((collar U.δ w∪bridge U.δ w)×ˢ Icc U.Llo U.Lhi)] z] fun b=>φ b.1+r^2*S b
  room : ∀ x∈collar U.δ w∪bridge U.δ w, ∀ L∈Icc U.Llo U.Lhi,
    (x,sameGluedGraph (ρ:=ρ) T φ U w d r h S a N x L)∈U.graphRegion
  mapLaw : WingMapValueLaws U (canonicalDatum ρ) T r h w (sameGluedGraph (ρ:=ρ) T φ U w d r h S a N)

/-- Assemble the value-level glued wing for the exact R20 graph.
The two endpoint tests use actual signed RK drift and the base
secant, rather than assuming a physical step outside the collar. -/
theorem same_completed_glued_wing_admission {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing} {d r h η K C Csection D F ℓ : ℝ}
    {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane}
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (r1 : r≤1) (h1 : h≤1)
    (ηp : 0<η) (ηδ : η≤U.δ/8) (K0 : 0≤K) (F0 : 0≤F) (D0 : 0≤D) (C0 : 0≤Csection) (ℓ0 : 0≤ℓ)
    (room : 3*(h*r^2)≤U.δ/8) (small : (K+F)*r≤1/64)
    (smallC : D*h*r^2*max 1 Csection≤1/2) (smallL : D*h*r^2*max 1 ℓ≤1/2)
    (lo : U.driftLo=1/16) (hi : U.driftHi=3) (curve : ∀ x, |x|≤3*U.δ→φ x=x^2)
    (band : CanonicalAdmissionBand (ρ:=ρ) T φ U d r h D F)
    (collarLaw : SameCompletedCollarBand (ρ:=ρ) T φ U w d r h η P S)
    (left : Function.LeftInverse σ (numericalGraphBase P S))
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (frozen : ∀ z,(numericalGraphBase P S z).2=z.2)
    (mono : ∀ L, StrictMono (completedInwardRadius P S w L))
    (slope : ∀ z u, |S z-S u|≤ℓ*‖z-u‖)
    (bridgeData : SameCompletedBridgeData (ρ:=ρ) T φ U w d r h K P S σ)
    (sectionData : SameCompletedSectionData (ρ:=ρ) T φ U w d r h K C Csection P S σ) :
    ∃ a N, SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K C Csection P S σ a N := by
  obtain ⟨a,N,g⟩ := same_completed_arc_family rp left right frozen bridgeData sectionData
  have δp := valid.1
  let G := sameGluedGraph (ρ:=ρ) T φ U w d r h S a N
  let q := sameGluedPoint (ρ:=ρ) T φ U w d r h S a N
  have sign (x : ℝ) : outward w*(outward w*x)=x := by cases w <;> simp [outward]
  have q_eq (L v : ℝ) : q L (outward w*v)=(v,G v L) := Prod.ext (sign v) rfl
  have safe (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) (u : ℝ) (hu : u∈Icc 0 (2*U.δ)) :
      bridgePointSafe φ U r (q L u) :=
    same_completed_glued_room rp hp r1 h1 δp ηp.le K0 F0 room small curve band (g L hl) collarLaw hl hu
  have arcSafe (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) (t : ℝ) (ht : t∈Icc (3*U.δ/4) (a L))
      (i : ℕ) (hi : i≤N L+1) : bridgePointSafe φ U r (arcPoint T (canonicalDatum ρ) φ w d r h L S i t) := by
    have b := same_completed_stack_room rp hp r1 h1 δp K0 F0 room small curve band (g L hl) hl ht i hi
    exact ⟨b.1,b.2.2⟩
  have cont (dir : Wing) (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) (u : ℝ) (hu : u∈Icc 0 (2*U.δ)) :
      let p := advance T (canonicalDatum ρ) d (r^2) h L dir (q L u)
      radius w p∈Icc 0 (2*U.δ) → p=q L (radius w p) := by
    by_cases same : dir=w
    · subst dir
      exact same_completed_inward_containment rp hp δp ηp.le room D0 C0 smallC band (g L hl) collarLaw hl (arcSafe L hl) hu
    · have other : dir=bridgeOpposite w := by cases dir <;> cases w <;> trivial
      subst dir
      obtain ⟨li,ri⟩ := actual_radial_inverse (w:=w) (L:=L) left right frozen
      exact same_completed_outward_containment rp hp δp ηp.le room D0 ℓ0 smallL band (g L hl) collarLaw hl li ri
        (mono L) slope (safe L hl) (arcSafe L hl) hu
  refine ⟨a,N,g,collarLaw,?_,?_,?_,?_,?_⟩
  · intro L hl u hu
    exact same_completed_glued_inner_margin rp hp δp ηδ room (g L hl) collarLaw hl hu
  · intro x hx L hl
    have b : U.δ/2≤outward w*x := by
      cases w <;> have e := hx.1 <;> simp only [collar,mem_Icc,outward,neg_one_mul,one_mul] at e ⊢ <;> linarith only [e.1,e.2]
    change gluedHeight T (canonicalDatum ρ) φ U w d r h S a N (outward w*x,L)=_
    simp [gluedHeight,ite_eq_right (not_lt_of_ge b),collarHeight,base,sign]
  · exact fun z hz=>same_completed_overlap_germ rp hp δp ηp ηδ room g collarLaw hz
  · intro x hx L hl
    have b := (outward_mem_paste δp w).mp hx
    rw [←q_eq]
    exact (safe L hl _ b).2.2
  · intro x hx L hl
    let u := outward w*x
    let V := vector (canonicalDatum ρ) (r^2) (r^2*L)
    let p := q L u
    have hu : u∈Icc 0 (2*U.δ) := (outward_mem_paste δp w).mp hx
    have px : p=(x,G x L) := q_eq L x
    have ps := safe L hl u hu
    have dirs (dir : Wing) (y : Plane) :
        branch (oriented T dir) V U.stageRegion dir.sign h p y ↔
          y=advance T (canonicalDatum ρ) d (r^2) h L dir p :=
      band.branchLaw dir L hl p ps.1 (bridge_center_implies_band ps.2.1) y
    have contained (dir : Wing) (y : Plane) (br : branch (oriented T dir) V U.stageRegion dir.sign h p y)
        (hy : y.1∈collar U.δ w∪bridge U.δ w) : y=(y.1,G y.1 L) := by
      have eq := (dirs dir y).mp br
      have mem : radius w y∈Icc 0 (2*U.δ) := (outward_mem_paste δp w).mp hy
      have ey := cont dir L hl u hu
      change radius w (advance T (canonicalDatum ρ) d (r^2) h L dir p)∈Icc 0 (2*U.δ) →
        advance T (canonicalDatum ρ) d (r^2) h L dir p=q L (radius w (advance T (canonicalDatum ρ) d (r^2) h L dir p)) at ey
      rw [←eq] at ey
      exact (ey mem).trans (q_eq L y.1)
    change (∃! out, branch T V U.stageRegion 1 h (x,G x L) out) ∧
      (∃! pre, branch (inverseTable T) V U.stageRegion (-1) h (x,G x L) pre) ∧
      (∀ out, branch T V U.stageRegion 1 h (x,G x L) out →
        U.driftLo*h*r^2≤out.1-x ∧ out.1-x≤U.driftHi*h*r^2 ∧
          (out.1∈collar U.δ w∪bridge U.δ w→ out=(out.1,G out.1 L))) ∧
      ∀ pre, branch (inverseTable T) V U.stageRegion (-1) h (x,G x L) pre →
        pre.1∈collar U.δ w∪bridge U.δ w→ pre=(pre.1,G pre.1 L)
    rw [←px]
    have fw : ∀ y, branch T V U.stageRegion 1 h p y↔y=advance T (canonicalDatum ρ) d (r^2) h L .attracting p := dirs .attracting
    have bw : ∀ y, branch (inverseTable T) V U.stageRegion (-1) h p y↔y=advance T (canonicalDatum ρ) d (r^2) h L .repelling p := dirs .repelling
    refine ⟨⟨_,(fw _).mpr rfl,fun y hy=>(fw y).mp hy⟩,
      ⟨_,(bw _).mpr rfl,fun y hy=>(bw y).mp hy⟩,?_,?_⟩
    · intro y br
      have eq := (fw _).mp br
      have drift := band.drift .attracting L hl p ps.1 ps.2.1
      change radius .attracting p-radius .attracting (advance T (canonicalDatum ρ) d (r^2) h L .attracting p)∈Icc _ _ at drift
      rw [←eq,←physical_radius_step_sign] at drift
      change 1*(y.1-p.1)∈Icc _ _ at drift
      rw [one_mul,show p.1=x from congrArg Prod.fst px] at drift
      refine ⟨?_,?_,contained .attracting y br⟩
      · rw [lo]; linarith only [drift.1,mul_pos hp (sq_pos_of_pos rp)]
      · rw [hi]; nlinarith only [drift.2]
    · exact fun y br=>contained .repelling y br

/-- The exact non-jet part of the frozen selection admission. -/
def MapValueAdmission {ρ : Radii} {n : ℕ} (U : Uniform) (J : Data ρ)
    (T : Table n) (r h : ℝ) (m : Selection) : Prop :=
  ∀ w,
    (∀ x∈collar U.δ w∩bridge U.δ w, ∀ L∈Icc U.Llo U.Lhi, m.m w x L=m.u w x L) ∧
    (∀ x∈collar U.δ w∪bridge U.δ w, ∀ L∈Icc U.Llo U.Lhi, (x,m.paste U.δ w x L)∈U.graphRegion) ∧
    WingMapValueLaws U J T r h w (m.paste U.δ w)

/-- Put these same two physical wings into the original Selection
type with the original gluedSelection; no new numerical graph is chosen. -/
theorem same_completed_selection_value_admission {ρ : Radii} {n : ℕ} {T : Table n}
    {φ : ℝ→ℝ} {U : Uniform} {d r h η K C Csection : ℝ}
    {P : Wing→State→State} {S : Wing→Plane→ℝ} {σ : Wing→Plane→Plane}
    {a : Wing→ℝ→ℝ} {N : Wing→ℝ→ℕ}
    (wings : ∀ w, SameCompletedWingAdmission (ρ:=ρ) T φ U w d r h η K C Csection (P w) (S w) (σ w) (a w) (N w)) :
    MapValueAdmission U (canonicalDatum ρ) T r h (gluedSelection T (canonicalDatum ρ) φ U d r h S a N) := by
  let m := gluedSelection T (canonicalDatum ρ) φ U d r h S a N
  intro w
  have eq : m.paste U.δ w=sameGluedGraph (ρ:=ρ) T φ U w d r h (S w) (a w) (N w) := by
    funext x L
    exact gluedSelection_paste w x L
  refine ⟨fun x hx L hl=>(wings w).overlap x hx L hl |>.symm,?_,?_⟩
  · rw [eq]
    exact (wings w).room
  · rw [eq]
    exact (wings w).mapLaw

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
