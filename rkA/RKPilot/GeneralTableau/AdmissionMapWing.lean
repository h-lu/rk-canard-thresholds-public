module
public import RKPilot.GeneralTableau.AdmissionMapLastCell
import all RKPilot.GeneralTableau.ActualCollar
import all RKPilot.GeneralTableau.Collar

/-! Both-direction endpoint laws on each whole glued wing. The outer
buffer keeps all contained outer steps on the actual collar. Inner
steps use the exact finite phase images and the inverse tableau.
The last inward step is treated by the ambient secant estimate. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings
open scoped ContDiff Topology
noncomputable section

theorem admitted_graph_half_room {U : Uniform} {φ : ℝ→ℝ} {r cap d : ℝ}
    {Z : Selection} (ad : admittedGraphs U φ r Z 4 cap)
    (graph : U.graphRegion=ball 0 (d/2))
    (w : Wing) {x L : ℝ} (hx : x∈collar U.δ w ∪ bridge U.δ w)
    (hl : L∈Icc U.Llo U.Lhi) : ‖((x,Z.paste U.δ w x L):Plane)‖≤d/2 := by
  have mem := (ad w).2.1 x hx L hl
  rw [graph,mem_ball_zero_iff] at mem
  exact mem.le

variable {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ}
  {U : Uniform} {w : Wing} {d r h A E M W C K Q ℓ B cap Bt Kf : ℝ}
  {S : Wing→Plane→ℝ} {e : Wing→Plane≃ₜ Plane} {a : Wing→ℝ→ℝ}
  {N : Wing→ℝ→ℕ} {y : Wing→ℝ→ℝ}

theorem glued_paste_collar {x L : ℝ} (hx : x∈collar U.δ w) :
    (gluedSelection T J φ U d r h S a N).paste U.δ w x L=φ x+r^2*S w (x,L) := by
  simp [Selection.paste,hx,gluedSelection]

set_option maxHeartbeats 1500000 in
/-- Every input of this very glued selection, on the whole closed
pasted interval, has the two unique continued endpoints. The identity
of a contained endpoint includes all launch, seam and central faces.
The top-drift premise is the strictly positive tube edge estimate
proved from the original analytic field in AdmissionMapRate. -/
theorem HighBridgeSeed.wing_map_branches
    (g : HighBridgeSeed T J φ U w d r h A E M W C K Q ℓ B (S w) (e w) (a w) (N w) (y w))
    (valid : U.valid) (crit : critical J U φ)
    (region : U.stageRegion=ball 0 d) (graph : U.graphRegion=ball 0 (d/2))
    (lo : U.driftLo=1/16) (hi : U.driftHi=1) (rp : 0<r) (hp : 0<h) (cap1 : 1≤cap)
    (ad : admittedGraphs (bridgeAdmissionGeometry U cap) φ r
      (gluedSelection T J φ U d r h S a N) 4 cap)
    {L : ℝ} (hl : L∈Icc U.Llo U.Lhi)
    (box : AdmissionStageBox T (vector J (r^2) (r^2*L)) d h Bt Kf)
    (buffer : h*Bt*Kf≤U.δ/8) (secantSmall : 2*h*Bt*Kf*cap≤1/48)
    (read : ∀ i≤N w L+1, ∀ t∈Icc (3*U.δ/4) (a w L),
      let p := point T J φ w d r h (S w) i (t,L)
      p=(p.1,(gluedSelection T J φ U d r h S a N).paste U.δ w p.1 L))
    (topDrift :
      let top := point T J φ w d r h (S w) (N w L) (3*U.δ/4,L)
      let bottom := point T J φ w d r h (S w) (N w L+1) (3*U.δ/4,L)
      radius w top-radius w bottom∈Icc (h*r^2/8) (9/4*(h*r^2)))
    {x : ℝ} (hx : x∈collar U.δ w ∪ bridge U.δ w) :
    let I := collar U.δ w ∪ bridge U.δ w
    let Z := gluedSelection T J φ U d r h S a N
    let z := fun v => (v,Z.paste U.δ w v L)
    let V := vector J (r^2) (r^2*L)
    let step := branch T V U.stageRegion 1 h
    let back := branch (inverseTable T) V U.stageRegion (-1) h
    (∃! out, step (z x) out) ∧ (∃! pre, back (z x) pre) ∧
    (∀ out, step (z x) out → (1/16)*h*r^2≤out.1-x ∧ out.1-x≤3*h*r^2 ∧
      (out.1∈I → out=z out.1)) ∧
    (∀ pre, back (z x) pre → pre.1∈I → pre=z pre.1) := by
  let I := collar U.δ w ∪ bridge U.δ w
  let Z := gluedSelection T J φ U d r h S a N
  let z := fun v => (v,Z.paste U.δ w v L)
  let V := vector J (r^2) (r^2*L)
  let u := outward w*x
  let loPhase := 3*U.δ/4
  let p := fun i t => point T J φ w d r h (S w) i (t,L)
  let arc := g.family.arc L hl
  have room {v : ℝ} (hv : v∈I) : ‖z v‖≤d/2 :=
    admitted_graph_half_room ad graph w hv hl
  have rz : radius w (z x)=u := rfl
  have uRange : u∈Icc 0 (2*U.δ) := (outward_mem_paste valid.1 w).mp hx
  have δp := valid.1
  have hν := mul_pos hp (sq_pos_of_pos rp)
  have sig : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have inBox := box.orient w
  have outBox := inBox.inverse
  change (∃! out, branch T V U.stageRegion 1 h (z x) out) ∧
    (∃! pre, branch (inverseTable T) V U.stageRegion (-1) h (z x) pre) ∧
    (∀ out, branch T V U.stageRegion 1 h (z x) out →
      (1/16)*h*r^2≤out.1-x ∧ out.1-x≤3*h*r^2 ∧ (out.1∈I → out=z out.1)) ∧
    (∀ pre, branch (inverseTable T) V U.stageRegion (-1) h (z x) pre → pre.1∈I → pre=z pre.1)
  rw [region]
  refine ⟨box.endpoint (room hx) (by norm_num),box.inverse.endpoint (room hx) (by norm_num),?_⟩
  by_cases outer : loPhase≤u
  · change 3*U.δ/4≤u at outer
    have xc : x∈collar U.δ w :=
      (collar_radius_iff w).mpr ⟨by change U.δ/2≤u; linarith only [outer,δp],uRange.2⟩
    have onCollar {v : ℝ} (hv : v∈collar U.δ w) :
        z v=collarGraphPoint φ (r^2) (S w) (v,L) :=
      Prod.ext rfl (glued_paste_collar hv)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,c⟩ := g.collarChoice
    let q : Plane := (x,L)
    let f := forwardCollarBase w (e w)
    have placed : q∈collar U.δ w ×ˢ Icc U.Llo U.Lhi := ⟨xc,hl⟩
    have laws := c.location.physical_branches placed
    have drift := c.drift q placed
    change U.driftLo*h*r^2≤(f q).1-x ∧ (f q).1-x≤U.driftHi*h*r^2 at drift
    have destCollar (v : Plane) (travel : ‖v-z x‖≤h*Bt*Kf) (hv : v.1∈I) :
        v.1∈collar U.δ w := by
      have range := (outward_mem_paste valid.1 w).mp hv
      have dist : |radius w v-u|≤h*Bt*Kf := by
        rw [← rz,radius_dist]
        exact (norm_fst_le (v-z x)).trans travel
      exact (collar_radius_iff w).mpr
        ⟨by change U.δ/2≤radius w v; linarith only [outer,(abs_le.mp dist).1,buffer,δp],range.2⟩
    have collarRead (v : Plane) (det : v.2=L) (hv : v.1∈collar U.δ w) :
        collarGraphPoint φ (r^2) (S w) v=z v.1 := by
      rw [onCollar hv,show v=(v.1,L) from Prod.ext rfl det]
    constructor
    · intro out br
      have br' : branch T V U.stageRegion 1 h (collarGraphPoint φ (r^2) (S w) q) out := by
        rw [region,← onCollar xc]
        exact br
      have eq := (laws.2.2.2.2.1 out).mp br'
      have ab := congrArg Prod.fst eq
      change out.1=(f q).1 at ab
      refine ⟨?_,?_,?_⟩
      · rw [ab,← lo]
        exact drift.1
      · rw [ab]
        rw [hi,one_mul] at drift
        nlinarith only [drift.2,hν]
      · intro hv
        have dc := destCollar out (box.travel (room hx) (by norm_num) br) hv
        have bc : (f q).1∈collar U.δ w := ab ▸ dc
        exact eq.trans ((collarRead (f q) laws.2.2.1 bc).trans (congrArg z ab.symm))
    · intro pre br hv
      have br' : branch (inverseTable T) V U.stageRegion (-1) h
          (collarGraphPoint φ (r^2) (S w) q) pre := by
        rw [region,← onCollar xc]
        exact br
      have eq := (laws.2.2.2.2.2 pre).mp br'
      have ab := congrArg Prod.fst eq
      change pre.1=(f.symm q).1 at ab
      have dc := destCollar pre (box.inverse.travel (room hx) (by norm_num) br) hv
      have bc : (f.symm q).1∈collar U.δ w := ab ▸ dc
      exact eq.trans ((collarRead (f.symm q) laws.2.2.2.1 bc).trans (congrArg z ab.symm))
  · have inner : u<3*U.δ/4 := lt_of_not_ge outer
    have xb : x∈bridge U.δ w :=
      (bridge_radius_iff w).mpr ⟨uRange.1,by change u≤U.δ; linarith only [inner,δp]⟩
    obtain ⟨i,ii,t,ht,hit⟩ := g.closed_target_cover valid crit rp hl
      ⟨uRange.1,inner.le.trans (g.family.length_pos L hl).le⟩
    change radius w (p i t)=u at hit
    have ip : i≠0 := by
      intro iz
      subst i
      have tt : radius w (p 0 t)=t := radius_base w L t
      rw [tt] at hit
      linarith only [hit,ht.1,inner]
    have sameX : (p i t).1=x := by
      rw [← signed_distance w (p i t),hit]
      exact reflect_radius w x
    have reads (j : ℕ) (hj : j≤N w L+1) (s : ℝ) (hs : s∈Icc loPhase (a w L)) :
        p j s=z (p j s).1 := read j hj s hs
    have start : p i t=z x := by rw [reads i ii t ht,sameX]
    have innerEdge (j : ℕ) (hj : j≤N w L) (s : ℝ) (hs : s∈Icc loPhase (a w L)) :
      branch (oriented T w) V (ball 0 d) w.sign h (p j s) (p (j+1) s) := by
      rw [← region]
      exact (arc.edge j hj s hs _).mpr rfl
    have positiveBridge (j : ℕ) (hj : j≤N w L) (s : ℝ) (hs : s∈Icc loPhase (a w L)) :
        (p j s).1∈bridge U.δ w :=
      (bridge_radius_iff w).mpr ⟨(g.domain L hl j hj s hs).source.1.le,
        (g.domain L hl j hj s hs).source.2⟩
    -- Inward motion uses a retained edge except for the clipped last cell.
    have inwardLaw : ∀ out, branch (oriented T w) V (ball 0 d) w.sign h (z x) out →
        radius w (z x)-radius w out∈Icc (h*r^2/16) (3*(h*r^2)) ∧
        (out.1∈I → out=z out.1) := by
      intro out br
      by_cases live : i≤N w L
      · have br' : branch (oriented T w) V U.stageRegion w.sign h (p i t) out := by
          rw [region,start]
          exact br
        have eq := (arc.edge i live t ht out).mp br'
        have mesh := g.edge_mesh rp hl live ht
        change radius w (p i t)-radius w (p (i+1) t)∈Icc (h*r^2/8) (3*(h*r^2)) at mesh
        rw [← start,eq]
        exact ⟨⟨by linarith only [mesh.1,hν],mesh.2⟩,fun _ => reads _ (by omega) t ht⟩
      · have il : i=N w L+1 := by omega
        let top := p (N w L) loPhase
        let bottom := p (N w L+1) loPhase
        have lowMem : loPhase∈Icc loPhase (a w L) :=
          ⟨le_rfl,(g.family.length_pos L hl).le⟩
        have highMem : a w L∈Icc loPhase (a w L) :=
          ⟨(g.family.length_pos L hl).le,le_rfl⟩
        have seam : p (N w L+1) (a w L)=top := arc.seam _ le_rfl
        have topB := positiveBridge _ le_rfl loPhase lowMem
        have topRead : top=z top.1 := reads _ (by omega) _ lowMem
        have bottomRead : bottom=z bottom.1 := reads _ le_rfl _ lowMem
        have topRoom : ‖top‖≤d/2 := topRead ▸ room (Or.inr topB)
        have topCap := g.last_radius rp hl highMem
        change radius w (p (N w L+1) (a w L))≤3*(h*r^2) at topCap
        rw [seam] at topCap
        have order' := (arc.ordered (N w L+1) le_rfl).monotoneOn ht highMem ht.2
        change radius w (p (N w L+1) t)/r≤radius w (p (N w L+1) (a w L))/r at order'
        have lastStart : p (N w L+1) t=z x := by rw [← il]; exact start
        rw [lastStart,seam] at order'
        have order : radius w (z x)≤radius w top := (div_le_div_iff_of_pos_right rp).mp order'
        have near : radius w top-radius w (z x)≤3*(h*r^2) := by
          linarith only [topCap,rz,uRange.1]
        have crossing' := arc.cover.2.1
        change radius w bottom/r≤0 at crossing'
        have crossing : radius w bottom≤0 := by simpa using (div_le_iff₀ rp).mp crossing'
        have sec : ‖z x-top‖≤cap*|radius w (z x)-radius w top| := by
          rw [radius_dist]
          have b := admitted_bridge_graph_secant ad cap1 w hl xb topB
          change ‖z x-z top.1‖≤cap*|x-top.1| at b
          exact topRead ▸ b
        have clipped := clipped_last_cell inBox hp (sq_pos_of_pos rp) cap1 secantSmall
          (room hx) topRoom order near sec crossing topDrift
          (innerEdge _ le_rfl _ lowMem) br
        exact ⟨clipped.1,fun hv => by
          have nonneg := ((outward_mem_paste valid.1 w).mp hv).1
          have eq := (clipped.2 nonneg).2
          rw [eq]
          exact bottomRead⟩
    -- Every inner input has a predecessor, because the launch band
    -- itself lies above loPhase. The inverse uses the original rows.
    have outwardLaw : ∀ pre, branch (inverseTable (oriented T w)) V (ball 0 d) (-w.sign) h (z x) pre →
        radius w pre-radius w (z x)∈Icc (h*r^2/16) (3*(h*r^2)) ∧
        (pre.1∈I → pre=z pre.1) := by
      intro pre br
      obtain ⟨j,ij⟩ := Nat.exists_eq_succ_of_ne_zero ip
      change i=j+1 at ij
      have jj : j≤N w L := by omega
      have jp := reads j (by omega) t ht
      have jb := positiveBridge j jj t ht
      have jr : ‖p j t‖≤d/2 := by rw [jp]; exact room (Or.inr jb)
      have ed := innerEdge j jj t ht
      have next : p (j+1) t=z x := by rw [← ij]; exact start
      rw [next] at ed
      have back := inBox.reverse jr (room hx) sig ed
      obtain ⟨o,_,uniq⟩ := outBox.endpoint (room hx) (by simpa using sig : |-w.sign|=1)
      have eq : pre=p j t := (uniq pre br).trans (uniq (p j t) back).symm
      have mesh := g.edge_mesh rp hl jj ht
      change radius w (p j t)-radius w (p (j+1) t)∈Icc (h*r^2/8) (3*(h*r^2)) at mesh
      rw [next] at mesh
      rw [eq]
      exact ⟨⟨by linarith only [mesh.1,hν],mesh.2⟩,fun _ => jp⟩
    -- Read the inward/outward signs as the literal forward and reverse
    -- branches of StatementA, keeping the inverse tableau on repelling.
    cases w with
    | attracting =>
      refine ⟨fun out br => ?_,fun pre br hv => ?_⟩
      · have law := inwardLaw out br
        have drift := law.1
        change -1*x-(-1*out.1)∈_ at drift
        exact ⟨by linarith only [drift.1],by linarith only [drift.2],law.2⟩
      · exact (outwardLaw pre br).2 hv
    | repelling =>
      refine ⟨fun out br => ?_,fun pre br hv => ?_⟩
      · have law := outwardLaw out (by simpa [oriented,twice_inverse,Wing.sign] using br)
        have drift := law.1
        change 1*out.1-1*x∈_ at drift
        exact ⟨by linarith only [drift.1],by linarith only [drift.2],law.2⟩
      · exact (inwardLaw pre br).2 hv

end
end RKPilot.SmallStep.CompactFold.AdmissionJets
