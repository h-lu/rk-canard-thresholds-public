module
public import RKPilot.GeneralTableau.MatchedCollarTransitionSeed
public import RKPilot.GeneralTableau.AdmissionBridgeSelection

/-! Carry the same paired collars through the existing high-order
retained physical arcs and the literal gluedSelection. In particular,
the pairing estimate accompanies the actual collar in the bridge,
rather than being re-selected after the bridge construction. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning ActualDetuningReadback MatchedCollar
open scoped ContDiff Topology
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)}

set_option maxHeartbeats 1800000 in
/-- Uniform bridge jet transport for the actual collar from HEAD, in
the uncentered divided height. This gives order seven at every retained
target, including the last full RK image. It does not assume the
bridge bound, any reference graph height, or a matched rule. -/
theorem uniform_transition_bridge_target_jets (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i)
    (hn : normalized G) (F : Family) (CW : ℝ) :
    ∃ R>0, ∃ H>0, ∃ A≥(1:ℝ), ∃ E≥(1:ℝ), ∃ M>0, ∃ W≥(1:ℝ),
      ∃ C>0, ∃ K>0, ∃ Q≥(1:ℝ), ∃ ℓ>0, ∃ B>0, ∃ B_pair>0, ∃ D≥(1:ℝ),
      ∃ U : Uniform, ∃ φ : Data ρ→ℝ→ℝ, ∃ d>0, ∃ P≥(1:ℝ),
      ∃ completion : TransitionCompletion U,
      U.valid ∧ U.stageRegion=ball 0 d ∧ U.graphRegion=ball 0 (d/2) ∧
      U.driftLo=1/16 ∧ U.driftHi=1 ∧ U.δ≤1/8 ∧ R≤1/2 ∧ H≤1/6 ∧ R≤U.δ/8 ∧ H≤U.δ/24 ∧
      (∀ J∈G, critical J U (φ J)) ∧
      (∀ J∈G, ∀ x, |x|≤3*U.δ → (parts J 0 0 (x,φ J x)).1=0) ∧
      (∀ J∈G, ∀ x, |x|≤2*U.δ → ‖(x,φ J x)‖≤d/3) ∧
      (∀ J∈G, ∀ x, |x|<3*U.δ → JetBound (𝕜 := ℝ) 7 P (φ J) x) ∧
      (∀ r∈Ioc 0 R, ∀ L∈Icc U.Llo U.Lhi, ∀ p∈U.stageRegion, coords p (r^2) (r^2*L)∈disc Ω) ∧
      (∀ J∈G, ∀ r∈Ioc 0 R, ∀ L, |L-center J|≤CW*r → L∈Icc U.Llo U.Lhi) ∧
      ∀ J∈G, ∀ r∈Ioc 0 R, ∃ S0 : Wing → Plane → ℝ,
        (∀ w, TransitionReferenceWing F J (φ J) U w d r B completion (S0 w)) ∧
        ∀ θ : F.Param, ∀ h∈Ioc 0 H, ∀ w,
          ∃ S e a N y, HighBridgeSeed (F.atParam θ) J (φ J) U w d r h A E M W C K Q ℓ B S e a N y ∧
            (∀ z, |S z-S0 w z| ≤ B_pair*h) ∧
            TransitionCollar (F.atParam θ) J (φ J) U w d r h ℓ completion S e ∧
          ∀ L∈Icc U.Llo U.Lhi, ∀ t∈Icc (3*U.δ/4) (a L), ∀ i≤N L+1,
            let q := scaledPhase (F.atParam θ) J (φ J) w d r h S i
            ∃ c : TargetChart q (t,L), ContDiffAt ℝ 7 c.phase (target q (t,L)) ∧
              ContDiffAt ℝ 7 c.height (target q (t,L)) ∧
              ∀ k≤7, ‖iteratedFDeriv ℝ k c.height (target q (t,L))‖≤D := by
  obtain ⟨R,Rp,H,Hp,A,a1,E,e1,M,mp,W,w1,C,cp,K,kp,Q,q1,ℓ,lp,B,bp,B_pair,Bpairp,U,φ,d,dp,P,p1,completion,
    valid,region,gRegion,lo,hi,δ8,rhalf,h6,rδ,hδ,small,ktube,cap,crit,critBuffer,criticalRoom,curve,width,dom,win,selected⟩ :=
    uniform_transition_collar_bridge_seed hΩ hn F CW
  let E₁ := bridgeNormalBudget E M W K Q
  let D₁ := bridgeFirstBudget A E M W C K Q B (U.Lhi-U.Llo)
  have D10 : 0≤D₁ := by
    have wd := sub_pos.mpr valid.2.1
    unfold D₁ bridgeFirstBudget inwardJetBudget detuningCost projectionConstant
    positivity
  have E11 : 1≤E₁ := q1.trans (le_max_left ..)
  obtain ⟨H₁,H₁p,D,D1,transport⟩ := uniform_inward_path_jets E11 bp.le D10 7 le_rfl
  let H' := min H H₁
  let D' := max D (A+E)
  refine ⟨R,Rp,H',lt_min Hp H₁p,A,a1,E,e1,M,mp,W,w1,C,cp,K,kp,Q,q1,ℓ,lp,B,bp,B_pair,Bpairp,D',D1.trans (le_max_left ..),
    U,φ,d,dp,P,p1,completion,valid,region,gRegion,lo,hi,δ8,rhalf,(min_le_left ..).trans h6,rδ,
    (min_le_left ..).trans hδ,crit,critBuffer,criticalRoom,curve,dom,win,?_⟩
  intro J hj r hr
  obtain ⟨S0, refcomp, chooseSeed⟩ := selected J hj r hr
  refine ⟨S0,refcomp,?_⟩
  intro θ h hh w
  have hh0 : h∈Ioc 0 H := ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  obtain ⟨S,e,a,N,y,g,pair,chart⟩ := chooseSeed θ h hh0 w
  have r1 : r≤1 := hr.2.trans (rhalf.trans (by norm_num))
  have δ1 : U.δ≤1 := δ8.trans (by norm_num)
  have hs₀ : 18*E*h≤1/4 :=
    (mul_le_mul_of_nonneg_left hh0.2 (by linarith only [e1])).trans small
  have Hcell : h*r∈Ioc 0 H₁ :=
    ⟨mul_pos hh.1 hr.1,(mul_le_of_le_one_right hh.1.le r1).trans (hh.2.trans (min_le_right ..))⟩
  refine ⟨S,e,a,N,y,g,pair,chart,?_⟩
  intro L hl t ht i hi
  obtain ⟨s,charts,value,path⟩ := g.phase_jet_path valid δ1 hr.1 hh.1 r1
    (hh0.2.trans h6) (hr.2.trans rδ) e1 a1 mp.le (zero_le_one.trans w1) cp.le kp.le q1
    hs₀ cap width hl ht
  let q := scaledPhase (F.atParam θ) J (φ J) w d r h S
  let p := fun i => target (q i) (t,L)
  have jets := transport (h*r) Hcell _ _ _ s (N L+1) path
  obtain ⟨c,eq,cr⟩ := charts i hi
  have reg := g.phase_high_regular valid hr.1 hh.1 mp.le cap width hl ht i hi
  refine ⟨c,cr,target_height_c7 c reg cr,?_⟩
  intro k hk
  rw [← eq]
  by_cases e : k=0
  · rw [e,norm_iteratedFDeriv_zero]
    exact (value i hi).trans (le_max_right ..)
  · exact (jets i hi k (by omega) hk).trans (le_max_left ..)


set_option maxHeartbeats 1800000 in
/-- Unconditional same-witness full numerical bridge jet transport on
independent positive upper faces. In particular, the original values
and all fifteen mixed jets on the entrance and bridge rectangles
satisfy the literal (3.10). This is an admission of the graphs,
not yet all the mapOK laws of Definition 3.3. -/
theorem uniform_transition_high_glued_selection (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i)
    (hn : normalized G) (F : Family) (CW : ℝ) :
    ∃ R>0, ∃ H>0, ∃ A≥(1:ℝ), ∃ E≥(1:ℝ), ∃ M>0, ∃ W≥(1:ℝ),
      ∃ C>0, ∃ K>0, ∃ Q≥(1:ℝ), ∃ ℓ>0, ∃ B>0, ∃ B_pair>0, ∃ D≥(1:ℝ),
      ∃ U : Uniform, ∃ φ : Data ρ→ℝ→ℝ, ∃ d>0, ∃ P≥(1:ℝ),
      ∃ completion : TransitionCompletion U,
      U.valid ∧ U.stageRegion=ball 0 d ∧ U.graphRegion=ball 0 (d/2) ∧
      U.driftLo=1/16 ∧ U.driftHi=1 ∧ R≤1/2 ∧ H≤1/6 ∧
      (∀ J∈G, critical J U (φ J)) ∧
      (∀ J∈G, ∀ x, |x|≤3*U.δ → (parts J 0 0 (x,φ J x)).1=0) ∧
      (∀ J∈G, ∀ x, |x|<3*U.δ → JetBound (𝕜 := ℝ) 7 P (φ J) x) ∧
      (∀ r∈Ioc 0 R, ∀ L∈Icc U.Llo U.Lhi, ∀ p∈U.stageRegion, coords p (r^2) (r^2*L)∈disc Ω) ∧
      (∀ J∈G, ∀ r∈Ioc 0 R, ∀ L, |L-center J|≤CW*r → L∈Icc U.Llo U.Lhi) ∧
      ∀ J∈G, ∀ r∈Ioc 0 R, ∃ S0 : Wing → Plane → ℝ,
        (∀ w, TransitionReferenceWing F J (φ J) U w d r B completion (S0 w)) ∧
        ∀ θ : F.Param, ∀ h∈Ioc 0 H,
        ∃ (S : Wing→Plane→ℝ) (e : Wing→Plane≃ₜ Plane) (a : Wing→ℝ→ℝ)
          (N : Wing→ℝ→ℕ) (y : Wing→ℝ→ℝ),
          let T := F.atParam θ
          let Z := gluedSelection T J (φ J) U d r h S a N
          admittedGraphs {U with graphBound := P+max B D} (φ J) r Z 4 (P+max B D) ∧
          (∀ w, HighBridgeSeed T J (φ J) U w d r h A E M W C K Q ℓ B (S w) (e w) (a w) (N w) (y w) ∧
            (∀ x∈collar U.δ w ∪ bridge U.δ w, ∀ L∈Icc U.Llo U.Lhi,
              ‖(x,Z.paste U.δ w x L)‖≤3*d/8) ∧
            (∀ L∈Icc U.Llo U.Lhi, ∀ i≤N w L+1, ∀ t∈Icc (3*U.δ/4) (a w L),
              let p := point T J (φ J) w d r h (S w) i (t,L)
              p=(p.1,Z.paste U.δ w p.1 L)) ∧
            (∀ L∈Icc U.Llo U.Lhi, Z.u w 0 L=y w L) ∧
            ∀ L∈Icc U.Llo U.Lhi, ∀ t∈Icc (3*U.δ/4) (a w L), ∀ i≤N w L+1,
              let q := scaledPhase T J (φ J) w d r h (S w) i
              ∃ c : TargetChart q (t,L), ContDiffAt ℝ 7 c.phase (target q (t,L)) ∧
                ContDiffAt ℝ 7 c.height (target q (t,L)) ∧
                ∀ k≤7, ‖iteratedFDeriv ℝ k c.height (target q (t,L))‖≤D) ∧
          (∀ w z, |S w z-S0 w z| ≤ B_pair*h) ∧
          (∀ w, TransitionCollar T J (φ J) U w d r h ℓ completion (S w) (e w)) := by
  classical
  obtain ⟨R,Rp,H,Hp,A,a1,E,e1,M,mp,W,w1,C,cp,K,kp,Q,q1,ℓ,lp,B,bp,B_pair,Bpairp,D,d1,U,φ,d,dp,P,p1,completion,
    valid,region,graphRegion,lo,hi,δ8,rhalf,h6,rδ,hδ,crit,critBuffer,criticalRoom,curve,dom,win,select⟩ :=
    uniform_transition_bridge_target_jets hΩ hn F CW
  let D₁ := max B D
  have Dp : 0<D₁ := bp.trans_le (le_max_left ..)
  let R' := min R (d/(24*D₁))
  have R'p : 0<R' := lt_min Rp (by positivity)
  have inR {r} (hr : r∈Ioc 0 R') : r∈Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  refine ⟨R',R'p,H,Hp,A,a1,E,e1,M,mp,W,w1,C,cp,K,kp,Q,q1,ℓ,lp,B,bp,B_pair,Bpairp,D,d1,U,φ,d,dp,P,p1,completion,
    valid,region,graphRegion,lo,hi,(min_le_left ..).trans rhalf,h6,crit,critBuffer,curve,
    fun r hr => dom r (inR hr),fun J hj r hr => win J hj r (inR hr),?_⟩
  intro J hj r hr
  obtain ⟨S0, refcomp, chooseSeed⟩ := select J hj r (inR hr)
  refine ⟨S0,refcomp,?_⟩
  intro θ h hh
  let T := F.atParam θ
  have r1 : r≤1 := (inR hr).2.trans (rhalf.trans (by norm_num))
  have r2 : r^2≤1 := pow_le_one₀ hr.1.le r1
  have small : U.driftHi*h*r^2<U.δ/8 := by
    rw [hi,one_mul]
    linarith only [mul_le_of_le_one_right hh.1.le r2,hh.2.trans hδ,valid.1]
  have margin : r^2*D₁≤d/24 := by
    have b := (le_div_iff₀ (show 0<24*D₁ by positivity)).mp (hr.2.trans (min_le_right ..))
    have c : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 hr.1.le]
    nlinarith only [b,mul_le_mul_of_nonneg_right c Dp.le]
  choose S e a N y cert using chooseSeed θ h hh
  let Z := gluedSelection T J (φ J) U d r h S a N
  have room (w : Wing) (x : ℝ) (hx : x∈collar U.δ w ∪ bridge U.δ w) (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) :
      ‖(x,Z.paste U.δ w x L)‖≤3*d/8 := by
    rcases hx with hc|hb
    · have law : Z.paste U.δ w x L=φ J x+r^2*S w (x,L) := by simp [Selection.paste,hc,Z,gluedSelection]
      rw [law]
      exact (cert w).1.collar_room (x,L) ⟨hc,hl⟩
    · rw [gluedSelection_paste]
      exact (cert w).1.glued_room valid hr.1 r1 bp.le dp small margin (criticalRoom J hj) (curve J hj) (cert w).2.2.2 x hb L hl
  refine ⟨S,e,a,N,y,?_,?_,fun w z => (cert w).2.1 z,fun w => (cert w).2.2.1⟩
  · intro w
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx L hl
      exact (gluedSelection_agrees (T := T) (J := J) (φ := φ J) (U := U) (d := d)
        (r := r) (h := h) (S := S) (a := a) (N := N) w (L := L) hx.1).symm
    · intro x hx L hl
      change (x,Z.paste U.δ w x L)∈U.graphRegion
      rw [graphRegion,mem_ball_zero_iff]
      exact (room w x hx L hl).trans_lt (by linarith only [dp])
    · exact jetBounds_mono (cert w).1.collar_mixed (fun i _ =>
        mul_le_mul_of_nonneg_right (by linarith only [p1,le_max_left B D]) (sq_nonneg r))
    · exact (cert w).1.glued_mixed valid hr.1 r1 bp.le (zero_le_one.trans d1) (zero_le_one.trans p1)
        small (curve J hj) (cert w).2.2.2
  intro w
  refine ⟨(cert w).1,room w,?_,?_,(cert w).2.2.2⟩
  · intro L hl i hi t ht
    let p := point T J (φ J) w d r h (S w) i (t,L)
    have same := (cert w).1.family.glued_point (cert w).1.collarChoice valid hr.1 small hl hi ht
    have readRadius : outward w*p.1=radius w p := rfl
    change p=(p.1,Z.paste U.δ w p.1 L)
    rw [gluedSelection_paste,readRadius]
    exact same.trans (Prod.ext (signed_distance w p) rfl)
  · intro L hl
    change gluedHeight T J (φ J) U w d r h (S w) (a w) (N w) (outward w*0,L)=y w L
    rw [mul_zero]
    exact (cert w).1.family.glued_section (cert w).1.collarChoice valid hr.1 small hl


end
end RKPilot.SmallStep.CompactFold.AdmissionJets
