module
public import RKPilot.GeneralTableau.AdmissionBridgeGlued

/-! Both original RK collar witnesses, with their literal high-jet
bridges and value overlap in StatementA.Selection. The graph cap
can be enlarged without changing either physical interval, the two
regions, either drift constant, or any chosen trajectory. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning ActualDetuningReadback
open scoped ContDiff Topology
noncomputable section

theorem jetBounds_mono {g : Graph} {I Λ : Set ℝ} {p q : ℕ} {B D : ℕ→ℝ}
    (jet : jetBounds g I Λ p q B) (bd : ∀ i≤p, B i≤D i) :
    jetBounds g I Λ p q D := by
  intro i hi j hj
  obtain ⟨continuous,point⟩ := jet i hi j hj
  refine ⟨continuous,?_⟩
  intro x hx L hl
  have v := point x hx L hl
  exact ⟨v.1.trans (bd i hi),v.2⟩

theorem bridge_coordinate_bound {U : Uniform} (valid : U.valid) (w : Wing)
    {x : ℝ} (hx : x∈bridge U.δ w) : |x|≤U.δ := by
  cases w <;> simp only [bridge,mem_Icc] at hx <;> apply abs_le.mpr <;>
    constructor <;> linarith only [valid.1,hx.1,hx.2]

variable {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ}
  {U : Uniform} {w : Wing} {d r h A E M W C K Q ℓ B D P : ℝ}
  {S : Plane→ℝ} {e : Plane≃ₜ Plane} {a : ℝ→ℝ} {N : ℝ→ℕ} {y : ℝ→ℝ}

/-- No second choice of collar or pasted graph is used in this
interior-room estimate. The smallness of r is a new upper face only. -/
theorem HighBridgeSeed.glued_room (g : HighBridgeSeed T J φ U w d r h A E M W C K Q ℓ B S e a N y)
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (B0 : 0≤B) (dp : 0<d)
    (small : U.driftHi*h*r^2<U.δ/8) (margin : r^2*max B D≤d/24)
    (criticalRoom : ∀ x, |x|≤2*U.δ → ‖(x,φ x)‖≤d/3)
    (curve : ∀ x, |x|<3*U.δ → JetBound (𝕜 := ℝ) 7 P φ x)
    (jets : ∀ L∈Icc U.Llo U.Lhi, ∀ t∈Icc (3*U.δ/4) (a L), ∀ i≤N L+1,
      let q := scaledPhase T J φ w d r h S i
      ∃ c : TargetChart q (t,L), ContDiffAt ℝ 7 c.phase (target q (t,L)) ∧
        ContDiffAt ℝ 7 c.height (target q (t,L)) ∧
        ∀ k≤7, ‖iteratedFDeriv ℝ k c.height (target q (t,L))‖≤D) :
    ∀ x∈bridge U.δ w, ∀ L∈Icc U.Llo U.Lhi,
      ‖(x,gluedHeight T J φ U w d r h S a N (outward w*x,L))‖≤3*d/8 := by
  intro x hx L hl
  let b : Plane := (x,L)
  have hb : b∈bridge U.δ w ×ˢ Icc U.Llo U.Lhi := ⟨hx,hl⟩
  obtain ⟨f,reg,bound,eq⟩ := g.glued_local valid rp r1 B0 small curve jets b hb
  have law := eq.eq_of_nhdsWithin hb
  have v := bound 0 (by decide)
  rw [norm_iteratedFDeriv_zero] at v
  change gluedHeight T J φ U w d r h S a N (outward w*x,L)=φ x+r^2*f (outward w*x/r,L) at law
  rw [law,show (x,φ x+r^2*f (outward w*x/r,L))=(x,φ x)+(0,r^2*f (outward w*x/r,L)) by
    ext <;> simp]
  have c := criticalRoom x ((bridge_coordinate_bound valid w hx).trans (by linarith only [valid.1]))
  have n : ‖((0:ℝ),r^2*f (outward w*x/r,L))‖≤d/24 := by
    rw [Prod.norm_def,norm_zero,max_le_iff]
    refine ⟨by positivity,?_⟩
    rw [norm_mul,Real.norm_eq_abs (r^2),abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left v (sq_nonneg r)).trans margin
  exact (norm_add_le ..).trans ((add_le_add c n).trans (by linarith))

variable {Ω : Radii} {G : Set (Data ρ)}

set_option maxHeartbeats 1800000 in
/-- Unconditional same-witness full numerical bridge jet transport on
independent positive upper faces. In particular, the original values
and all fifteen mixed jets on the entrance and bridge rectangles
satisfy the literal (3.10). This is an admission of the graphs,
not yet all the mapOK laws of Definition 3.3. -/
theorem uniform_actual_high_glued_selection (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i)
    (hn : normalized G) (F : Family) (CW : ℝ) :
    ∃ R>0, ∃ H>0, ∃ A≥(1:ℝ), ∃ E≥(1:ℝ), ∃ M>0, ∃ W≥(1:ℝ),
      ∃ C>0, ∃ K>0, ∃ Q≥(1:ℝ), ∃ ℓ>0, ∃ B>0, ∃ D≥(1:ℝ),
      ∃ U : Uniform, ∃ φ : Data ρ→ℝ→ℝ, ∃ d>0, ∃ P≥(1:ℝ),
      U.valid ∧ U.stageRegion=ball 0 d ∧ U.graphRegion=ball 0 (d/2) ∧
      U.driftLo=1/16 ∧ U.driftHi=1 ∧ R≤1/2 ∧ H≤1/6 ∧
      (∀ J∈G, critical J U (φ J)) ∧
      (∀ J∈G, ∀ x, |x|<3*U.δ → JetBound (𝕜 := ℝ) 7 P (φ J) x) ∧
      (∀ r∈Ioc 0 R, ∀ L∈Icc U.Llo U.Lhi, ∀ p∈U.stageRegion, coords p (r^2) (r^2*L)∈disc Ω) ∧
      (∀ J∈G, ∀ r∈Ioc 0 R, ∀ L, |L-center J|≤CW*r → L∈Icc U.Llo U.Lhi) ∧
      ∀ J∈G, ∀ θ : F.Param, ∀ r∈Ioc 0 R, ∀ h∈Ioc 0 H,
        ∃ (S : Wing→Plane→ℝ) (e : Wing→Plane≃ₜ Plane) (a : Wing→ℝ→ℝ)
          (N : Wing→ℝ→ℕ) (y : Wing→ℝ→ℝ),
          let T := F.atParam θ
          let Z := gluedSelection T J (φ J) U d r h S a N
          admittedGraphs {U with graphBound := P+max B D} (φ J) r Z 4 (P+max B D) ∧
          ∀ w, HighBridgeSeed T J (φ J) U w d r h A E M W C K Q ℓ B (S w) (e w) (a w) (N w) (y w) ∧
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
                ∀ k≤7, ‖iteratedFDeriv ℝ k c.height (target q (t,L))‖≤D := by
  classical
  obtain ⟨R,Rp,H,Hp,A,a1,E,e1,M,mp,W,w1,C,cp,K,kp,Q,q1,ℓ,lp,B,bp,D,d1,U,φ,d,dp,P,p1,
    valid,region,graphRegion,lo,hi,δ8,rhalf,h6,rδ,hδ,crit,criticalRoom,curve,dom,win,select⟩ :=
    uniform_actual_bridge_target_jets hΩ hn F CW
  let D₁ := max B D
  have Dp : 0<D₁ := bp.trans_le (le_max_left ..)
  let R' := min R (d/(24*D₁))
  have R'p : 0<R' := lt_min Rp (by positivity)
  have inR {r} (hr : r∈Ioc 0 R') : r∈Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  refine ⟨R',R'p,H,Hp,A,a1,E,e1,M,mp,W,w1,C,cp,K,kp,Q,q1,ℓ,lp,B,bp,D,d1,U,φ,d,dp,P,p1,
    valid,region,graphRegion,lo,hi,(min_le_left ..).trans rhalf,h6,crit,curve,
    fun r hr => dom r (inR hr),fun J hj r hr => win J hj r (inR hr),?_⟩
  intro J hj θ r hr h hh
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
  choose S e a N y cert using select J hj θ r (inR hr) h hh
  let Z := gluedSelection T J (φ J) U d r h S a N
  have room (w : Wing) (x : ℝ) (hx : x∈collar U.δ w ∪ bridge U.δ w) (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) :
      ‖(x,Z.paste U.δ w x L)‖≤3*d/8 := by
    rcases hx with hc|hb
    · have law : Z.paste U.δ w x L=φ J x+r^2*S w (x,L) := by simp [Selection.paste,hc,Z,gluedSelection]
      rw [law]
      exact (cert w).1.collar_room (x,L) ⟨hc,hl⟩
    · rw [gluedSelection_paste]
      exact (cert w).1.glued_room valid hr.1 r1 bp.le dp small margin (criticalRoom J hj) (curve J hj) (cert w).2 x hb L hl
  refine ⟨S,e,a,N,y,?_,?_⟩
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
        small (curve J hj) (cert w).2
  intro w
  refine ⟨(cert w).1,room w,?_,?_,(cert w).2⟩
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
