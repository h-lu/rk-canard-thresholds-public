module
public import RKPilot.GeneralTableau.AdmissionMapStages
import all RKPilot.GeneralTableau.Collar

/-! A full-step orbit of the admitted map itself, up to the first entry
at physical distance 3δ/4. The mesh uses the admitted drift bounds. -/

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp OverlapOrbit BridgeDetuning
open CoupledTransport.SelectedWing ActualGluedWingReadback IndependentWings AdmissionJets
open scoped ContDiff Topology
noncomputable section

/-- Physical nodes `u` give divided nodes `z = u/r`. At the last node
both the bridge and the collar graphs give the same value. -/
structure AdmittedExit {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) (U : Uniform)
    (w : Wing) (r h L : ℝ) (m : Selection) (k : ℕ) (u : ℕ → ℝ) : Prop where
  positive : 0 < k
  start : u 0 = 0
  first : ∀ j < k, u j < 3*U.δ/4
  nodes : ∀ j ≤ k, u j ∈ Icc 0 (7*U.δ/8)
  terminal : u k ∈ Icc (3*U.δ/4) (7*U.δ/8)
  overlap : outward w*u k ∈ collar U.δ w ∩ bridge U.δ w
  mesh : ∀ j < k, u (j+1)-u j ∈ Icc (U.driftLo*h*r^2) (U.driftHi*h*r^2)
  steps : ∀ j < k,
    let p := fun i => (outward w*u i,m.u w (outward w*u i) L)
    let V := vector J (r^2) (r^2*L)
    (∀ y, branch (inverseTable (oriented T w)) V U.stageRegion (outward w) h (p j) y ↔ y = p (j+1)) ∧
    (∀ y, branch (oriented T w) V U.stageRegion w.sign h (p (j+1)) y ↔ y = p j)

private theorem stop_on_overlap {δ a b : ℝ} {edge : ℝ → ℝ → Prop}
    (dp : 0 < δ) (ap : 0 < a) (cap : b ≤ δ/8)
    (step : ∀ x ∈ Icc 0 (3*δ/4), ∃ y, y-x ∈ Icc a b ∧ edge x y) :
    ∃ k : ℕ, ∃ u : ℕ → ℝ, 0 < k ∧ u 0 = 0 ∧ (∀ j < k, u j < 3*δ/4) ∧
      (∀ j ≤ k, u j ∈ Icc 0 (7*δ/8)) ∧ u k ∈ Icc (3*δ/4) (7*δ/8) ∧
      ∀ j < k, u (j+1)-u j ∈ Icc a b ∧ edge (u j) (u (j+1)) := by
  classical
  choose! nextU law using step
  let u := fun j : ℕ => nextU^[j] 0
  have move (j : ℕ) (hj : u j ∈ Icc 0 (3*δ/4)) :
      u (j+1)-u j ∈ Icc a b ∧ edge (u j) (u (j+1)) := by
    rw [show u (j+1) = nextU (u j) from Function.iterate_succ_apply' nextU j 0]
    exact law _ hj
  have lower (j : ℕ) (before : ∀ i < j, u i < 3*δ/4) : (j:ℝ)*a ≤ u j := by
    induction j with
    | zero => simp [u]
    | succ j ih =>
      have hj := ih (fun i hi => before i (Nat.lt_succ_of_lt hi))
      have hu := (move j ⟨(by positivity : 0 ≤ (j:ℝ)*a).trans hj,before j (by omega) |>.le⟩).1.1
      push_cast
      linarith only [hj,hu]
  have hit : ∃ j, 3*δ/4 ≤ u j := by
    by_contra! miss
    obtain ⟨j,hj⟩ := exists_nat_gt (3*δ/4/a)
    exact (miss j).not_ge (((div_lt_iff₀ ap).mp hj).le.trans (lower j (fun i _ => miss i)))
  let k := Nat.find hit
  have first (j : ℕ) (hj : j < k) := lt_of_not_ge (Nat.find_min hit hj)
  have kp : 0 < k := Nat.pos_of_ne_zero (by
    intro hk
    have h : 3*δ/4 ≤ u k := Nat.find_spec hit
    rw [hk,show u 0 = 0 by rfl] at h
    linarith only [dp,h])
  have bounds (j : ℕ) (hj : j < k) : u j ∈ Icc 0 (3*δ/4) :=
    ⟨(by positivity : 0 ≤ (j:ℝ)*a).trans
      (lower j (fun i hi => first i (hi.trans hj))), (first j hj).le⟩
  have endpt : u k ∈ Icc (3*δ/4) (7*δ/8) := by
    refine ⟨Nat.find_spec hit,?_⟩
    have last := bounds (k-1) (by omega)
    have d := (move (k-1) last).1.2
    rw [Nat.sub_add_cancel kp] at d
    linarith only [d,last.2,cap]
  refine ⟨k,u,kp,rfl,first,?_,endpt,fun j hj => move j (bounds j hj)⟩
  intro j hj
  rcases hj.eq_or_lt with rfl|lt
  · exact ⟨(by positivity : 0 ≤ 3*δ/4).trans endpt.1,endpt.2⟩
  exact ⟨(bounds j lt).1,(bounds j lt).2.trans (by linarith only [dp])⟩

set_option maxHeartbeats 1600000 in
/-- On the inner quarter use the independent outward step estimate.
Farther out the stage travel bound alone keeps the endpoint on the
bridge. Reversal at that endpoint recovers the exact forward drift
on the attracting wing too. -/
theorem actual_admitted_exit {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {T : Table n} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
    {b K η B d r h L : ℝ} {m : Selection}
    (box : FieldBox Ω ρ G b K η) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (hj : J ∈ G) (η0 : 0 ≤ η) (B1 : 1 ≤ B)
    (valid : U.valid) (region : U.stageRegion = ball 0 d) (graph : U.graphRegion = ball 0 (d/2))
    (dp : 0 < d) (da : d ≤ b) (crit : critical J U φ)
    (rp : 0 < r) (r1 : r ≤ 1) (ep : r^2 ≤ b) (lp : |r^2*L| ≤ b)
    (small : AdmissionStepSmall U B K h) (row : A06.RowBound T.1 B)
    (inv : A06.RowBound (inverseTable T).1 B) (wt : ∑ i, |T.2.1 i| ≤ B) (ord : orderTwo T)
    (cap : U.driftHi*h*r^2 ≤ U.δ/8) (ad : mapOK U φ J T r h m) (hl : L ∈ Icc U.Llo U.Lhi) :
    ∃ k u, AdmittedExit J T U w r h L m k u := by
  let V := vector J (r^2) (r^2*L)
  let p := fun x => (outward w*x,m.u w (outward w*x) L)
  let Q := inverseTable (oriented T w)
  let edge := fun x y =>
    (∀ z, branch Q V U.stageRegion (outward w) h (p x) z ↔ z = p y) ∧
    (∀ z, branch (oriented T w) V U.stageRegion w.sign h (p y) z ↔ z = p x)
  have pos := valid.1
  have size : U.δ ≤ d := by
    have e := (crit.2.2 U.δ ⟨by linarith only [pos],by linarith only [pos]⟩).2
    rw [graph,mem_ball_zero_iff] at e
    have q : |U.δ| < d/2 := (norm_fst_le _).trans_lt e
    rw [abs_of_pos pos] at q
    linarith only [q,dp]
  have slice := field_slice hΩ hn box η0 hj
    (show r^2 ∈ Icc (0:ℝ) 1 from ⟨sq_nonneg r,pow_le_one₀ rp.le r1⟩) ep lp
  have stages : AdmissionStageBox T V d h B K :=
    ⟨dp,small.positive.le,B1,box.bound_one,row,inv,wt,small.contraction,
      small.travel.trans (by linarith only [size]),fun x hx => slice.bounded x (hx.trans da),
      fun x y hx hy => slice.lip x y (hx.trans da) (hy.trans da)⟩
  have hit (x : ℝ) (hx : x ∈ Icc 0 U.δ) := outward_bridge w hx
  have eq (x : ℝ) (hx : x ∈ Icc 0 U.δ) := paste_on_bridge ad.1 w (hit x hx) hl
  have room (x : ℝ) (hx : x ∈ Icc 0 U.δ) : ‖p x‖ ≤ d/2 := by
    have e := (ad.1 w).2.1 _ (Or.inr (hit x hx)) L hl
    rw [graph,mem_ball_zero_iff,eq x hx] at e
    exact e.le
  have nextNode (x : ℝ) (hx : x ∈ Icc 0 (3*U.δ/4)) :
      ∃ y ∈ Icc 0 U.δ, branch Q V U.stageRegion (outward w) h (p x) (p y) := by
    by_cases near : x ≤ U.δ/4
    · obtain ⟨y,hy,br⟩ := admitted_outward_step (w := w) box hΩ hn hj η0 (zero_le_one.trans B1)
        valid region da rp r1 ep lp small row inv wt ord ad ⟨hx.1,near⟩ hl
      exact ⟨y,⟨hx.1.trans hy.1,hy.2.trans (by linarith only [pos])⟩,br⟩
    have hx' : x ∈ Icc 0 U.δ := ⟨hx.1,hx.2.trans (by linarith only [pos])⟩
    obtain ⟨z,br,_⟩ := (stages.orient w).inverse.endpoint (room x hx') (outward_abs w)
    let y := outward w*z.1
    have xz : z.1 = outward w*y := by cases w <;> simp [y,outward]
    have dist := (norm_fst_le _).trans ((stages.orient w).inverse.travel (room x hx') (outward_abs w) br)
    change |z.1-outward w*x| ≤ h*B*K at dist
    rw [xz,← mul_sub,abs_mul,outward_abs,one_mul] at dist
    have hy : y ∈ Icc 0 U.δ :=
      ⟨by linarith only [near,(abs_le.mp dist).1,small.travel],
       by linarith only [hx.2,(abs_le.mp dist).2,small.travel]⟩
    rw [← region] at br
    have g := ad.2 w _ (Or.inr (hit x hx')) L hl
    dsimp only at g
    rw [eq x hx'] at g
    have hz : z.1 ∈ collar U.δ w ∪ bridge U.δ w := Or.inr (xz.symm ▸ hit y hy)
    have law : z = (z.1,m.paste U.δ w z.1 L) := by
      cases w
      · exact g.2.2.2 z br hz
      · rw [show inverseTable (oriented T .repelling) = T from twice_inverse T] at br
        exact (g.2.2.1 z br).2.2 hz
    rw [xz,eq y hy] at law
    exact ⟨y,hy,by rw [← show z = p y from law]; exact br⟩
  have step (x : ℝ) (hx : x ∈ Icc 0 (3*U.δ/4)) :
      ∃ y, y-x ∈ Icc (U.driftLo*h*r^2) (U.driftHi*h*r^2) ∧ edge x y := by
    have hx' : x ∈ Icc 0 U.δ := ⟨hx.1,hx.2.trans (by linarith only [pos])⟩
    obtain ⟨y,hy,br⟩ := nextNode x hx
    have back := (stages.orient w).inverse.reverse (room x hx') (room y hy) (outward_abs w) (region ▸ br)
    rw [twice_inverse,show -outward w = w.sign by cases w <;> norm_num [outward,Wing.sign],← region] at back
    refine ⟨y,?_,?_,?_⟩
    · have law (u : ℝ) (hu : u ∈ Icc 0 U.δ) (v : ℝ)
          (fwd : branch T V U.stageRegion 1 h (p u) (p v)) :
          (p v).1-(p u).1 ∈ Icc (U.driftLo*h*r^2) (U.driftHi*h*r^2) := by
        have g := (ad.2 w _ (Or.inr (hit u hu)) L hl).2.2.1 (p v)
        dsimp only at g
        rw [eq u hu] at g
        exact ⟨(g fwd).1,(g fwd).2.1⟩
      cases w
      · rw [show y-x = -1*x- -1*y by ring]
        exact law y hy x back
      · unfold Q at br
        rw [show inverseTable (oriented T .repelling) = T from twice_inverse T] at br
        simpa [p,outward] using law x hx' y br
    · intro z
      have unique := (stages.orient w).inverse.endpoint (room x hx') (outward_abs w)
      rw [← region] at unique
      exact ⟨fun h => unique.unique h br,fun e => e.symm ▸ br⟩
    · intro z
      have unique := (stages.orient w).endpoint (room y hy)
        (show |w.sign| = 1 by cases w <;> norm_num [Wing.sign])
      rw [← region] at unique
      exact ⟨fun h => unique.unique h back,fun e => e.symm ▸ back⟩
  obtain ⟨k,u,kp,start,first,nodes,last,good⟩ := stop_on_overlap pos
    (mul_pos (mul_pos valid.2.2.2.1 small.positive) (sq_pos_of_pos rp)) cap step
  refine ⟨k,u,kp,start,first,nodes,last,?_,fun j hj => (good j hj).1,fun j hj => (good j hj).2⟩
  cases w <;> simp only [outward,collar,bridge,mem_inter_iff,mem_Icc] <;>
    constructor <;> constructor <;> linarith only [pos,last.1,last.2]

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
