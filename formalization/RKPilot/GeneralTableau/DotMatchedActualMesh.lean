module
public import RKPilot.GeneralTableau.DotMatchedMerge
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.StageMap

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
  {J : Data ρ} {f m : Selection} {R b K r L t s : ℝ} {w : Wing}

variable {F : Family} {p : Rule ρ F} {θ : F.Param} {g : CellScale}
  {D P E h : ℝ} {n k : ℕ} {T : Table n} {u : ℕ → ℝ}

def overlapDistance (U : Uniform) := 3*U.δ/4

def traceStability (U : Uniform) (K : ℝ) := columnLoss U K/U.driftLo

theorem traceStability_nonneg (valid : U.valid) (kp : 0 ≤ K) : 0 ≤ traceStability U K :=
  div_nonneg (columnLoss_nonneg valid kp) valid.2.2.2.1.le

theorem traceSlopeLaw_stable (valid : U.valid) (kp : 0 ≤ K) (rp : 0 < r)
    (hf : flowOK U (φ J) J r f) (hl : L ∈ Icc U.Llo U.Lhi) (T : Table n) (w : Wing) :
    stableLaw (traceSlopeLaw J T U w r L K f) (overlapDistance U) (traceStability U K) := by
  intro x hx
  have hu : x ∈ Ico 0 U.δ := ⟨hx.1,hx.2.trans_lt (by unfold overlapDistance; linarith only [valid.1])⟩
  let V := (traceRate J w r L f x).1
  let a := clippedRate J U w r L K f x
  have lo := valid.2.2.2.1
  have av : U.driftLo*r^2 ≤ V := (trace_tangent valid hf w hl hu).2.1
  have vp := (mul_pos lo (sq_pos_of_pos rp)).trans_le av
  have al : -columnLoss U K*r^2 ≤ a := le_max_left ..
  refine ⟨a/V,?_,?_⟩
  · rw [le_div_iff₀ vp]
    have e := mul_le_mul_of_nonpos_left av (neg_nonpos.mpr (traceStability_nonneg valid kp))
    exact e.trans ((show -traceStability U K*(U.driftLo*r^2) = -columnLoss U K*r^2 by
      unfold traceStability; field_simp).le.trans al)
  · intro y z
    unfold traceSlopeLaw
    dsimp only [V,a]
    ring

def meshGoal (U : Uniform) (p : Rule ρ F) (J : Data ρ) (θ : F.Param) (w : Wing) (r L : ℝ) :=
  r^4*p.collarJet J θ r w (outward w*overlapDistance U) L

def meshValue (p : Rule ρ F) (J : Data ρ) (θ : F.Param) (w : Wing)
    (r L h : ℝ) (u : ℕ → ℝ) (i : ℕ) :=
  dividedGap (p.flow J r) (p.map J θ r h) w L h (u i)

private theorem overshoot {x y z q d v : ℝ}
    (_step : 0 ≤ y-x) (bound : y-x ≤ g.M*g.h)
    (D : E ≤ g.M) (term : |z-d| ≤ E*g.h) (eq : z = v+(y-x)*q)
    (slope : |q| ≤ g.M^426) {b : ℝ} (bx : x ≤ b) (by' : b ≤ y) :
    |v+(b-x)*q-d| ≤ g.M^428*g.h := by
  have hp := g.pos
  have mp := g.mp
  have diff : |v+(b-x)*q-z| ≤ g.M^427*g.h := by
    rw [eq,add_sub_add_left_eq_sub,← sub_mul,sub_sub_sub_cancel_right,abs_mul,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr by')]
    exact (mul_le_mul (by linarith only [bound,bx] : y-b ≤ g.M*g.h) slope (abs_nonneg _)
      (by positivity)).trans_eq (by rw [show (427:ℕ) = 426+1 by decide,pow_succ]; ring)
  have big : g.M ≤ g.M^427 := by simpa using g.inc (show 1 ≤ 427 by decide)
  exact (abs_sub_le _ z _).trans ((add_le_add diff
    (term.trans (mul_le_mul_of_nonneg_right (D.trans big) hp.le))).trans
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (g.twice 427) hp.le))

set_option maxHeartbeats 1600000 in
theorem ExitEstimate.mesh (ee : ExitEstimate p U J θ w r L g.h k u K E)
    (room : ScaleRoom g U r) (j : CellJets g J U w r L K D P)
    (hf : flowOK U (φ J) J r (p.flow J r))
    (hm : mapOK U (φ J) J (F.atParam θ) r g.h (p.map J θ r g.h))
    (hl : L ∈ Icc U.Llo U.Lhi)
    (row : A06.RowBound (F.atParam θ).1 g.M)
    (inv : A06.RowBound (inverseTable (F.atParam θ)).1 g.M)
    (wt : ∑ i, |(F.atParam θ).2.1 i| ≤ g.M)
    (Ep : 0 < E) (Er : E/r ≤ g.M) (km : K+2*U.graphBound ≤ g.M)
    (sm : g.h*(K+2*U.graphBound) ≤ 1) :
    MeshTrace (overlapDistance U) g.h (g.M^428) (meshGoal U p J θ w r L)
      (traceSlopeLaw J (inverseTable (oriented (F.atParam θ) w)) U w r L K (p.flow J r))
      k u (meshValue p J θ w r L g.h u) := by
  let f := p.flow J r
  let m := p.map J θ r g.h
  let d := dividedGap f m w L g.h
  have chain := ee.chain
  obtain ⟨a,C,_,ce,ev⟩ := ee.evolution
  have E1 : E ≤ g.M := (le_div_iff₀ room.rp |>.mpr (mul_le_of_le_one_right Ep.le room.r1)).trans Er
  have v := room.valid
  have node := fun i (hi : i ≤ k) => exit_node v chain hi
  have low (i) (hi : i ≤ k) : -columnLoss U K*r^2 ≤ a i := by
    have h0 := div_nonneg (node i hi).1 v.2.2.2.2.1.le
    linarith only [ev.lower i hi,h0]
  have step (i) (hi : i < k) : u i < u (i+1) := by
    have lo := v.2.2.2.1
    have hp := g.pos
    have rp := room.rp
    exact sub_pos.mp (lt_of_lt_of_le (by positivity) (chain.mesh i hi).1)
  obtain ⟨ord,rw',wt'⟩ := outward_table (F.order θ.1 θ.2) row inv wt w
  refine ⟨chain.positive,chain.start,chain.terminal.1,chain.first,step,?_⟩
  intro i lt
  let t := u i
  let s := u (i+1)
  let q := chordSlope d t s
  have ts : t < s := step i lt
  have exact' : d s = d t+(s-t)*q := (chordValue_right d ts).symm
  have sm' : |g.h*a i| ≤ 1 := by
    rw [abs_mul,abs_of_pos g.pos]
    exact (mul_le_mul_of_nonneg_left (ev.size i lt.le) g.pos.le).trans sm
  have inc := (ev.step i lt).2.2
  have co := fun x (hx : x ∈ Icc t s) =>
    (show CellInterval g U r t s x from
      ⟨room,node i lt.le,node (i+1) lt,hx,chain.mesh i lt⟩)
  have val (x) (hx : x ∈ Icc t s) :=
    (co x hx).cell_pair j hf hm.1 hl ((ee.divided _ lt.le).trans Er)
      ((ee.divided _ lt).trans Er) ord rw' wt' (((chain.steps i lt).1 _).mpr rfl)
      ((ev.size i lt.le).trans km) ((ev.size (i+1) lt).trans km)
      (low _ lt.le) (low _ lt) (ev.normal _ lt.le) (ev.normal _ lt) sm' inc.1
      (inc.2.trans (mul_le_mul_of_nonneg_right (ce.trans E1) (pow_nonneg g.pos.le 3)))
  refine ⟨q,fun x hx => ((val x hx).weaken (show 426 ≤ 428 by decide)).err,exact',?_⟩
  intro hit
  have last : i+1 = k := by
    by_contra ne
    exact (chain.first (i+1) (by omega)).not_ge hit
  have e : |d s-meshGoal U p J θ w r L| ≤ E*g.h := by
    unfold s; rw [last]
    exact ee.at_overlap.trans (mul_le_of_le_one_right (mul_pos Ep g.pos).le (pow_le_one₀ room.rp.le room.r1))
  have left := left_mem_Icc.mpr ts.le
  exact overshoot (sub_nonneg.mpr ts.le) (co t left).width E1 e exact' (val t left).left
    (chain.first i lt).le hit

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
