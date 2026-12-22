module
public import RKPilot.CoupledTransportPrefix

/-! Section-based predecessors and the first collar node on the polynomial fold. -/
@[expose] public section
namespace RKPilot.SmallStep.CoupledTransport
open Set A06 ParallelWeightedTransport
open CommonTarget (source)
noncomputable section

variable {n : ℕ} {T : Table n} {k l H Z A : ℝ}

/-- Inner physical height of a graph whose excess over the fold parabola is W. -/
def graphHeight (k : ℝ) (W : ℝ → ℝ) (x : ℝ) := A05.graph k (W x) x

/-- Horizontal output of the continued RK branch on this graph. -/
def graphBase (T : Table n) (k l H : ℝ) (W : ℝ → ℝ) (x : ℝ) :=
  projection T k l H (W x) x

structure TubeProfile (Z : ℝ) (W : ℝ → ℝ) : Prop where
  bound : ∀ x ∈ Icc 0 Z, |W x| ≤ 1/8
  slope : LipschitzOnWith 1 W (Icc 0 Z)

/-- The inward graph identity only where both abscissae belong to the retained domain. -/
def InwardInvariant (T : Table n) (k l H Z : ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc 0 Z, let t := graphBase T k l H W x
    t ∈ Icc 0 Z → (step T k l H (source x (graphHeight k W x))).2 = graphHeight k W t

variable (b : Box T k l H Z) {W : ℝ → ℝ}

private theorem abs_in_box {x : ℝ} (hx : x ∈ Icc 0 Z) : |x| ≤ Z := by
  simpa only [abs_of_nonneg hx.1] using hx.2

include b in
/-- S2.23's projected order on the entire graph at a fixed parameter. -/
theorem graphBase_strictMono (p : TubeProfile Z W) :
    StrictMonoOn (graphBase T k l H W) (Icc 0 Z) := by
  intro x hx y hy hxy
  have dom {v : ℝ} (hv : v ∈ Icc 0 Z) :=
    b.mem_domain (abs_in_box hv) ((p.bound v hv).trans_lt (by norm_num : (1:ℝ)/8 < 1/4))
  have rateLip := rate_source_bound T zero_le_one b.rows b.weights b.parameter (dom hx) (dom hy)
  have slope := p.slope.dist_le_mul y hy x hx
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_of_pos (sub_pos.mpr hxy)] at slope
  simp only [abs_neg, abs_of_pos b.step_pos, abs_of_pos (sub_pos.mpr hxy), one_mul, mul_one] at rateLip
  have lip : rate T k l (-H) (y,W y) - rate T k l (-H) (x,W x) ≤ 3*(y-x) := by
    have small : 36*H ≤ 1 := by linarith only [b.step_le]
    linarith only [(le_abs_self _).trans rateLip, slope,
      mul_le_mul_of_nonneg_right small (sub_nonneg.mpr hxy.le)]
  unfold graphBase projection
  have coeff : 0 < 1-3*H := by linarith only [b.step_le]
  linarith only [mul_le_mul_of_nonneg_left lip b.step_pos.le, mul_pos coeff (sub_pos.mpr hxy)]

include b in
/-- Each target with outward room has one predecessor in the whole retained interval.
The two-sided mesh estimate refers to its actual RK displacement. -/
theorem graph_predecessor (p : TubeProfile Z W) {t : ℝ} (left : 0 ≤ t) (room : t+H ≤ Z) :
    ∃ x ∈ Icc 0 Z, graphBase T k l H W x = t ∧ x-t ∈ Icc (H/4) (3*H/4) ∧
      ∀ y ∈ Icc 0 Z, graphBase T k l H W y = t → y = x := by
  let f := graphBase T k l H W
  have ends : t ≤ t+H := by linarith only [b.step_pos]
  have sub := Icc_subset_Icc left room
  have cont : ContinuousOn f (Icc t (t+H)) := by
    intro x hx
    have hx' := sub hx
    have hr := (rate_smooth T zero_le_one b.rows b.parameter
      (b.mem_domain (abs_in_box hx') ((p.bound x hx').trans_lt (by norm_num)))).continuousAt
    have arg := continuousWithinAt_id.prodMk ((p.slope.continuousOn.mono sub) x hx)
    exact continuousWithinAt_id.sub (continuousWithinAt_const.mul (hr.comp_continuousWithinAt (f := fun v => (v,W v)) arg))
  have speeds {x : ℝ} (hx : x ∈ Icc 0 Z) :=
    speed b (abs_in_box hx) (p.bound x hx)
  have lo := (speeds (sub (left_mem_Icc.mpr ends))).1
  have hi := (speeds (sub (right_mem_Icc.mpr ends))).2
  have bracket : t ∈ Icc (f t) (f (t+H)) := by
    dsimp [f, graphBase, projection]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left lo b.step_pos.le,
      mul_le_mul_of_nonneg_left hi b.step_pos.le, b.step_pos]
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc ends cont bracket
  have bounds := speeds (sub hx)
  refine ⟨x,sub hx,eq,?_,fun y hy ey =>
    (graphBase_strictMono b p).injOn hy (sub hx) (ey.trans eq.symm)⟩
  change x-H*rate T k l (-H) (x,W x) = t at eq
  constructor <;> linarith only [eq, mul_le_mul_of_nonneg_left bounds.1 b.step_pos.le,
    mul_le_mul_of_nonneg_left bounds.2 b.step_pos.le]

/-- A is the inner edge of the incoming collar. The edges are numbered outward. -/
structure StoppedChain (T : Table n) (k l H Z A : ℝ) (W : ℝ → ℝ) (z : ℕ → ℝ) (N : ℕ) : Prop
    extends NumericalPrefix T k l H Z (graphHeight k W) z N where
  first : ∀ i < N, z i < A
  terminal : z N ∈ Ico A (A+3*H/4)
  nodes : ∀ i ≤ N, z i ∈ Icc 0 Z
  mesh : ∀ i < N, z (i+1)-z i ∈ Icc (H/4) (3*H/4)
  unique_source : ∀ i < N, ∀ x ∈ Icc 0 Z, graphBase T k l H W x = z i → x = z (i+1)

theorem StoppedChain.distance {z : ℕ → ℝ} {N : ℕ} (c : StoppedChain T k l H Z A W z N)
    {i : ℕ} (hi : i ≤ N) : z i ∈ Icc (i*(H/4)) (i*(3*H/4)) := by
  induction i with
  | zero => simp [c.section_node]
  | succ i ih =>
    obtain ⟨lo,hi'⟩ := ih (by omega)
    obtain ⟨a,d⟩ := c.mesh i (by omega)
    simp only [Nat.cast_succ]
    constructor <;> linarith

include b in
/-- Construct all numerical nodes from the section, stopping at the first collar entry.
Neither a node list, a length, nor a specified outer point is an input. -/
theorem exists_stopped_chain (p : TubeProfile Z W) (inv : InwardInvariant T k l H Z W)
    (start : 0 < A) (room : A+H ≤ Z) :
    ∃ (z : ℕ → ℝ) (N : ℕ), StoppedChain T k l H Z A W z N := by
  classical
  let pred := fun t : ℝ => if h : 0 ≤ t ∧ t < A then
    (graph_predecessor b p h.1 (by linarith only [room,h.2])).choose else t
  let z := fun i : ℕ => pred^[i] 0
  have node0 : z 0 = 0 := rfl
  have next (i : ℕ) (lo : 0 ≤ z i) (hi : z i < A) :
      z (i+1) ∈ Icc 0 Z ∧ graphBase T k l H W (z (i+1)) = z i ∧
      z (i+1)-z i ∈ Icc (H/4) (3*H/4) ∧
      ∀ y ∈ Icc 0 Z, graphBase T k l H W y = z i → y = z (i+1) := by
    have recur : z (i+1) = pred (z i) := Function.iterate_succ_apply' pred i 0
    rw [recur, show pred (z i) = _ from dite_eq_left (And.intro lo hi)]
    exact (graph_predecessor b p lo (by linarith only [room,hi])).choose_spec
  have nodes (i : ℕ) : z i ∈ Icc 0 Z := by
    induction i with
    | zero => exact ⟨le_rfl,b.radius⟩
    | succ i ih =>
      by_cases hi : z i < A
      · exact (next i ih.1 hi).1
      · have recur : z (i+1) = pred (z i) := Function.iterate_succ_apply' pred i 0
        rwa [recur, show pred (z i) = z i from dite_eq_right (fun h => hi h.2)]
  have reaches : ∃ i, A ≤ z i := by
    by_contra! miss
    have lower (i : ℕ) : i*(H/4) ≤ z i := by
      induction i with
      | zero => simp [node0]
      | succ i ih =>
        have d := (next i (nodes i).1 (miss i)).2.2.1.1
        rw [Nat.cast_succ]
        linarith
    obtain ⟨j,hj⟩ := exists_nat_gt (A/(H/4))
    have beyond := (div_lt_iff₀ (by linarith only [b.step_pos] : 0 < H/4)).mp hj
    exact (miss j).not_ge (beyond.le.trans (lower j))
  let N := Nat.find reaches
  have first : ∀ i < N, z i < A := fun i hi => lt_of_not_ge (Nat.find_min reaches hi)
  have hit : A ≤ z N := Nat.find_spec reaches
  have pos : N ≠ 0 := by intro e; rw [e,node0] at hit; exact start.not_ge hit
  obtain ⟨j,ej⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have hlast : j < N := by omega
  have last := (next j (nodes j).1 (first j hlast)).2.2.1.2
  have upper : z N < A+3*H/4 := by rw [ej]; linarith only [last,first j hlast]
  have edge (i : ℕ) (hi : i < N) := next i (nodes i).1 (first i hi)
  refine ⟨z,N,⟨⟨node0,?_,?_,?_⟩,first,⟨hit,upper⟩,fun i _ => nodes i,
    fun i hi => (edge i hi).2.2.1,fun i hi => (edge i hi).2.2.2⟩⟩
  · intro i _
    refine ⟨abs_in_box (nodes _),?_⟩
    simpa [graphHeight,A05.graph] using p.bound (z (i+1)) (nodes _)
  · intro i hi
    linarith only [first i hi,room]
  · intro i hi
    have eq := (edge i hi).2.1
    have snd := inv (z (i+1)) (nodes _) (eq ▸ nodes i)
    exact Prod.ext ((step_graph_fst ..).trans eq) (eq ▸ snd)

/-- The terminal phase belongs to the half-open fundamental arc. Its outer end maps
to A in one genuine step on the same graph. -/
theorem StoppedChain.fundamental_arc {z : ℕ → ℝ} {N : ℕ}
    (c : StoppedChain T k l H Z A W z N) (b : Box T k l H Z) (w : TubeProfile Z W)
    (inv : InwardInvariant T k l H Z W) (hA : 0 < A) (room : A+H ≤ Z) :
    ∃ a ∈ Icc 0 Z, graphBase T k l H W a = A ∧
      step T k l H (source a (graphHeight k W a)) = source A (graphHeight k W A) ∧
      z N ∈ Ico A a ∧ ∀ y ∈ Icc 0 Z, graphBase T k l H W y = A → y = a := by
  obtain ⟨a,ha,ea,_,unique⟩ := graph_predecessor b w hA.le room
  have aIn : A ∈ Icc 0 Z := ⟨hA.le,by linarith only [room,b.step_pos]⟩
  have pos : N ≠ 0 := by
    intro e
    have := c.terminal.1
    rw [e,c.section_node] at this
    exact hA.not_ge this
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have endpoint := congrArg Prod.fst (c.numerical j (Nat.lt_succ_self j))
  have e : graphBase T k l H W (z (j+1)) = z j := (step_graph_fst ..).symm.trans endpoint
  have inside : z (j+1) < a := by
    apply lt_of_not_ge
    intro rev
    have order := (graphBase_strictMono b w).monotoneOn ha (c.nodes _ le_rfl) rev
    rw [ea,e] at order
    exact (c.first j (Nat.lt_succ_self j)).not_ge order
  exact ⟨a,ha,ea,Prod.ext ((step_graph_fst ..).trans ea) (ea ▸ inv a ha (ea ▸ aIn)),
    ⟨c.terminal.1,inside⟩,unique⟩

/-- Two choices of witnesses for the same retained graph have the same stop and the
same nodes through that stop. Values of the numbering beyond it play no role. -/
theorem StoppedChain.unique {z y : ℕ → ℝ} {N M : ℕ}
    (c : StoppedChain T k l H Z A W z N) (d : StoppedChain T k l H Z A W y M) :
    N = M ∧ ∀ i ≤ N, z i = y i := by
  have agree (i : ℕ) (hi : i ≤ N) (hj : i ≤ M) : z i = y i := by
    induction i with
    | zero => exact c.section_node.trans d.section_node.symm
    | succ i ih =>
      have edge := (step_graph_fst ..).symm.trans (congrArg Prod.fst (d.numerical i (by omega)))
      exact (c.unique_source i (by omega) (y (i+1)) (d.nodes _ hj)
        (edge.trans (ih (by omega) (by omega)).symm)).symm
  have same : N = M := by
    rcases lt_trichotomy N M with h | h | h
    · exact False.elim ((d.first N h).not_ge ((agree N le_rfl h.le) ▸ c.terminal.1))
    · exact h
    · exact False.elim ((c.first M h).not_ge ((agree M h.le le_rfl).symm ▸ d.terminal.1))
  exact ⟨same, fun i hi => agree i hi (same ▸ hi)⟩

end
end RKPilot.SmallStep.CoupledTransport
