module
public import RKPilot.GeneralTableau.DotMatchedCellPair
import all RKPilot.GeneralTableau.Collar
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

/-- Each mesh has its own last node. Comparisons end at the same
interior point T, even if both meshes overshoot it. -/
structure MeshTrace (T h D b : ℝ) (law : ℝ → ℝ → ℝ) (k : ℕ) (u v : ℕ → ℝ) : Prop where
  positive : 0 < k
  start : u 0 = 0
  reach : T ≤ u k
  before : ∀ i < k, u i < T
  strict : ∀ i < k, u i < u (i+1)
  data : ∀ i < k, ∃ q : ℝ,
    (∀ x ∈ Icc (u i) (u (i+1)),
      |q-law x (v i+(x-u i)*q)| ≤ D*h) ∧
    v (i+1) = v i+(u (i+1)-u i)*q ∧
    (T ≤ u (i+1) → |v i+(T-u i)*q-b| ≤ D*h)

def stableLaw (law : ℝ → ℝ → ℝ) (T L : ℝ) :=
  ∀ x ∈ Icc 0 T, ∃ a, -L ≤ a ∧ ∀ y z, law x y-law x z = a*(y-z)

private theorem exponential_step {l L E a p q x : ℝ} (l0 : 0 ≤ l) (L0 : 0 ≤ L)
    (small : l*L ≤ 1/2) (al : -L ≤ a)
    (err : |p-q-a*x| ≤ E) :
    |x| ≤ Real.exp (2*L*l)*(|x+l*(p-q)|+l*E) := by
  have den : 0 < 1-l*L := by linarith only [small]
  have b := mul_le_mul_of_nonneg_left al l0
  have aa : 1-l*L ≤ 1+l*a := by linarith only [b]
  have ap := den.trans_le aa
  have c : (1-l*L)*|x| ≤ |x+l*(p-q)|+l*E := by
    refine (mul_le_mul_of_nonneg_right aa (abs_nonneg _)).trans ?_
    rw [← abs_of_pos ap,← abs_mul,
      show (1+l*a)*x = (x+l*(p-q))-l*(p-q-a*x) by ring]
    refine (abs_sub ..).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_nonneg l0]
    exact mul_le_mul_of_nonneg_left err l0
  have inv : (1-l*L)⁻¹ ≤ Real.exp (2*L*l) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [inv_le_iff_one_le_mul₀ den]
    nlinarith only [mul_le_mul_of_nonneg_left small (mul_nonneg l0 L0)]
  have n0 := (mul_nonneg den.le (abs_nonneg x)).trans c
  exact (inv_mul_cancel_left₀ den.ne' |x|).symm.le.trans
    (mul_le_mul inv c (mul_nonneg den.le (abs_nonneg _)) (Real.exp_pos _).le)

private theorem merge_step {x y T L D h s a b p q : ℝ} {law : ℝ → ℝ → ℝ}
    (Dp : 0 ≤ D) (hp : 0 < h) (sp : 0 < s)
    (stable : stableLaw law T L) (L0 : 0 ≤ L) (hx : x ∈ Icc 0 T)
    (xy : x ≤ y) (yt : y ≤ T) (sm : (y-x)*L ≤ 1/2)
    (ha : |p-law x a| ≤ D*h) (hb : |q-law x b| ≤ D*s)
    (endpt : |(a+(y-x)*p)-(b+(y-x)*q)| ≤
      Real.exp (2*L*(T-y))*(D*(h+s)*(1+(T-y)))) :
    |a-b| ≤ Real.exp (2*L*(T-x))*(D*(h+s)*(1+(T-x))) := by
  obtain ⟨c,cl,sub⟩ := stable x hx
  have d : |p-q-c*(a-b)| ≤ D*(h+s) := by
    rw [← sub,show p-q-(law x a-law x b)=(p-law x a)-(q-law x b) by ring,mul_add]
    exact (abs_sub ..).trans (add_le_add ha hb)
  refine (exponential_step (sub_nonneg.mpr xy) L0 sm cl d).trans ?_
  rw [show a-b+(y-x)*(p-q)=(a+(y-x)*p)-(b+(y-x)*q) by ring]
  have nonneg := sub_nonneg.mpr yt
  have e : 1 ≤ Real.exp (2*L*(T-y)) := Real.one_le_exp_iff.mpr (by positivity)
  have u : (y-x)*(D*(h+s)) ≤ Real.exp (2*L*(T-y))*((y-x)*(D*(h+s))) :=
    le_mul_of_one_le_left (mul_nonneg (sub_nonneg.mpr xy) (by positivity)) e
  refine (mul_le_mul_of_nonneg_left (add_le_add endpt u) (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_add,← mul_assoc,← Real.exp_add,show 2*L*(y-x)+2*L*(T-y)=2*L*(T-x) by ring]
  ring


set_option maxHeartbeats 1200000 in
theorem MeshTrace.compare {h s T D b L : ℝ} {law : ℝ → ℝ → ℝ}
    {k l : ℕ} {u v y z : ℕ → ℝ}
    (m : MeshTrace T h D b law k u v) (n : MeshTrace T s D b law l y z)
    (Dp : 0 ≤ D) (hp : 0 < h) (sp : 0 < s)
    (stable : stableLaw law T L) (L0 : 0 ≤ L)
    (small : ∀ i < k, (u (i+1)-u i)*L ≤ 1/2) :
    |v 0-z 0| ≤ Real.exp (2*L*T)*(D*(h+s)*(1+T)) := by
  classical
  choose! p pe pv pend using m.data
  choose! q qe qv qend using n.data
  let A := fun i x => v i+(x-u i)*p i
  let B := fun j x => z j+(x-y j)*q j
  let cost := fun x => Real.exp (2*L*(T-x))*(D*(h+s)*(1+(T-x)))
  have bound (N i j : ℕ) (hi : i < k) (hj : j < l) (len : k-i+(l-j) ≤ N)
      (x : ℝ) (hx : x ∈ Ico 0 T) (mx : x ∈ Ico (u i) (u (i+1)))
      (nx : x ∈ Ico (y j) (y (j+1))) : |A i x-B j x| ≤ cost x := by
    induction N generalizing i j x with
    | zero => omega
    | succ N ih =>
      let t := min T (min (u (i+1)) (y (j+1)))
      have xt : x < t := lt_min hx.2 (lt_min mx.2 nx.2)
      have tt : t ≤ T := min_le_left ..
      have um : t ≤ u (i+1) := (min_le_right ..).trans (min_le_left ..)
      have ym : t ≤ y (j+1) := (min_le_right ..).trans (min_le_right ..)
      have sm := (mul_le_mul_of_nonneg_right (sub_le_sub um mx.1) L0).trans (small i hi)
      refine merge_step Dp hp sp stable L0 (Ico_subset_Icc_self hx) xt.le tt sm
        (pe i hi x (Ico_subset_Icc_self mx)) (qe j hj x (Ico_subset_Icc_self nx)) ?_
      rw [show A i x+(t-x)*p i = A i t by unfold A; ring,
        show B j x+(t-x)*q j = B j t by unfold B; ring]
      rcases tt.eq_or_lt with eq|lt
      · rw [eq,sub_self,mul_zero,Real.exp_zero,add_zero,mul_one,one_mul,mul_add]
        exact (abs_sub_le _ b _).trans (add_le_add (pend i hi (eq ▸ um))
          (by rw [abs_sub_comm]; exact qend j hj (eq ▸ ym)))
      have tx : t ∈ Ico 0 T := ⟨hx.1.trans xt.le,lt⟩
      have nextA (e : t = u (i+1)) : i+1 < k ∧ t ∈ Ico (u (i+1)) (u (i+2)) ∧
          A i t = A (i+1) t := by
        have suc : i+1 < k := by
          by_contra bad
          have last : i+1 = k := by omega
          have lastT := m.reach
          rw [← last,← e] at lastT
          exact lt.not_ge lastT
        rw [e]
        exact ⟨suc,⟨le_rfl,m.strict _ suc⟩,by simp only [A,sub_self,zero_mul,add_zero]; exact (pv i hi).symm⟩
      have nextB (e : t = y (j+1)) : j+1 < l ∧ t ∈ Ico (y (j+1)) (y (j+2)) ∧
          B j t = B (j+1) t := by
        have suc : j+1 < l := by
          by_contra bad
          have last : j+1 = l := by omega
          have lastT := n.reach
          rw [← last,← e] at lastT
          exact lt.not_ge lastT
        rw [e]
        exact ⟨suc,⟨le_rfl,n.strict _ suc⟩,by simp only [B,sub_self,zero_mul,add_zero]; exact (qv j hj).symm⟩
      rcases um.eq_or_lt with am|am
      · obtain ⟨i',ha,ea⟩ := nextA am
        rw [ea]
        rcases ym.eq_or_lt with bm|bm
        · obtain ⟨j',hb,eb⟩ := nextB bm
          rw [eb]
          exact ih _ _ i' j' (by omega) _ tx ha hb
        · exact ih _ _ i' hj (by omega) _ tx ha ⟨nx.1.trans xt.le,bm⟩
      · have bm : t = y (j+1) := ym.eq_or_lt.resolve_right (fun bad =>
          (lt_irrefl t) (lt_min lt (lt_min am bad)))
        obtain ⟨j',hb,eb⟩ := nextB bm
        rw [eb]
        exact ih _ _ hi j' (by omega) _ tx ⟨mx.1.trans xt.le,am⟩ hb
  have a := m.strict 0 m.positive
  have e := n.strict 0 n.positive
  rw [m.start] at a
  rw [n.start] at e
  have t0 := m.before 0 m.positive
  rw [m.start] at t0
  have res := bound (k+l) 0 0 m.positive n.positive (by omega) 0 ⟨le_rfl,t0⟩
    ⟨m.start.le,a⟩ ⟨n.start.le,e⟩
  simpa [A,B,cost,m.start,n.start] using res


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
