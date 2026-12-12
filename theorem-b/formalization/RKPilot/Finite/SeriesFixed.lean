module
public import RKPilot.Finite.SeriesTriangular

/-! Finite stabilization of the triangular recurrence and exact recovery of the two parts of its source. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

variable {K : Type} [CommRing K] {n m : ℕ} {b d : Vector K}

structure Closer (n : ℕ) (b d : Vector K) : Prop extends Near n b d where
  upper : Same (n+1-10) b.V d.V
  column : Same (n+1) b.B d.B

namespace Near
variable (e : Near n b d) (a : Data K) (m : ℕ)
include e

theorem fast_update (i : Stage) (h : Same (n+1-10) b.V d.V) :
    Same (n+1-10) ((a.rule m).fast b i) ((a.rule m).fast d i) :=
  ((e.gain a m i).weaken (by omega)).mul (((Same.rfl _ _).add h).add
    ((e.gap a m i).weaken (by omega)))

theorem push : Closer n (a.push m b) (a.push m d) := by
  have l := (e.source a m).trim m
  have v := l.down.mul_left (C (a.c+a.c))
  have c := l.axis
  refine ⟨⟨v.weaken (by omega),c.weaken (by omega),?_,?_⟩,v,c⟩
  · intro i
    exact (((((e.graph.boost_left (high_add high_X high_X)).weaken (by omega)).add e.cost).add
      ((e.rem a m i).weaken (by omega))).trim m)
  intro i
  exact (((e.gain a m i).weaken (by omega)).mul
    ((e.W a m).add ((e.gap a m i).weaken (by omega)))).trim m

end Near

theorem Closer.push (e : Closer n b d) (a : Data K) (m : ℕ) :
    Near (n+1) (a.push m b) (a.push m d) := by
  have i := e.toNear.push a m
  refine ⟨i.upper,i.column,fun j => ?_,fun j => (e.fast_update a m j e.upper).trim m⟩
  exact ((((e.upper.boost_left (high_add high_X high_X)).weaken (by omega)).add e.column).add
    (e.rem a m j)).trim m

theorem low_mul_C {p : Poly K} (h : Low n p) (u : K) : Low n (C u*p) := by
  intro i hi
  rw [coeff_mul,C,coeff_single,Finsupp.sum_single_index (by simp)]
  apply Finset.sum_eq_zero
  intro j hj
  by_cases a : j = i
  · subst j; simp [h _ hi]
  simp [a]

structure Bound (n : ℕ) (b : Vector K) : Prop where
  graph : Low n b.V
  column : Low n b.B
  normal : ∀ i, Low n (b.U i)
  fast : ∀ i, Low n (b.F i)

theorem Near.eq (a : Near (n+10) b d) (p : Bound n b) (q : Bound n d) : b = d := by
  have v := a.graph
  rw [Nat.add_sub_cancel] at v
  have h := v.eq p.graph q.graph
  have j := (a.cost.weaken (Nat.le_add_right n 10)).eq p.column q.column
  have k := funext fun i => ((a.normal i).weaken (Nat.le_add_right n 10)).eq (p.normal i) (q.normal i)
  have l := funext fun i => ((a.fast i).weaken (by omega)).eq (p.fast i) (q.fast i)
  cases b
  cases d
  simp_all only

namespace Data
variable (a : Data K) (m : ℕ)
theorem push_bound (b : Vector K) : Bound m (a.push m b) := by
  refine ⟨low_mul_C ?_ _,axis_low (trim_low _ _),fun _ => trim_low _ _,fun _ => trim_low _ _⟩
  exact tail_low fun i hi => trim_low _ _ _ (by omega)

theorem solve_bound (j : ℕ) : Bound m (a.solve m j) := by
  cases j with
  | zero =>
    have h : Low m (0:Poly K) := by intro i _; simp
    exact ⟨h,h,fun _ => h,fun _ => h⟩
  | succ j => exact a.push_bound m _

theorem attract (n j l : ℕ) : Near n (a.solve m (j+2*n)) (a.solve m (l+2*n)) := by
  induction n with
  | zero => exact ⟨Same.zero _ _,Same.zero _ _,fun _ => Same.zero _ _,fun _ => Same.zero _ _⟩
  | succ n h =>
    rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]
    exact (h.push a m).push a m

theorem stable {j : ℕ} (h : 2*(m+10) ≤ j) : a.solve m j = a.trial m := by
  have e := a.attract m (m+10) (j-2*(m+10)) 10
  rw [Nat.sub_add_cancel h,show 10+2*(m+10) = 2*m+30 by omega] at e
  exact e.eq (a.solve_bound m _) (a.solve_bound m _)

theorem fixed : a.push m (a.trial m) = a.trial m :=
  a.stable m (j := 2*m+30+1) (by omega)

theorem fixed_parts (hc : (a.c+a.c)+(a.c+a.c) = 1) :
    let b := a.trial m
    (X+X)*b.V+b.B = trim m ((a.rule m).source b) := by
  let p := trim m ((a.rule m).source (a.trial m))
  change (X+X)*(a.trial m).V+(a.trial m).B = p
  conv_lhs => rw [← a.fixed m]
  change (X+X)*(C (a.c+a.c)*tail p)+axis p = p
  have e : C (a.c+a.c)+C (a.c+a.c) = 1 := by rw [← C_add,hc,C_one]
  rw [← mul_assoc,add_mul,← mul_add,e,mul_one,split]

end Data

end Series

end
end RKPilot.Physical.Finite
