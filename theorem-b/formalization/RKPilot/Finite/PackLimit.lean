module
public import RKPilot.Finite.PackMass

/-! Joint control of the step degree and absolute integer coefficients under products, differences and shifted composition. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

def Span (p : Form) (a : ℤ) := ∀ i ∈ p.coeff.support, (i.2.2:ℤ) ≤ level i+a
structure Limit (p : Form) (a : ℤ) (r : ℝ) : Prop where
  span : Span p a
  size_le : size 5 p ≤ r

variable {p q : Form} {a b : ℤ} {r t : ℝ}

namespace Span
theorem weaken (e : Span p a) (l : a ≤ b) : Span p b :=
  fun i hi => (e i hi).trans (by linarith)

theorem zero (a : ℤ) : Span 0 a := by simp [Span]
theorem add (e : Span p a) (f : Span q a) : Span (p+q) a := by
  intro i hi
  rw [coeff_add] at hi
  rcases Finset.mem_union.mp (Finsupp.support_add hi) with h|h
  · exact e i h
  exact f i h

theorem neg (e : Span p a) : Span (-p) a := by
  simpa only [Span,coeff_neg,Finsupp.support_neg] using e

theorem atom {u : Slot} (k : ℤ) (l : (u.2.2:ℤ) ≤ level u+a) : Span (single u k) a := by
  intro i hi
  rw [coeff_single] at hi
  rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hi)]

theorem sum {ι : Type} {s : Finset ι} {f : ι → Form} (e : ∀ i ∈ s, Span (f i) a) :
    Span (∑ i ∈ s, f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | @insert i s hi h =>
    rw [Finset.sum_insert hi]
    exact (e _ (Finset.mem_insert_self ..)).add (h fun j hj => e j (Finset.mem_insert_of_mem hj))

theorem mul (e : Span p a) (f : Span q b) : Span (p*q) (a+b) := by
  rw [mul_def]
  apply sum
  intro i hi
  apply sum
  intro j hj
  apply atom
  have x := e i hi
  have y := f j hj
  simp only [level_add,Prod.snd_add]
  omega

theorem width (e : Span p a) (h : a ≤ 1) : Width p 1 := by
  intro i hi; have := e i hi; omega

end Span

namespace Limit
theorem up (e : Limit p a r) (l : a ≤ b) (k : r ≤ t) : Limit p b t :=
  ⟨e.span.weaken l,e.size_le.trans k⟩
theorem zero (a : ℤ) : Limit 0 a 0 := ⟨Span.zero _,size_zero _ |>.le⟩
theorem number (n : ℕ) : Limit (n:Form) 0 n := by
  refine ⟨?_,(size_num ..).le⟩
  induction n with
  | zero => simpa using Span.zero 0
  | succ n h =>
    rw [Nat.cast_succ]
    exact h.add (Span.atom (u := 0) 1 (by simp))
theorem atom (u : Slot) (a : ℤ) (h : (u.2.2:ℤ) ≤ level u+a) :
    Limit (single u 1) a (radius 5 u) :=
  ⟨Span.atom 1 h,by simp⟩
theorem mono (e : Limit p a r) (l : a ≤ b) : Limit p b r := e.up l le_rfl
theorem add (e : Limit p a r) (f : Limit q a t) : Limit (p+q) a (r+t) :=
  ⟨e.span.add f.span,(size_add ..).trans (add_le_add e.size_le f.size_le)⟩
theorem neg (e : Limit p a r) : Limit (-p) a r :=
  ⟨e.span.neg,by rw [size_neg]; exact e.size_le⟩
theorem sub (e : Limit p a r) (f : Limit q a t) : Limit (p-q) a (r+t) := by
  rw [sub_eq_add_neg]; exact e.add f.neg
theorem mul (e : Limit p a r) (f : Limit q b t) : Limit (p*q) (a+b) (r*t) :=
  ⟨e.span.mul f.span,(size_mul ..).trans (mul_le_mul e.size_le f.size_le
    (size_nonneg _ _) ((size_nonneg _ _).trans e.size_le))⟩
theorem times (n : ℕ) (e : Limit p a r) : Limit ((n:Form)*p) a (n*r) := by
  simpa only [zero_add] using (number n).mul e
theorem power (e : Limit p a r) (n : ℕ) : Limit (p^n) (n*a) (r^n) := by
  induction n with
  | zero =>
    simpa only [pow_zero,Nat.cast_zero,zero_mul,Nat.cast_one] using number 1
  | succ n h =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact h.mul e
theorem sum {ι : Type} {f : ι → Form} {g : ι → ℝ} {s : Finset ι}
    (e : ∀ i ∈ s, Limit (f i) a (g i)) : Limit (∑ i ∈ s, f i) a (∑ i ∈ s, g i) :=
  ⟨Span.sum fun i hi => (e i hi).span,(size_sum ..).trans (Finset.sum_le_sum fun i hi =>
    (e i hi).size_le)⟩

theorem check {v : Code} (e : Limit p 1 (10^5)) (f : Fits p v) (u : test v = true) :
    Quiet p :=
  verify f (small_of_size (e.span.width le_rfl) e.size_le) (e.span.width le_rfl) u

end Limit

end Pack

end
end RKPilot.Physical.Finite
