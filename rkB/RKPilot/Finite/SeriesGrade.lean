module
public import RKPilot.StatementB
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift

/-! Grading of the two-variable inner expansion. A spatial degree costs 10 and a slow degree costs 21. The extra unit makes the spatial derivative multiplied by the slow parameter strictly triangular. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

abbrev Index := ℕ × ℕ
abbrev Poly (K : Type) [Semiring K] := AddMonoidAlgebra K Index
def grade (i : Index) := 10*i.1 + 21*i.2
theorem grade_add (i j : Index) : grade (i+j) = grade i + grade j := by
  simp only [grade,Prod.fst_add,Prod.snd_add]; omega

variable {K : Type} [CommRing K] {p q u v : Poly K} {n m : ℕ}

def X : Poly K := single (1,0) 1
def S : Poly K := single (0,1) 1
def C (r : K) : Poly K := single 0 r

def Same (n : ℕ) (p q : Poly K) := ∀ i, grade i < n → p.coeff i = q.coeff i
abbrev High (n : ℕ) (p : Poly K) := Same n p 0
def Low (n : ℕ) (p : Poly K) := ∀ i, n ≤ grade i → p.coeff i = 0
def trim (n : ℕ) (p : Poly K) : Poly K :=
  .ofCoeff (p.coeff.filter fun i => grade i < n)
def axis (p : Poly K) : Poly K := .ofCoeff (p.coeff.filter fun i => i.1 = 0)
def tail (p : Poly K) : Poly K :=
  p.coeff.sum fun i r => if i.1 = 0 then 0 else single (i.1-1,i.2) r

@[simp] theorem trim_coeff (i : Index) :
    (trim n p).coeff i = if grade i < n then p.coeff i else 0 :=
  Finsupp.filter_apply .. 
@[simp] theorem axis_coeff (i : Index) :
    (axis p).coeff i = if i.1 = 0 then p.coeff i else 0 :=
  Finsupp.filter_apply ..

theorem trim_low (n : ℕ) (p : Poly K) : Low n (trim n p) := by
  intro i h; simp [not_lt.mpr h]

theorem trim_same (n : ℕ) (p : Poly K) : Same n (trim n p) p := by
  intro i h; simp [h]

namespace Same

theorem rfl (n : ℕ) (p : Poly K) : Same n p p := fun _ _ => Eq.refl _
theorem zero (p q : Poly K) : Same 0 p q := fun _ h => absurd h (Nat.not_lt_zero _)
theorem weaken (a : Same n p q) (h : m ≤ n) : Same m p q :=
  fun i e => a i (e.trans_le h)
theorem symm (a : Same n p q) : Same n q p := fun i h => (a i h).symm
theorem trans (a : Same n p q) (b : Same n q v) : Same n p v :=
  fun i h => (a i h).trans (b i h)

theorem eq (a : Same n p q) (h : Low n p) (k : Low n q) : p = q := by
  ext i
  rcases lt_or_ge (grade i) n with b|b
  · exact a _ b
  rw [h _ b,k _ b]

theorem add (a : Same n p q) (b : Same n u v) : Same n (p+u) (q+v) := by
  intro i h; simp [a i h,b i h]

theorem sub (a : Same n p q) (b : Same n u v) : Same n (p-u) (q-v) := by
  intro i h; simp [a i h,b i h]

theorem high (a : Same n p q) : High n (p-q) := by simpa using a.sub (rfl n q)

theorem of_high (a : High n (p-q)) : Same n p q := by
  intro i h
  simpa [sub_eq_zero] using a i h

theorem trim (a : Same n p q) (m : ℕ) : Same n (Series.trim m p) (Series.trim m q) := by
  intro i h; simp [a i h]

theorem axis (a : Same n p q) : Same n (Series.axis p) (Series.axis q) := by
  intro i h; simp [a i h]

end Same

theorem high_iff : High n p ↔ ∀ i ∈ p.coeff.support, n ≤ grade i := by
  simp only [High,Same,coeff_zero,Finsupp.zero_apply,Finsupp.mem_support_iff]
  exact forall_congr' fun i => by rw [← not_lt]; tauto

theorem high_mul (a : High n p) (b : High m q) : High (n+m) (p*q) := by
  intro i h
  rw [coeff_mul,coeff_zero,Finsupp.zero_apply]
  apply Finset.sum_eq_zero
  intro j hj
  apply Finset.sum_eq_zero
  intro k hk
  have l := high_iff.mp a j hj
  have u := high_iff.mp b k hk
  exact ite_eq_right fun e => by rw [← e,grade_add] at h; omega

theorem high_none (p : Poly K) : High 0 p := Same.zero _ _
theorem high_X : High 10 (X : Poly K) := by
  intro i h
  have a : (1,0) ≠ i := fun e => by rw [← e] at h; norm_num [grade] at h
  simp [X,a]
theorem high_S : High 21 (S : Poly K) := by
  intro i h
  have a : (0,1) ≠ i := fun e => by rw [← e] at h; norm_num [grade] at h
  simp [S,a]

namespace Same

theorem boost (a : Same n p q) (b : High m u) : Same (n+m) (p*u) (q*u) := by
  apply of_high; rw [← sub_mul]; exact high_mul a.high b

theorem boost_left (a : Same n p q) (b : High m u) : Same (n+m) (u*p) (u*q) := by
  rw [mul_comm u p,mul_comm u q]; exact a.boost b

theorem mul (a : Same n p q) (b : Same n u v) : Same n (p*u) (q*v) :=
  (a.boost (high_none _)).trans (b.boost_left (high_none _))

theorem mul_right (a : Same n p q) (v : Poly K) : Same n (p*v) (q*v) := a.mul (rfl _ _)
theorem mul_left (a : Same n p q) (v : Poly K) : Same n (v*p) (v*q) := (rfl _ _).mul a

theorem pow (a : Same n p q) (m : ℕ) : Same n (p^m) (q^m) := by
  induction m with
  | zero => simp [Same]
  | succ m ih => rw [pow_succ,pow_succ]; exact ih.mul a

theorem sum {ι : Type} {s : Finset ι} {f g : ι → Poly K} (h : ∀ i ∈ s, Same n (f i) (g i)) :
    Same n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro i hi
  simp only [coeff_sum,Finsupp.finsetSum_apply]
  exact Finset.sum_congr (.refl _) (fun j hj => h j hj i hi)

end Same

end Series

end
end RKPilot.Physical.Finite
