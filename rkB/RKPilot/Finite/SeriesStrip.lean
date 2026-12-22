module
public import RKPilot.Finite.SeriesGrade

/-! Split a polynomial into its constant spatial column and the quotient by the spatial variable. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra
variable {K L : Type} [CommRing K] [CommRing L] {p q u v : Poly K} {n m : ℕ}

@[simp] theorem C_zero : C (0:K) = 0 := single_zero _
@[simp] theorem C_one : C (1:K) = 1 := rfl
@[simp] theorem C_add (a b : K) : C (a+b) = C a + C b := by simp [C]
@[simp] theorem C_mul (a b : K) : C (a*b) = C a*C b := by simp [C,single_mul_single]
theorem C_pow (a : K) (n : ℕ) : C (a^n) = C a^n := by
  induction n with
  | zero => simp
  | succ _ h => simp only [pow_succ,C_mul,h]

theorem combine (p : Poly K) :
    (∑ i ∈ p.coeff.support, single i (p.coeff i)) = p := by
  ext
  simp only [coeff_sum,coeff_single]
  rw [show (∑ i ∈ p.coeff.support, Finsupp.single i (p.coeff i)) = _ from
    Finsupp.sum_single p.coeff]

@[simp] theorem tail_zero : tail (0 : Poly K) = 0 := by simp [tail]
theorem tail_add (p q : Poly K) : tail (p+q) = tail p+tail q := by
  unfold tail
  rw [coeff_add,Finsupp.sum_add_index'] <;> intros <;> split <;> simp

theorem tail_single (i : Index) (r : K) :
    tail (single i r) = if i.1 = 0 then 0 else single (i.1-1,i.2) r := by
  simp only [tail,coeff_single]
  rw [Finsupp.sum_single_index (by simp)]

@[simp] theorem tail_coeff (i : Index) : (tail p).coeff i = p.coeff (i.1+1,i.2) := by
  induction p using induction_linear with
  | zero => simp
  | add p q a b => simp [tail_add,a,b]
  | single j r =>
    rw [tail_single]
    split
    · rename_i h
      have e : j ≠ (i.1+1,i.2) := fun he => by rw [he] at h; simp at h
      simp [e]
    rename_i h
    simp only [coeff_single,Finsupp.single_apply]
    rcases j with ⟨a,b⟩
    rcases i with ⟨c,d⟩
    simp only [Prod.mk.injEq] at *
    split <;> split <;> first | rfl | omega

theorem Same.tail (a : Same (n+10) p q) : Same n (Series.tail p) (Series.tail q) := by
  intro i h; simp only [tail_coeff]; exact a _ (by simp only [grade] at *; omega)

theorem tail_low (a : Low (n+10) p) : Low n (tail p) := by
  intro i h; simp only [tail_coeff]; exact a _ (by simp only [grade] at *; omega)

theorem axis_low (a : Low n p) : Low n (axis p) := by
  intro i h; simp [a i h]

@[simp] theorem axis_zero : axis (0 : Poly K) = 0 := by ext; simp
theorem axis_add (p q : Poly K) : axis (p+q) = axis p+axis q := by
  ext; simp; split <;> simp
theorem axis_single (i : Index) (r : K) :
    axis (single i r) = if i.1 = 0 then single i r else 0 := by
  ext j
  split
  · rename_i a
    by_cases e : i = j
    · subst j; simp [a]
    simp [e]
  rename_i a
  by_cases e : i = j
  · subst j; simp [a]
  simp [e]

theorem split (p : Poly K) : X * tail p + axis p = p := by
  induction p using induction_linear with
  | zero => simp
  | add p q a b => rw [tail_add,axis_add,mul_add,add_add_add_comm,a,b]
  | single i r =>
    rw [tail_single,axis_single]
    split
    · simp
    rename_i h
    have e : (1,0) + (i.1-1,i.2) = i := by ext <;> simp; omega
    simp [X,single_mul_single,e]

abbrev lift (f : K →+* L) : Poly K →+* Poly L := mapRingHom Index f
@[simp] theorem lift_X (f : K →+* L) : lift f X = X := by simp [lift,X]
@[simp] theorem lift_S (f : K →+* L) : lift f S = S := by simp [lift,S]
@[simp] theorem lift_C (f : K →+* L) (x : K) : lift f (C x) = C (f x) := by simp [lift,C]
@[simp] theorem lift_trim (f : K →+* L) (p : Poly K) (n : ℕ) :
    lift f (trim n p) = trim n (lift f p) := by ext; simp [lift]; split <;> simp
@[simp] theorem lift_axis (f : K →+* L) (p : Poly K) :
    lift f (axis p) = axis (lift f p) := by ext; simp [lift]; split <;> simp
@[simp] theorem lift_tail (f : K →+* L) (p : Poly K) :
    lift f (tail p) = tail (lift f p) := by ext; simp [lift]

end Series

end
end RKPilot.Physical.Finite
