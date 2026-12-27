module
public import RKPilot.Finite.InnerTranslate

/-! Spatial degrees after evaluation of the coefficient lists. In particular the attack column is independent of the spatial variable. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

open Pack (Book Key)
def Short (m : ℕ) (p : P) := ∀ i ∈ p.coeff.support, i.1 ≤ m

namespace Short
variable {m : ℕ} {p q : P}

theorem zero (m : ℕ) : Short m 0 := by simp [Short]
theorem add (a : Short m p) (b : Short m q) : Short m (p+q) := by
  intro i hi
  rw [coeff_add] at hi
  rcases Finset.mem_union.mp (Finsupp.support_add hi) with h|h
  · exact a i h
  exact b i h
theorem sub (a : Short m p) (b : Short m q) : Short m (p-q) := by
  rw [sub_eq_add_neg]; exact a.add (by simpa [Short] using b)

theorem atom {i : Series.Index} (h : i.1 ≤ m) (r : ℂ) : Short m (single i r) := by
  intro j hj
  by_cases e : i = j
  · exact e ▸ h
  simp [e] at hj

theorem scale (a : Short m p) (r : ℂ) : Short m (C r*p) := by
  intro i hi
  by_contra h
  apply Finsupp.mem_support_iff.mp hi
  have e := Finsupp.notMem_support_iff.mp (fun h' => h (a i h'))
  rw [C,← zero_add i,coeff_single_mul_add,e,mul_zero]

theorem of_book {b : Book} (a : Knobs)
    (h : ∀ i ∈ Pack.keys, ∀ u ∈ b i, Book.degX u ≤ m) :
    Short m (a.read (Book.form b)) := by
  have row (i : Key) (hi : i ∈ Pack.keys) (l : List ℕ) (v : l ⊆ b i) :
      Short m (a.read (Book.row i l)) := by
    induction l with
    | nil => simp [Book.row,zero]
    | cons u l ih =>
      rw [show Book.row i (u::l) = Book.cell i u + Book.row i l by simp [Book.row],
        map_add,Book.cell,Knobs.read_cell]
      exact (atom (i := (Book.degX u,i.1)) (h i hi u (v List.mem_cons_self)) _).add
        (ih fun _ hu => v (List.mem_cons_of_mem _ hu))
  unfold Book.form
  rw [map_sum]
  exact Finset.sum_induction _ (Short m) (fun _ _ => add) (zero m)
    (fun i hi => row i (List.mem_toFinset.mp hi) _ (List.Subset.refl _))

theorem constant (a : Short 0 p) : axis p = p ∧ tail p = 0 := by
  constructor
  · ext i; rw [axis_coeff]
    split
    · rfl
    rename_i h
    exact (Finsupp.notMem_support_iff.mp (fun e => h (Nat.eq_zero_of_le_zero (a _ e)))).symm
  ext i; rw [tail_coeff,coeff_zero,Finsupp.zero_apply]
  exact Finsupp.notMem_support_iff.mp (fun e => Nat.not_succ_le_zero _ (a _ e))

end Short

attribute [local irreducible] Book.form Knobs.read
open Pack.Certificate
theorem book_axis : (Pack.keys.all fun i => (bookB i).all fun u => Book.degX u == 0) = true := by
  decide +kernel

theorem lower_column (a : Knobs) : Short 0 (a.lower data).B := by
  refine Short.of_book (b := bookB) a ?_
  intro i hi u hu
  exact le_of_eq (eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp book_axis i hi) u hu))

theorem lower_graph (a : Knobs) (q : Pack.Input) (h : Pack.Good q) : Short 24 (a.lower q).V := by
  apply Short.sub
  · apply Short.scale
    refine Short.of_book (b := q.w) a ?_
    exact fun _ hi _ hu => (Nat.le_add_right _ _).trans (Book.valid_cell h.valid hi hu).1
  apply Short.add
  · exact (Short.atom (i := 0) (by decide) (1/4)).add (Short.atom (i := 0) (by decide) (1/4))
  change Short 24 ((C (1/4)+C (1/4)+C (1/4))*X)
  rw [← C_add,← C_add]
  exact (Short.atom (i := (1,0)) (by decide) 1).scale _

end Inner

end
end RKPilot.Physical.Finite
