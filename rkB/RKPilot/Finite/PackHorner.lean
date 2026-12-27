module
public import RKPilot.Finite.PackCompose

/-! Horner evaluation in the spatial variable after a complete step. The iteration keeps the higher spatial powers factored. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

namespace Book
def clear (u : ℕ) := u/1024*1024 + degH u
def slice (k : ℕ) (l : List ℕ) := (l.filter fun u => degX u == k).map clear
def column (b : Book) (k : ℕ) : Book := fun i => slice k (b i)

theorem clear_same (u : ℕ) :
    degX (clear u) = 0 ∧ degH (clear u) = degH u ∧ coeff (clear u) = coeff u := by
  have a : clear u/1024 = u/1024 := by unfold clear degH; omega
  have b : clear u/2048 = u/2048 := by unfold clear degH; omega
  refine ⟨?_,?_,by unfold coeff positive mag; rw [a,b]⟩
  · unfold degX clear degH; omega
  unfold degH clear degH; omega

def monoAt (x : Form) (k : ℕ) (i : Key) (u : ℕ) :=
  if k ≤ degX u then cell i (clear u)*x^(degX u-k) else 0
def portion (x : Form) (k : ℕ) (i : Key) (l : List ℕ) :=
  (l.map (monoAt x k i)).sum
def suffix (x : Form) (k : ℕ) (b : Book) :=
  ∑ i ∈ keys.toFinset, portion x k i (b i)

theorem head (x : Form) (i : Key) (u : ℕ) : monoAt x 0 i u = substitute x (cell i u) := by
  obtain ⟨a,b,c⟩ := clear_same u
  simp [monoAt,cell,substitute_single,slot,bare,a,b,c]

theorem suffix_zero (b : Book) (x : Form) : suffix x 0 b = substitute x (form b) := by
  unfold suffix form
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [portion,row,map_list_sum,List.map_map,Function.comp_def]
  rw [show monoAt x 0 i = (fun u => substitute x (cell i u)) from funext (head x i)]

theorem portion_rec (x : Form) (k : ℕ) (i : Key) (l : List ℕ) :
    row i (slice k l)+x*portion x (k+1) i l = portion x k i l := by
  induction l with
  | nil => simp [portion,slice,row]
  | cons u l h =>
    have r : (if degX u = k then cell i (clear u) else 0)+x*monoAt x (k+1) i u =
        monoAt x k i u := by
      rcases lt_trichotomy (degX u) k with a|a|a
      · simp [a.ne,a.not_ge,show ¬ k+1 ≤ degX u by omega,monoAt]
      · simp [monoAt,a]
      have w := show degX u-k = degX u-(k+1)+1 by omega
      simp only [a.ne',ite_false,monoAt,show k+1 ≤ degX u by omega,ite_true,zero_add,
        a.le,w,pow_succ]
      ring
    rw [show row i (slice k (u::l)) = (if degX u = k then cell i (clear u) else 0) +
          row i (slice k l) from by
        unfold row slice; by_cases h : degX u = k <;> simp [h]]
    simp only [portion,List.map_cons,List.sum_cons,mul_add]
    unfold portion at h
    rw [add_add_add_comm,r,h]

theorem suffix_rec (b : Book) (x : Form) (k : ℕ) :
    form (column b k)+x*suffix x (k+1) b = suffix x k b := by
  unfold suffix form column
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => portion_rec x k i _

theorem suffix_end {b : Book} (h : valid b = true) (x : Form) : suffix x 25 b = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  have e := (valid_cell h (List.mem_toFinset.mp hi) hu).1
  simp [monoAt,show ¬25 ≤ degX u by omega]

end Book

end Pack

end
end RKPilot.Physical.Finite
