module
public import RKPilot.Finite.PackStages

/-! The constant coefficient of an input polynomial. Its only possible contribution comes from index zero and step degree zero. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

namespace Book

def start (l : List ℕ) : ℤ :=
  (l.map fun u => if degX u = 0 ∧ degH u = 0 then coeff u else 0).sum

theorem row_zero (i : Key) (l : List ℕ) :
    (row i l).coeff 0 = if i = 0 then start l else 0 := by
  induction l with
  | nil => simp [row,start]
  | cons u l ih =>
    rw [show row i (u::l) = cell i u+row i l by simp [row],coeff_add,Finsupp.add_apply,ih,
      cell,coeff_single,Finsupp.single_apply]
    by_cases h : i = 0
    · subst i
      simp [slot,start,show (0:Slot) = ((0:Key),0,0) from rfl]
    have a : slot i u ≠ 0 := fun j => h (congrArg Prod.fst j)
    simp [a,h]

/-- The outer coefficient at zero can be read without summing unrelated rows. -/
theorem head_sum (b : Book) (s : Finset Key) (h : 0 ∈ s) :
    (∑ i ∈ s, row i (b i)).coeff 0 = start (b 0) := by
  rw [coeff_sum,Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem 0 h]
  · simp [row_zero]
  exact fun i _ e => by simp [row_zero,e]

theorem head_term (b : Book) : (form b).coeff 0 = start (b 0) := by
  have e : form b = ∑ i ∈ keys.toFinset, row i (b i) := rfl
  exact (congrArg (fun p : Form => p.coeff 0) e).trans
    (head_sum b keys.toFinset (List.mem_toFinset.mpr (keys_mem.mpr (by decide))))

end Book

theorem no_constant {p : Form} (v : Span p 0) (b : p.coeff 0 = 1) :
    ∀ i ∈ (p-1).coeff.support, 1 ≤ level i := by
  intro i hi
  rw [Finsupp.mem_support_iff,coeff_sub,Finsupp.sub_apply] at hi
  by_cases e : i = 0
  · subst i; simp [b,one_def] at hi
  have n : p.coeff i ≠ 0 := by
    simpa [one_def,Ne.symm e] using hi
  have w := v i (Finsupp.mem_support_iff.mpr n)
  rcases i with ⟨⟨s,p,t,r,d⟩,x,h⟩
  simp only [level,cost] at *
  by_contra z
  have : s = 0 ∧ p = 0 ∧ t = 0 ∧ r = 0 ∧ d = 0 ∧ x = 0 ∧ h = 0 := by omega
  exact e (by simp [this.1,this.2.1,this.2.2.1,this.2.2.2.1,this.2.2.2.2.1,
    this.2.2.2.2.2.1,this.2.2.2.2.2.2])

attribute [local irreducible] Book.form

theorem picked_input (q : Input) (i : Fin 3) : q.f.get i = Checked.input (q.F.get i) := by
  fin_cases i <;> rfl

theorem input_constant (b : Book) :
    (Checked.input b).f.coeff 0 = Book.start (b 0) := by
  exact (congrArg (fun f : Form => f.coeff 0) (input_def b)).trans (Book.head_term b)

theorem fast_const_term (q : Input) (i : Fin 3) :
    (q.f.get i).f.coeff 0 = Book.start ((q.F.get i) 0) := by
  rw [picked_input,input_constant]

namespace Certificate
theorem w_constant : data.height.f.coeff 0 = 1 := by
  rw [Input.height,input_constant]
  decide +kernel

theorem f_constant (i : Fin 3) : (data.f.get i).f.coeff 0 = 1 := by
  rw [fast_const_term]
  fin_cases i <;> decide +kernel

end Certificate

end Pack

end
end RKPilot.Physical.Finite
