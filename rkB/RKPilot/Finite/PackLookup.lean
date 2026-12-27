module
public import RKPilot.Finite.PackBook

/-! A sparse balanced index for the integer records. All records are checked after lookup, so no property of the indexing function is required for soundness. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

inductive Tree where
  | leaf (k : ℕ) (v : List ℕ)
  | branch (sep : ℕ) (l r : Tree)

def Tree.get : Tree → ℕ → List ℕ
  | leaf k v, a => if a == k then v else []
  | branch t l r, a => if a < t then l.get a else r.get a

def index (i : Key) : ℕ := i.1+13*(i.2.1+7*(i.2.2.1+7*(i.2.2.2.1+7*i.2.2.2.2)))

def Tree.book (t : Tree) : Book := fun i => t.get (index i)

namespace Book
def approved (b : Book) (n : ℕ) := valid b && (load b ≤ n)
theorem approved_limits {b : Book} {n : ℕ} (v : approved b n = true)
    {r : ℝ} (e : (n:ℝ) ≤ r*quota) : Limit (form b) 0 r := by
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq] at v
  exact limits v.1 (le_trans (by exact_mod_cast v.2) e)
end Book

end Pack

end
end RKPilot.Physical.Finite
