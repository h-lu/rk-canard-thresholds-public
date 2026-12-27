module
public import RKPilot.Finite.RKAttack

/-! The stagewise quadratic identity for the reference scheme and its reverse, and its stability on an open tableau neighborhood. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

def refNode (w : Wing) (i : Index) := sumRow (reference w i) 1

theorem ref_moment (w : Wing) (i : Index) :
    refNode w i ∈ Icc 0 1 ∧
    refNode w i * refNode w i - 2*sumRow (reference w i) (refNode w) = 1/24 := by
  cases w <;> fin_cases i <;>
    norm_num [refNode,sumRow,reference,raw,weights,Fin.sum_univ_three,Matrix.cons_val]

variable {w : Wing} {T : Method}

theorem Table.near_node (h : Table w T) (i : Index) :
    |absc w T i - refNode w i| ≤ 3/10^7 := by
  have u := h.row_close (x := 1) (H := 1) (fun _ => by simp) i
  rw [mul_one] at u
  exact u

theorem Table.node_mem (h : Table w T) (i : Index) :
    absc w T i ∈ box (-(1001/1000)) (1001/1000) := by
  have a := h.row_abs (x := 1) (H := 1) (fun _ => by simp) i
  rw [mul_one] at a
  norm_num [box,IntervalRat.mem_def]
  exact abs_le.mp a

theorem Table.stage_moment (h : Table w T) (i : Index) :
    |absc w T i*absc w T i-2*row w T (absc w T) i-1/24| ≤ 1/10^5 := by
  have m (j) : |refNode w j| ≤ 1 := by
    rw [abs_of_nonneg (ref_moment w j).1.1]; exact (ref_moment w j).1.2
  have a := h.row_close m i
  have b := h.row_abs (x := fun j => absc w T j-refNode w j) h.near_node i
  rw [row_sub] at b
  have f := h.near_node i
  have v₀ : |absc w T i| ≤ 1001/1000*1 := h.row_abs (x := 1) (fun _ => by simp) i
  have t : |absc w T i + refNode w i| ≤ 3 := (abs_add_le ..).trans
    (by linarith [m i])
  have v : |(absc w T i-refNode w i)*(absc w T i+refNode w i)| ≤ 3/10^7*3 := by
    rw [abs_mul]; exact mul_le_mul f t (abs_nonneg _) (by norm_num)
  rw [abs_le]
  constructor <;> linarith only [(ref_moment w i).2,(abs_le.mp v).1,(abs_le.mp v).2,
    (abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp b).1,(abs_le.mp b).2]

theorem Table.transform_nodes (h : Table w T) {s : ℝ} (hs : s ∈ Icc 0 (78/100))
    (i : Index) :
    row w T (relax w T s) i + s*row w T (row w T (relax w T s)) i = absc w T i := by
  have e := row_linear w T 1 s (relax w T s) (row w T (relax w T s)) i
  have u : (fun j => 1*relax w T s j + s*row w T (relax w T s) j) = 1 := by
    funext j; rw [(h.relax_spec hs).2 j,one_mul,sub_add_cancel]; rfl
  rw [u,one_mul] at e
  exact e.symm

end RK
end
end RKPilot.Physical.Finite
