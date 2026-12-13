module
public import RKPilot.Finite.SeriesRecover

/-! Translation in the spatial variable, including the midpoint rule for a square-zero increment. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

variable {K : Type} [CommRing K] {p q d : Poly K} {a : Data K} {b : Vector K} {n m : ℕ}

def move (d : Poly K) : Poly K →+* Poly K :=
  (atPoint (X+d) S).comp (Series.lift embed)

theorem move_single (d : Poly K) (i : Index) (r : K) :
    move d (single i r) = C r*((X+d)^i.1*S^i.2) := by simp [move,lift]
@[simp] theorem move_X (d : Poly K) : move d X = X+d := by simp [move]
@[simp] theorem move_S (d : Poly K) : move d S = S := by simp [move]
@[simp] theorem move_C (d : Poly K) (x : K) : move d (C x) = C x := by simp [move]

theorem move_delta (d p : Poly K) : move d p = p+d*diff p d := by
  induction p using induction_linear with
  | zero => simp [diff]
  | add p q e t => rw [map_add,diff_add,e,t]; ring
  | single i r =>
    have h := geom_sum₂_mul (X+d) X i.1
    rw [add_sub_cancel_left] at h
    have j : single i r = C r*S^i.2*X^i.1 := by
      simp [S,X,C,single_pow,single_mul_single,Prod.smul_mk,smul_eq_mul]
    rw [move_single,diff_single,block,j]
    linear_combination -(C r*S^i.2)*h

@[simp] theorem move_zero (p : Poly K) : move 0 p = p := by simp [move_delta]

theorem move_high (a : High 10 d) (h : High n p) : High n (move d p) := by
  rw [move_delta]
  apply high_add h
  rcases le_total 10 n with e|e
  · have z : High (n-10+10) p := by rwa [Nat.sub_add_cancel e]
    exact (high_mul a (diff_high z a)).weaken (by omega)
  exact (high_left a _).weaken e

theorem move_axis (d p : Poly K) : move d (axis p) = axis p := by
  induction p using induction_linear with
  | zero => simp
  | add p q e f => rw [axis_add,map_add,e,f]
  | single i r =>
    rw [axis_single]
    split
    · rename_i h
      rcases i with ⟨i,j⟩
      change i = 0 at h
      subst i
      simp [move_single,S,C,single_pow,single_mul_single,Prod.smul_mk,smul_eq_mul]
    rw [map_zero]

def geom (x y : K) (m : ℕ) := ∑ j ∈ Finset.range m, x^j*y^(m-1-j)

theorem geom_succ (x y : K) (m : ℕ) : geom x y (m+1) = y^m+x*geom x y m := by
  rw [geom,Finset.sum_range_succ',geom,Finset.mul_sum,add_comm]
  simp [pow_succ',mul_assoc,Nat.sub_right_comm m 1,Nat.sub_add_eq]

theorem nil_midpoint {t : K} (x : K) (h : t*t = 0) (m : ℕ) :
    geom (x+(t+t)) x m = geom (x+t) (x+t) m ∧
      x^m = (x+t)^m-t*geom (x+t) (x+t) m := by
  induction m with
  | zero => simp [geom]
  | succ m ih =>
    rw [geom_succ,geom_succ,ih.1]
    constructor
    · linear_combination ih.2
    rw [pow_succ,pow_succ (x+t)]
    linear_combination x*ih.2 + geom (x+t) (x+t) m * h

theorem midpoint (h : d*d = 0) (p : Poly K) :
    diff p (d+d) = move d (diff p 0) := by
  induction p using induction_linear with
  | zero => simp [diff]
  | add p q e f => rw [diff_add,diff_add,map_add,e,f]
  | single i r =>
    simp only [diff_single,block,map_mul,map_pow,map_sum,move_C,move_S,move_X,add_zero]
    rw [← geom,← geom,(nil_midpoint X h i.1).1]

end Series

end
end RKPilot.Physical.Finite
