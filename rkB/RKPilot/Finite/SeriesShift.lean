module
public import RKPilot.Finite.SeriesStrip

/-! Exact spatial divided differences, including vanishing displacements, in the graded algebra. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra
variable {K L : Type} [CommRing K] [CommRing L] {p q u v : Poly K} {n m : ℕ}

def block (d : Poly K) (i : Index) :=
  S^i.2 * ∑ j ∈ Finset.range i.1, (X+d)^j * X^(i.1-1-j)
def diff (p d : Poly K) := p.coeff.sum fun i a => C a*block d i
def inv (n : ℕ) (p : Poly K) := ∑ i ∈ Finset.range n, p^i

theorem high_pow (a : High n p) (m : ℕ) : High (n*m) (p^m) := by
  induction m with
  | zero => rw [Nat.mul_zero]; exact high_none _
  | succ m b => rw [Nat.mul_succ,pow_succ]; exact high_mul b a

theorem high_add (a : High n p) (b : High n q) : High n (p+q) := by simpa using a.add b
theorem high_sub (a : High n p) (b : High n q) : High n (p-q) := by simpa using a.sub b
theorem high_left (a : High n p) (q : Poly K) : High n (p*q) := high_mul a (high_none _)
theorem high_right (p : Poly K) (a : High n q) : High n (p*q) := by
  rw [mul_comm]; exact high_left a _
theorem high_sum {ι : Type} {s : Finset ι} {f : ι → Poly K}
    (a : ∀ i ∈ s, High n (f i)) : High n (∑ i ∈ s, f i) := by simpa using Same.sum a

theorem block_high (a : High 10 p) {i : Index} (h : n+10 ≤ grade i) :
    High n (block p i) := by
  unfold block
  rw [Finset.mul_sum]
  apply high_sum
  intro j hj
  rw [Finset.mem_range] at hj
  apply (high_mul (high_pow high_S _) (high_mul (high_pow (high_add high_X a) _)
    (high_pow high_X _))).weaken
  unfold grade at h; omega

theorem diff_single (i : Index) (x : K) (p : Poly K) :
    diff (single i x) p = C x * block p i := by
  simp only [diff,coeff_single]
  rw [Finsupp.sum_single_index (by simp)]

theorem diff_add (p q d : Poly K) : diff (p+q) d = diff p d + diff q d := by
  simp only [diff,coeff_add]
  rw [Finsupp.sum_add_index'] <;> simp [add_mul]

theorem diff_high (a : High (n+10) p) (b : High 10 q) : High n (diff p q) :=
  high_sum fun i hi => high_right _ (block_high b (high_iff.mp a i hi))

theorem Same.diff (a : Same (n+10) p q) (b : Same n u v) (h : High 10 u) :
    Same n (Series.diff p u) (Series.diff q v) := by
  apply Same.trans (q := Series.diff q u)
  · apply of_high
    rw [sub_eq_iff_eq_add.mpr (show Series.diff p u = Series.diff (p-q) u + Series.diff q u by
      rw [← diff_add,sub_add_cancel])]
    exact diff_high a.high h
  apply Same.sum
  intro i _
  apply Same.mul_left
  apply Same.mul_left
  apply Same.sum
  exact fun j _ => (((Same.rfl n X).add b).pow j).mul_right _

theorem Same.inv (a : Same n p q) (m : ℕ) : Same n (Series.inv m p) (Series.inv m q) :=
  sum fun i _ => a.pow i

theorem inv_exact (p : Poly K) (n : ℕ) :
    (1-p)*inv n p = 1-p^n := by
  induction n with
  | zero => simp [inv]
  | succ n ih =>
    rw [show inv (n+1) p = inv n p + p^n from Finset.sum_range_succ _ _,mul_add,ih,pow_succ]
    ring

theorem inv_same (h : High 10 p) (a : n ≤ 10*m) : Same n ((1-p)*inv m p) 1 := by
  rw [inv_exact]
  simpa using (Same.rfl n 1).sub ((high_pow h m).weaken a)

@[simp] theorem lift_block (f : K →+* L) (p : Poly K) (i : Index) :
    lift f (block p i) = block (lift f p) i := by simp [block]
@[simp] theorem lift_inv (f : K →+* L) (p : Poly K) (m : ℕ) :
    lift f (inv m p) = inv m (lift f p) := by simp [inv]
@[simp] theorem lift_diff (f : K →+* L) (p q : Poly K) :
    lift f (diff p q) = diff (lift f p) (lift f q) := by
  induction p using induction_linear with
  | zero => simp [diff]
  | add x y a b => rw [diff_add,map_add,a,b,map_add,diff_add]
  | single i a =>
    rw [diff_single, show lift f (single i a) = single i (f a) from mapRingHom_single f i a,
      diff_single,map_mul,lift_C,lift_block]

end Series

end
end RKPilot.Physical.Finite
