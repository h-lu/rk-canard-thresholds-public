module
public import RKPilot.Finite.SeriesMass

/-! Loss in taking a divided difference on a slightly enlarged disk. The bound is uniform in the small displacement. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

namespace Disk
variable {K : Type} [NormedCommRing K] [NormOneClass K] {p q : Poly K} {n m : ℕ}

variable (d : Disk) {a b c : ℝ}

omit [NormOneClass K] in
theorem add (i : d.mass p ≤ a) (j : d.mass q ≤ b) :
    d.mass (p+q) ≤ a+b := (d.mass_add _ _).trans (add_le_add i j)

omit [NormOneClass K] in
theorem sub (i : d.mass p ≤ a) (j : d.mass q ≤ b) :
    d.mass (p-q) ≤ a+b := (d.mass_sub _ _).trans (add_le_add i j)

omit [NormOneClass K] in
theorem mul (i : d.mass p ≤ a) (j : d.mass q ≤ b) :
    d.mass (p*q) ≤ a*b := (d.mass_mul _ _).trans (mul_le_mul i j (d.nn q) ((d.nn p).trans i))

theorem power (h : d.mass p ≤ a) (m : ℕ) : d.mass (p^m) ≤ a^m :=
  (d.mass_pow p m).trans (pow_le_pow_left₀ (d.nn _) h _)

theorem inflated {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (k : ℕ) :
    (1-(k:ℝ)*y/x)*(x+y)^k ≤ x^k := by
  induction k with
  | zero => simp
  | succ k h =>
    rw [pow_succ (x+y),pow_succ x]
    push_cast
    have z : (1-((k:ℝ)+1)*y/x)*(x+y) ≤ (1-k*y/x)*x := by
      field_simp
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg y)]
    rw [mul_comm ((x+y)^k),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right z (by positivity)).trans
      (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right h hx.le)

theorem mass_block (i : Index) (h : (i.1:ℝ) ≤ a)
    (b : 0 < c) (s : c*(1-a*d.mass q/d.x) ≥ 1) :
    d.mass (block q i) ≤ (a*c/d.x)*d.cost i := by
  have w := d.nn q
  have x := d.hx
  have y := d.hs
  have ca := (Nat.cast_nonneg _).trans h
  have u (j : ℕ) (hj : j ∈ Finset.range i.1) :
      d.mass ((X+q)^j * (X:Poly K)^(i.1-1-j)) ≤ c*d.x^i.1/d.x := by
    rw [Finset.mem_range] at hj
    have v : (d.x+d.mass q)^j ≤ c*d.x^j := by
      calc
        _ ≤ (c*(1-(j:ℝ)*d.mass q/d.x))*(d.x+d.mass q)^j := by
          apply le_mul_of_one_le_left (by positivity)
          refine le_trans s ?_
          gcongr
          exact le_trans (by exact_mod_cast hj.le) h
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (inflated x w j) b.le
    have f := (d.power (d.add d.mass_X.le (le_refl (d.mass q))) j).trans v
    refine (d.mul f (d.power d.mass_X.le (i.1-1-j))).trans ?_
    rw [le_div_iff₀ x,mul_assoc c,← pow_add,mul_assoc,← pow_succ,show j+(i.1-1-j)+1 = i.1 by omega]
  unfold block
  have e := (d.mass_sum _ _).trans ((Finset.sum_le_sum u).trans
    (show (∑ _j ∈ Finset.range i.1, c*d.x^i.1/d.x) ≤ a*(c*d.x^i.1/d.x) by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right h (by positivity)))
  refine (d.mul (d.power d.mass_S.le _) e).trans ?_
  unfold cost
  exact le_of_eq (by ring)

theorem mass_diff (h : ∀ i ∈ p.coeff.support, (i.1:ℝ) ≤ a)
    (b : 0 < c) (s : c*(1-a*d.mass q/d.x) ≥ 1) :
    d.mass (diff p q) ≤ (a*c/d.x)*d.mass p := by
  unfold diff
  refine (d.mass_sum _ _).trans ?_
  unfold mass Finsupp.sum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact (d.mul (d.mass_C _).le (d.mass_block i (h i hi) b s)).trans (by ring_nf; exact le_rfl)

end Disk

end Series

end
end RKPilot.Physical.Finite
