module
public import RKPilot.Finite.SeriesEval
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Tactic.LinearCombination

/-! The weighted truncation ideal. In the quotient, the finite reciprocal and the triangular normal equation are exact. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra
variable {K L : Type} [CommRing K] [CommRing L] {p q u v : Poly K} {n m : ℕ}

def cut (K : Type) [CommRing K] (n : ℕ) : Ideal (Poly K) where
  carrier := {p | High n p}
  zero_mem' := Same.rfl n 0
  add_mem' := high_add
  smul_mem' := fun c _ h => high_right c h

abbrev Truncated (K : Type) [CommRing K] (n : ℕ) := Poly K ⧸ cut K n
abbrev down (n : ℕ) : Poly K →+* Truncated K n := Ideal.Quotient.mk (cut K n)

theorem down_iff : down n p = down n q ↔ Same n p q := by
  rw [← sub_eq_zero,← map_sub]
  exact (Ideal.Quotient.eq_zero_iff_mem (I := cut K n)).trans ⟨fun h => Same.of_high h, fun h => h.high⟩
@[simp] theorem down_trim (n : ℕ) (p : Poly K) : down n (trim n p) = down n p :=
  down_iff.mpr (trim_same _ _)
theorem down_inverse (n : ℕ) (h : High 10 p) :
    (1-down n p)*down n (inv n p) = 1 := by
  simpa only [map_one,map_mul,map_sub] using
    down_iff.mpr (inv_same h (show n ≤ 10*n by omega))

theorem quarter_down (f : K →+* L) {c : K} (h : c+c+(c+c) = 1) :
    f c+f c+(f c+f c) = 1 := by rw [← map_add,← map_add,h,map_one]

theorem fraction_change {x y r s : K} (a : (1-x)*r = 1) (b : (1-y)*s = 1) :
    y*s-x*r = (y-x)*r*s := by
  linear_combination -y*s*a + x*r*b

theorem base_cancel {x r c : K} (h : c+c+(c+c) = 1) (e : (1-x)*r = 1) :
    (x+x)*(1-(c+c)*(x*r))*(c+c+(c+c+c)*x)-(x*r)*(1-x^2) = -((1+c)*x^3*r) := by
  have j : (x+x)*(c+c) = x := by linear_combination x*h
  rw [mul_sub,mul_one,← mul_assoc,j]
  linear_combination -((x+x)*(c+c+(c+c+c)*x))*e + (x*r-2*x^3*r)*h

theorem normal_identity {x r c j v g b k s z : K} (h : c+c+(c+c) = 1)
    (e : (1-x)*r = 1) (a : g = 1-(c+c)*j) :
    let l := c+c+(c+c+c)*x
    (x+x)*v+b+(-((1+c)*x^3*r)-x*(j-x*r)*l-x*j*v+(x+x)*g*k-(j-x*r)*(1-x^2)
      +b*(-((c+c)*j)-g*x^2)-s*(j-b*g)*(l+v-z)) =
    (x+x)*(g*(l+v+k))-(j-b*g)*(1-x^2+s*(l+v-z)) := by
  dsimp only
  subst g
  rw [← base_cancel h e]
  linear_combination x*((j-x*r)*(c+c+(c+c+c)*x)+j*v)*h

end Series

end
end RKPilot.Physical.Finite
