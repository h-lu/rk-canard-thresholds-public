module
public import RKPilot.Finite.SeriesStill

/-! A formal Runge–Kutta step with square zero. Translation is affine in each stage abscissa. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

variable {K : Type} [CommRing K] {p q d : Poly K} {a : Data K} {b : Vector K} {n m : ℕ}

theorem nil_pow {x y z : K} (h : x*y = 0) (n : ℕ) :
    x*(z+y)^n = x*z^n := by
  induction n with
  | zero => simp
  | succ n e =>
    rw [pow_succ,pow_succ,← mul_assoc,e,mul_add,mul_right_comm _ _ y,h,zero_mul,add_zero,mul_assoc]

theorem nil_diff {h : Poly K} (t : h*d = 0) (p : Poly K) :
    h*diff p d = h*diff p 0 := by
  induction p using induction_linear with
  | zero => simp [diff]
  | add p q e f => rw [diff_add,diff_add,mul_add,e,f,← mul_add]
  | single i r =>
    rw [diff_single,diff_single,block,block,mul_left_comm h,mul_left_comm h (S^i.2),
      mul_left_comm h (C r),mul_left_comm h (S^i.2),add_zero]
    simp only [Finset.mul_sum]
    simp only [← mul_assoc h,nil_pow t]

theorem nil_move (h : d*d = 0) (p : Poly K) :
    move d p = p+d*diff p 0 := by rw [move_delta,nil_diff h]

theorem nil_move_mul {h : Poly K} (t : h*d = 0) (p : Poly K) :
    h*move d p = h*p := by rw [move_delta,mul_add,← mul_assoc h d,t,zero_mul,add_zero]

structure Nil (a : Data K) : Prop where
  square : a.h*a.h = 0
  rows : ∀ i, ∑ j, a.A i j = a.node i

namespace Station
variable (z : Station n a)

def W := a.line+z.V
def N := (X+X)*z.F-z.G
def delta := S*(C a.h*z.F)
def tick (a : Data K) (i : Stage) := C a.h*C (a.node i)
def advance (i : Stage) := S*(tick a i*z.F)
def half := C (a.c+a.c)*z.delta

def trial : Vector K where
  V := z.V
  B := z.B
  F := fun i => move (z.advance i) z.F
  U := fun i => (X+X)*move (z.advance i) z.F-move (z.advance i) z.G

theorem slow_trial (i : Stage) :
    (a.rule n).slow z.trial i = move (z.advance i) z.G := by
  change (X+X)*move (z.advance i) z.F - ((X+X)*_ - _) = _
  rw [sub_sub_cancel]

theorem high_shift (i : Stage) : High 10 (z.advance i) :=
  (high_left high_S _).weaken (by decide)

theorem as_delta (i : Stage) : z.advance i = C (a.node i)*z.delta := by
  unfold advance tick delta; ring

theorem half_twice : z.half+z.half = z.delta := by
  rw [half,← add_mul,← C_add,z.unit,C_one,one_mul]

theorem line_rate (q : Poly K) :
    diff z.W q = (a.rule n).half+(a.rule n).c+diff z.V q := by
  rw [W,diff_add,diff_line,C_add,C_add]; rfl

variable (u : Nil a)
include u
theorem nil : C a.h*C a.h = 0 := by rw [← C_mul,u.square,C_zero]
theorem nil_delta : C a.h*z.delta = 0 := by
  unfold delta; linear_combination S*z.F*nil u
theorem nil2 : z.delta*z.delta = 0 := by
  unfold delta; linear_combination (S*z.F)^2*nil u
theorem nil_half : z.half*z.half = 0 := by
  rw [half,mul_mul_mul_comm,z.nil2 u,mul_zero]
theorem nil_advance (i : Stage) : z.advance i*z.advance i = 0 := by
  rw [as_delta,mul_mul_mul_comm,z.nil2 u,mul_zero]

end Station

end Series

end
end RKPilot.Physical.Finite
