module
public import RKPilot.Finite.SeriesUniform

/-! Converse to the residual calculation. A solution of the cleared equations in the graded quotient satisfies the triangular update there. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

variable {K : Type} [CommRing K] {p q d : Poly K} {a : Data K} {b : Vector K} {n m : ℕ}

structure Equations (n : ℕ) (a : Data K) (b : Vector K) : Prop where
  unit : a.c+a.c+(a.c+a.c) = 1
  F : ∀ i, High n ((a.rule n).residualF b i)
  G : ∀ i, High n ((a.rule n).residualG b i)
  W : High n ((a.rule n).residualW b)

namespace Equations
variable (u : Equations n a b)

theorem J (a : Data K) (n : ℕ) (b : Vector K) (i : Stage) :
    let r := a.rule n
    (1-down n (r.shift b i))*down n (r.J b i) = down n (r.shift b i) := by
  dsimp only [Rule.J]
  rw [map_mul,mul_left_comm,show (1-down n _)*down n ((a.rule n).reciprocal _) = 1 from
    down_inverse n (a.shift_high n b i),mul_one]

theorem top (a : Data K) (n : ℕ) (b : Vector K) (i : Stage) :
    let r := a.rule n
    (1-down n (r.shift b i))*down n (r.gain b i) = down n (r.top b i) := by
  dsimp only [Rule.gain,Rule.top]
  rw [map_sub,map_one,map_mul,mul_sub,mul_one,mul_left_comm,J a n b i,
    map_sub,map_sub,map_one,map_mul]

theorem cancel {x y z : Poly K} (h : High 10 x)
    (e : (1-down n x)*down n y = (1-down n x)*down n z) : down n y = down n z := by
  have m := congrArg (fun v => v*down n (inv n x)) e
  rwa [mul_right_comm,down_inverse n h,one_mul,mul_right_comm,down_inverse n h,one_mul] at m

include u
theorem fast (i : Stage) : down n (b.F i) = down n ((a.rule n).fast b i) := by
  apply cancel (a.shift_high n b i)
  have e := down_iff.mpr (u.F i)
  rw [Rule.residualF,map_sub,map_zero,sub_eq_zero,map_mul,map_sub,map_one,map_mul] at e
  rw [Rule.fast,map_mul,← mul_assoc (1-down n _),top a n b i]
  exact e

theorem slow (i : Stage) :
    let r := a.rule n
    down n (r.slow b i) = (down n (r.J b i)-down n b.B*down n (r.gain b i))*down n (r.factor b i) := by
  let r := a.rule n
  have e := down_iff.mpr (u.G i)
  rw [Rule.residualG,map_sub,map_zero,sub_eq_zero,map_mul,map_sub,map_one,map_mul,map_sub,map_mul] at e
  have l : down n (r.slow b i) =
      down n ((r.J b i-b.B*r.gain b i)*r.factor b i) := by
    apply cancel (a.shift_high n b i)
    rw [map_mul,map_sub,map_mul,← mul_assoc,mul_sub,
      mul_left_comm (1-down n _) (down n b.B),show r = a.rule n from rfl,J a n b i,top a n b i]
    exact e
  rwa [map_mul,map_sub,map_mul] at l

theorem normal (i : Stage) : down n (b.U i) = down n ((a.rule n).normal b i) := by
  let r := a.rule n
  have j := quarter_down (down n) (quarter_down embed u.unit)
  have y := u.slow i
  dsimp only [Rule.slow] at y
  rw [map_sub,map_mul,map_add,u.fast i] at y
  have e := normal_identity (j := down n (r.J b i)) (v := down n b.V) (b := down n b.B)
      (k := down n (r.gap b i)) (s := down n r.s) (z := down n (r.mix (r.slow b) i))
      j (down_inverse n high_X)
      (show down n (r.gain b i) = 1-(down n r.c+down n r.c)*down n (r.J b i) by
        rw [Rule.gain,Rule.half,map_sub,map_one,map_mul,map_add])
  have t : down n (r.drift b i) = down n (r.J b i) - down n X*down n (inv n X) := by
    dsimp only [Rule.drift,Rule.J]
    rw [map_mul,map_mul,map_mul,map_mul, show r.reciprocal = inv n from rfl, fraction_change
      (down_inverse n high_X) (down_inverse n (a.shift_high n b i))]
    unfold Rule.shift
    rw [map_add,show r.x = X from rfl,add_sub_cancel_left,map_mul]
  have solved {x y z : Truncated K n} (l : x-y=z) : y=x-z := by rw [← l,sub_sub_cancel]
  rw [solved y]
  simp only [Rule.normal,Rule.rem,Rule.fast,Rule.W,Rule.line,Rule.half,Rule.factor,
    map_add,map_sub,map_mul,map_neg,map_one,map_pow]
  rw [show down n ((a.rule n).drift b i) = _ from t]
  exact e.symm

theorem source :
    let r := a.rule n
    down n (r.source b) = down n ((X+X)*b.V+b.B) := by
  let r := a.rule n
  have e := down_iff.mpr u.W
  rw [Rule.residualW,map_sub,map_zero,sub_eq_zero] at e
  dsimp only [Rule.source]
  rw [map_sub,e]
  simp only [Rule.mean,map_mul,map_add,u.normal,Rule.normal]
  have j : down n r.c+down n r.c+(down n r.c+down n r.c) = 1 :=
    quarter_down (down n) (quarter_down embed u.unit)
  rw [show (a.rule n).x = X from rfl]
  change down n r.c * _ - down n r.c * _ = _
  linear_combination ((down n X+down n X)*down n b.V+down n b.B)*j

end Equations

end Series

end
end RKPilot.Physical.Finite
