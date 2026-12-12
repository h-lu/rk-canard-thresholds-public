module
public import RKPilot.Finite.SeriesQuotient

/-! The trial satisfies both original stage equations with cleared denominators and the projected graph equation through the prescribed grade. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra
variable {K L : Type} [CommRing K] [CommRing L] {p q u v : Poly K} {n m : ℕ}

namespace Rule
variable (a : Rule K) (b : State K)

def top (i : Stage) := 1-a.shift b i-a.half*a.shift b i
def factor (i : Stage) := 1-a.x^2+a.s*(a.W b-a.mix (a.slow b) i)
def residualF (i : Stage) :=
  (1-a.shift b i)*b.F i - a.top b i*(a.W b+a.gap b i)
def residualG (i : Stage) :=
  (1-a.shift b i)*a.slow b i-(a.shift b i-b.B*a.top b i)*a.factor b i
def residualW := a.descent b-a.mean b.U

end Rule

namespace Data
variable (a : Data K) (n : ℕ)
theorem normal_trial (i : Stage) :
    (a.trial n).U i = trim n ((a.rule n).normal (a.trial n) i) :=
  congrArg (fun b => b.U i) (a.fixed n).symm
theorem fast_trial (i : Stage) :
    (a.trial n).F i = trim n ((a.rule n).fast (a.trial n) i) :=
  congrArg (fun b => b.F i) (a.fixed n).symm

theorem down_J (i : Stage) :
    let r := a.rule n
    let b := a.trial n
    (1-down n (r.shift b i))*down n (r.J b i) = down n (r.shift b i) := by
  dsimp only [Rule.J]
  rw [map_mul,mul_left_comm,show (1-down n _)*down n ((a.rule n).reciprocal _) = 1 from
    down_inverse n (a.shift_high n (a.trial n) i),mul_one]

theorem down_top (i : Stage) :
    let r := a.rule n
    let b := a.trial n
    (1-down n (r.shift b i))*down n (r.gain b i) = down n (r.top b i) := by
  dsimp only [Rule.gain,Rule.top]
  rw [map_sub,map_one,map_mul,mul_sub,mul_one,mul_left_comm,a.down_J n i,
    map_sub,map_sub,map_one,map_mul]

theorem down_drift (i : Stage) :
    let r := a.rule n
    let b := a.trial n
    down n (r.drift b i) = down n (r.J b i) - down n X*down n (inv n X) := by
  dsimp only [Rule.drift,Rule.J]
  rw [map_mul,map_mul,map_mul,map_mul, show (a.rule n).reciprocal = inv n from rfl, fraction_change (down_inverse n high_X)
    (down_inverse n (a.shift_high n (a.trial n) i))]
  unfold Rule.shift
  rw [map_add,show (a.rule n).x = (X:Poly K) from rfl,add_sub_cancel_left,map_mul]

theorem orderF (i : Stage) : High n ((a.rule n).residualF (a.trial n) i) := by
  apply down_iff.mp
  rw [Rule.residualF,map_sub,map_zero,sub_eq_zero,map_mul,map_sub,map_one,
    a.fast_trial,down_trim,Rule.fast,map_mul,← mul_assoc,a.down_top,map_mul]

theorem orderG (i : Stage) (h : a.c+a.c+(a.c+a.c) = 1) :
    High n ((a.rule n).residualG (a.trial n) i) := by
  let r := a.rule n
  let b := a.trial n
  have u : down n (b.U i) = down n (r.normal b i) := by rw [show b.U i = _ from a.normal_trial n i,down_trim]
  have f : down n (b.F i) = down n (r.fast b i) := by rw [show b.F i = _ from a.fast_trial n i,down_trim]
  have j : r.c+r.c+(r.c+r.c) = 1 := quarter_down embed h
  have e : down n (r.normal b i) =
      (down n r.x+down n r.x)*down n (r.fast b i) -
      (down n (r.J b i)-down n b.B*down n (r.gain b i))*down n (r.factor b i) := by
    have z := normal_identity (j := down n (r.J b i)) (v := down n b.V) (b := down n b.B)
      (k := down n (r.gap b i)) (s := down n r.s) (z := down n (r.mix (r.slow b) i))
      (quarter_down (down n) j) (down_inverse n high_X)
      (show down n (r.gain b i) = 1-(down n r.c+down n r.c)*down n (r.J b i) by
        rw [Rule.gain,Rule.half,map_sub,map_one,map_mul,map_add])
    simp only [Rule.normal,Rule.rem,Rule.fast,Rule.W,Rule.line,Rule.half,Rule.factor,
      map_add,map_sub,map_mul,map_neg,map_one,map_pow]
    rw [show down n (r.drift b i) = _ from a.down_drift n i]
    exact z
  apply down_iff.mp
  change down n (r.residualG b i) = _
  rw [Rule.residualG,map_zero,map_sub,sub_eq_zero,map_mul,map_sub,map_one,Rule.slow,
    map_sub,map_mul,map_add,f,u,e,sub_sub_cancel,← mul_assoc,mul_sub,a.down_J n i,
    map_mul,mul_left_comm (1-down n _) (down n b.B),a.down_top n i,
    map_sub,map_mul]

theorem orderW (h : a.c+a.c+(a.c+a.c) = 1) :
    High n ((a.rule n).residualW (a.trial n)) := by
  let r := a.rule n
  let b := a.trial n
  have u (i : Stage) : down n (b.U i) = down n (r.normal b i) := by
    rw [show b.U i = _ from a.normal_trial n i,down_trim]
  have j := quarter_down (down n) (quarter_down embed h)
  have v := a.fixed_parts n h
  change (X+X)*b.V+b.B = trim n (r.source b) at v
  have l : down n (r.mean b.U) = down n ((X+X)*b.V+b.B) + down n (r.mean (r.rem b)) := by
    change down n (r.mean b.U) = down n ((r.x+r.x)*b.V+b.B) + down n (r.mean (r.rem b))
    change down n r.c+down n r.c+(down n r.c+down n r.c) = 1 at j
    simp only [Rule.mean,map_mul,map_add,u,Rule.normal]
    linear_combination ((down n r.x+down n r.x)*down n b.V+down n b.B)*j
  apply down_iff.mp
  change down n (r.residualW b) = _
  rw [Rule.residualW,map_zero,map_sub,sub_eq_zero,l,v,down_trim,Rule.source,map_sub,sub_add_cancel]

end Data

end Series

end
end RKPilot.Physical.Finite
