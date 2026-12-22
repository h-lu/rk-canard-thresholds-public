module
public import RKPilot.Finite.SeriesTransport

/-! The stationary stage equation expressed as the graph equation in space alone. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

variable {K : Type} [CommRing K] {p q d : Poly K} {a : Data K} {b : Vector K} {n m : ℕ}

namespace Data
def still (a : Data K) := { a with h := 0 }
def node (a : Data K) : Stage → K := ![0,a.c+a.c,1]
def line (a : Data K) : Poly K := C (a.c+a.c)+C (a.c+a.c+a.c)*X
def numerator (a : Data K) : Poly K := 1-X-C (a.c+a.c)*X
end Data

structure Station (n : ℕ) (a : Data K) where
  V : Poly K
  B : Poly K
  F : Poly K
  G : Poly K
  unit : a.c+a.c+(a.c+a.c) = 1
  axis_eq : axis B = B
  fast : High n ((1-X)*F-a.numerator*(a.line+V))
  slow : High n ((1-X)*G-(X-B*a.numerator)*(1-X^2+S*(a.line+V)))
  steady : Same n ((X+X)*F-G) (S*F*diff (a.line+V) 0)

theorem diff_line (a : Data K) (d : Poly K) :
    diff a.line d = C (a.c+a.c+a.c) := by
  have e (x : K) : diff (C x) d = 0 := by simp [C,diff_single,block]
  have f (x : K) : diff (C x*X) d = C x := by
    rw [X,C,single_mul_single,zero_add,mul_one,diff_single]
    simp [block,C]
  rw [Data.line,diff_add,e,f,zero_add]

theorem Data.axis_trial (a : Data K) (n : ℕ) : axis (a.trial n).B = (a.trial n).B := by
  rw [← a.fixed n]
  ext i
  simp only [push,axis_coeff]
  split <;> simp_all

namespace Data
variable (a : Data K) (n : ℕ)
theorem still_equal (i : Stage) :
    (a.still.trial n).F i = (a.still.trial n).F 0 ∧
    (a.still.trial n).U i = (a.still.trial n).U 0 := by
  rw [a.still.fast_trial n i,a.still.fast_trial n 0,a.still.normal_trial n i,
    a.still.normal_trial n 0]
  have e (f : Stage → Poly K) (j : Stage) : (a.still.rule n).mix f j = 0 := by
    unfold Rule.mix
    rw [show (a.still.rule n).h = C 0 from rfl,C_zero,zero_mul]
  simp only [Rule.fast,Rule.normal,Rule.rem,Rule.gain,Rule.J,Rule.gap,Rule.drift,Rule.shift,e]
  exact ⟨trivial,trivial⟩

theorem still_mean (f : Stage → Poly K) (h : ∀ i, f i = f 0)
    (e : a.c+a.c+(a.c+a.c) = 1) : (a.still.rule n).mean f = f 0 := by
  rw [Rule.mean,h 1,h 2,show (a.still.rule n).c = C a.c from rfl]
  have l : C a.c+C a.c+(C a.c+C a.c) = 1 := by simp only [← C_add,e,C_one]
  linear_combination f 0 * l

def station (e : a.c+a.c+(a.c+a.c) = 1) : Station n a where
  V := (a.still.trial n).V
  B := (a.still.trial n).B
  F := (a.still.trial n).F 0
  G := (a.still.rule n).slow (a.still.trial n) 0
  unit := e
  axis_eq := a.still.axis_trial n
  fast := by
    have h := a.still.orderF n 0
    simpa [Rule.residualF,Rule.top,Rule.shift,Rule.gap,Rule.W,Rule.mix,Rule.half,Rule.line,
      Data.rule,Data.map,still,numerator,line] using h
  slow := by
    have h := a.still.orderG n 0 e
    simpa [Rule.residualG,Rule.top,Rule.shift,Rule.factor,Rule.W,Rule.mix,Rule.half,Rule.line,
      Data.rule,Data.map,still,numerator,line] using h
  steady := by
    have h := (Same.of_high (a.still.orderW n e)).symm
    rw [Rule.descent,Rule.pace,Rule.advance,Rule.pace,
      a.still_mean n _ (fun i => (a.still_equal n i).1) e,
      a.still_mean n _ (fun i => (a.still_equal n i).2) e,
      show (a.still.rule n).h = C 0 from rfl,C_zero,zero_mul,mul_zero,sub_zero] at h
    rw [Rule.slow,show (a.still.rule n).x = X from rfl,sub_sub_cancel,diff_add,diff_line,C_add,C_add]
    exact h

end Data

end Series

end
end RKPilot.Physical.Finite
