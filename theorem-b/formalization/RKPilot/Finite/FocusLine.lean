module
public import RKPilot.Finite.FocusReal

/-! Short complex straight lines around the closed box, including the endpoints in all three controls. The parameter of a line has radius 1/25. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

namespace Focus
open Pack (Book Key)
open Pack.Certificate

open Scan
variable {q d t y z : ℝ} {x v : Point}

def along (a b : ℝ) (r : ℂ) := (a:ℂ)+r*b

structure Line (t : ℝ) (x v : Point) : Prop where
  valid : Scan.Slice x.1.1 x.2.1 t x.1.2
  band : x.2.2 ∈ Icc (1/4) 4
  q : |v.1.1| ≤ 1
  y : |v.1.2| ≤ 1/4
  d : |v.2.1| ≤ 1
  z : |v.2.2| ≤ 1

namespace Line
variable (l : Line t x v) {r : ℂ}

def Q (x v : Point) := along x.1.1 v.1.1
def Y (x v : Point) := along x.1.2 v.1.2
def D (x v : Point) := along x.2.1 v.2.1
def Z (x v : Point) := along x.2.2 v.2.2
def H (x v : Point) (r : ℂ) := Z x v r/(80*Y x v r)
def R (t : ℝ) (x v : Point) (r : ℂ) :=
  scaled (Q x v r) (D x v r) t (Y x v r) (Z x v r) -
  principal (Q x v r) (D x v r) t (Y x v r) (Z x v r)

theorem movement {a b : ℝ} (h : ‖r‖ ≤ 1/25) (k : |b| ≤ 1) :
    ‖along a b r-(a:ℂ)‖ ≤ 1/25 := by
  rw [along,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (norm_nonneg _) k).trans h

theorem high {a b c : ℝ} (h : ‖r‖ ≤ 1/25) (k : |b| ≤ 1) (j : |a| ≤ c) :
    ‖along a b r‖ ≤ c+1/25 := by
  have e := norm_add_le (a:ℂ) (r*b)
  rw [Complex.norm_real,Real.norm_eq_abs] at e
  have m := movement (a := a) h k
  rw [along,add_sub_cancel_left] at m
  exact e.trans (add_le_add j m)

theorem low {a b : ℝ} (h : ‖r‖ ≤ 1/25) (k : |b| ≤ 1) :
    a-1/25 ≤ ‖along a b r‖ := by
  have f := norm_sub_norm_le (a:ℂ) (along a b r)
  rw [Complex.norm_real,Real.norm_eq_abs,norm_sub_rev] at f
  linarith only [movement (a := a) h k,f,le_abs_self a]

include l
theorem panel (h : ‖r‖ ≤ 1/25) : Panel (Q x v r) (D x v r) t (Y x v r) := by
  have m := l.valid
  have a := m.arg
  have b := m.gain_mem
  have c := m.chain_mem
  have f := m.moment_mem
  norm_num [yRange,yMin,yMax,qRange,dRange,tRange] at a b c f
  have y' : |v.1.2| ≤ 1 := l.y.trans (by norm_num)
  constructor
  · rw [Q,show along x.1.1 v.1.1 r-1 = along (x.1.1-1) v.1.1 r by unfold along; push_cast; ring]
    exact (high h l.q (c := 1/4) (by rw [abs_le]; constructor <;> linarith)).trans (by norm_num)
  · exact (high h l.d (a := x.2.1) (c := 3/2) (by rw [abs_le]; constructor <;> linarith)).trans
      (by norm_num)
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_le]; constructor <;> linarith
  · exact le_trans (by linarith) (low (a := x.1.2) h y')
  exact (high h y' (a := x.1.2) (c := 10201/10000)
    (by rw [abs_le]; constructor <;> linarith)).trans (by norm_num)

theorem step (h : ‖r‖ ≤ 1/25) : Z x v r ≠ 0 ∧ ‖Z x v r‖ ≤ 9/2 := by
  constructor
  · exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith only [l.band.1]) (low (a := x.2.2) h l.z))
  exact (high h l.z (a := x.2.2) (c := 4)
    (by rw [abs_le]; constructor <;> linarith only [l.band.1,l.band.2])).trans (by norm_num)

theorem bound (h : ‖r‖ ≤ 1/25) : ‖R t x v r‖ ≤ 1/10^8 :=
  (l.panel h).local_error (l.step h).1 (l.step h).2

end Line

end Focus

end Inner

end
end RKPilot.Physical.Finite
