module
public import RKPilot.Finite.InnerShrink
public import RKPilot.Finite.SeriesUniform
public import Mathlib.Tactic.Algebra.Basic

/-! From the integer input to the fractional stage coefficients. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

theorem asScalar (z : ℂ) : C z = algebraMap ℂ P z := rfl

namespace Knobs
open Pack (Input Rates Checked)
variable (a : Knobs) (q : Input)

def scheme : Data ℂ :=
  ⟨1/4,a.h,fun i j => raw i j/48 + (a.d-a.t*skew i)*skew j +
    (43*a.r*middle i-6321*a.r^2*skew i+a.p)*second j⟩

def rule := a.scheme.rule depth
def lower : Vector ℂ := ⟨C (1/2)*a.read q.height.f - a.rule.line,
    a.read q.attack.f,fun i => a.read (q.u.get i).f,fun i => C (1/2)*a.read (q.f.get i).f⟩

def upper := a.scheme.trial depth

theorem unit : (a.scheme.c+a.scheme.c)+(a.scheme.c+a.scheme.c) = 1 := by norm_num [scheme]

theorem read_rows (p : Rates) (i : Stage) :
    a.read (Pack.rows p |>.get i).f =
      48*∑ j, (a.rule.A i j)*a.read (p.get j).f := by
  fin_cases i <;>
    norm_num [Fin.sum_univ_three, Pack.rows, Pack.dev, Pack.edge, Pack.se, Pack.sk, Pack.Triple.get,
      read_d, read_p, read_t, read_rr, read_r,rule,Data.rule,Data.map,scheme,raw,middle,skew,
      second, Matrix.cons_val, map_ofNat] <;> simp only [asScalar,map_ofNat] <;> algebra

end Knobs

end Inner

end
end RKPilot.Physical.Finite
