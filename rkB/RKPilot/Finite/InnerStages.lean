module
public import RKPilot.Finite.InnerScheme

/-! Restoration of the cleared stage equations in unscaled variables. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

namespace Knobs
open Pack (Input Rates Checked Form)
open Pack.Checked
set_option maxRecDepth 1400
set_option maxHeartbeats 550000
attribute [local irreducible] Pack.Book.form read Pack.Checked.input
variable (a : Knobs) (q : Input)

theorem read_a (i : Stage) :
    a.read (q.a i).f = 8*a.rule.mix (a.lower q).F i := by
  simp only [Input.a,f_hmul,map_mul,read_h,read_rows,Rule.mix,Fin.sum_univ_three]
  change _ = 8*(C a.h*_)
  simp only [lower,asScalar]
  algebra

theorem read_z (i : Stage) :
    a.read (q.z i).f = 4*a.rule.mix (a.lower q).U i := by
  simp only [Input.z,f_hmul,map_mul,read_h,read_rows,Rule.mix]
  change _ = 4*(C a.h*(∑ j, a.rule.A i j*a.read (q.u.get j).f))
  simp only [asScalar]
  algebra

theorem read_base : a.read Input.base.f = C (1/2)*X := by
  simp [Input.base,read_x]

theorem read_shift (i : Stage) :
    a.read (q.shift i).f = C (1/2)*a.rule.shift (a.lower q) i := by
  simp only [Input.shift,f_add,f_move,map_add,map_mul,read_base,read_s,read_a,Rule.shift]
  change _ = _*(X+S*_)
  simp only [asScalar]
  algebra

theorem read_den (i : Stage) :
    a.read (q.den i).f = 1-a.rule.shift (a.lower q) i := by
  simp only [Input.den,f_sub,f_num,f_times,map_sub,map_mul,map_natCast,read_shift,asScalar]
  push_cast
  algebra

theorem read_top (i : Stage) :
    a.read (q.top i).f = a.rule.top (a.lower q) i := by
  simp only [Input.top,f_sub,f_num,f_times,map_sub,map_mul,map_natCast,read_shift,Rule.top,
    Rule.half]
  rw [show a.rule.c = C (1/4) from rfl]
  simp only [asScalar]
  push_cast
  algebra

theorem read_gap (i : Stage) :
    a.read (q.gap i).f = 4*(a.rule.W (a.lower q)+a.rule.gap (a.lower q) i) := by
  simp only [Input.gap,Input.delta,f_move,f_times,f_add,f_mul,map_add,map_mul,map_natCast,
    read_z,read_s,read_a,Rule.gap,Rule.W]
  rw [show a.rule.s = S from rfl,show (a.lower q).V = C (1/2)*a.read q.height.f-a.rule.line from rfl]
  simp only [asScalar]
  push_cast
  algebra

theorem read_slow (i : Stage) :
    a.read (q.slow i).f = a.rule.slow (a.lower q) i := by
  simp only [Input.slow,f_sub,f_times,f_xmul,map_sub,map_mul,map_natCast,read_x,Rule.slow,
    lower,asScalar]
  rw [show a.rule.x = X from rfl]
  push_cast
  algebra

theorem read_factor (i : Stage) :
    a.read (q.factor i).f = a.rule.factor (a.lower q) i := by
  simp only [Input.factor,f_move,f_xmul,f_times,f_num,f_add,f_sub,map_add,map_sub,map_mul,
    map_natCast,read_base,read_x,read_s,read_a,read_z,Rule.factor,Rule.W,Rule.mix,
    Fin.sum_univ_three,Rule.slow,lower]
  rw [show a.rule.s = S from rfl,show a.rule.x = X from rfl]
  simp only [asScalar]
  push_cast
  algebra

theorem restoreF (i : Stage) :
    a.rule.residualF (a.lower q) i = C (1/4)*a.read (q.checkF i).f := by
  simp only [Input.checkF,f_sub,f_mul,f_times,map_mul,map_sub,map_natCast,read_den,
    read_top,read_gap,Rule.residualF]
  rw [show (a.lower q).F i = C (1/2)*a.read (q.f.get i).f from rfl]
  simp only [asScalar]
  push_cast
  algebra

theorem restoreG (i : Stage) :
    a.rule.residualG (a.lower q) i = a.read (q.checkG i).f := by
  simp only [Input.checkG,f_sub,f_mul,f_times,map_mul,map_sub,map_natCast,read_den,
    read_top,read_shift,read_factor,read_slow,Rule.residualG]
  rw [show (a.lower q).B = a.read q.attack.f from rfl]
  simp only [asScalar]
  push_cast
  algebra

end Knobs

end Inner

end
end RKPilot.Physical.Finite
