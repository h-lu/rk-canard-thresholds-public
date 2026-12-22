module
public import RKPilot.Finite.InnerStages

/-! Translation of the height column and the exact spatial divided difference, including a zero displacement. -/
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
variable (a : Knobs) (q : Input)

theorem expand_cell (i : Series.Index) (r : ℂ) :
    single i r = C r*S^i.2*X^i.1 := by
  simp [S,X,C,single_pow,single_mul_single,Prod.smul_mk,smul_eq_mul]

theorem scalar_bare (i : Pack.Slot) :
    a.scalar i = a.scalar (Pack.bare i)*(1/2)^i.2.1 := by
  simp only [scalar,Pack.bare,pow_zero]; ring

theorem translated (t : Form) (d : P) (l : a.read t = C (1/2)*(X+d)) (p : Form) :
    a.read (Pack.substitute t p)-a.read p = diff (a.read p) d*d := by
  induction p using induction_linear with
  | zero => simp [diff]
  | add p r u v =>
    rw [map_add,map_add,map_add,diff_add,add_mul,← u,← v]
    ring
  | single i r =>
    rw [Pack.substitute_single,map_mul,map_pow,l,read_cell,read_cell,diff_single,
      expand_cell,expand_cell,block,scalar_bare a i,Pack.bare]
    simp only [pow_zero,mul_one,C_mul,C_pow,mul_pow]
    have h := geom_sum₂_mul (X+d) X i.2.1
    rw [add_sub_cancel_left] at h
    rw [mul_assoc _ (S^i.1.1*_),mul_assoc (S^i.1.1),h]
    ring

theorem diff_scale (r : ℂ) (p d : P) :
    diff (C r*p) d = C r*diff p d := by
  induction p using induction_linear with
  | zero => simp [diff]
  | add p v i j => rw [mul_add,diff_add,i,j,diff_add,mul_add]
  | single i x =>
    rw [C,single_mul_single,zero_add,diff_single,diff_single,C_mul,mul_assoc]; rfl

theorem diff_line (d : P) :
    diff a.rule.line d = a.rule.half+a.rule.c := by
  change diff (C (1/4)+C (1/4)+(C (1/4)+C (1/4)+C (1/4))*X) d =
    C (1/4)+C (1/4)+C (1/4)
  rw [diff_add,← C_add,← C_add,diff_scale]
  have g (v : ℂ) : diff (C v) d = 0 := by simp [C,diff_single,block]
  have j : diff X d = 1 := by simp [X,diff_single,block]
  rw [g,j,mul_one,zero_add]

theorem diff_sub (p v d : P) : diff (p-v) d = diff p d-diff v d := by
  rw [eq_sub_iff_add_eq,← diff_add,sub_add_cancel]

attribute [local irreducible] Pack.Book.form read Pack.Checked.input

theorem read_sumF :
    a.read (Pack.sum3 q.f).f = 8*a.rule.pace (a.lower q) := by
  simp only [Pack.sum3,f_add,f_times,map_add,map_mul,map_natCast,Rule.pace,Rule.mean,
    lower,Pack.Triple.get,Matrix.cons_val]
  rw [show a.rule.c = C (1/4) from rfl]
  simp only [asScalar]
  push_cast
  algebra

theorem read_sumU :
    a.read (Pack.sum3 q.u).f = 4*a.rule.mean (a.lower q).U := by
  simp only [Pack.sum3,f_add,f_times,map_add,map_mul,map_natCast,Rule.mean,
    lower,Pack.Triple.get,Matrix.cons_val]
  rw [show a.rule.c = C (1/4) from rfl]
  simp only [asScalar]
  push_cast
  algebra

theorem read_next :
    a.read q.nextX.f = C (1/2)*(X+a.rule.advance (a.lower q)) := by
  simp only [Input.nextX,Input.jump,f_add,f_times,f_move,f_hmul,map_add,map_mul,map_natCast,
    read_base,read_s,read_h,read_sumF,Rule.advance]
  rw [show a.rule.h = C a.h from rfl,show a.rule.s = S from rfl]
  simp only [asScalar]
  push_cast
  algebra

theorem restoreW (v : Pack.Book.valid q.w = true) :
    C a.h*a.rule.residualW (a.lower q) = C (1/2)*a.read q.checkW.f := by
  rw [q.checkW_eq v,map_sub,map_sub,a.translated _ _ (a.read_next q)]
  simp only [Input.change,f_add,f_times,f_hmul,f_move,f_mul,map_add,map_mul,map_natCast,
    read_s,read_h,read_sumF,read_sumU,Rule.residualW,Rule.descent]
  rw [show (a.lower q).V = C (1/2)*a.read q.height.f-a.rule.line from rfl,
    show a.rule.divided = diff from rfl,diff_sub,diff_scale,diff_line,Rule.advance,
    show a.rule.h = C a.h from rfl,show a.rule.s = S from rfl]
  simp only [asScalar]
  push_cast
  algebra

end Knobs

end Inner

end
end RKPilot.Physical.Finite
