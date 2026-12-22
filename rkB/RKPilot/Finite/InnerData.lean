module
public import RKPilot.Finite.InnerDegree
public import RKPilot.Finite.InnerConstant

/-! Complex parameter boxes and coefficient estimates for the two trial states. -/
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

structure TableBounds (a : Knobs) : Prop where
  step : ‖a.h‖ ≤ 101/100
  gain : ‖a.p‖ ≤ 3/10^9
  moment : ‖a.t‖ ≤ 2/10^9
  middle : ‖a.r‖ ≤ 2/10^11
  chain : ‖a.d‖ ≤ 6/10^18

variable {a}
theorem Allowed.table (u : Allowed a) : TableBounds a :=
  ⟨u.step.trans (by norm_num),u.gain,u.moment,u.middle,u.chain⟩

theorem TableBounds.entry (u : TableBounds a) (i j : Stage) :
    ‖a.scheme.A i j‖ ≤ |raw i j|/48 + 1/1000 := by
  have e (j : Stage) : ‖(skew j : ℂ)‖ ≤ 1 := by
    fin_cases j <;> norm_num [skew,Matrix.cons_val]
  have f (j : Stage) : ‖(second j : ℂ)‖ ≤ 2 := by
    fin_cases j <;> norm_num [second,Matrix.cons_val]
  have g : ‖(Physical.middle i : ℂ)‖ ≤ 1 := by
    fin_cases i <;> norm_num [Physical.middle,Matrix.cons_val]
  have v := u.gain
  have w := u.moment
  have k := u.middle
  have t := u.chain
  simp only [scheme]
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
  simp only [norm_mul,norm_div,Complex.norm_ofNat]
  rw [Complex.norm_real (raw i j),Real.norm_eq_abs]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (norm_sub_le ..)
    (norm_nonneg _))) (mul_le_mul_of_nonneg_right ((norm_add_le ..).trans
      (add_le_add (norm_sub_le ..) le_rfl)) (norm_nonneg _))).trans ?_
  simp only [norm_mul,norm_pow,Complex.norm_ofNat]
  have e1 := e i
  have e2 := e j
  have f2 := f j
  have h : ‖a.d‖ + ‖a.t‖ * ‖(skew i : ℂ)‖ ≤ 1/10^7 :=
    (add_le_add t (mul_le_mul w e1 (norm_nonneg _) (by norm_num))).trans (by norm_num)
  have m : 43*‖a.r‖*‖(Physical.middle i : ℂ)‖+6321*‖a.r‖^2*‖(skew i : ℂ)‖+‖a.p‖ ≤ 1/10^7 := by
    calc
      _ ≤ (43:ℝ)*(2/10^11)*1+6321*(2/10^11)^2*1+3/10^9 := by gcongr
      _ ≤ _ := by norm_num
  calc
    _ ≤ |raw i j|/48 + 1/10^7*1 + 1/10^7*2 := by gcongr
    _ ≤ _ := by linarith

theorem TableBounds.params (u : TableBounds a) : Params a.scheme := by
  refine ⟨a.unit,by norm_num [scheme],u.step,fun i => (Finset.sum_le_sum
    (fun j _ => u.entry i j)).trans ?_⟩
  fin_cases i <;> norm_num [Fin.sum_univ_three,raw,Matrix.cons_val]

theorem Allowed.constant (u : Allowed a) {p : Form} {r : ℝ} (h : Pack.Limit p 0 r)
    (z : p.coeff 0 = 1) : mass (a.read p-1) ≤ (1/64)*(r+1) := by
  rw [← map_one a.read,← map_sub]
  refine (u.shrink _ 1 (Pack.no_constant h.span z)).trans ?_
  rw [pow_one]
  have e : Pack.size 5 (1:Form) = 1 := by simp [one_def,Pack.radius,Pack.weight]
  exact mul_le_mul_of_nonneg_left ((Pack.size_sub ..).trans (add_le_add h.size_le e.le))
    (by norm_num)

end Knobs

end Inner

end
end RKPilot.Physical.Finite
