module
public import RKPilot.Finite.InnerData
public import RKPilot.Finite.PackExact

/-! Both states have bounded coefficients and small cleared residuals on the same bidisk. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

open Pack.Certificate
variable {a : Knobs} {p q : P} {b : Vector ℂ}
attribute [local irreducible] Knobs.read Pack.Book.form Data.trial

structure Tidy (a : Knobs) (b : Vector ℂ) : Prop where
  graph : mass b.V ≤ 55/1000
  attack : mass b.B ≤ 11/1000
  column : Short 0 b.B
  fast : ∀ i, mass (b.F i) ≤ 7/10
  normal : ∀ i, mass (b.U i) ≤ 11/100
  smallF : ∀ i, mass (a.rule.residualF b i) ≤ 1/10^44
  smallG : ∀ i, mass (a.rule.residualG b i) ≤ 1/10^44
  smallW : mass (a.rule.residualW b) ≤ 1/10^44

theorem mass_C (x : ℂ) {y : ℝ} (l : ‖x‖ ≤ y) : mass (C x) ≤ y :=
  (small.mass_C x).le.trans l

theorem x : mass X ≤ 1/160 := small.mass_X.le
theorem s : mass S ≤ 23/10^7 := small.mass_S.le
theorem one : mass 1 ≤ 1 := small.mass_one.le
theorem half : mass (C (1/2)) ≤ 1/2 := mass_C _ (by norm_num)

theorem bound_disk (p : P) : mass p ≤ disk.mass p := by
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  unfold Disk.cost
  have := small.hx
  have := small.hs
  gcongr <;> norm_num [small,disk]

theorem discard (h : High depth p) (z : disk.mass p ≤ 2) :
    mass p ≤ 1/10^44 := by
  have e : mass p ≤ (19/20:ℝ)^depth * disk.mass p := by
    unfold mass Disk.mass Finsupp.sum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have := small.hx
    have := small.hs
    calc
      _ ≤ ((19/20:ℝ)^10*disk.x)^i.1*((19/20:ℝ)^21*disk.s)^i.2 := by
        unfold Disk.cost; gcongr <;> norm_num [small,disk]
      _ = (19/20:ℝ)^(grade i)*disk.cost i := by
        simp only [Disk.cost,grade,pow_add,pow_mul,mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num)
        (by norm_num) (high_iff.mp h i hi)) (disk.positive i).le
  have r := factor_small.trans
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^46)
      (pow_le_pow_right₀ (by norm_num) (by decide : 46 ≤ 260)))
  exact e.trans ((mul_le_mul r z (disk.nn _) (by positivity)).trans (by norm_num))

namespace Knobs
theorem upper_column (a : Knobs) : Short 0 a.upper.B := by
  unfold upper
  rw [← a.scheme.fixed depth,Data.push]
  intro i hi
  by_contra h
  simp [show i.1 ≠ 0 from by omega] at hi

theorem TableBounds.of_disk (u : TableBounds a)
    (v : Safe disk depth b) (col : Short 0 b.B)
    (f : ∀ i, High depth (a.rule.residualF b i))
    (g : ∀ i, High depth (a.rule.residualG b i))
    (w : High depth (a.rule.residualW b)) : Tidy a b := by
  have k := u.params
  exact ⟨(bound_disk _).trans v.v,(bound_disk _).trans v.attack,col,
    fun i => (bound_disk _).trans (v.fastMass i),
    fun i => (bound_disk _).trans ((v.normalMass i).trans (by norm_num)),
    fun i => discard (f i) (budget.residualF k v i),
    fun i => discard (g i) (budget.residualG k v i),
    discard w (budget.residualW k v)⟩

theorem TableBounds.upper_tidy (u : TableBounds a) : Tidy a (a.scheme.trial depth) :=
  u.of_disk (budget.trial u.params) a.upper_column (a.scheme.orderF depth)
    (fun i => a.scheme.orderG depth i a.unit) (a.scheme.orderW depth a.unit)

namespace Allowed
theorem stage_f {q : Pack.Input} (h : Pack.Good q) (i : Stage) :
    Pack.Limit (q.checkF i).f 1 26 :=
  (((((h.den i).mul (h.fast.component i)).times 2).mono (by decide)).sub
    ((h.top i).mul (h.gap i))).up le_rfl (by norm_num)

theorem stage_g {q : Pack.Input} (h : Pack.Good q) (i : Stage) :
    Pack.Limit (q.checkG i).f 1 4 := by
  have j := (((h.shift i).times 2).mono (by decide)).sub (h.B.mul (h.top i))
  exact (((h.den i).mul (h.slow i)).sub (j.mul (h.factor i))).up (by decide) (by norm_num)

theorem stage_w {q : Pack.Input} (h : Pack.Good q) : Pack.Limit q.checkW.f 1 9 := by
  rw [q.checkW_eq h.valid]
  have j := Pack.shifted_height h.valid h.charge h.nextX
  exact (((j.sub h.height).mono (by decide)).sub h.change).up le_rfl (by norm_num)

variable (u : Allowed a)
include u

theorem lower_fast (i : Stage) : mass ((a.lower data).F i) ≤ 53/100 := by
  have e := u.constant (checked.fast.component i) (f_constant i)
  have k := small.add e one
  rw [sub_add_cancel] at k
  exact (small.mul half k).trans (by norm_num)

theorem lower_v : mass (a.lower data).V ≤ 55/1000 := by
  have e := u.constant checked.height w_constant
  have t : (a.lower data).V = C (1/2)*(a.read data.height.f-1) - C (3/4)*X := by
    change C (1/2)*a.read data.height.f -
      (C (1/4)+C (1/4)+(C (1/4)+C (1/4)+C (1/4))*X) = _
    simp only [asScalar]
    algebra
  rw [t]
  exact (small.sub (small.mul half e)
    (small.mul (mass_C (3/4) (y := 3/4) (by norm_num)) x)).trans (by norm_num)

theorem lower_w (l : ‖a.h‖ = 1) : mass (a.rule.residualW (a.lower data)) ≤ 1/10^44 := by
  let p := a.rule.residualW (a.lower data)
  have t : p = C (a.h⁻¹)*(C a.h*p) := by
    have j : a.h ≠ 0 := by intro w; rw [w,norm_zero] at l; norm_num at l
    rw [← mul_assoc,← C_mul,inv_mul_cancel₀ j,C_one,one_mul]
  change mass p ≤ _
  rw [t,show C a.h*p = C (1/2)*a.read data.checkW.f from a.restoreW data checked.valid]
  exact (small.mul (mass_C (a.h⁻¹) (y := 1) (by rw [norm_inv,l,inv_one]))
    (small.mul half (u.shrink _ 25 zeroW |>.trans (mul_le_mul_of_nonneg_left
      (stage_w checked).size_le (by norm_num))))).trans (by norm_num)

theorem lower_tidy (l : ‖a.h‖ = 1) : Tidy a (a.lower data) := by
  refine ⟨u.lower_v,(u.read_le _).trans (checked.B.size_le.trans (by norm_num)),
    lower_column a,fun i => (u.lower_fast i).trans (by norm_num),
    fun i => (u.read_le _).trans (checked.normal.component i).size_le,?_,?_,u.lower_w l⟩
  · intro i
    rw [restoreF]
    exact (small.mul (mass_C (1/4) (y := 1/4) (by norm_num))
      (u.shrink _ 25 (zeroF i) |>.trans (mul_le_mul_of_nonneg_left
        (stage_f checked i).size_le (by norm_num)))).trans (by norm_num)
  intro i
  rw [restoreG]
  exact (u.shrink _ 25 (zeroG i)).trans ((mul_le_mul_of_nonneg_left
    (stage_g checked i).size_le (by norm_num)).trans (by norm_num))

end Allowed
end Knobs

end Inner

end
end RKPilot.Physical.Finite
