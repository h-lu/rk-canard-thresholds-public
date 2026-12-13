module
public import RKPilot.Finite.MotionField

/-! Parameter and joint affine derivatives of the true completed velocity on the whole real chart. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
namespace Flight
open Circle Operator RKPilot.Enclosure LeanCert.Core
variable {w : Wing} {b : ℝ} {η p k x z : ℝ → ℝ} {X V : Plane}

theorem small_z (a : X.2 ∈ tube) (h : ‖V‖ ≤ 10^7*b) :
    Bound (fun t : ℝ => X.2+t*V.2) 1 (10^7*b) 0 :=
  (Jet.line X.2 V.2).bound (by rw [Real.norm_eq_abs,abs_le]
                               constructor <;> linarith [a.1,a.2])
    (le_trans (le_max_right ..) h) norm_zero.le

namespace Inputs
variable (a : Inputs η p k)
include a

theorem attack :
    Bound (fun t => chartAttack (η t) (p t)) 2 (1/1000) 1 :=
  ((Bound.real (27/20) (a := 27/20) (by norm_num)).add
    (a.slow.mul a.tilt)).widen (by norm_num) (by norm_num) (by norm_num)

theorem span (s : b = 0 ∨ b = 1) (i : Spatial w x b) (z₁ : Bound z 1 (10^7*b) 0) :
    Bound (fun t => Finite.tilt w (η t) (p t) (x t) * (prey (sourceU w (x t)) + η t*z t) -
        2 * distU (x t) * z t) 40 (1+10^13*b) (10^24) := by
  have m := ((i.shift.scale_by (9/20)).mul i.reciprocal).add ((a.slow.scale_by w.sign).mul a.tilt)
  rw [sign_norm] at m
  have l : Bound (fun t => Finite.tilt w (η t) (p t) (x t)) 6 (1/1000+10^10*b) (10^20) := by
    simp only [Finite.tilt,div_eq_mul_inv]
    exact m.widen (by norm_num) (by rcases s with rfl|rfl <;> norm_num)
      (by rcases s with rfl|rfl <;> norm_num)
  have q := (l.mul (i.prey.add (a.slow.mul z₁))).sub ((i.shift.scale_by 2).mul z₁)
  exact q.widen (by norm_num) (by rcases s with rfl|rfl <;> norm_num)
    (by rcases s with rfl|rfl <;> norm_num)

theorem interior (s : b = 0 ∨ b = 1) (i : Spatial w x b) (z₁ : Bound z 1 (10^7*b) 0) :
    Bound (fun t => plain w (η t) (p t) (x t) (z t)) 500 (20+10^17*b) (10^35) := by
  have u := (Bound.real 1 (a := 1) (by norm_num)).sub i.turn
  have d := a.slow.mul ((((i.turn.mul i.ratio).divide width).mul z₁).add
    (u.mul (Bound.real (35/100) (a := 1) (by norm_num))))
  have m := (i.turn.mul (i.ratio.mul (a.span s i z₁))).add
    (u.mul (((a.attack.scale_by (15/100)).sub z₁).divide 2))
  exact (d.widen (by norm_num [width]) (by rcases s with rfl|rfl <;> norm_num [width])
    (by rcases s with rfl|rfl <;> norm_num [width])).pair
    (m.widen (by norm_num) (by rcases s with rfl|rfl <;> norm_num)
      (by rcases s with rfl|rfl <;> norm_num))

theorem rate (w : Wing) (hz : X.2 ∈ tube) (s : b = 0 ∨ b = 1) (h : ‖V‖ ≤ 10^7*b) :
    Bound (fun t : ℝ => velocity w (η t) (p t) (X+t • V)) 1 (20+10^17*b) (10^35) := by
  have i : ‖velocity w (η 0) (p 0) (X+(0:ℝ) • V)‖ ≤ 1 := by
    simpa only [zero_smul,add_zero] using velocity_bound w a.arg a.pin (X := X) hz
  suffices Bound (fun t : ℝ => velocity w (η t) (p t) (X+t • V)) 500 (20+10^17*b) (10^35) from
    this.revalue i
  have d := small_z hz h
  by_cases e : X.1 ∈ ramp
  · have l := a.interior s (spatial w e s h) d
    exact l.congr (Eventually.of_forall fun _ => (plain_eq ..).symm)
  have v := ((a.attack.scale_by (15/100)).sub d).divide 2
  have m := a.slow.mul (Bound.real (35/100) (a := 1) (by norm_num))
  apply ((m.widen (by norm_num) (by rcases s with rfl|rfl <;> norm_num) (by norm_num)).pair
    (v.widen (by norm_num) (by rcases s with rfl|rfl <;> norm_num) (by norm_num))).congr
  have c : Continuous (fun t : ℝ => X.1+t*V.1) := by fun_prop
  have k : ∀ᶠ t : ℝ in 𝓝 0, X.1+t*V.1 ∉ ramp :=
    c.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds (by simpa using e))
  filter_upwards [k] with t ht
  rw [velocity,vertical_eq]
  simp [Finite.base,active,unused,weight_zero ht]

theorem forcing (w : Wing) (hz : X.2 ∈ tube) (s : b = 0 ∨ b = 1) (h : ‖V‖ ≤ 10^7*b) :
    Bound (fun t : ℝ => k t • velocity w (η t) (p t) (X+t • V)) 1 (10+10^17*b) (10^36) := by
  have m := a.rate w hz s h
  have u := a.step.mul m.fst
  have v := a.step.mul m.snd
  exact (u.widen (by norm_num) (by rcases s with rfl|rfl <;> norm_num)
    (by rcases s with rfl|rfl <;> norm_num)).pair
    (v.widen (by norm_num) (by rcases s with rfl|rfl <;> norm_num)
      (by rcases s with rfl|rfl <;> norm_num))

end Inputs

end Flight

end Motion

end
end RKPilot.Physical.Finite
