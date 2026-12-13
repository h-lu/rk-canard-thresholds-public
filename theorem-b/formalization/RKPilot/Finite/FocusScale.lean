module
public import RKPilot.Finite.FocusBox

/-! The normalization in the frozen statement cancels the quadratic factor of the step. Both estimates are uniform as the step decreases to zero. -/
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

variable {q d t y z h : ℂ}
theorem denominator (h : ℂ) (y : ℂ) :
    (beta:ℂ)*(80*h*y)^2/6400 = beta*y^2*h^2 := by ring
theorem base_pos : 0 < beta := by norm_num [beta]

namespace Panel
variable (v : Panel q d t y)
include v

theorem scaled_eq (h : ℂ) : scaled q d t y (80*h*y) =
    (rate q d t y h-rate q d t y 0)/(beta*y^2*h^2) := by
  have e : 80*h*y/(80*y) = h := by have := v.nz; field_simp
  exact congrArg₂ (fun a b : ℂ => (rate q d t y a-rate q d t y 0)/b) e (denominator h y)

theorem leading (h : ℂ) (hp : h ≠ 0) :
    scaled q d t y (80*h*y)-principal q d t y (80*h*y) =
      gap (setting q d t) (rho*y) h/(beta*y^2*h^2) := by
  rw [v.scaled_eq,gap,chosen_value _ _ _ _ _ v.nz]
  have t := v.nz
  have s : (beta:ℂ) ≠ 0 := by exact_mod_cast base_pos.ne'
  conv_rhs => rw [sub_div,mul_div_cancel_left₀ _ (show (beta:ℂ)*y^2*h^2 ≠ 0 by positivity)]
  rfl

theorem estimate {E : ℝ} (n : 0 ≤ E) (hp : h ≠ 0)
    (k : ‖gap (setting q d t) (rho*y) h‖ ≤ E*‖h‖^2) :
    ‖scaled q d t y (80*h*y)-principal q d t y (80*h*y)‖ ≤ E/(55/10^32) := by
  have c : 55/10^32 ≤ ‖(beta:ℂ)‖*‖y‖^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos base_pos]
    exact le_trans (by norm_num [beta]) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) v.lower 2) base_pos.le)
  have p := norm_pos_iff.mpr hp
  have b := mul_le_mul_of_nonneg_right c (sq_nonneg ‖h‖)
  rw [v.leading h hp,norm_div,norm_mul,norm_mul,norm_pow,norm_pow,div_le_div_iff₀
    (lt_of_lt_of_le (by positivity) b) (by norm_num)]
  exact (mul_le_mul_of_nonneg_right k (by norm_num)).trans (by
    rw [mul_assoc,mul_comm (‖h‖^2)]; exact mul_le_mul_of_nonneg_left b n)

theorem full (hp : h ≠ 0) (b : ‖h‖ ≤ 1) :
    ‖scaled q d t y (80*h*y)-principal q d t y (80*h*y)‖ ≤ 2/10^5 :=
  (v.estimate (by norm_num) hp (v.box.disk b)).trans (by norm_num)

theorem local_error (hp : z ≠ 0) (b : ‖z‖ ≤ 9/2) :
    ‖scaled q d t y z-principal q d t y z‖ ≤ 1/10^8 := by
  have t := v.nz
  have e := v.estimate (h := z/(80*y)) (by norm_num) (div_ne_zero hp (mul_ne_zero (by norm_num : (80:ℂ) ≠ 0) t))
    (v.box.interior (v.step b))
  rw [show (80:ℂ)*(z/(80*y))*y = z by field_simp] at e
  exact e.trans (by norm_num)

end Panel

end Focus

end Inner

end
end RKPilot.Physical.Finite
