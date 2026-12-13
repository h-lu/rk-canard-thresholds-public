module
public import RKPilot.Finite.FocusPrincipal
public import RKPilot.Finite.FlowData

/-! The complex cover of a physical slice and uniform estimates in the original slow and step scales. -/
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

structure Panel (q d t y : ℂ) : Prop where
  gain : ‖q-1‖ ≤ 1/2
  chain : ‖d‖ ≤ 2
  moment : ‖t‖ ≤ 2
  lower : 45/100 ≤ ‖y‖
  upper : ‖y‖ ≤ 107/100

def rate (q d t y h : ℂ) := high (setting q d t) (rho*y) h
def candidate (q d t y h : ℂ) := cp*rate q d t y h/(rho*y)
def scaled (q d t y z : ℂ) :=
  (rate q d t y (z/(80*y))-rate q d t y 0)/(beta*z^2/6400)

theorem candidate_base (q d t y h : ℂ) (e : y ≠ 0) :
    candidate q d t y h - pCenter =
      cp*(rate q d t y h-3/8*(rho*y))/(rho*y) := by
  unfold candidate pCenter cp u rho
  push_cast
  field_simp
  ring

namespace Panel
variable (a : Panel q d t y)
include a

theorem nz : y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) a.lower)
theorem slow : ‖(rho:ℂ)*y‖ ≤ 23/10^7 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left a.upper (abs_nonneg _)).trans (by norm_num [rho])
theorem slow_lower : 9/10^7 ≤ ‖(rho:ℂ)*y‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact le_trans (by norm_num [rho]) (mul_le_mul_of_nonneg_left a.lower (abs_nonneg rho))

theorem box : Box (setting q d t) (rho*y) := by
  have c : ‖(δ₀:ℂ)*d‖ ≤ 6/10^18 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left a.chain (norm_nonneg _)).trans (by norm_num [δ₀])
  have e : ‖t/10^9‖ ≤ 2/10^9 := by
    rw [norm_div,norm_pow,Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right a.moment (by norm_num)
  refine ⟨a.slow,by norm_num,?_,e,by norm_num [setting,t₀],c⟩
  have k : ‖(7*(t₀:ℂ)/64)*(q-1)‖ ≤ 1/10^10 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left a.gain (norm_nonneg _)).trans (by norm_num [t₀])
  have l : ‖25/128-9*((δ₀:ℂ)*d)/16‖ ≤ 1/5 := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_div,norm_div,norm_mul]
    norm_num only [Complex.norm_ofNat]
    linarith only [c]
  simp only [setting]
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add k ?_))
    (norm_nonneg _)).trans (show ‖(32:ℂ)/7‖*(1/10^10+1/5*(2/10^9)) ≤ 3/10^9 from
      by norm_num)
  rw [norm_mul]
  exact mul_le_mul l e (norm_nonneg _) (by norm_num)

theorem params (b : ‖h‖ ≤ 1) : Params (spec q d t h) := (a.box.allowed b).table.params

theorem attack (b : ‖h‖ ≤ 1) :
    ‖candidate q d t y h-pCenter‖ ≤ 1/10^5 := by
  rw [candidate_base _ _ _ _ _ a.nz,norm_div,norm_mul,div_le_iff₀
    (lt_of_lt_of_le (by norm_num) a.slow_lower)]
  exact (mul_le_mul_of_nonneg_left (a.box.absolute b) (norm_nonneg _)).trans
    (le_trans (by norm_num [cp,u]) (mul_le_mul_of_nonneg_left a.slow_lower (by norm_num)))

theorem step (p : ‖z‖ ≤ 9/2) : ‖z/(80*y)‖ ≤ 1/8 := by
  rw [norm_div,norm_mul,Complex.norm_ofNat,div_le_iff₀ (by have := a.lower; linarith)]
  linarith only [p,a.lower]

end Panel

end Focus

end Inner

end
end RKPilot.Physical.Finite
