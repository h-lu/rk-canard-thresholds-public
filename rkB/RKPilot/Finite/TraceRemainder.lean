module
public import RKPilot.Finite.TraceTrial

/-! Exact residual after matching the first three powers. The actual attack remains a variable. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Higher
open RKPilot.Enclosure LeanCert.Core
variable {U η p z x : ℝ} {w : Wing}

def error (η U : ℝ) :=
  terms η U * thirdZ U + (t₁ U + η*(t₂ U + η*t₃ U))*secondZ U +
  (t₂ U + η*t₃ U)*correction U + t₃ U*leading U

def offset (η p U : ℝ) :=
  (p-centerP η)*(prey U + η*centerZ η U) + η^3*error η U

def linear (w : Wing) (η p x : ℝ) := tilt w η p x + w.sign*centerD η (sourceU w x)
def residue (w : Wing) (η p x : ℝ) := w.sign * offset η p (sourceU w x)

set_option maxHeartbeats 500000 in
theorem matched (h : 0 < U) (η : ℝ) :
    2*(U-u)*(leading U-centerZ η U)+η*(centerP η*prey U+terms η U*centerZ η U) =
      η*(η^3*error η U) := by
  unfold error centerZ centerP terms
  linear_combination -η*(cancel₀ h) -η^2*(cancel₁ h) -η^3*(cancel₂ h)

theorem linear_eq (w : Wing) (η p x : ℝ) :
    linear w η p x = w.sign*(terms η (sourceU w x)+η*(p-centerP η)) := by
  rw [linear,Field.tilt_theta]
  unfold Field.theta centerD centerP terms t₀ t₁ t₂ t₃
  ring

theorem centered (w : Wing) (η p : ℝ) (h : 0 < sourceU w x) :
    2*distU x*(leading (sourceU w x)-centerZ η (sourceU w x)) +
      η*(w.sign*p*prey (sourceU w x) + linear w η p x*centerZ η (sourceU w x)) =
      η*residue w η p x := by
  have d : w.sign*(sourceU w x-u) = distU x := by
    rw [source_eq,add_sub_cancel_left,← mul_assoc,sign_sq,one_mul]
  rw [← d,linear_eq]
  unfold residue offset
  linear_combination w.sign*(matched h η)

theorem difference (w : Wing) (he : η ∈ slowBox) (p : ℝ) (hx : 0 < sourceU w x)
    (hz : 0 < z) :
    rawRate w η p x z - centerD η (sourceU w x) * (-(w.sign*width)) =
      width / z * ((linear w η p x - 2*distU x/η) *
        (z - centerZ η (sourceU w x)) + residue w η p x) := by
  have ep := slow_pos he
  rw [rawRate,recenter]
  have ce := centered w η p hx
  apply mul_right_cancel₀ (mul_pos ep hz).ne'
  rw [sub_mul,div_mul_cancel₀ _ (mul_pos ep hz).ne',mul_comm η z,
    ← mul_assoc (width / z * _) z, mul_right_comm (width / z) _ z,div_mul_cancel₀ _ hz.ne']
  rw [mul_assoc width _ η,add_mul _ (residue ..) η,
    mul_right_comm (linear .. - _) _ η,sub_mul (linear ..),div_mul_cancel₀ _ ep.ne']
  unfold linear at *
  linear_combination width * ce

def approx (w : Wing) (η x : ℝ) := centerZ η (sourceU w x)
def deviation (w : Wing) (η p x : ℝ) := joined w η p x - approx w η x
def rate (w : Wing) (η p x : ℝ) :=
  width / joined w η p x * ((linear w η p x - 2*distU x/η)*deviation w η p x + residue w η p x)

theorem deviation_deriv (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hx : x ∈ across) :
    HasDerivWithinAt (deviation w η p) (rate w η p x) across x := by
  have i := turn_positive w (turn_across hx)
  have d := (center_deriv η i).comp x (source_deriv w x)
  apply ((join_sol w he hp _ hx).sub d.hasDerivWithinAt).congr_deriv
  exact difference w he p i (last_height (join_high w he hp hx))

end Higher

end Trace

end
end RKPilot.Physical.Finite
