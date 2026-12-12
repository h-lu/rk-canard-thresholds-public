module
public import RKPilot.Finite.TracePrecision

/-! Cancellation of the leading part of the total tree source, in quantities that stay bounded on the whole incoming interval. -/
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

open Trace.Field

def a0 (η p U : ℝ) := chartAttack η p * response U - Physical.m
def logTerm (η p U z : ℝ) := a0 η p U + dp U*z + response U*radial η p U z
def tiltTerm (η p U z : ℝ) := p*response U + dp U*phi η U z + response U*sigma η p U z
def bendTerm (η p U z : ℝ) :=
  p*dp U*prey U + chartAttack η p * dp U*z + tiltTerm η p U z * df U +
    logTerm η p U z * radial η p U z - 2*response U*phi η U z
def curveTerm (η p U z : ℝ) :=
  2*response U*radial η p U z +
  chartAttack η p*(ddp U*(prey U+η*z) + 2*dp U*grad η p U z) +
  grad η p U z*(ddp U*z+2*dp U*radial η p U z)
def bendScale (η p U z : ℝ) := 2*speed U z + η*bendTerm η p U z
def chainScale (η p U z : ℝ) :=
  bendTerm η p U z * response U * df U +
    bendScale η p U z * (a0 η p U-dp U*z) - speed U z * curveTerm η p U z

theorem speed_leading (h : 0 < U) : speed U (leading U) = 9/40*(1-U) := by
  have hb := add_pos (by norm_num [b] : 0 < b) h
  unfold speed response leading prey
  field_simp

theorem log_leading (h : 0 < U) : dp U*leading U + response U*leadingD U = -(9/40) := by
  have hb := add_pos (by norm_num [b] : 0 < b) h
  unfold dp response leading leadingD prey
  field_simp
  ring

theorem bend_leading (h : 0 < U) :
    27/20 * dp U*prey U + (27/20*response U - Physical.m - 9/40)*df U = 2*speed U (leading U) := by
  have hb := add_pos (by norm_num [b] : 0 < b) h
  rw [speed_leading h]
  unfold response dp df prey
  field_simp
  unfold u b Physical.m
  ring

theorem speed_eq (he : η ∈ slowBox) (h : 0 < U) (z : ℝ) :
    speed U z = 9/40*(1-U)+η*response U*phi η U z := by
  rw [← speed_leading h]
  unfold speed
  linear_combination response U * phi_eq he U z

theorem log_eq (he : η ∈ slowBox) (h : 0 < U) (p z : ℝ) :
    logTerm η p U z = 27/20*response U - Physical.m - 9/40 + η*tiltTerm η p U z := by
  rw [logTerm,sigma_eq he p U z]
  unfold a0 chartAttack tiltTerm
  linear_combination log_leading h + dp U*phi_eq he U z

theorem bend_first (he : η ∈ slowBox) (p U z : ℝ) :
    bend η p U z = η*(chartAttack η p*dp U*(prey U+η*z) + logTerm η p U z*grad η p U z) := by
  simp only [bend,normal,act,point,dx,gx,gy,logTerm,a0]
  linear_combination response U * grad η p U z * radial_eq he p U z

theorem bend_eq (he : η ∈ slowBox) (h : 0 < U) (p z : ℝ) :
    bend η p U z = η*bendScale η p U z := by
  rw [bend_first he]
  congr 1
  unfold bendScale bendTerm speed
  have u := bend_leading h
  unfold speed at u
  have a : chartAttack η p = 27/20+η*p := rfl
  linear_combination u + logTerm η p U z * radial_eq he p U z +
    df U * log_eq he h p z + dp U*prey U*a - 2*response U*phi_eq he U z

theorem tr_eq (η p U z : ℝ) :
    tr η p U z = response U*df U + η*(a0 η p U-dp U*z) := by
  simp only [tr,dx,gy,point,a0]
  ring

theorem curv_eq (he : η ∈ slowBox) (p U z : ℝ) :
    curv η p U z = 2*response U*df U + η*curveTerm η p U z := by
  simp only [curv,normal,quad,point,dxx,curveTerm]
  linear_combination (2*response U+2*dp U*grad η p U z)*radial_eq he p U z

theorem chain_eq (he : η ∈ slowBox) (h : 0 < U) (p z : ℝ) :
    stem η p U z + fan η p U z = -width*η*chainScale η p U z := by
  rw [stem,fan,bend_eq he h,tr_eq,curv_eq he]
  have a := slow_pos he
  unfold chainScale bendScale
  field_simp
  ring

theorem accel_eq (he : η ∈ slowBox) (h : 0 < U) (p z : ℝ) :
    accel η p U z = -(speed U z*bendScale η p U z)*η := by
  rw [accel,bend_eq he h]
  ring

end Higher

end Trace

end
end RKPilot.Physical.Finite
