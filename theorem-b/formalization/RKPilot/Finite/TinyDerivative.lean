module
public import RKPilot.Finite.TinyLanding

/-! A differential inequality in real step length, with zero initial height error. -/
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

namespace Tiny
open Carry (central extended tip sharp origin)
open Trace (selected)

open Flight
attribute [local irreducible] Data.trial
namespace Anchor
variable (a : Anchor)

variable {k : ℝ}

def vxReal (k : ℝ) := (deriv a.launch.X (k:ℂ)).re
def vzReal (k : ℝ) := (deriv a.launch.Z (k:ℂ)).re
def errRate (k : ℝ) :=
  a.vzReal k - rate a.w a.y (a.xReal k) (track a.w a.y (a.xReal k)) * a.vxReal k

theorem derivative (h : k ∈ Icc 0 splitStep) : HasDerivAt a.error (a.errRate k) k := by
  have i := (disk h).trans_lt (by norm_num : (1:ℝ)/1000 < 1/10)
  have x : HasDerivAt a.xReal (a.vxReal k) k := (a.launch.X_diff i).hasDerivAt.real_of_complex
  have z : HasDerivAt a.zReal (a.vzReal k) k := (a.launch.Z_diff i).hasDerivAt.real_of_complex
  exact z.sub ((track_deriv a.w a.slice.arg (a.real_image h).2.2).comp k x)

theorem normal (h : k ∈ Icc 0 splitStep) :
    |a.vzReal k-rate a.w a.y (a.xReal k) (a.zReal k)*a.vxReal k| ≤ (a.W/10^159)*k^2 := by
  obtain ⟨i,j,m⟩ := a.real_image h
  have x : a.launch.horizontal k = (a.speed (a.xReal k) (a.zReal k):ℂ) := by
    change a.vx (a.launch.X k) (a.launch.Z k) = _
    rw [i,j,a.vx_real m]
  have z : a.launch.vertical k = ((rate a.w a.y (a.xReal k) (a.zReal k) *
      a.speed (a.xReal k) (a.zReal k):ℝ):ℂ) := by
    change a.vz (a.launch.X k) (a.launch.Z k) = _
    rw [i,j,a.vz_real m (a.real_bound h)]
  have u := (Complex.abs_re_le_norm _).trans (a.cross_quadratic (disk h))
  have e : (a.launch.cross k).re = (a.vzReal k-rate a.w a.y (a.xReal k) (a.zReal k)*a.vxReal k)*
      a.speed (a.xReal k) (a.zReal k) := by
    rw [Start.cross,x,z,Complex.sub_re,Complex.mul_re,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,vzReal,vxReal]
    ring
  rw [e,abs_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs] at u
  linarith only [u,mul_le_mul_of_nonneg_left (a.speed_low m (a.real_bound h))
    (abs_nonneg (a.vzReal k-rate a.w a.y (a.xReal k) (a.zReal k)*a.vxReal k))]

theorem estimate (h : k ∈ Icc 0 splitStep) :
    |a.errRate k| ≤ (a.W/10^159)*k^2+10^11*|a.error k| := by
  have m := (a.real_image h).2.2
  have x : |a.vxReal k| ≤ 3 :=
    (Complex.abs_re_le_norm _).trans (a.x_velocity ((disk h).trans (by norm_num)))
  have i := rate_lip a.w a.slice.arg m
    (Icc_subset_Icc (by norm_num : (2:ℝ)/100 ≤ 109/1000) (by norm_num : (46:ℝ)/100 ≤ 62/100)
      (track_bounds a.w a.slice.arg m).1)
    (a.real_bound h)
  let u := rate a.w a.y (a.xReal k) (a.zReal k)
  let v := rate a.w a.y (a.xReal k) (track a.w a.y (a.xReal k))
  change |u-v| ≤ 10^10*|a.error k| at i
  change |a.vzReal k-v*a.vxReal k| ≤ _
  rw [show a.vzReal k-v*a.vxReal k = (a.vzReal k-u*a.vxReal k)+(u-v)*a.vxReal k by ring]
  refine (abs_add_le ..).trans (add_le_add (a.normal h) ?_)
  rw [abs_mul]
  exact (mul_le_mul i x (abs_nonneg _) (by positivity)).trans
    (by linarith only [abs_nonneg (a.error k)])

end Anchor

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite
