module
public import RKPilot.Finite.SeriesQuadratic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Liouville

/-! Factoring a zero of order two from a uniform circle bound. The estimates on the closed disk also cover both endpoints. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Cauchy
variable {r b : ℝ} {x : ℂ} {f : ℂ → ℂ}

def Hol (f : ℂ → ℂ) (r : ℝ) := DifferentiableOn ℂ f (closedBall 0 r)
theorem disk {z : ℂ} : z ∈ closedBall (0:ℂ) r ↔ ‖z‖ ≤ r := by simp [mem_closedBall]
theorem edge {z : ℂ} : z ∈ sphere (0:ℂ) r ↔ ‖z‖ = r := by simp

theorem maximum (h : Hol f r) (p : 0 < r) (e : ∀ z, ‖z‖ = r → ‖f z‖ ≤ b)
    (a : ‖x‖ ≤ r) : ‖f x‖ ≤ b := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ((show DifferentiableOn ℂ f (closedBall 0 r) from h).diffContOnCl_ball (Subset.refl _))
  · rw [frontier_ball 0 p.ne']
    exact fun z hz => e z (edge.mp hz)
  rw [closure_ball 0 p.ne']
  exact disk.mpr a

theorem Hol.down (h : Hol f r) (p : 0 < r) : Hol (dslope f 0) r :=
  (Complex.differentiableOn_dslope (closedBall_mem_nhds (0:ℂ) p)).mpr h

theorem one (e : f 0 = 0) (z : ℂ) : z*dslope f 0 z = f z := by
  simpa only [sub_zero,e,smul_eq_mul] using sub_smul_dslope f 0 z

theorem two (e : f 0 = 0) (k : HasDerivAt f 0 0) (z : ℂ) :
    z^2*dslope (dslope f 0) 0 z = f z := by
  have y : dslope f 0 0 = 0 := by rw [dslope_same,k.deriv]
  rw [sq,mul_assoc,one y,one e]

theorem quadratic (h : Hol f r) (p : 0 < r) (v : f 0 = 0) (k : HasDerivAt f 0 0)
    (e : ∀ z, ‖z‖ = r → ‖f z‖ ≤ b*r^2) (a : ‖x‖ ≤ r) : ‖f x‖ ≤ b*‖x‖^2 := by
  have u (z : ℂ) (hz : ‖z‖ = r) : ‖dslope (dslope f 0) 0 z‖ ≤ b := by
    have w := e z hz
    rw [← two v k,norm_mul,norm_pow,hz,mul_comm] at w
    exact le_of_mul_le_mul_right w (by positivity)
  rw [← two v k,norm_mul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (maximum ((h.down p).down p) p u a) (sq_nonneg _)

theorem Hol.differentiable (h : Hol f r) (a : ‖x‖ < r) : DifferentiableAt ℂ f x :=
  DifferentiableOn.differentiableAt h (closedBall_mem_nhds_of_mem (by simpa using a))

theorem Hol.zero (h : Hol f r) (p : 0 < r) : DifferentiableAt ℂ f 0 :=
  h.differentiable (by simpa using p)

theorem Hol.first (h : Hol f r) (p : 0 < r) (e : ∀ z, ‖z‖ ≤ r → ‖f z‖ ≤ b) :
    ‖deriv f 0‖ ≤ b/r :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le p
    (DifferentiableOn.diffContOnCl_ball h (Subset.refl _)) fun z hz => e z (edge.mp hz).le

theorem Hol.second (h : Hol f r) (p : 0 < r) (e : ∀ z, ‖z‖ ≤ r → ‖f z‖ ≤ b) :
    ‖deriv (deriv f) 0‖ ≤ 2*b/r^2 := by
  have l := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 p
    (DifferentiableOn.diffContOnCl_ball h (Subset.refl _)) (fun z hz => e z (edge.mp hz).le)
  norm_num [iteratedDeriv_succ,Nat.factorial] at l
  exact l

end Cauchy

end
end RKPilot.Physical.Finite
