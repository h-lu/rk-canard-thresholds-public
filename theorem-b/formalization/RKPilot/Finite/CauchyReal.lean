module
public import RKPilot.Finite.CauchyCircle

/-! Cauchy estimates transferred to a real curve through an equality of germs. No analytic assumption on the curve outside this neighborhood. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Cauchy
variable {r b : ℝ} {x : ℂ} {f : ℂ → ℂ}

structure Estimate (f : ℂ → ℂ) (r b : ℝ) : Prop where
  positive : 0 < r
  hol : Hol f r
  bound : ∀ z, ‖z‖ ≤ r → ‖f z‖ ≤ b

def Mirror (f : ℂ → ℂ) (g : ℝ → ℝ) :=
  ∀ᶠ t : ℝ in 𝓝 0, f t = (g t:ℂ)

variable {g : ℝ → ℝ}

theorem Mirror.real (e : Mirror f g) :
    g =ᶠ[𝓝 0] (fun t : ℝ => (f t).re) := by
  filter_upwards [e] with t ht; rw [ht,Complex.ofReal_re]

namespace Estimate
variable (a : Estimate f r b)
include a

theorem zero : ‖f 0‖ ≤ b := a.bound _ (by simpa using a.positive.le)
theorem value (e : Mirror f g) : |g 0| ≤ b := by
  have i := a.zero
  have m := e.self_of_nhds
  rw [Complex.ofReal_zero] at m
  rwa [m,Complex.norm_real,Real.norm_eq_abs] at i

theorem analytic : AnalyticAt ℂ f 0 :=
  DifferentiableOn.analyticAt a.hol (closedBall_mem_nhds _ a.positive)

theorem smooth (e : Mirror f g) : ContDiffAt ℝ 2 g 0 := by
  have l : ContDiffAt ℂ 2 f ((0:ℝ):ℂ) := by rw [Complex.ofReal_zero]; exact a.analytic.contDiffAt
  have i := (l.restrict_scalars ℝ).comp (0:ℝ) (Complex.ofRealCLM.contDiff.contDiffAt)
  exact (Complex.reCLM.contDiff.contDiffAt.comp _ i).congr_of_eventuallyEq e.real

theorem differentiate (e : Mirror f g) :
    deriv g =ᶠ[𝓝 0] (fun t : ℝ => (deriv f t).re) := by
  have c : ContinuousAt (fun x : ℝ => (x:ℂ)) 0 := Complex.continuous_ofReal.continuousAt
  filter_upwards [eventually_eventually_nhds.mpr e.real,
    c.norm.eventually (gt_mem_nhds (by simpa using a.positive : ‖((0:ℝ):ℂ)‖ < r))]
    with t he ht
  exact (a.hol.differentiable ht).hasDerivAt.real_of_complex.congr_of_eventuallyEq he |>.deriv

theorem first (e : Mirror f g) : |deriv g 0| ≤ b/r := by
  rw [(a.differentiate e).self_of_nhds]
  simp only [Complex.ofReal_zero]
  exact (Complex.abs_re_le_norm _).trans (a.hol.first a.positive a.bound)

theorem second (e : Mirror f g) : |deriv (deriv g) 0| ≤ 2*b/r^2 := by
  have k : HasDerivAt (deriv f) (deriv (deriv f) 0) ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    exact a.analytic.deriv.differentiableAt.hasDerivAt
  rw [(k.real_of_complex.congr_of_eventuallyEq (a.differentiate e)).deriv]
  exact (Complex.abs_re_le_norm _).trans (a.hol.second a.positive a.bound)

end Estimate

end Cauchy

end
end RKPilot.Physical.Finite
