module
public import RKPilot.Finite.MotionOps

/-! Differentiating a selected fixed point. The budget uses the contraction only at the actual parameter. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {x u v : E} {f : E → F} {g : F → G} {h : ℝ → E}

variable {j : ℝ → F} {φ : E × F → F}
structure Fixed (φ : E × F → F) (h : ℝ → E) (j : ℝ → F) : Prop where
  smooth : ContDiffAt ℝ 2 φ (h 0,j 0)
  input : ContDiffAt ℝ 2 h 0
  output : ContDiffAt ℝ 2 j 0
  law : ∀ᶠ t in 𝓝 (0:ℝ), j t = φ (h t,j t)
  contract : ∀ z, ‖lin φ (h 0,j 0) (0,z)‖ ≤ 9/10*‖z‖

namespace Fixed
variable (a : Fixed φ h j)
include a

theorem equations :
    let D := fun u v => lin φ (h 0,j 0) (u,v)
    let v := (deriv h 0,deriv j 0)
    deriv j 0 = D (deriv h 0) (deriv j 0) ∧
    deriv (deriv j) 0 = quad φ (h 0,j 0) v + D (deriv (deriv h) 0) (deriv (deriv j) 0) := by
  have s := Jet.of_smooth a.output
  exact (s.unique ((((Jet.of_smooth a.input).pair s).push a.smooth).congr a.law)).2

theorem speed {L : ℝ}
    (b : ‖deriv (fun t => φ (h t,j 0)) 0‖ ≤ L) :
    ‖deriv j 0‖ ≤ 10*L := by
  have u := ((Jet.of_smooth a.input).pair (Jet.const (j 0))).push a.smooth
  rw [u.first.deriv] at b
  let z := deriv j 0
  have m : z = lin φ (h 0,j 0) (deriv h 0,0) + lin φ (h 0,j 0) (0,z) := by
    unfold lin
    rw [← map_add]
    simp only [Prod.mk_add_mk,add_zero,zero_add]
    exact a.equations.1
  have g := (norm_add_le ..).trans (add_le_add b (a.contract z))
  rw [← m] at g
  change ‖z‖ ≤ _
  linarith only [g]

theorem accel {L : ℝ}
    (b : ‖deriv (deriv (fun t => φ (h t,j 0+t • deriv j 0))) 0‖ ≤ L) :
    ‖deriv (deriv j) 0‖ ≤ 10*L := by
  have s := ((Jet.of_smooth a.input).pair (Jet.line (j 0) (deriv j 0))).push a.smooth
  rw [s.second.deriv] at b
  let z := deriv (deriv j) 0
  let v := (deriv h 0,deriv j 0)
  have m : z = (quad φ (h 0,j 0) v + lin φ (h 0,j 0) (deriv (deriv h) 0,0)) +
      lin φ (h 0,j 0) (0,z) := by
    unfold lin
    rw [add_assoc,← map_add]
    simp only [Prod.mk_add_mk,add_zero,zero_add]
    exact a.equations.2
  have g := (norm_add_le ..).trans (add_le_add b (a.contract z))
  rw [← m] at g
  change ‖z‖ ≤ _
  linarith only [g]

end Fixed

namespace Stages
open RK
variable {w : Wing} {f : ℝ → Inp}

def apply (w : Wing) (a : Inp × Rate) := a.2 - residual w a
def all (w : Wing) (f : ℝ → Inp) (t : ℝ) := stages w (f t)
def legal (w : Wing) (a : Inp) : Prop :=
  RK.Domain w a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2

theorem fixed (c : ContDiffAt ℝ 2 f 0) (e : legal w (f 0)) :
    Fixed (apply w) f (all w f) := by
  unfold legal at e
  have s : ContDiffAt ℝ 2 (apply w) (f 0,all w f 0) :=
    contDiffAt_snd.sub ((e.smooth_residual e.norm_solved.le).of_le (by decide))
  refine ⟨s,c,(e.smooth.of_le (m := 2) (by decide)).comp (f := f) 0 c,?_,?_⟩
  · filter_upwards [c.continuousAt.eventually e.nhds] with t ht
    have m := (RK.Domain.solution ht).2.1
    simp only [apply,RK.residual,all,stages,m,sub_self,sub_zero]
  intro z
  have g := ((Jet.const (f 0)).pair (Jet.line (all w f 0) z)).push s
  have hn : {t | ‖all w f 0+t • z‖ ≤ 3} ∈ 𝓝 (0:ℝ) := by
    have d : Continuous (fun t : ℝ => ‖all w f 0+t • z‖) := by fun_prop
    have j : ‖all w f 0‖ < 3 := e.norm_solved
    exact (d.continuousAt.eventually_lt continuousAt_const (by simpa using j :
      ‖all w f 0+(0:ℝ) • z‖ < 3)).mono (fun _ h => h.le)
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp g.first).norm
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn,self_mem_nhdsWithin] with t ht d
  have h := e.contract ht (show ‖all w f 0‖ ≤ 3 from e.norm_solved.le)
  simp only [zero_add,zero_smul,add_zero,apply,RK.residual,sub_sub_cancel,norm_smul,
    Real.norm_eq_abs,abs_inv]
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at h
  rw [inv_mul_le_iff₀ (abs_pos.mpr (show t ≠ 0 from d))]
  exact h.trans_eq (by ring)

end Stages

end Motion

end
end RKPilot.Physical.Finite
