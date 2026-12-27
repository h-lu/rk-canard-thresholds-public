module
public import RKPilot.Finite.CarryScale

/-! Directional derivatives through order two. A line in parameter and distance need not have a straight image after projection. -/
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

def lin (f : E → F) (x u : E) := fderiv ℝ f x u
def quad (f : E → F) (x u : E) := fderiv ℝ (fderiv ℝ f) x u u

structure Jet (h : ℝ → E) (x u v : E) : Prop where
  value : h 0 = x
  first : HasDerivAt h u 0
  second : HasDerivAt (deriv h) v 0
  smooth : ContDiffAt ℝ 2 h 0

namespace Jet

theorem unique {a b c : E} (e : Jet h x u v) (d : Jet h a b c) :
    x = a ∧ u = b ∧ v = c := ⟨e.value.symm.trans d.value,e.first.unique d.first,
      e.second.unique d.second⟩

theorem of_smooth (c : ContDiffAt ℝ 2 h 0) : Jet h (h 0) (deriv h 0) (deriv (deriv h) 0) :=
  ⟨rfl,(c.differentiableAt (by decide)).hasDerivAt,
    ((c.derivWithin (m := 1) (by decide)).differentiableAt (by decide)).hasDerivAt,c⟩

theorem congr {γ : ℝ → E} (a : Jet h x u v) (d : γ =ᶠ[𝓝 0] h) : Jet γ x u v :=
  ⟨d.self_of_nhds.trans a.value,a.first.congr_of_eventuallyEq d,
    a.second.congr_of_eventuallyEq d.deriv,a.smooth.congr_of_eventuallyEq d⟩

theorem push (a : Jet h x u v) (c : ContDiffAt ℝ 2 f x) :
    Jet (fun t => f (h t)) (f x) (lin f x u) (quad f x u + lin f x v) := by
  rw [← a.value] at c ⊢
  have d := (c.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 a.first
  refine ⟨rfl,d,?_,c.comp _ a.smooth⟩
  have e := ((c.fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt 0 a.first
  have b := e.clm_apply a.second
  rw [a.first.deriv] at b
  refine b.congr_of_eventuallyEq ?_
  filter_upwards [a.smooth.eventually (by decide),
    a.first.continuousAt.eventually (c.eventually (by decide))] with t ht hc
  exact ((hc.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
    (ht.differentiableAt (by decide)).hasDerivAt).deriv

theorem const (x : E) : Jet (fun _ => x) x 0 0 :=
  ⟨rfl,hasDerivAt_const _ _,by simp; exact hasDerivAt_const _ _,contDiffAt_const⟩

theorem line (x u : E) : Jet (fun t : ℝ => x+t • u) x u 0 := by
  have d (y : ℝ) : HasDerivAt (fun t : ℝ => x+t • u) u y := by
    simpa using ((hasDerivAt_id' y).smul_const u).const_add x
  exact ⟨by simp,d _,(hasDerivAt_const _ _).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => (d _).deriv),by fun_prop⟩

theorem along (c : ContDiffAt ℝ 2 f x) (u : E) :
    Jet (fun t : ℝ => f (x+t • u)) (f x) (lin f x u) (quad f x u) := by
  simpa only [lin,map_zero,add_zero] using (line x u).push c

theorem pair {k : ℝ → F} {a b c : F} (e : Jet h x u v) (d : Jet k a b c) :
    Jet (fun t => (h t,k t)) (x,a) (u,b) (v,c) := by
  refine ⟨Prod.ext e.value d.value,e.first.prodMk d.first,?_,e.smooth.prodMk d.smooth⟩
  refine (e.second.prodMk d.second).congr_of_eventuallyEq ?_
  filter_upwards [e.smooth.eventually (by decide),d.smooth.eventually (by decide)] with t he hd
  exact ((he.differentiableAt (by decide)).hasDerivAt.prodMk
    (hd.differentiableAt (by decide)).hasDerivAt).deriv

theorem add {k : ℝ → E} {a b c : E} (e : Jet h x u v) (d : Jet k a b c) :
    Jet (fun t => h t+k t) (x+a) (u+b) (v+c) := by
  refine ⟨congrArg₂ (· + ·) e.value d.value,e.first.add d.first,?_,e.smooth.add d.smooth⟩
  refine (e.second.add d.second).congr_of_eventuallyEq ?_
  filter_upwards [e.smooth.eventually (by decide),d.smooth.eventually (by decide)] with t he hd
  exact ((he.differentiableAt (by decide)).hasDerivAt.add
    (hd.differentiableAt (by decide)).hasDerivAt).deriv

theorem sub {k : ℝ → E} {a b c : E} (e : Jet h x u v) (d : Jet k a b c) :
    Jet (fun t => h t-k t) (x-a) (u-b) (v-c) := by
  refine ⟨congrArg₂ (· - ·) e.value d.value,e.first.sub d.first,?_,e.smooth.sub d.smooth⟩
  refine (e.second.sub d.second).congr_of_eventuallyEq ?_
  filter_upwards [e.smooth.eventually (by decide),d.smooth.eventually (by decide)] with t he hd
  exact ((he.differentiableAt (by decide)).hasDerivAt.sub
    (hd.differentiableAt (by decide)).hasDerivAt).deriv

theorem mul {j k : ℝ → ℝ} {a b c w y z : ℝ} (e : Jet j a b c) (d : Jet k w y z) :
    Jet (fun t => j t*k t) (a*w) (b*w+a*y) (c*w+2*b*y+a*z) := by
  refine ⟨congrArg₂ (· * ·) e.value d.value,?_,?_,e.smooth.mul d.smooth⟩
  · exact (e.first.mul d.first).congr_deriv (by rw [e.value,d.value])
  have m := (e.second.mul d.first).add (e.first.mul d.second)
  refine (m.congr_deriv (by rw [e.first.deriv,d.first.deriv,e.value,d.value]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [e.smooth.eventually (by decide),d.smooth.eventually (by decide)] with t he hd
  exact ((he.differentiableAt (by decide)).hasDerivAt.mul
    (hd.differentiableAt (by decide)).hasDerivAt).deriv

end Jet

end Motion

end
end RKPilot.Physical.Finite
