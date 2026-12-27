module
public import RKPilot.Finite.TraceBlend

/-! The step derivative at zero determines the effect of simultaneous second-order changes of attack and input height. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Motion

variable {V : Source → Plane} {f : Data → Plane} {s : Source} {E : Plane}
  {P : Type} {l : Filter P} {a b : P → Source} {c k : P → ℝ} {d : Source}
variable (h : Motion V f s E)
include h

theorem first_zero (d : Source) :
    fderiv ℝ (dt f) (0,s) (0,d) = fderiv ℝ V s d := by
  have i : HasFDerivAt (fun x : Source => ((0:ℝ),x)) (.inr ℝ ℝ Source) s :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have u := ((dt_smooth (m := 1) h.smooth (by decide) (by decide)).differentiableAt
    (by decide)).hasFDerivAt.comp s i
  have a := (u.congr_of_eventuallyEq (f₁ := V) (h.start.mono fun _ e => e.2.symm)).fderiv
  rw [a]
  rfl

theorem rate_shift (ha : Tendsto a l (𝓝 s)) (hb : Tendsto b l (𝓝 s))
    (e : Tendsto (fun u => c u • (a u - b u)) l (𝓝 d)) :
    Tendsto (fun v : ℝ × P => c v.2 • (dt f (v.1,a v.2)-dt f (v.1,b v.2)))
      (near l) (𝓝 (fderiv ℝ V s d)) := by
  rw [← h.first_zero d]
  have m := dt_smooth (m := 1) h.smooth (by decide) (by decide)
  have z := m.hasStrictFDerivAt (m.differentiableAt (by decide)).hasFDerivAt (by decide)
  apply scaled_secant z ((tends_zero l).prodMk_nhds (ha.comp tendsto_snd))
    ((tends_zero l).prodMk_nhds (hb.comp tendsto_snd))
  simpa only [Prod.mk_sub_mk,sub_self,Prod.smul_mk,smul_zero,Function.comp_apply] using!
    (tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds (e.comp (tendsto_snd (f := 𝓝[>] (0:ℝ))))

theorem shift (ha : Tendsto a l (𝓝 s)) (hb : Tendsto b l (𝓝 s))
    (e : Tendsto (fun u => c u • (a u - b u)) l (𝓝 d)) (hk : Tendsto k l (𝓝[>] 0)) :
    Tendsto (fun u => (k u)⁻¹ • c u • (f (k u,a u)-f (k u,b u)-((a u).2-(b u).2)))
      l (𝓝 (fderiv ℝ V s d)) := by
  let J := fun v : ℝ × P => c v.2 • (f (v.1,a v.2)-f (v.1,b v.2)-((a v.2).2-(b v.2).2))
  let Q := fun v : ℝ × P => c v.2 • (dt f (v.1,a v.2)-dt f (v.1,b v.2))
  have u {t : ℝ} {x : P} (e₁ : ContDiffAt ℝ 2 f (t,a x)) (e₂ : ContDiffAt ℝ 2 f (t,b x)) :
      HasDerivAt (fun r => J (r,x)) (Q (t,x)) t :=
    (((time_deriv (n := 2) e₁ (by decide)).sub (time_deriv (n := 2) (v := (t,b x)) e₂ (by decide))).sub_const ((a x).2-(b x).2)).const_smul (c x)
  have t := h.smooth.eventually (by decide)
  have j : ∀ᶠ x in l, J (0,x) = 0 ∧ ContinuousAt (fun r => J (r,x)) 0 := by
    filter_upwards [ha.eventually h.start,hb.eventually h.start,
      (tendsto_const_nhds.prodMk_nhds ha).eventually t,
      (tendsto_const_nhds.prodMk_nhds hb).eventually t] with x i m r v
    exact ⟨by simp [J,i.1,m.1],(u (x := x) r v).continuousAt⟩
  have p : ∀ᶠ v in near l, HasDerivAt (fun r => J (r,v.2)) (Q v) v.1 := by
    filter_upwards [((tends_zero l).prodMk_nhds (ha.comp tendsto_snd)).eventually t,
      ((tends_zero l).prodMk_nhds (hb.comp tendsto_snd)).eventually t] with v r w
    exact u r w
  have l' := pair_quotient j p (h.rate_shift ha hb e)
  exact l'.comp (hk.prodMk tendsto_id)

end Motion

end Trace

end
end RKPilot.Physical.Finite
