module
public import RKPilot.Finite.TraceShift

/-! The projected residual of a step on a field trajectory, uniformly as the starting point moves. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

def src (p : ℝ) (Z : ℝ → ℝ) (x : ℝ) : Source := (p,x,Z x)
def run (p : ℝ) (Z : ℝ → ℝ) (v : Plane) : Data := (v.1,src p Z v.2)
def normal (m : ℝ) (X : Plane) := X.2-m*X.1
def miss (f : Data → Plane) (p : ℝ) (Z : ℝ → ℝ) (v : Plane) :=
  (f (run p Z v)).2 - Z (f (run p Z v)).1
def change (f : Data → Plane) (p : ℝ) (Z S : ℝ → ℝ) (v : Plane) :=
  normal (S (f (run p Z v)).1) (dt f (run p Z v))

structure Profile (V : Source → Plane) (p : ℝ) (Z S : ℝ → ℝ) (x : ℝ) : Prop where
  slope : ∀ᶠ u in 𝓝 x, HasDerivAt Z (S u) u
  cont : ContinuousAt S x
  tangent : ∀ᶠ u in 𝓝 x, (V (src p Z u)).2 = S u*(V (src p Z u)).1

namespace Profile

variable {V : Source → Plane} {f : Data → Plane} {x p : ℝ} {Z S : ℝ → ℝ} {E : Plane}
variable (z : Profile V p Z S x) (h : Motion V f (src p Z x) E)

include z

theorem strict : HasStrictDerivAt Z (S x) x :=
  hasStrictDerivAt_of_hasDerivAt_of_continuousAt z.slope z.cont

theorem source : ContinuousAt (src p Z) x :=
  continuousAt_const.prodMk_nhds (continuousAt_id.prodMk_nhds z.strict.hasDerivAt.continuousAt)

theorem path : Tendsto (run p Z) (near (𝓝 x)) (near (𝓝 (src p Z x))) :=
  tendsto_fst.prodMk (z.source.tendsto.comp tendsto_snd)

include h

theorem out : Tendsto (fun v => f (run p Z v)) (near (𝓝 x)) (𝓝 (x,Z x)) :=
  h.tends.comp z.path

theorem x_out : Tendsto (fun v => (f (run p Z v)).1) (near (𝓝 x)) (𝓝 x) :=
  continuous_fst.continuousAt.tendsto.comp (z.out h)

theorem speed : Tendsto (fun v => ((f (run p Z v)).1 - v.2)/v.1)
    (near (𝓝 x)) (𝓝 (V (src p Z x)).1) := by
  have c := h.smooth.eventually (by decide)
  have i := (tendsto_const_nhds.prodMk_nhds z.source.tendsto).eventually c
  have b := (tends_input.comp z.path).eventually c
  refine quotient (f := fun v => ((f (run p Z v)).1 - v.2))
    (g := fun v => (dt f (run p Z v)).1) ?_ ?_ ?_
  · filter_upwards [z.source.tendsto.eventually h.start,i] with v hv hv'
    exact ⟨by simp only [run,hv.1]; exact sub_self v,((first_deriv (time_deriv hv' (by decide))).sub_const v).continuousAt⟩
  · filter_upwards [b] with v hv
    exact (first_deriv (time_deriv hv (by decide))).sub_const v.2
  exact continuous_fst.continuousAt.tendsto.comp (h.time_tends.comp z.path)

theorem miss_init : ∀ᶠ u in 𝓝 x, miss f p Z (0,u) = 0 ∧ ContinuousAt (fun t => miss f p Z (t,u)) 0 := by
  have c := h.smooth.eventually (by decide)
  have i := (tendsto_const_nhds.prodMk_nhds z.source.tendsto).eventually c
  filter_upwards [z.source.tendsto.eventually h.start,i,z.slope] with v hv hv' hz
  have b : ContinuousAt (fun t => f (t,src p Z v)) 0 := (time_deriv hv' (by decide)).continuousAt
  have m : ContinuousAt Z (f (0,src p Z v)).1 := by rw [hv.1]; exact hz.continuousAt
  exact ⟨by simp only [miss,run,hv.1]; exact sub_self (Z v),b.snd.sub (m.comp (f := fun t => (f (t,src p Z v)).1) b.fst)⟩

theorem miss_deriv : ∀ᶠ v in near (𝓝 x),
    HasDerivAt (fun t => miss f p Z (t,v.2)) (change f p Z S v) v.1 := by
  filter_upwards [(tends_input.comp z.path).eventually (h.smooth.eventually (by decide)),
    (z.x_out h).eventually z.slope] with v hv hz
  have d : HasDerivAt (fun t => f (t,src p Z v.2)) (dt f (run p Z v)) v.1 :=
    time_deriv hv (by decide)
  exact (second_deriv d).sub (hz.comp v.1 (first_deriv d))

theorem miss_first : Tendsto (fun v => miss f p Z v/v.1) (near (𝓝 x)) (𝓝 0) := by
  have d := h.time_tends.comp z.path
  have a := continuous_fst.continuousAt.tendsto.comp d
  have b := continuous_snd.continuousAt.tendsto.comp d
  have r := b.sub ((z.cont.tendsto.comp (z.x_out h)).mul a)
  simp only [Function.comp_apply,z.tangent.self_of_nhds,sub_self] at r
  exact quotient (z.miss_init h) (z.miss_deriv h) r

theorem miss_next {n : ℕ} {A : Plane}
    (a : Tendsto (fun v => miss f p Z v/v.1^n) (near (𝓝 x)) (𝓝 0))
    (b : Tendsto (fun v => (v.1^n)⁻¹ • errorRate V f v) (near (𝓝 (src p Z x))) (𝓝 A)) :
    Tendsto (fun v => miss f p Z v/v.1^(n+1)) (near (𝓝 x)) (𝓝 (normal (S x) A/(n+1))) := by
  let u := fun v => f (run p Z v)
  have m : Tendsto (fun v => (v.1^n)⁻¹ • (V (p,u v) - V (src p Z (u v).1)))
      (near (𝓝 x)) (𝓝 0) := by
    refine scaled_zero h.velocity (tendsto_const_nhds.prodMk_nhds (z.out h))
      (z.source.tendsto.comp (z.x_out h)) ?_
    have i := (tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds a
    apply ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds i).congr'
    filter_upwards with v
    ext <;> simp [src,u,miss,div_eq_inv_mul]
  have e := (b.comp z.path).add m
  rw [add_zero] at e
  have q := (continuous_snd.continuousAt.tendsto.comp e).sub
    ((z.cont.tendsto.comp (z.x_out h)).mul (continuous_fst.continuousAt.tendsto.comp e))
  refine power_step (z.miss_init h) (z.miss_deriv h) ?_
  apply q.congr'
  filter_upwards [(z.x_out h).eventually z.tangent] with v hv
  simp only [src,run] at hv
  simp only [Function.comp_apply,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,
    Prod.snd_sub,Prod.fst_sub,smul_eq_mul,hv,change,normal,errorRate,atOutput,run,u,src]
  ring

theorem miss_cubic : Tendsto (fun v => miss f p Z v/v.1^3) (near (𝓝 x)) (𝓝 (normal (S x) E/3)) := by
  have a := z.miss_next h (n := 1) (A := 0) (by simpa using z.miss_first h) (by simpa using h.error_small)
  have b : Tendsto (fun v => miss f p Z v/v.1^2) (near (𝓝 x)) (𝓝 0) := by
    simpa [normal] using a
  simpa only [Nat.cast_ofNat,show (2:ℝ)+1 = 3 by norm_num] using z.miss_next h b h.limit


end Profile

end Trace

end
end RKPilot.Physical.Finite
