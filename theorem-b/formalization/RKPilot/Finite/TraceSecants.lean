module
public import RKPilot.Finite.TraceExact

/-! Scaled secants and second-order agreement of motions with the same velocity. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

open Asymptotics

theorem scaled_secant {P E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter P}
    {f : E → F} {x v : E} {d : E →L[ℝ] F} {a b : P → E} {k : P → ℝ}
    (h : HasStrictFDerivAt f d x) (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 x))
    (e : Tendsto (fun u => k u • (a u - b u)) l (𝓝 v)) :
    Tendsto (fun u => k u • (f (a u) - f (b u))) l (𝓝 (d v)) := by
  have m := h.isLittleO.comp_tendsto (ha.prodMk_nhds hb)
  have n := (isBigO_refl k l).smul_isLittleO m
  have z := (n.trans_isBigO (e.isBigO_one ℝ)).tendsto_zero_of_tendsto
    (tendsto_const_nhds (x := (1:ℝ)))
  have q := z.add (d.continuous.continuousAt.tendsto.comp e)
  simpa only [zero_add,Function.comp_apply,smul_sub,map_smul,map_sub,sub_add_cancel] using q

theorem scaled_zero {P E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter P}
    {f : E → F} {x : E} {a b : P → E} {k : P → ℝ}
    (h : ContDiffAt ℝ 2 f x) (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 x))
    (e : Tendsto (fun u => k u • (a u - b u)) l (𝓝 0)) :
    Tendsto (fun u => k u • (f (a u) - f (b u))) l (𝓝 0) := by
  have d := h.hasStrictFDerivAt (h.differentiableAt (by decide)).hasFDerivAt (by decide)
  simpa only [map_zero] using scaled_secant d ha hb e

namespace Motion
variable {V : Source → Plane} {f g : Data → Plane} {E D : Plane} {s : Source}
variable (u : Motion V f s E) (v : Motion V g s D)

theorem starts (u : Motion V f s E) : f (0,s) = s.2 := u.start.self_of_nhds.1

theorem tends (u : Motion V f s E) : Tendsto f (near (𝓝 s)) (𝓝 s.2) := by
  have a := u.smooth.continuousAt.tendsto.comp tends_input
  rw [u.starts] at a
  exact a

theorem time_tends (u : Motion V f s E) : Tendsto (dt f) (near (𝓝 s)) (𝓝 (V s)) := by
  have a := (dt_smooth (m := 1) u.smooth (by decide) (by decide)).continuousAt.tendsto.comp tends_input
  rw [u.start.self_of_nhds.2] at a
  exact a

theorem error_small (u : Motion V f s E) :
    Tendsto (fun a => a.1⁻¹ • errorRate V f a) (near (𝓝 s)) (𝓝 0) := by
  have b := (tends_zero (𝓝 s)).smul u.limit
  rw [zero_smul] at b
  apply b.congr'
  filter_upwards [positive (𝓝 s)] with a h
  rw [smul_smul,show a.1 * (a.1^2)⁻¹ = a.1⁻¹ by field_simp]

theorem field_small {f g : Data → Plane} {k : Data → ℝ}
    (c : ContDiffAt ℝ 2 V s) (a : Tendsto f (near (𝓝 s)) (𝓝 s.2))
    (b : Tendsto g (near (𝓝 s)) (𝓝 s.2))
    (d : Tendsto (fun v => k v • (f v-g v)) (near (𝓝 s)) (𝓝 0)) :
    Tendsto (fun v => k v • (atOutput V f v-atOutput V g v)) (near (𝓝 s)) (𝓝 0) := by
  have t : Tendsto (fun v : Data => v.2.1) (near (𝓝 s)) (𝓝 s.1) :=
    continuous_fst.continuousAt.tendsto.comp tendsto_snd
  apply scaled_zero c (t.prodMk_nhds a) (t.prodMk_nhds b)
  simpa only [Prod.mk_sub_mk,sub_self,Prod.smul_mk,smul_zero] using!
    (tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds d

include u v

theorem close_one : Tendsto (fun a : Data => a.1⁻¹ • (f a-g a)) (near (𝓝 s)) (𝓝 0) := by
  have c : Continuous (fun p : Source => ((0:ℝ),p)) := by fun_prop
  have a := u.smooth.eventually (by decide)
  have b := v.smooth.eventually (by decide)
  refine pair_quotient (f := fun a => f a - g a) (g := fun a => dt f a-dt g a) ?_ ?_ ?_
  · filter_upwards [u.start,v.start,c.continuousAt.eventually a,c.continuousAt.eventually b]
      with p i j i' j'
    exact ⟨sub_eq_zero.mpr (i.1.trans j.1.symm),
      ((time_deriv i' (by decide)).sub (time_deriv j' (by decide))).continuousAt⟩
  · filter_upwards [tends_input.eventually a,tends_input.eventually b] with p i j
    exact (time_deriv i (by decide)).sub (time_deriv j (by decide))
  simpa using u.time_tends.sub v.time_tends

theorem close_two : Tendsto (fun a : Data => (a.1^2)⁻¹ • (f a-g a)) (near (𝓝 s)) (𝓝 0) := by
  have c : Continuous (fun p : Source => ((0:ℝ),p)) := by fun_prop
  have a := u.smooth.eventually (by decide)
  have b := v.smooth.eventually (by decide)
  have law : Tendsto (fun p => (p.1^1)⁻¹ • (dt f p-dt g p)) (near (𝓝 s)) (𝓝 0) := by
    have m := field_small u.velocity u.tends v.tends (u.close_one v)
    have e := (u.error_small.sub v.error_small).add m
    rw [sub_zero,add_zero] at e
    apply e.congr'
    filter_upwards with p
    simp only [errorRate,smul_sub,pow_one]
    abel
  have d : ∀ᶠ p in 𝓝 s, f (0,p)-g (0,p) = 0 ∧
      ContinuousAt (fun t => f (t,p)-g (t,p)) 0 := by
    filter_upwards [u.start,v.start,c.continuousAt.eventually a,c.continuousAt.eventually b]
      with p i j i' j'
    exact ⟨sub_eq_zero.mpr (i.1.trans j.1.symm),
      ((time_deriv i' (by decide)).sub (time_deriv j' (by decide))).continuousAt⟩
  have h := pair_step (f := fun p => f p-g p) (g := fun p => dt f p - dt g p) (n := 1) d
    (by filter_upwards [tends_input.eventually a,tends_input.eventually b] with p i j;
        exact (time_deriv i (by decide)).sub (time_deriv j (by decide))) law
  simpa using h

end Motion

end Trace

end
end RKPilot.Physical.Finite
