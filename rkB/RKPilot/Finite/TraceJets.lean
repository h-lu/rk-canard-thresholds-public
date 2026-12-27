module
public import RKPilot.Finite.TraceRate

/-! The first two time derivatives of a vector field evaluated at a moving stage. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

abbrev Lin := Plane →L[ℝ] Plane
abbrev Bilin := Plane →L[ℝ] Lin
def jacobian (F : Plane → Plane) (X : Plane) : Lin := fderiv ℝ F X
def hessian (F : Plane → Plane) (X : Plane) : Bilin := fderiv ℝ (jacobian F) X

structure Jet (f : ℝ → Plane) (x y z : Plane) : Prop where
  value : f 0 = x
  first : HasDerivAt f y 0
  second : HasDerivAt (deriv f) z 0
  smooth : ContDiffAt ℝ 2 f 0

variable {X Y Z : Plane} {f : ℝ → Plane}

theorem Jet.congr {g : ℝ → Plane} (h : Jet f X Y Z) (e : g =ᶠ[𝓝 0] f) :
    Jet g X Y Z :=
  ⟨e.self_of_nhds.trans h.value,h.first.congr_of_eventuallyEq e,
    h.second.congr_of_eventuallyEq e.deriv,h.smooth.congr_of_eventuallyEq e⟩

theorem jet_sum {ι : Type} [Fintype ι] (a : ι → ℝ) {b : ι → ℝ → Plane}
    {x y z : ι → Plane} (h : ∀ i, Jet (b i) (x i) (y i) (z i)) :
    Jet (fun t => ∑ i, a i • b i t) (∑ i, a i • x i)
      (∑ i, a i • y i) (∑ i, a i • z i) := by
  have m : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, ContDiffAt ℝ 2 (b i) t := by
    rw [eventually_all]
    exact fun i => (h i).smooth.eventually (by decide)
  have k : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun r => ∑ i, a i • b i r)
      (∑ i, a i • deriv (b i) t) t := by
    filter_upwards [m] with t ht
    exact HasDerivAt.fun_sum (A := fun i r => a i • b i r)
      fun i _ => (((ht i).differentiableAt (by decide)).hasDerivAt.const_smul (a i))
  refine ⟨Finset.sum_congr rfl (fun i _ => by rw [(h i).value]),?_,?_,?_⟩
  · exact HasDerivAt.fun_sum (A := fun i r => a i • b i r)
      fun i _ => (h i).first.const_smul (a i)
  · exact (HasDerivAt.fun_sum (u := Finset.univ) (A := fun i r => a i • deriv (b i) r)
      (A' := fun i => a i • z i) (fun i _ => (h i).second.const_smul (a i))
      ).congr_of_eventuallyEq (k.mono fun _ e => e.deriv)
  exact ContDiffAt.sum fun i _ => (h i).smooth.const_smul _

theorem moved (X : Plane) (c : ContDiffAt ℝ 2 f 0) (e : f 0 = Y) (d : HasDerivAt f Z 0) :
    Jet (fun k : ℝ => X+k • f k) X Y (2 • Z) := by
  have u := (c.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have v := (((hasDerivAt_id' (0:ℝ)).smul d).const_add X)
  refine ⟨by simp, v.congr_deriv (by simp [e]),?_,contDiffAt_const.add (contDiffAt_id.smul c)⟩
  have s := d.add ((hasDerivAt_id' 0).smul u.hasDerivAt)
  apply (s.congr_deriv (g' := 2 • Z) (by simp [d.deriv,two_smul])).congr_of_eventuallyEq
  filter_upwards [c.eventually (by decide)] with t ht
  have a := ((hasDerivAt_id' t).smul ((ht.differentiableAt (by decide)).hasDerivAt)).const_add X
  exact a.deriv.trans (by simp [add_comm])

theorem Jet.image {V : Plane → Plane} (h : Jet f X Y Z) (c : ContDiffAt ℝ 2 V X) :
    Jet (fun t => V (f t)) (V X) (jacobian V X Y)
      (hessian V X Y Y + jacobian V X Z) := by
  rw [← h.value] at c ⊢
  have d := (c.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 h.first
  refine ⟨rfl,d,?_,c.comp 0 h.smooth⟩
  have e := ((c.fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt 0 h.first
  have a := e.clm_apply h.second
  rw [h.first.deriv] at a
  refine a.congr_of_eventuallyEq ?_
  filter_upwards [h.smooth.eventually (by decide),
    h.first.continuousAt.eventually (c.eventually (by decide))] with t ht hc
  exact ((hc.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
    (ht.differentiableAt (by decide)).hasDerivAt).deriv

end Trace

end
end RKPilot.Physical.Finite
