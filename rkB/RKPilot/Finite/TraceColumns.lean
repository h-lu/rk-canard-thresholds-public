module
public import RKPilot.Finite.TraceResponse

/-! The normal derivative of the true velocity is exactly the previously verified spatial variational equation. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

variable {p x c : ℝ} {Z W : ℝ → ℝ}

theorem jac_normal {V : Source → Plane} {F A B : ℝ → ℝ → ℝ} {s : Set ℝ}
    (h : DifferentiableAt ℝ V (src p Z x)) (i : Z x ∈ interior s)
    (a : ContinuousAt (A (Z x)) (Z x)) (b : ContinuousAt (B x) (Z x))
    (value : ∀ q, ∀ z ∈ s, (V (q,x,z)).2 = F q z*(V (q,x,z)).1)
    (chord : ∀ q, ∀ z ∈ s, F q z - F p (Z x) = -A (Z x) z*(z-Z x)+B x z*(q-p))
    (W : ℝ → ℝ) (c : ℝ) :
    normal (F p (Z x)) (jac V p c Z W x) =
      (V (src p Z x)).1 * (-A (Z x) (Z x)*W x + B x (Z x)*c) := by
  let Y := fun t => Z x+t*W x
  let P := fun t => p+t*c
  let G := fun t => (P t,x,Y t)
  have z : G 0 = src p Z x := by simp [G,P,Y,src]
  have v : HasDerivAt G (c,0,W x) 0 := by
    have d (a b : ℝ) : HasDerivAt (fun t => a+t*b) b 0 := by
      simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a
    exact (d p c).prodMk ((hasDerivAt_const _ x).prodMk (d _ _))
  have j : HasDerivAt (V ∘ G) (jac V p c Z W x) 0 := by
    have n : HasFDerivAt V (fderiv ℝ V (src p Z x)) (G 0) := z.symm ▸ h.hasFDerivAt
    exact n.comp_hasDerivAt _ v
  have d : Tendsto Y (𝓝[≠] (0:ℝ)) (𝓝 (Z x)) := by
    have hY : Continuous Y := by unfold Y; fun_prop
    simpa [Y] using (hY.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
  have g := j.continuousAt.fst.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have u := g.mul (((a.tendsto.comp d).neg.mul_const (W x)).add ((b.tendsto.comp d).mul_const c))
  simp only [Function.comp_apply,z] at u
  have e := ((second_deriv j).sub ((first_deriv j).const_mul (F p (Z x)))).tendsto_slope_zero
  refine tendsto_nhds_unique e (u.congr' ?_)
  filter_upwards [d.eventually (mem_interior_iff_mem_nhds.mp i),
    self_mem_nhdsWithin] with t ht ne
  have f : (V (G t)).2 = F (P t) (Y t)*(V (G t)).1 := value _ _ ht
  have b₀ : (V (src p Z x)).2 = F p (Z x)*(V (src p Z x)).1 := value _ _ (interior_subset i)
  have m := chord (P t) (Y t) ht
  have hv : Y t-Z x = t*W x := add_sub_cancel_left _ _
  have hp : P t-p = t*c := add_sub_cancel_left _ _
  rw [hv,hp] at m
  have nt : t ≠ 0 := ne
  simp only [zero_add,Function.comp_apply,Pi.sub_apply,z,smul_eq_mul,f,b₀]
  rw [show F (P t) (Y t) = F p (Z x) + (-A (Z x) (Y t)*(t*W x)+B x (Y t)*(t*c)) by
    linarith only [m]]
  field_simp
  ring

theorem tube_band {z : ℝ} (h : z ∈ interior Circle.tube) : z ∈ interior band := by
  rw [Circle.tube,interior_Icc] at h
  rw [band,interior_Icc]
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem tube_end {z : ℝ} (h : z ∈ interior Circle.tube) : z ∈ interior lastBand := by
  rw [Circle.tube,interior_Icc] at h
  rw [lastBand,interior_Icc]
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem raw_tangent (w : Wing) {η z : ℝ} (h : η ∈ slowBox) (p x : ℝ) (k : z ∈ lastBand) :
    response (sourceU w x)*rawNumer w η p x z = rawRate w η p x z*progress w η x z := by
  have a := last_height k
  have b := slow_pos h
  unfold rawRate progress width
  field_simp

namespace Frame
variable (r : Frame)

theorem turn_jac (h : Z x ∈ interior Circle.tube) (p c : ℝ) (W : ℝ → ℝ) :
    normal (turnRate r.w r.η p x (Z x)) (jac r.turn p c Z W x) =
      (r.turn (src p Z x)).1 * (-turnA r.w r.η p x (Z x) (Z x)*W x + turnB r.w r.η x (Z x)*c) := by
  have d := tube_band h
  have a := r.positive
  have b := Finite.base_pos r.w x (interior_subset d)
  refine jac_normal (F := fun q => turnRate r.w r.η q x) (A := turnA r.w r.η p x)
    (B := turnB r.w r.η) (r.turn_smooth.differentiable (by decide) _) d ?_ ?_ ?_
    (fun q _ h' => turn_diff r.w r.slow p q x (interior_subset d) h') W c
  · unfold Finite.base at b
    unfold turnA Finite.base
    fun_prop (disch := positivity)
  · unfold Finite.base at b
    unfold turnB forcing Finite.base
    fun_prop (disch := positivity)
  intro q z hz
  exact (div_mul_cancel₀ _ (mul_pos a (Finite.base_pos r.w x hz)).ne').symm

theorem raw_jac (h : Z x ∈ interior Circle.tube) (hx : 0 < sourceU r.w x) (p c : ℝ)
    (W : ℝ → ℝ) : normal (rawRate r.w r.η p x (Z x)) (jac r.raw p c Z W x) =
      (r.raw (src p Z x)).1 * (-rawA r.w r.η p x (Z x) (Z x)*W x + rawB r.w r.η x (Z x)*c) := by
  have d := tube_end h
  have a := r.positive
  have b := last_height (interior_subset d)
  refine jac_normal (F := fun q => rawRate r.w r.η q x) (A := rawA r.w r.η p x)
    (B := rawB r.w r.η) ((r.raw_smooth (s := src p Z x) hx).differentiableAt (by decide)) d ?_ ?_
    (fun q _ h' => raw_tangent r.w r.slow q x h')
    (fun q _ h' => raw_diff r.w r.slow p q x (interior_subset d) h') W c
  · unfold rawA
    fun_prop (disch := positivity)
  unfold rawB
  fun_prop (disch := positivity)

end Frame

end Trace

end
end RKPilot.Physical.Finite
