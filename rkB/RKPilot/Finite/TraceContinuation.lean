module
public import RKPilot.Finite.TraceJoined

/-! Local continuation to the right of the section. Only the reference trajectory needs the full nonlinear equation off the incoming arc. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

variable {w : Wing} {η p x a b : ℝ} {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}

theorem extend_ode (d : Solves a 0 F f) (ha : a < 0)
    (c : ContDiffAt ℝ 1 (Function.uncurry F) (0,f 0)) :
    ∃ g : ℝ → ℝ, EqOn g f (Icc a 0) ∧ ∃ b > 0, Solves a b F g := by
  let v := fun X : Plane => ((1:ℝ),F X.1 X.2)
  have h : ContDiffAt ℝ 1 v (0,f 0) := contDiffAt_const.prodMk c
  obtain ⟨Y,e,r,hp,u⟩ := h.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have j : ∀ t ∈ Icc 0 (r/2), HasDerivAt Y (v (Y t)) t :=
    fun _ ht => u _ ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have m : ∀ t ∈ Icc 0 (r/2), HasDerivWithinAt (fun x => (Y x).1-x) 0 (Icc 0 (r/2)) t := by
    intro t ht
    exact ((first_deriv (j t ht)).sub (hasDerivAt_id' t)).hasDerivWithinAt.congr_deriv (sub_self 1)
  have hr : 0 < r/2 := by positivity
  have n : Solves 0 (r/2) F (fun t => (Y t).2) := by
    intro t ht
    have h₁ := (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le m (C := 0)
      (fun _ _ => le_of_eq norm_zero) (left_mem_Icc.mpr hr.le) ht
    simp only [e,sub_zero,zero_mul,norm_le_zero_iff,sub_eq_zero] at h₁
    exact (second_deriv (j t ht)).hasDerivWithinAt.congr_deriv (congrArg (fun y => F y (Y t).2) h₁)
  exact ⟨_,fun _ ht => ite_eq_left ht.2,r/2,hr,d.paste ha.le hr.le n (by rw [e])⟩

theorem extend_slope (d : Solves a 0 F f) (ha : a < 0)
    (c : ContinuousOn (fun x => F x (f x)) (Icc a 0)) :
    ∃ g : ℝ → ℝ, EqOn g f (Icc a 0) ∧ ∀ x ∈ Icc a 0, HasStrictDerivAt g (F x (f x)) x := by
  let D := fun x => F (clip ha.le x) (f (clip ha.le x))
  have v : Continuous D := c.comp_continuous (clip_cont _) (fun _ => clip_mem _ _)
  let g := fun x => f a + ∫ t in a..x, D t
  have dg (t : ℝ) : HasDerivAt g (D t) t := (primitive_deriv v a t).const_add (f a)
  have eq (x : ℝ) (hx : x ∈ Icc a 0) : D x = F x (f x) := by simp only [D,clip_id _ hx]
  have h (x : ℝ) (hx : x ∈ Icc a 0) :
      HasDerivWithinAt (fun y => g y-f y) 0 (Icc a 0) x :=
    ((dg x).hasDerivWithinAt.sub (d x hx)).congr_deriv (sub_eq_zero.mpr (eq x hx))
  refine ⟨g,?_,fun x hx => ?_⟩
  · intro x hx
    have k := (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le h (C := 0)
      (fun _ _ => le_of_eq norm_zero) (left_mem_Icc.mpr ha.le) hx
    have ga : g a = f a := by simp [g]
    simpa [ga,sub_eq_zero] using k
  rw [← eq x hx]
  exact hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Eventually.of_forall dg) v.continuousAt

theorem raw_extend (r : Frame) (hp : p ∈ pBox) :
    ∃ Z : ℝ → ℝ, EqOn Z (joined r.w r.η p) across ∧ ∀ t ∈ tailArc,
      Profile r.raw p Z (fun x => rawRate r.w r.η p x (Z x)) t := by
  have h := join_sol r.w r.slow hp
  have k := slow_pos r.slow
  have h₀ : (0:ℝ) ∈ across := by constructor <;> norm_num [beginRaw]
  have a := last_height (join_high r.w r.slow hp h₀)
  have b := turn_positive r.w (turn_across h₀)
  have c : ContDiffAt ℝ 1 (Function.uncurry (rawRate r.w r.η p)) (0,joined r.w r.η p 0) := by
    unfold Function.uncurry rawRate rawNumer tilt sourceU prey distU
    unfold sourceU at b
    fun_prop (disch := first | exact b.ne' | positivity)
  obtain ⟨Z,e,δ,pδ,s⟩ := extend_ode h (by norm_num [beginRaw]) c
  refine ⟨Z,e,?_⟩
  intro t ht
  have v : t ∈ across := ⟨le_trans (by norm_num [beginRaw]) ht.1,ht.2⟩
  have m : t ∈ Ioo beginRaw δ :=
    ⟨lt_of_lt_of_le (by norm_num [beginRaw]) ht.1,ht.2.trans_lt pδ⟩
  have d : ∀ᶠ x in 𝓝 t, HasDerivAt Z (rawRate r.w r.η p x (Z x)) x := by
    filter_upwards [isOpen_Ioo.mem_nhds m] with x hx
    exact (s x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have z : Z t ∈ interior Circle.tube := (e v).symm ▸ join_open r.w r.slow hp v
  have i := turn_positive r.w (turn_across v)
  have f := last_height (interior_subset (tube_end z))
  have u := d.self_of_nhds.continuousAt
  refine ⟨d,?_,?_⟩
  · unfold rawRate rawNumer tilt
    fun_prop (disch := first | exact i.ne' | positivity)
  filter_upwards [u.eventually (isOpen_interior.mem_nhds (tube_end z))] with x hx
  exact raw_tangent r.w r.slow p x (interior_subset hx)

end Trace

end
end RKPilot.Physical.Finite
