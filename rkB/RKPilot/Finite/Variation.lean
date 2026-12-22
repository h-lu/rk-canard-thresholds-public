module
public import RKPilot.Finite.SecantArc

/-! Continuous divided differences by a spatial integrating factor. This includes the response of the periodic inlet. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

variable {a b l r p : ℝ} {I : Set ℝ}

section Linear
variable {P : Type} [TopologicalSpace P] {A B : P → ℝ → ℝ}

def factor (A : P → ℝ → ℝ) (a : ℝ) (q : P) (t : ℝ) :=
  Real.exp (∫ s in a..t, A q s)

omit [TopologicalSpace P] in
theorem factor_pos (A : P → ℝ → ℝ) (a : ℝ) (q : P) (t : ℝ) :
    0 < factor A a q t := Real.exp_pos _

theorem factor_cont (h : Continuous (Function.uncurry A)) (a : ℝ) :
    Continuous (Function.uncurry (factor A a)) :=
  (intervalIntegral.continuous_parametric_primitive_of_continuous h).rexp

theorem primitive_deriv {f : ℝ → ℝ} (h : Continuous f) (a t : ℝ) :
    HasDerivAt (fun u => ∫ s in a..u, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable a t)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem factor_deriv (h : Continuous (Function.uncurry A)) (a : ℝ) (q : P) (t : ℝ) :
    HasDerivAt (factor A a q) (factor A a q t * A q t) t :=
  (primitive_deriv (h.uncurry_left q) a t).exp

theorem linear_columns (ca : Continuous (Function.uncurry A))
    (cb : Continuous (Function.uncurry B)) (a : ℝ)
    {ini : P → ℝ} (hi : Continuous ini) :
    ∃ w : P → ℝ → ℝ, (∀ t, Continuous (fun q => w q t)) ∧
      ∀ q, w q a = ini q ∧ ∀ t, HasDerivAt (w q) (-A q t * w q t + B q t) t := by
  let R := factor A a
  let H := fun q t => R q t * B q t
  have cr := factor_cont ca a
  have ch : Continuous (Function.uncurry H) := cr.mul cb
  let N := fun q (t : ℝ) => ini q + ∫ s in a..t, H q s
  refine ⟨fun q t => N q t / R q t,fun t => ?_,fun q => ⟨?_,fun t => ?_⟩⟩
  · exact (hi.add (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ch a t)).div (cr.uncurry_right t) (fun q => (factor_pos ..).ne')
  · simp [N,R,factor]
  · have dN : HasDerivAt (N q) (R q t * B q t) t :=
      (primitive_deriv (ch.uncurry_left q) a t).const_add _
    have nz : R q t ≠ 0 := (factor_pos ..).ne'
    have dR : HasDerivAt (R q) (R q t * A q t) t := factor_deriv ca a q t
    convert dN.fun_div dR nz using 1
    field_simp
    ring

theorem linear_periodic (ca : Continuous (Function.uncurry A))
    (cb : Continuous (Function.uncurry B)) (hab : a < b)
    (pos : ∀ q, ∀ x ∈ Icc a b, 0 < A q x) :
    ∃ w : P → ℝ → ℝ, (∀ t, Continuous (fun q => w q t)) ∧
      ∀ q, w q a = w q b ∧ ∀ t, HasDerivAt (w q) (-A q t * w q t + B q t) t := by
  have gt (q : P) : 1 < factor A a q b := Real.one_lt_exp_iff.mpr
    (intervalIntegral.integral_pos hab (ca.uncurry_left q).continuousOn
      (fun t ht => (pos q t (Ioc_subset_Icc_self ht)).le)
      ⟨a,left_mem_Icc.mpr hab.le,pos q _ (left_mem_Icc.mpr hab.le)⟩)
  let H := fun q t => factor A a q t * B q t
  let N := fun q => ∫ t in a..b, H q t
  have cr := factor_cont ca a
  have ch : Continuous (Function.uncurry H) := cr.mul cb
  have cn : Continuous N :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ch a b
  let v := fun q => N q / (factor A a q b - 1)
  have cv : Continuous v := cn.div ((cr.uncurry_right b).sub continuous_const)
    fun q => sub_ne_zero.mpr (gt q).ne'
  obtain ⟨w,cw,hw⟩ := linear_columns ca cb a cv
  refine ⟨w,cw,fun q => ⟨?_,(hw q).2⟩⟩
  have dd (x : ℝ) : HasDerivAt (fun t => factor A a q t * w q t) (H q x) x := by
    convert (factor_deriv ca a q x).mul ((hw q).2 x) using 1
    unfold H
    ring
  have id : N q = factor A a q b * w q b - factor A a q a * w q a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dd t)
      ((ch.uncurry_left q).intervalIntegrable ..)
  rw [show factor A a q a = 1 by simp [factor],one_mul] at id
  have base : w q a * (factor A a q b - 1) = N q := by
    rw [(hw q).1]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr (gt q).ne')
  exact mul_left_cancel₀ (factor_pos A a q b).ne' (by linarith)

theorem zero_homogeneous {v : ℝ → ℝ} {q : P} (ca : Continuous (Function.uncurry A))
    (sol : Solves a b (fun t z => -A q t * z) v) (zero : v a = 0) :
    ∀ x ∈ Icc a b, v x = 0 := by
  intro x hx
  have dv (t) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => factor A a q s * v s) 0 (Icc a b) t := by
    convert (factor_deriv ca a q t).hasDerivWithinAt.mul (sol t ht) using 1
    ring
  have hn := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le dv
    (C:=0) (fun _ _ => le_of_eq (norm_zero)) (left_mem_Icc.mpr (hx.1.trans hx.2)) hx
  simp only [zero,mul_zero,sub_zero,zero_mul,norm_le_zero_iff] at hn
  exact (mul_eq_zero.mp hn).resolve_left (factor_pos ..).ne'
end Linear

theorem divided_deriv {f : ℝ → ℝ} {s : I → ℝ} (hp : p ∈ I)
    (hs : Continuous s) (heq : ∀ q : I, f q - f p = s q * (q.val - p)) :
    HasDerivWithinAt f (s ⟨p,hp⟩) I p := by
  classical
  let g := fun q : ℝ => if h : q ∈ I then s ⟨q,h⟩ else 0
  have cg : ContinuousOn g I := by
    rw [continuousOn_iff_continuous_domRestrict]
    simpa [domRestrict,g] using hs
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hg : Tendsto g (𝓝[I \ {p}] p) (𝓝 (g p)) :=
    (cg p hp).mono sdiff_subset
  rw [show g p = s ⟨p,hp⟩ from dite_eq_left hp] at hg
  apply hg.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [slope_def_field,heq ⟨q,hq.1⟩,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hq.2)]
  exact dite_eq_left hq.1

end
end RKPilot.Physical.Finite
