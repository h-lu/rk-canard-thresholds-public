module
public import RKPilot.GeneralTableau.BaseInverse
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Joint state regularity for the two cutoffs in (S2.14)–(S2.15). -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section

/-- The local function is needed only on the closed box supporting the product. -/
theorem joint_cutoff_smooth {U : Uniform} {w : Wing} {χ : Plane → ℝ} {K A : ℝ}
    (cut : ChartCutoff U w χ K) (a1 : 1 ≤ A) {f : Plane × ℝ → ℝ}
    (reg : ∀ z ∈ chartRectangle U, ∀ t, |t| ≤ A+1 → ContDiffAt ℝ ∞ f (z,t)) :
    ContDiff ℝ ∞ (fun s : Plane × ℝ => normalTaper A a1 s.2*(χ s.1*f s)) := by
  let ζ := normalTaper A a1
  let D := chartRectangle U ×ˢ Icc (-(A+1)) (A+1)
  have closed : IsClosed D := (isClosed_Icc.prod isClosed_Icc).prod isClosed_Icc
  apply contDiff_iff_contDiffAt.mpr
  intro s
  by_cases hs : s ∈ D
  · exact (ζ.contDiff.comp contDiff_snd).contDiffAt.mul
      ((cut.smooth.comp contDiff_fst).contDiffAt.mul (reg s.1 hs.1 s.2 (abs_le.mpr hs.2)))
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [closed.isOpen_compl.mem_nhds hs] with b hb
    by_cases hc : χ b.1 = 0
    · simp [hc]
    obtain ⟨hx,hL⟩ := cut.support _ hc
    have high : A+1 < |b.2| := lt_of_not_ge fun ht => hb ⟨⟨abs_le.mp hx.1,hL⟩,abs_le.mp ht⟩
    have zero := ζ.zero_of_le_dist (x := b.2) (by
      change A+1/2 ≤ dist b.2 0
      rw [Real.dist_eq,sub_zero]; linarith)
    simp [show normalTaper A a1 b.2 = 0 from zero]

/-- The slope of the taper multiplies the size of the physical increment. -/
theorem taper_secant {A Z k : ℝ} (a1 : 1 ≤ A) (Zp : 0 ≤ Z) (kp : 0 ≤ k)
    (zb : ∀ t, |t| ≤ A+1 → |deriv (normalTaper A a1) t| ≤ Z) {f : ℝ → ℝ}
    (localBounds : ∀ t, |t| ≤ A+1 → DifferentiableAt ℝ f t ∧ |f t| ≤ k ∧ |deriv f t| ≤ k) :
    ∀ v u, |normalTaper A a1 v*f v-normalTaper A a1 u*f u| ≤ ((Z+1)*k)*|v-u| := by
  let ζ := normalTaper A a1
  have jets (v : ℝ) : ∃ D, HasDerivAt (fun t => ζ t*f t) D v ∧ |D| ≤ (Z+1)*k := by
    by_cases hv : |v| ≤ A+1
    · obtain ⟨df,b,d⟩ := localBounds v hv
      have dj := ((ζ.contDiff (n := 1)).differentiable (by decide) v).hasDerivAt.fun_mul df.hasDerivAt
      refine ⟨_,dj,(abs_add_le ..).trans ?_⟩
      rw [abs_mul,abs_mul,abs_of_nonneg (ζ.nonneg' v)]
      linarith only [mul_le_mul (zb v hv) b (abs_nonneg _) Zp,
        mul_le_mul (show ζ v ≤ 1 from ζ.le_one) d (abs_nonneg _) zero_le_one]
    · have near : ∀ᶠ u in 𝓝 v, A+1/2 < |u| :=
        continuousAt_const.eventually_lt continuous_abs.continuousAt (by push Not at hv; linarith)
      refine ⟨0,(hasDerivAt_const v (0:ℝ)).congr_of_eventuallyEq ?_,by rw [abs_zero]; positivity⟩
      filter_upwards [near] with u hu
      rw [ζ.zero_of_le_dist (by simpa [ζ,normalTaper,Real.dist_eq] using hu.le),zero_mul]
  intro v u
  exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun t _ => (jets t).choose_spec.1.differentiableAt)
    (fun t _ => (jets t).choose_spec.1.deriv ▸ (jets t).choose_spec.2) (mem_univ u) (mem_univ v)

private theorem smooth_height_partial {f : Plane × ℝ → ℝ} {s : Plane × ℝ}
    (reg : ContDiffAt ℝ ∞ f s) :
    ContDiffAt ℝ ∞ (fun a : Plane × ℝ => deriv (fun t => f (a.1,t)) a.2) s := by
  have h : ContDiffAt ℝ ∞ (fun b : (Plane × ℝ) × ℝ => f (b.1.1,b.2)) (s,s.2) :=
    reg.comp (s,s.2) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have d := ContDiffAt.fderiv (f := fun (a : Plane × ℝ) t => f (a.1,t)) (g := Prod.snd)
    h (contDiffAt_snd (n := ∞)) (by simp)
  exact d.clm_apply contDiffAt_const

/-- Recover the very same normal witness from its initial value and its
prescribed derivative. The rescaled integration interval is fixed for either sign of v. -/
theorem normal_cutoff_joint {U : Uniform} {w : Wing} {χ : Plane → ℝ} {A K m : ℝ}
    {P N : Plane → ℝ → ℝ} (cut : ChartCutoff U w χ K) (a1 : 1 ≤ A)
    (localReg : ∀ z ∈ chartRectangle U, ∀ t, |t| ≤ A+1 →
      ContDiffAt ℝ ∞ (fun s : Plane × ℝ => N s.1 s.2) (z,t))
    (initial : ContDiff ℝ ∞ (fun z => P z 0)) (fibre : ∀ z, Differentiable ℝ (P z))
    (formula : ∀ z, normalCutoffFiber A m (χ z) a1 (N z) (P z)) :
    ContDiff ℝ ∞ (fun s : Plane × ℝ => P s.1 s.2) := by
  let f := fun s : Plane × ℝ => N s.1 s.2-m*s.2
  let M := fun s : Plane × ℝ => m+normalTaper A a1 s.2*(χ s.1*deriv (fun t => f (s.1,t)) s.2)
  have sm : ContDiff ℝ ∞ M := contDiff_const.add (joint_cutoff_smooth cut a1 (fun z hz t ht =>
    smooth_height_partial ((localReg z hz t ht).sub (contDiffAt_const.mul contDiffAt_snd))))
  have derivative (z : Plane) (t : ℝ) : HasDerivAt (P z) (M (z,t)) t := by
    have eq := (formula z).2.2 t
    rw [deriv_const_mul_field] at eq
    change deriv (P z) t = M (z,t) at eq
    rw [← eq]; exact (fibre z t).hasDerivAt
  let scaled := fun s : (Plane × ℝ) × ℝ => M (s.1.1,s.2*s.1.2)
  have si : ContDiff ℝ ∞ scaled := sm.comp (by fun_prop : ContDiff ℝ ∞
    (fun s : (Plane × ℝ) × ℝ => (s.1.1,s.2*s.1.2)))
  have primitive := si.parametric_intervalIntegral (μ := MeasureTheory.volume) (a := 0) (b := 1)
  suffices eq : (fun s : Plane × ℝ => P s.1 s.2) =
      fun s => P s.1 0 + s.2*(∫ t in (0:ℝ)..1, scaled (s,t)) by
    rw [eq]; exact (initial.comp contDiff_fst).add (contDiff_snd.mul primitive)
  funext ⟨z,v⟩
  have scale := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) (fun t => M (z,t)) v
  have cont : Continuous (fun t => M (z,t)) := sm.continuous.comp (continuous_const.prodMk continuous_id)
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := v)
    (fun t _ => derivative z t) (cont.intervalIntegrable 0 v)
  change P z v = P z 0 + v*(∫ t in (0:ℝ)..1, M (z,t*v))
  rw [← smul_eq_mul,scale,zero_mul,one_mul,ft]
  ring

/-- Globalize the horizontal height column on the actual taper and assemble
joint regularity for both coordinates of the fixed-height package. -/
theorem joint_cutoff_coordinates {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ}
    {U : Uniform} {w : Wing} {d ν h A κ C₀ C K Z : ℝ} {χ : Plane → ℝ}
    {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ}
    (a1 : 1 ≤ A) (kp : 0 ≤ C₀*h*ν) (Zp : 0 ≤ Z) (cut : ChartCutoff U w χ K)
    (zb : ∀ t, |t| ≤ A+1 → |deriv (normalTaper A a1) t| ≤ Z)
    (base : fixedHeightChart T J φ U w d ν h A κ C χ (normalTaper A a1) E P)
    (formula : ∀ z, normalCutoffFiber A (1-κ*h) (χ z) a1
      (fun t => dividedHeight φ ν (chartOutput (oriented T w) J φ d ν (w.sign*h) t z)) (P z))
    (cells : ∀ z ∈ chartRectangle U, ∀ t, |t| ≤ A+1 →
      baseCell T J φ d ν h t C₀ w z ∧ jointCell (oriented T w) J φ d ν (w.sign*h) z t (C₀*h*ν)) :
    ContDiff ℝ ∞ (fun s : Plane × ℝ => E s.2 s.1) ∧
    ContDiff ℝ ∞ (fun s : Plane × ℝ => P s.1 s.2) ∧
    ∀ z v u, ‖E v z-E u z‖ ≤ ((Z+1)*(C₀*h*ν))*|v-u| := by
  let p := fun s : Plane × ℝ => chartOutput (oriented T w) J φ d ν (w.sign*h) s.2 s.1
  let X := fun s : Plane × ℝ => (p s).1-s.1.1
  let ζ := normalTaper A a1
  have cutX := joint_cutoff_smooth (f := X) cut a1 (fun z hz t ht =>
    ((cells z hz t ht).2.endpoint.fst.sub (contDiffAt_fst.comp (z,t) contDiffAt_fst)).of_le (by simp))
  constructor
  · have eq : (fun s : Plane × ℝ => E s.2 s.1) =
        fun s => (s.1.1+ζ s.2*(χ s.1*X s),s.1.2) := funext fun s => base.cutoff s.2 s.1
    rw [eq]
    exact ((contDiff_fst.comp contDiff_fst).add cutX).prodMk (contDiff_snd.comp contDiff_fst)
  constructor
  · exact normal_cutoff_joint cut a1 (fun z hz t ht => (cells z hz t ht).2.height.of_le (by simp))
      (base.normal_strip_jet 0 (by rw [abs_zero]; linarith)).1
      (fun z => (base.normal.2.2.2 z).1.differentiable (by decide)) formula
  intro z v u
  have bound : |ζ v*(χ z*X (z,v))-ζ u*(χ z*X (z,u))| ≤ ((Z+1)*(C₀*h*ν))*|v-u| := by
    by_cases hc : χ z = 0
    · simp only [hc,zero_mul,mul_zero,sub_zero,abs_zero]; positivity
    obtain ⟨hx,hL⟩ := cut.support _ hc
    have hz : z ∈ chartRectangle U := ⟨abs_le.mp hx.1,hL⟩
    have tb := taper_secant (f := fun t => X (z,t)) a1 Zp kp zb (by
      intro t ht
      obtain ⟨b,j⟩ := cells z hz t ht
      have df := (j.endpoint.fst.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
      exact ⟨df.sub_const z.1,b.travel,by simpa only [X,p,deriv_sub_const] using j.vertical⟩) v u
    rw [show ζ v*(χ z*X (z,v))-ζ u*(χ z*X (z,u)) = χ z*(ζ v*X (z,v)-ζ u*X (z,u)) by ring,
      abs_mul,abs_of_nonneg (cut.range z).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cut.range z).2).trans tb
  rw [base.cutoff,base.cutoff]
  simpa [Prod.norm_def,X,p,ζ,Real.norm_eq_abs] using bound

end
end RKPilot.SmallStep.CompactFold
