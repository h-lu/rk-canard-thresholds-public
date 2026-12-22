module
public import RKPilot.GeneralTableau.BaseCutoff

/-! Transfer of the tangential secant through the physical normal derivative cutoff. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section

/-- The taper is fixed once the common normal strip is chosen. -/
theorem normal_taper_bound {A : ℝ} (a1 : 1 ≤ A) :
    ∃ Z ≥ (1:ℝ), ∀ t, |t| ≤ A+1 → |deriv (normalTaper A a1) t| ≤ Z := by
  have cont := ((normalTaper A a1).contDiff (n := 1)).continuous_deriv (by decide)
  obtain ⟨b,hb⟩ := (isCompact_Icc (a := -(A+1)) (b := A+1)).bddAbove_image
    (continuous_abs.comp cont).continuousOn
  exact ⟨max 1 b,le_max_left ..,fun t ht => (hb (mem_image_of_mem _ (abs_le.mp ht))).trans (le_max_right ..)⟩

/-- Subtract two completed fibres, then subtract the tapered difference of
their local normal increments. In the derivative only the derivative of the
fixed taper survives. Both infinite tails have the same affine slope. -/
theorem normal_cutoff_secant {A hi Z l : ℝ} (a1 : 1 ≤ A) (Zp : 0 ≤ Z) (lp : 0 ≤ l)
    {χ : Plane → ℝ} {N P : Plane → ℝ → ℝ}
    (zb : ∀ t, |t| ≤ A+1 → |deriv (normalTaper A a1) t| ≤ Z)
    (reg : ∀ z, Differentiable ℝ (P z))
    (spec : ∀ z, normalCutoffFiber A hi (χ z) a1 (N z) (P z))
    (localLip : ∀ t, |t| ≤ A+1 → ∀ z y,
      |χ z*(N z t-hi*t)-χ y*(N y t-hi*t)| ≤ l*‖z-y‖) :
    ∀ v z y, |P z v-P y v| ≤ ((1+Z*(A+1))*l)*‖z-y‖ := by
  intro v z y
  let ζ := normalTaper A a1
  let f := fun t => P z t-P y t
  let g := fun t => χ z*(N z t-hi*t)-χ y*(N y t-hi*t)
  let k := l*‖z-y‖
  let a := A+3/4
  have ap : 0 < a := by dsimp [a]; linarith
  have kp : 0 ≤ k := mul_nonneg lp (norm_nonneg _)
  obtain ⟨pz,dz,tz⟩ := spec z
  obtain ⟨py,dy,ty⟩ := spec y
  have core (u : ℝ) (hu : |u| ≤ a) : |f u| ≤ ((1+Z*(A+1))*l)*‖z-y‖ := by
    let H := fun t => f t-ζ t*g t
    have dr (t : ℝ) (ht : |t| ≤ a) : HasDerivAt H (-(deriv ζ t*g t)) t := by
      have small : |t| < A+1 := ht.trans_lt (by dsimp [a]; linarith)
      have dg := (dz t small).hasDerivAt.fun_sub (dy t small).hasDerivAt
      have df := (reg z t).hasDerivAt.fun_sub (reg y t).hasDerivAt
      have res := df.fun_sub ((((ζ.contDiff (n := 1)).differentiable (by decide) t).hasDerivAt).fun_mul dg)
      convert res using 1
      rw [tz,ty]
      dsimp only [g,ζ]; ring
    have bound (t : ℝ) (ht : |t| ≤ a) : |deriv H t| ≤ Z*k := by
      rw [(dr t ht).deriv,abs_neg,abs_mul]
      have inside := ht.trans (show a ≤ A+1 by dsimp [a]; linarith)
      exact mul_le_mul (zb t inside) (localLip t inside z y) (abs_nonneg _) Zp
    have zero : H 0 = 0 := by
      have h0 : |(0:ℝ)| ≤ A+1/4 := by rw [abs_zero]; linarith
      have one : ζ 0 = 1 := ζ.one_of_mem_closedBall (by simp [ζ,normalTaper]; linarith)
      dsimp [H,f,g]
      rw [one,pz 0 h0,py 0 h0]
      ring
    have h0 : (0:ℝ) ∈ Icc (-a) a := ⟨by linarith,ap.le⟩
    have hb := (convex_Icc (-a) a).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun t ht => (dr t (abs_le.mpr ht)).differentiableAt)
      (fun t ht => bound t (abs_le.mpr ht)) h0 (abs_le.mp hu)
    rw [zero,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at hb
    have right := (mul_le_mul_of_nonneg_left (hu.trans (by dsimp [a]; linarith : a ≤ A+1)) (mul_nonneg Zp kp))
    have gu := localLip u (hu.trans (by dsimp [a]; linarith)) z y
    have small : |ζ u*g u| ≤ k := by
      rw [abs_mul,abs_of_nonneg (ζ.nonneg' u)]
      exact (mul_le_mul ζ.le_one gu (abs_nonneg _) zero_le_one).trans_eq (one_mul k)
    have tri : |f u| ≤ |H u|+|ζ u*g u| := norm_le_norm_sub_add (f u) (ζ u*g u)
    change |H u| ≤ Z*k*|u| at hb
    linarith only [tri,hb,right,small,show (1+Z*(A+1))*l*‖z-y‖ = k+Z*k*(A+1) by dsimp [k]; ring]
  by_cases hv : |v| ≤ a
  · exact core v hv
  have flat (x y' : ℝ) (tail : ∀ t ∈ uIcc x y', a ≤ |t|) : f y' = f x := by
    have zero (t : ℝ) (ht : t ∈ uIcc x y') : HasDerivAt f 0 t := by
      have vanish : ζ t = 0 := ζ.zero_of_le_dist (by
        simpa [ζ,normalTaper,Real.dist_eq] using (show A+1/2 ≤ |t| by linarith [tail t ht,show a=A+3/4 from rfl]))
      have df := (reg z t).hasDerivAt.fun_sub (reg y t).hasDerivAt
      simpa only [tz,ty,show normalTaper A a1 t = 0 from vanish,zero_mul,add_zero,sub_self] using df
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt zero (intervalIntegrable_const (c := (0:ℝ)))
    exact sub_eq_zero.mp (by simpa using eq.symm)
  rcases lt_or_ge v 0 with neg | pos
  · have low : v ≤ -a := by rw [abs_of_neg neg] at hv; linarith
    have eq := flat (-a) v (by
      intro t ht; rw [uIcc_of_ge low] at ht
      rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
    change |f v| ≤ _
    rw [eq]
    exact core (-a) (by simp [abs_of_pos ap])
  · have high : a ≤ v := by rw [abs_of_nonneg pos] at hv; linarith
    have eq := flat a v (by
      intro t ht; rw [uIcc_of_le high] at ht
      rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1)
    change |f v| ≤ _
    rw [eq]
    exact core a (abs_of_pos ap).le

end
end RKPilot.SmallStep.CompactFold
