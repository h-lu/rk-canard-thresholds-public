module
public import RKPilot.Finite.MotionBounds

/-! Inversion, coordinates, finite products, and a quantitative rule for implicitly defined rates. -/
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
variable {j : ℝ → E} {k : ℝ → F} {a b c d e p : ℝ}

namespace Bound
variable {ι : Type} [Fintype ι] {g : ℝ → ι → E}

theorem apply (s : Bound g a b c) (i : ι) :
    Bound (fun t => g t i) a b c :=
  s.linear (.proj i) (fun _ => norm_le_pi_norm _ i)

theorem pi [Nonempty ι] (s : ∀ i, Bound (fun t => g t i) a b c) : Bound g a b c := by
  have z := (s (Classical.arbitrary ι)).pos
  have q : ContDiffAt ℝ 2 g 0 := contDiffAt_pi.mpr fun i => (s i).smooth
  have m := Jet.of_smooth q
  have k (i : ι) : Jet (fun t => g t i) (g 0 i) (deriv g 0 i) (deriv (deriv g) 0 i) := by
    refine ⟨rfl,hasDerivAt_pi.mp m.first i,?_,(s i).smooth⟩
    apply (hasDerivAt_pi.mp m.second i).congr_of_eventuallyEq
    filter_upwards [q.eventually (by decide)] with t ht
    exact (hasDerivAt_pi.mp (ht.differentiableAt (by decide)).hasDerivAt i).deriv
  exact ⟨q,(pi_norm_le_iff_of_nonneg z.1).mpr fun i => (s i).value,
    (pi_norm_le_iff_of_nonneg z.2.1).mpr fun i => by rw [← (k i).first.deriv]; exact (s i).first,
    (pi_norm_le_iff_of_nonneg z.2.2).mpr fun i => by rw [← (k i).second.deriv]; exact (s i).second⟩

theorem inv {j : ℝ → ℝ} (s : Bound j a b c) (h : j 0 ≠ 0) (l : |(j 0)⁻¹| ≤ d) :
    Bound (fun t => (j t)⁻¹) d (b*d^2) (2*b^2*d^3+c*d^2) := by
  have g := Jet.of_smooth (s.smooth.inv h)
  have e := s.jet.mul g
  have q : (fun _ : ℝ => (1:ℝ)) =ᶠ[𝓝 0] (fun t => j t * (j t)⁻¹) :=
    (s.smooth.continuousAt.eventually_ne h).mono fun _ hi => (mul_inv_cancel₀ hi).symm
  have u := (e.congr q).unique (Jet.const 1)
  let f := fun t => (j t)⁻¹
  have m : deriv f 0 = -(deriv j 0)*(j 0)⁻¹^2 := by
    have s : deriv j 0 * (j 0)⁻¹ + j 0 * deriv f 0 = 0 := u.2.1
    field_simp at s ⊢
    linarith only [s]
  have n : deriv (deriv f) 0 = 2*(deriv j 0)^2*(j 0)⁻¹^3 - deriv (deriv j) 0*(j 0)⁻¹^2 := by
    have a : deriv (deriv j) 0 * (j 0)⁻¹ + 2*deriv j 0*deriv f 0 + j 0*deriv (deriv f) 0 = 0 :=
      u.2.2
    rw [m] at a
    field_simp at a ⊢
    linarith only [a]
  have b0 := s.pos.2.1
  have c0 := s.pos.2.2
  have d0 := (abs_nonneg _).trans l
  have h₁ : |deriv j 0| ≤ b := s.first
  have h₂ : |deriv (deriv j) 0| ≤ c := s.second
  refine ⟨g.smooth,l,?_,?_⟩
  · change |deriv f 0| ≤ _
    rw [m,abs_mul,abs_neg,abs_pow]; gcongr
  change |deriv (deriv f) 0| ≤ _
  rw [n]; refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
  gcongr

theorem row {j k : ℝ → RK.Vec} (s : ∀ i, Bound (fun t => j t i) a b c)
    (u : ∀ i, Bound (fun t => k t i) d e p) :
    Bound (fun t => RK.sumRow (j t) (k t)) (3*(a*d)) (3*(b*d+a*e)) (3*(c*d+2*b*e+a*p)) := by
  simp only [RK.sumRow,Fin.sum_univ_three]
  have z (i : RK.Index) := (s i).mul (u i)
  simpa only [show ∀ y : ℝ, y+y+y = 3*y by intro y; ring] using ((z 0).add (z 1)).add (z 2)

theorem product {j : ℝ → RK.Vec} {k : ℝ → RK.Rate} (s : ∀ i, Bound (fun t => j t i) a b c)
    (u : Bound k d e p) :
    Bound (fun t => RK.product (j t) (k t)) (3*(a*d)) (3*(b*d+a*e)) (3*(c*d+2*b*e+a*p)) :=
  (row (k := fun t i => (k t i).1) s (fun i => (u.apply i).fst)).pair
    (row (k := fun t i => (k t i).2) s (fun i => (u.apply i).snd))

end Bound

end Motion

end
end RKPilot.Physical.Finite
