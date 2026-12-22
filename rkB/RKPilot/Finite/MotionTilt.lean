module
public import RKPilot.Finite.MotionDefect

/-! The affine tilt absorbs the unknown linear graph error before the second variation. Its second derivative is zero. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff

variable {x y : ℝ} {Z S : Surface} {f : Rule}

namespace Graph
variable (a : Graph f Z Z x y) (i : ContDiffAt ℝ 2 S (base x)) (j : ContDiffAt ℝ 2 S (base y))
include a i j

theorem first_error (u : Plane) :
    let E := error Z S
    lin E (base y) (land f Z x u) =
      off (side S y) (lin f (lift Z x) up) * lin E (base x) u +
        deriv (test f S x u (E (base x)) 0) 0 := by
  have e : S (base x)+error Z S (base x) = Z (base x) := by unfold error; ring
  have d := test_jet i _ 0 u e (a.residual_smooth j)
  dsimp only
  rw [(a.residual_jet j u).1,← a.residual_column j,d.first.deriv,add_zero]
  have k : along Z x u = lin (error Z S) (base x) u • up + (u,lin S (base x) u) := by
    rw [(tst_error a.initial i u).1]; simp [along,up]
  rw [k]
  unfold lin
  rw [map_add,map_smul,smul_eq_mul,mul_comm]

theorem second_error (u : Plane) :
    let E := error Z S
    quad E (base y) (land f Z x u) =
      factor f Z Z x y * quad E (base x) u +
      (deriv (deriv (test f S x u (E (base x)) (lin E (base x) u))) 0 -
        side E y * ((quad f (lift Z x) (along Z x u)).1 + quad S (base x) u * (lin f (lift Z x) up).1)) := by
  have e : S (base x)+error Z S (base x) = Z (base x) := by unfold error; ring
  have d := test_jet i _ (lin (error Z S) (base x) u) u e (a.residual_smooth j)
  have g : lin S (base x) u + lin (error Z S) (base x) u = lin Z (base x) u := by
    rw [(tst_error a.initial i u).1]; ring
  have t : side (error Z S) y = side Z y-side S y := (tst_error a.final j vertical).1
  have c := (a.residual_jet j u).2
  dsimp only at c ⊢
  rw [d.second.deriv,g,(tst_error a.initial i u).2,t,a.residual_column j]
  rw [t,a.residual_column j] at c
  unfold factor off along at *
  linarith only [c]

theorem first_bound {b g c A m ρ : ℝ} (h : First (error Z S) x c b)
    (v : Invert f Z x c ρ) (n : |off (side S y) (lin f (lift Z x) up)| ≤ m)
    (d : ∀ u, |deriv (test f S x u (error Z S (base x)) 0) 0| ≤ g*size c u)
    (k : m*b+g ≤ A*ρ) (l : 0 ≤ A) :
    First (error Z S) y c A := by
  intro u
  obtain ⟨p,rfl⟩ := v.pre u
  rw [a.first_error i j]
  refine (triangle n (h p) (d p)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right k (size_ge c p),
    mul_le_mul_of_nonneg_left (v.valid p) l]

theorem second_bound {b g c A m ρ t r : ℝ} (h : Second (error Z S) x c b)
    (v : Invert f Z x c ρ) (n : |factor f Z Z x y| ≤ m)
    (d : ∀ u, |deriv (deriv (test f S x u (error Z S (base x)) (lin (error Z S) (base x) u))) 0|
      ≤ g*size c u^2)
    (s : |side (error Z S) y| ≤ t)
    (q : ∀ u, |(quad f (lift Z x) (along Z x u)).1 + quad S (base x) u * (lin f (lift Z x) up).1| ≤ r*size c u^2)
    (k : m*b+g+t*r ≤ A*ρ^2) (l : 0 ≤ A) :
    Second (error Z S) y c A := by
  intro u
  obtain ⟨p,rfl⟩ := v.pre u
  rw [a.second_error i j]
  refine (triangle n (h p) ((abs_sub ..).trans (add_le_add (d p) (show _ ≤ t*(r*size c p^2) from ?_)))).trans ?_
  · rw [abs_mul]
    exact mul_le_mul s (q p) (abs_nonneg _) ((abs_nonneg _).trans s)
  have u := pow_le_pow_left₀ (mul_nonneg v.positive.le (size_ge c p)) (v.valid p) 2
  linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg (size c p)),mul_le_mul_of_nonneg_left u l]

end Graph

end Motion

end
end RKPilot.Physical.Finite
