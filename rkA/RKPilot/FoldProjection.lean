module
public import RKPilot.FoldNormal
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The limiting half-Gaussian projection in `eq:Q10-projection`. -/
@[expose] public section
namespace RKPilot.SmallStep.Fold
open Cubic Real MeasureTheory Set
noncomputable section

def halfGaussian (Q : ℝ → ℝ) : ℝ :=
  √(8 / π) * ∫ X in Ioi (0 : ℝ), exp (-2*X^2) * Q X

private theorem gaussian_mass :
    √(8 / π) * (∫ X in Ioi (0 : ℝ), exp (-2*X^2)) = 1 := by
  rw [integral_gaussian_Ioi, ← mul_div_assoc, ← Real.sqrt_mul (by positivity)]
  rw [show 8 / π * (π / 2) = 4 by field_simp; ring]
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

private theorem gaussian_second :
    (∫ X in Ioi (0 : ℝ), X^2 * exp (-2*X^2)) =
      (1/4 : ℝ) * ∫ X in Ioi (0 : ℝ), exp (-2*X^2) := by
  have zeroMoment := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 0) (b := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have secondMoment := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := 2)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [Real.rpow_zero, one_mul, Real.rpow_two, zero_add] at zeroMoment
  simp only [Real.rpow_two] at secondMoment
  rw [secondMoment, zeroMoment, show -((2:ℝ)+1)/2 = -1/2 + (-1) by ring,
    Real.rpow_add (by norm_num : 0 < (2:ℝ)), Real.rpow_neg_one,
    show ((2:ℝ)+1)/2 = 1/2 + 1 by ring, Real.Gamma_add_one (by norm_num)]
  ring

/-- Integrate the exact constant and second moment on the positive half-line. -/
theorem project_quadratic (c d : ℝ) :
    halfGaussian (fun X => c + d*X^2) = c + d/4 := by
  have h0 := (integrable_exp_neg_mul_sq (by norm_num : 0 < (2:ℝ))).integrableOn (s := Ioi 0)
  have h2 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 2) (s := 2) (by norm_num) (by norm_num)
  simp only [Real.rpow_two] at h2
  unfold halfGaussian
  simp_rw [show ∀ X : ℝ, exp (-2*X^2)*(c+d*X^2) =
    c*exp (-2*X^2) + d*(X^2*exp (-2*X^2)) by intro X; ring]
  rw [integral_add (h0.const_mul c) (h2.const_mul d), integral_const_mul, integral_const_mul,
    gaussian_second]
  linear_combination (c+d/4) * gaussian_mass

/-- The branched coefficient is the centered quadratic mode before integration. -/
theorem q10_hermite (j : Fin 7 → ℝ) (a b X : ℝ) :
    q10 j a b X = -3*b*((j 0+j 1)-2*(j 4+j 5))/8 +
      2*(b-a)*(j 4+j 5)*(X^2-1/4) := by
  unfold q10
  ring

private theorem q10_projection (j : Fin 7 → ℝ) (a b : ℝ) :
    halfGaussian (q10 j a b) = -3*b*((j 0+j 1)-2*(j 4+j 5))/8 := by
  unfold q10
  rw [project_quadratic]
  ring

/-- Unit branched coordinate in the linear defect operator. Its local value at `X=0`
is `(E+F_s)/2`; its full normalized half-line projection vanishes. -/
theorem branched_mode {ρ : Radii} (J : Data ρ) (hD : J.1 3 + 2 ≠ 0) :
    let B := fun X => deriv (fun r => shiftedNormal J.1 (center J) 1 0 r X) 0
    (∀ X, B X = (J.1 4 + J.1 5)*(1/2 - 2*X^2)) ∧ halfGaussian B = 0 := by
  dsimp only
  simp_rw [(radius_contraction_at_center J hD 1 0 _).deriv]
  exact ⟨fun X => by unfold q10; ring, by rw [q10_projection]; ring⟩

/-- Eq. Q10-projection applied to the radius derivative of the actual differential
operator on the first fold jet, for the tableau coordinates of the signed RK defect. -/
theorem projected_fold_cubic {ρ : Radii} (J : Data ρ) (hD : J.1 3 + 2 ≠ 0)
    {n : ℕ} (T : Table n) :
    halfGaussian (fun X => deriv (fun r => shiftedNormal J.1 (center J) (alpha T) (beta T) r X) 0)
      = -3 * beta T * ((J.1 0 + J.1 1) - 2*(J.1 4 + J.1 5)) / 8 := by
  simp_rw [(radius_contraction_at_center J hD (alpha T) (beta T) _).deriv]
  exact q10_projection J.1 (alpha T) (beta T)

/-- Algebraic normalization appearing in the existing Theorem A statement. -/
theorem normalized_projection {ρ : Radii} (J : Data ρ) (hD : J.1 3 + 2 ≠ 0)
    {n : ℕ} (T : Table n) :
    2/(J.1 3+2) * halfGaussian
      (fun X => deriv (fun r => shiftedNormal J.1 (center J) (alpha T) (beta T) r X) 0)
      = coefficient J T := by
  rw [projected_fold_cubic J hD T]
  unfold coefficient beta
  field_simp
  ring

end
end RKPilot.SmallStep.Fold
