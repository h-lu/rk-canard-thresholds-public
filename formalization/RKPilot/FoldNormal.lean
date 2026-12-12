module
public import RKPilot.FoldGraphStep
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp

/-! The cubic normal contraction on the manuscript's first weighted fold jet. -/
@[expose] public section
namespace RKPilot.SmallStep.Fold
open Cubic
noncomputable section

/-- Coefficients are ordered as in `SmallStep.Data`. Here `L` is held fixed in the radius jet. -/
def field (j : Fin 7 → ℝ) (L r : ℝ) (p : Plane) : Plane :=
  (p.1 ^ 2 - p.2 + r * (j 0 * p.1 ^ 3 + j 1 * p.1 * p.2 + (j 2 + j 3 * L) * p.1),
   p.1 + r * (-L + j 4 * p.1 ^ 2 + j 5 * p.2 + j 6))

/-- Dividing the *original* field by the inner time and coordinate scales leaves exactly
the two rescaled holomorphic remainders from the existing specification. -/
theorem weighted_field_identity {ρ : Radii} (J : Data ρ) (r L : ℝ) (hr : r ≠ 0) (p : Plane) :
    let z : C4 := ![((r*p.1 : ℝ) : ℂ), ((r^2*p.2 : ℝ) : ℂ), ((r^2 : ℝ) : ℂ),
      ((r^2*L : ℝ) : ℂ)]
    let V := vector J (r^2) (r^2*L) (r*p.1, r^2*p.2)
    (V.1/r^2, V.2/r^3) = field J.1 L r p +
      ((extend J.2.1 z).re/r^2, (extend J.2.2 z).re/r) := by
  apply Prod.ext <;> dsimp only [vector, parts, field, Prod.fst_add, Prod.snd_add] <;>
    field_simp <;> ring

def theta (j : Fin 7 → ℝ) (L : ℝ) : ℝ :=
  (j 2 - j 1 / 2 + j 3 * L) / 2 + (3 * (j 0 + j 1) - 2 * (j 4 + j 5)) / 8

def graph (j : Fin 7 → ℝ) (L r X : ℝ) : ℝ :=
  X ^ 2 - 1/2 + r * ((j 0 + j 1) * X ^ 3 + 2 * theta j L * X)

private def jac (j : Fin 7 → ℝ) (L r : ℝ) (p v : Plane) : Plane :=
  ((2*p.1 + r*(3*j 0*p.1^2 + j 1*p.2 + j 2 + j 3*L))*v.1 + (-1 + r*j 1*p.1)*v.2,
   (1 + r*2*j 4*p.1)*v.1 + r*j 5*v.2)

private def quadratic (j : Fin 7 → ℝ) (r : ℝ) (p v : Plane) : Plane :=
  ((1 + r*3*j 0*p.1)*v.1^2 + r*j 1*v.1*v.2, r*j 4*v.1^2)

/-- Exact restriction of the displayed polynomial field to any affine line. -/
private theorem field_on_line (j : Fin 7 → ℝ) (L r : ℝ) (p v : Plane) :
    field j L r ∘ (fun t : ℝ => p + t • v) = fun t =>
      field j L r p + (t • jac j L r p v +
        (t^2 • quadratic j r p v + t^3 • (r*j 0*v.1^3, (0 : ℝ)))) := by
  funext t
  apply Prod.ext <;> simp [field, jac, quadratic] <;> ring

/-- Identify both explicit arrays with genuine Fréchet derivatives, on unrestricted directions. -/
private theorem field_derivatives (j : Fin 7 → ℝ) (L r : ℝ) (p v : Plane) :
    fderiv ℝ (field j L r) p v = jac j L r p v ∧
    iteratedFDeriv ℝ 2 (field j L r) p (fun _ => v) = (2 : ℝ) • quadratic j r p v := by
  let line := fun t : ℝ => p + t • v
  have smooth : ContDiff ℝ 2 (field j L r) := by unfold field; fun_prop
  have hline : ContDiff ℝ 2 line := by dsimp [line]; fun_prop
  have hz : line 0 = p := by simp [line]
  have h1 : deriv line 0 = v := by
    simpa [line] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).deriv
  have h2 : iteratedDeriv 2 line 0 = 0 := by
    rw [show line = (fun t : ℝ => p + t • v) from rfl, iteratedDeriv_const_add (by decide : 0 < 2),
      iteratedDeriv_smul_const (f := fun t : ℝ => t) (by fun_prop)]
    simp [iteratedDeriv_fun_id_zero]
  have tangent := fderiv_comp_deriv (0 : ℝ) (smooth.differentiable (by norm_num) (line 0))
    (hline.differentiable (by norm_num) 0)
  have curvature := iteratedDeriv_vcomp_two (smooth.contDiffAt (x := line 0)) (hline.contDiffAt (x := 0))
  rw [hz, h1] at tangent
  rw [hz, h1, h2, map_zero, add_zero] at curvature
  refine ⟨tangent.symm.trans ?_, curvature.symm.trans ?_⟩
  · rw [← iteratedDeriv_one, field_on_line, iteratedDeriv_const_add (by decide : 0 < 1)]
    simp (disch := fun_prop) only [iteratedDeriv_fun_add, iteratedDeriv_smul_const,
      iteratedDeriv_fun_id_zero, iteratedDeriv_fun_pow_zero]
    norm_num
  · rw [field_on_line, iteratedDeriv_const_add (by decide : 0 < 2)]
    simp (disch := fun_prop) only [iteratedDeriv_fun_add, iteratedDeriv_smul_const,
      iteratedDeriv_fun_id_zero, iteratedDeriv_fun_pow_zero]
    norm_num

private theorem field_jac (j : Fin 7 → ℝ) (L r : ℝ) (p v : Plane) :
    fderiv ℝ (field j L r) p v = jac j L r p v := (field_derivatives j L r p v).1

private theorem field_hessian (j : Fin 7 → ℝ) (L r : ℝ) (p v : Plane) :
    iteratedFDeriv ℝ 2 (field j L r) p (fun _ => v) = (2 : ℝ) • quadratic j r p v :=
  (field_derivatives j L r p v).2

def point (j : Fin 7 → ℝ) (L r X : ℝ) : Plane := (X, graph j L r X)

/-- Height translation at the input contributes the vertical derivative of the field. -/
def shiftedNormal (j : Fin 7 → ℝ) (L a b r X : ℝ) : ℝ :=
  graphCoefficient a b (field j L r) (point j L r X) (deriv (graph j L r) X)

private theorem graph_slope (j : Fin 7 → ℝ) (L r X : ℝ) :
    deriv (graph j L r) X = 2*X + r*(3*(j 0+j 1)*X^2 + 2*theta j L) := by
  unfold graph
  simp (disch := fun_prop) [deriv_fun_add, deriv_fun_mul, deriv_fun_sub]
  ring_nf
  simp

private theorem normal_formula (j : Fin 7 → ℝ) (L a b r X : ℝ) :
    let p := point j L r X
    let v := field j L r p
    shiftedNormal j L a b r X =
      normal (2*X + r*(3*(j 0+j 1)*X^2 + 2*theta j L))
        (a • ((2 : ℝ) • quadratic j r p v) + b • jac j L r p (jac j L r p v) +
          ((a-b)/2) • jac j L r p (0,1)) := by
  simp only [shiftedNormal, graphCoefficient, graph_slope, defect, branched, chain,
    field_jac, field_hessian]

/-- The individual unshifted normal components on the canonical orbit and their translated sum. -/
theorem canonical_normals (j : Fin 7 → ℝ) (L a b X : ℝ) :
    let F := field j L 0
    let p := point j L 0 X
    normal (2*X) (branched F p) = -X ∧ normal (2*X) (chain F p) = X ∧
      normal (2*X) (defect a b F p) = (b-a)*X ∧ shiftedNormal j L a b 0 X = 0 := by
  simp only [normal_formula, defect, branched, chain, field_jac,
    field_hessian, normal, jac, quadratic, field, point, graph]
  constructor
  · simp; ring
  constructor
  · simp; ring
  constructor <;> simp <;> ring

/-- The first graph jet at the manuscript's center satisfies the slow-component compatibility. -/
theorem center_compatibility {ρ : Radii} (J : Data ρ) (hD : J.1 3 + 2 ≠ 0) :
    J.1 6 = theta J.1 (center J) + center J + J.1 5 / 2 := by
  unfold theta center
  field_simp
  ring

/-- The polynomial in eq:Q10, in the tree coordinates of the signed-step expansion. -/
def q10 (j : Fin 7 → ℝ) (a b X : ℝ) : ℝ :=
  -3*b*(j 0+j 1)/8 + (a/2+b/4)*(j 4+j 5) + 2*(b-a)*(j 4+j 5)*X^2

/-- Radius derivative of the translated cubic contraction on the compatible first fold jet
(appendix `app-res:Q10-contraction` and main text `eq:Q10`). -/
theorem radius_contraction (j : Fin 7 → ℝ) (L a b X : ℝ)
    (hcompat : j 6 = theta j L + L + j 5/2) :
    HasDerivAt (fun r => shiftedNormal j L a b r X) (q10 j a b X) 0 := by
  simp_rw [normal_formula]
  simp only [normal, quadratic, jac, field, graph, point, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul]
  apply DifferentiableAt.hasDerivAt (by fun_prop) |>.congr_deriv
  simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_fun_mul, deriv_fun_pow,
    deriv_const, deriv_id'', zero_mul, mul_zero, zero_add, add_zero, mul_one, one_mul,
    Nat.cast_ofNat]
  rw [hcompat]
  unfold theta q10
  ring

theorem radius_contraction_at_center {ρ : Radii} (J : Data ρ) (hD : J.1 3 + 2 ≠ 0)
    (a b X : ℝ) :
    HasDerivAt (fun r => shiftedNormal J.1 (center J) a b r X) (q10 J.1 a b X) 0 :=
  radius_contraction J.1 (center J) a b X (center_compatibility J hD)

end
end RKPilot.SmallStep.Fold
