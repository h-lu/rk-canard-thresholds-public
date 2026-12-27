module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import RKPilot.PalomarDefinitions

@[expose] public section
namespace RKPilot
namespace Physical
noncomputable section
def inwardTable (w : Wing) (q d t : ℝ) (i j : Fin 3) : ℝ :=
  match w with
  | .attracting => tableau q d t i j
  | .repelling => weights j - tableau q d t i j

def inwardStages (w : Wing) (q d t η a k : ℝ) (X : Plane) (S : Fin 3 → Plane) :=
  Stages (inwardTable w q d t) (field η a) (w.sign*k) X S

/-- Inverse-stage identity: using the same stages at the forward output
gives the complementary tableau at negative time. -/
theorem inverse_stages {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {w : Fin n → ℝ} {F : Plane → Plane} {h : ℝ} {x : Plane} {S : Fin n → Plane}
    (hs : Stages A F h x S) :
    Stages (fun i j => w j - A i j) F (-h) (stepOutput w F h x S) S := by
  intro i
  rw [hs i]
  simp only [stepOutput, sub_smul, Finset.sum_sub_distrib, smul_sub, neg_smul]
  abel

theorem inverse_output {n : ℕ} (w : Fin n → ℝ) (F : Plane → Plane)
    (h : ℝ) (x : Plane) (S : Fin n → Plane) :
    stepOutput w F (-h) (stepOutput w F h x S) S = x := by
  simp [stepOutput]

def orderTwoIdentities (q d t : ℝ) : Prop :=
  (∀ i, ∑ j, tableau q d t i j = nodes i) ∧
  (∑ i, weights i) = 1 ∧ (∑ i, weights i * nodes i) = 1/2 ∧
  (∑ i, weights i * ∑ j, tableau q d t i j * nodes j) = 1/6 + δ₀*d

theorem lift_moments (q d t : ℝ) : orderTwoIdentities q d t := by
  unfold orderTwoIdentities
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_three, tableau, nodes, raw, skew, second, middle,
      t₀, δ₀, Matrix.cons_val] <;> ring
  · norm_num [Fin.sum_univ_three, weights, Matrix.cons_val]
  · norm_num [Fin.sum_univ_three, weights, nodes, Matrix.cons_val]
  · norm_num [Fin.sum_univ_three, tableau, nodes, weights, raw, skew, second, middle,
      t₀, δ₀, Matrix.cons_val]
    ring

/-- C is the completed flow, T is the original inward RK step and P is the
original inward flow, all in the source chart, using compatible lifts. -/
def switchedStep (C T P : Plane → Plane) (X : Plane) : Plane :=
  C X + ψ X.1 • (T X-P X)

end
end Physical
end RKPilot
