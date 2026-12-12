module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
namespace RKPilot

abbrev Plane := ℝ × ℝ

/-- Stage equations in the original affine coordinates, including implicit tableaux. -/
def Stages {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (F : Plane → Plane)
    (h : ℝ) (x : Plane) (S : Fin n → Plane) : Prop :=
  ∀ i, S i = x + h • ∑ j, A i j • F (S j)

def stepOutput {n : ℕ} (b : Fin n → ℝ) (F : Plane → Plane)
    (h : ℝ) (x : Plane) (S : Fin n → Plane) : Plane :=
  x + h • ∑ j, b j • F (S j)

namespace Physical
noncomputable section

def u : ℝ := 2/5
def b : ℝ := 1/5
def m : ℝ := 9/10
def width : ℝ := 19/50
def e : ℝ := 1/32
def cp : ℝ := (9/20)^2 / ((2/3)*u)
def eta (y : ℝ) := y / 2^19
def radius (y : ℝ) := (3/2048) * Real.sqrt y
def attack (η L : ℝ) := 27/20 + η*cp*L
def response (U : ℝ) := U/(b+U)
def prey (U : ℝ) := (1-U)*(b+U)
def field (η a : ℝ) (X : Plane) : Plane :=
  (response X.1 * (prey X.1 - a*X.2), η*(a*response X.1-m)*X.2)

def weights : Fin 3 → ℝ := ![1/4,1/2,1/4]
def nodes : Fin 3 → ℝ := ![0,1/2,1]
def skew : Fin 3 → ℝ := ![-1,0,1]
def second : Fin 3 → ℝ := ![1,-2,1]
def middle : Fin 3 → ℝ := ![0,1,0]
def raw : Matrix (Fin 3) (Fin 3) ℝ := !![2,-2,0; 13,12,-1; 12,26,10]
def t₀ : ℝ := 129/150323855360
def δ₀ : ℝ := -1161/461168601842738790400

def tableau (q d t : ℝ) (i j : Fin 3) : ℝ :=
  let δ := δ₀*d
  let θ := t/10^9
  let μ := (32/7)*((7*t₀/64)*(q-1)-(25/128-9*δ/16)*θ)
  raw i j/48 + (δ-θ*skew i)*skew j + (t₀*middle i+δ₀*skew i+μ)*second j

inductive Wing | attracting | repelling deriving DecidableEq, Repr

def Wing.sign : Wing → ℝ | .attracting => 1 | .repelling => -1

def inwardTable (w : Wing) (q d t : ℝ) (i j : Fin 3) : ℝ :=
  match w with
  | .attracting => tableau q d t i j
  | .repelling => weights j - tableau q d t i j

def sourceU (w : Wing) (ξ : ℝ) := u - w.sign*width*ξ
def physicalPoint (w : Wing) (η a : ℝ) (X : Plane) : Plane :=
  (sourceU w X.1, prey (sourceU w X.1)/a + η*X.2)
def inChart (w : Wing) (η a : ℝ) (X : Plane) : Plane :=
  ((u-X.1)/(w.sign*width), (X.2-prey X.1/a)/η)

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

def qRange : Set ℝ := Set.Icc (3/4) (1+1/75000)
def dRange : Set ℝ := Set.Icc (1/2) (3/2)
def tRange : Set ℝ := Set.Icc (3/4) (11/8)
def yMin : ℝ := 1/2
def yMax : ℝ := 10201/10000
def yRange : Set ℝ := Set.Icc yMin yMax
def stepRange : Set ℝ := Set.Ioc 0 (5/2)
def zStep (y k : ℝ) := y*k/e
def kStep (y z : ℝ) := e*z/y
def opening (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 1 else
    Real.exp (-1/s)/(Real.exp (-1/s)+Real.exp (-1/(1-s)))
/-- Representative in [-1,1) of the circle of period two. -/
def phase (ξ : ℝ) := ξ - 2*⌊(ξ+1)/2⌋
def switched (a b c d ξ : ℝ) :=
  opening ((phase ξ-a)/(b-a)) * opening ((d-phase ξ)/(d-c))
def χ := switched (-63/100) (-57/100) (-8/100) (-6/100)
def ψ := switched (-54/100) (-51/100) (-11/100) (-95/1000)

def inwardField (w : Wing) (η a : ℝ) (X : Plane) : Plane :=
  let U := sourceU w X.1
  let P := a*response U
  (η*P*X.2/width,
    w.sign*((P-m)*(prey U/a+η*X.2)+(2*(u-U)/a)*P*X.2))
def completedField (w : Wing) (η a : ℝ) (X : Plane) : Plane :=
  χ X.1 • inwardField w η a (phase X.1,X.2) + (1-χ X.1) • ((35/100)*η, -(X.2-15/100)/2)

/-- C is the completed flow, T is the original inward RK step and P is the
original inward flow, all in the source chart, using compatible lifts. -/
def switchedStep (C T P : Plane → Plane) (X : Plane) : Plane :=
  C X + ψ X.1 • (T X-P X)

def capture (y L : ℝ) : Prop := |L-3/8| ≤ radius y
def heightSplit (height : Wing → ℝ → ℝ) (L : ℝ) := height .repelling L - height .attracting L

end
end Physical
end RKPilot
