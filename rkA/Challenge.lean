module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.Instances.Matrix

section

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
end

section

/-! Proposition-valued specification of R65 A. No inhabitant is supplied. -/
@[expose] public section
namespace RKPilot.SmallStep
open Set Physical
open scoped BoundedContinuousFunction
noncomputable section

abbrev C4 := Fin 4 → ℂ
abbrev Radii := Fin 4 → ℝ
def disc (ρ : Radii) : Set C4 := {v | ∀ i, ‖v i‖ < ρ i}
abbrev Data (ρ : Radii) := (Fin 7 → ℝ) × (disc ρ →ᵇ ℂ) × (disc ρ →ᵇ ℂ)

def extend {ρ : Radii} (R : disc ρ →ᵇ ℂ) (v : C4) : ℂ := by
  classical
  exact if h : v ∈ disc ρ then R ⟨v,h⟩ else 0

def remainder {ρ : Radii} (R : disc ρ →ᵇ ℂ) (order : ℕ) : Prop :=
  AnalyticOnNhd ℂ (extend R) (disc ρ) ∧
  (∀ v ∈ disc ρ, extend R (fun i => star (v i)) = star (extend R v)) ∧
  ∀ v : C4, ∀ n < order,
    iteratedDeriv n (fun t : ℂ => extend R (fun i => t^(if i = 0 then 1 else 2 : ℕ)*v i)) 0 = 0

def normalized {ρ : Radii} (G : Set (Data ρ)) : Prop :=
  G.Nonempty ∧ IsCompact G ∧ (∃ c > (0:ℝ), ∀ J ∈ G, c ≤ J.1 3+2) ∧
  ∀ J ∈ G, remainder J.2.1 4 ∧ remainder J.2.2 3

def parts {ρ : Radii} (J : Data ρ) (ε lam : ℝ) (X : Plane) : Plane :=
  let x := X.1
  let y := X.2
  let v : C4 := ![(x:ℂ), (y:ℂ), (ε:ℂ), (lam:ℂ)]
  let a := J.1
  (x^2-y+a 0*x^3+a 1*x*y+a 2*x*ε+a 3*x*lam+(extend J.2.1 v).re,
    x-lam+a 4*x^2+a 5*y+a 6*ε+(extend J.2.2 v).re)
def vector {ρ : Radii} (J : Data ρ) (ε lam : ℝ) (X : Plane) : Plane :=
  ((parts J ε lam X).1, ε*(parts J ε lam X).2)

abbrev Table (n : ℕ) := Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × (Fin n → ℝ)
def inverseTable {n : ℕ} (T : Table n) : Table n :=
  (fun i j => T.2.1 j-T.1 i j, T.2.1, fun i => 1-T.2.2 i)
def orderTwo {n : ℕ} (T : Table n) : Prop :=
  (∀ i, ∑ j, T.1 i j = T.2.2 i) ∧ (∑ i, T.2.1 i) = 1 ∧
  (∑ i, T.2.1 i*T.2.2 i) = 1/2

structure Family where
  pieces : ℕ
  inhabitedPieces : 0 < pieces
  label : Fin pieces → Type
  topology : ∀ i, TopologicalSpace (label i)
  nonempty : ∀ i, Nonempty (label i)
  compact : ∀ i, @CompactSpace (label i) (topology i)
  stages : Fin pieces → ℕ
  table : (i : Fin pieces) → label i → Table (stages i)
  continuous : ∀ i, @Continuous _ _ (topology i) _ (table i)
  order : ∀ i x, orderTwo (table i x)

abbrev Family.Param (F : Family) := (i : Fin F.pieces) × F.label i
def Family.atParam (F : Family) (θ : F.Param) := F.table θ.1 θ.2

def center {ρ : Radii} (J : Data ρ) : ℝ :=
  let a := J.1
  (-3*a 0-a 1-4*a 2+2*a 4-2*a 5+8*a 6)/(4*(a 3+2))
def coefficient {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) :=
  let β := (∑ i, T.2.1 i * ∑ j, T.1 i j*T.2.2 j)-1/6
  (-3)*β*(J.1 0+J.1 1-2*(J.1 4+J.1 5))/(4*(J.1 3+2))

structure Uniform where
  δ : ℝ
  Llo : ℝ
  Lhi : ℝ
  graphBound : ℝ
  driftLo : ℝ
  driftHi : ℝ
  graphRegion : Set Plane
  stageRegion : Set Plane

def Uniform.valid (U : Uniform) : Prop :=
  0<U.δ ∧ U.Llo<U.Lhi ∧ 0<U.graphBound ∧ 0<U.driftLo ∧ 0<U.driftHi ∧
  IsOpen U.graphRegion ∧ IsOpen U.stageRegion ∧ U.graphRegion ⊆ U.stageRegion

def collar (δ : ℝ) : Wing → Set ℝ
  | .attracting => Icc (-2*δ) (-δ/2) | .repelling => Icc (δ/2) (2*δ)
def bridge (δ : ℝ) : Wing → Set ℝ
  | .attracting => Icc (-δ) 0 | .repelling => Icc 0 δ
abbrev Graph := ℝ → ℝ → ℝ -- x, then L
structure Selection where
  m : Wing → Graph
  u : Wing → Graph

def Selection.paste (S : Selection) (δ : ℝ) (w : Wing) (x L : ℝ) : ℝ :=
  by classical exact if x ∈ collar δ w then S.m w x L else S.u w x L

def dx (I : Set ℝ) (g : Graph) : Graph := fun x L => derivWithin (g · L) I x
def dL (Λ : Set ℝ) (g : Graph) : Graph := fun x L => derivWithin (g x) Λ L
def mixed (I Λ : Set ℝ) (i j : ℕ) (g : Graph) : Graph := (dx I)^[i] ((dL Λ)^[j] g)

/-- Classical mixed derivatives on the rectangle, including its admitted faces. -/
def jetBounds (g : Graph) (I Λ : Set ℝ) (p q : ℕ) (bound : ℕ → ℝ) : Prop :=
  ∀ i ≤ p, ∀ j ≤ q,
    let v := mixed I Λ i j g
    ContinuousOn (Function.uncurry v) (I ×ˢ Λ) ∧
    ∀ x ∈ I, ∀ L ∈ Λ, |v x L| ≤ bound i ∧
      (i < p → DifferentiableWithinAt ℝ (v · L) I x) ∧
      (i = 0 → j < q → DifferentiableWithinAt ℝ (v x) Λ L)

def admittedGraphs (U : Uniform) (φ : ℝ → ℝ) (r : ℝ) (S : Selection) (p : ℕ) (B : ℝ) : Prop :=
  let Λ := Icc U.Llo U.Lhi
  ∀ w, let I := collar U.δ w; let K := bridge U.δ w
       (∀ x ∈ I ∩ K, ∀ L ∈ Λ, S.m w x L = S.u w x L) ∧
       (∀ x ∈ I ∪ K, ∀ L ∈ Λ, (x,S.paste U.δ w x L) ∈ U.graphRegion) ∧
       jetBounds (fun x L => S.m w x L-φ x) I Λ p 2 (fun _ => B*r^2) ∧
       jetBounds (S.u w) K Λ p 2 (fun i => B/r^(i-2))

def critical {ρ : Radii} (J : Data ρ) (U : Uniform) (φ : ℝ → ℝ) : Prop :=
  φ 0 = 0 ∧ ContinuousOn φ (Icc (-2*U.δ) (2*U.δ)) ∧
  ∀ x ∈ Icc (-2*U.δ) (2*U.δ), (parts J 0 0 (x,φ x)).1 = 0 ∧ (x,φ x) ∈ U.graphRegion

def flowOK {ρ : Radii} (U : Uniform) (φ : ℝ → ℝ) (J : Data ρ) (r : ℝ) (S : Selection) :=
  admittedGraphs U φ r S 4 U.graphBound ∧
  ∀ w, let I := collar U.δ w ∪ bridge U.δ w
       ∀ x ∈ I, ∀ L ∈ Icc U.Llo U.Lhi,
         let v := parts J (r^2) (r^2*L) (x,S.paste U.δ w x L)
         r^2*v.2 = derivWithin (S.paste U.δ w · L) I x * v.1 ∧
           U.driftLo*r^2 ≤ v.1 ∧ v.1 ≤ U.driftHi*r^2

/-- Continuation of the zero-step stages within the fixed stage neighbourhood. -/
def branch {n : ℕ} (T : Table n) (F : Plane → Plane) (D : Set Plane)
    (direction h : ℝ) (x out : Plane) : Prop :=
  ∃ s : ℝ → Fin n → Plane, ContinuousOn s (Icc 0 h) ∧ (∀ i, s 0 i = x) ∧
    (∀ τ ∈ Icc 0 h, Stages T.1 F (direction*τ) x (s τ) ∧ (∀ i, s τ i ∈ D) ∧
      ∀ᶠ s' in nhds (s τ), Stages T.1 F (direction*τ) x s' → s' = s τ) ∧
    out = stepOutput T.2.1 F (direction*h) x (s h)

def mapOK {ρ : Radii} {n : ℕ} (U : Uniform) (φ : ℝ → ℝ)
    (J : Data ρ) (T : Table n) (r h : ℝ) (S : Selection) :=
  admittedGraphs U φ r S 4 U.graphBound ∧
  ∀ w, let I := collar U.δ w ∪ bridge U.δ w
       ∀ x ∈ I, ∀ L ∈ Icc U.Llo U.Lhi,
         let z := fun v => (v,S.paste U.δ w v L)
         let field := vector J (r^2) (r^2*L)
         let step := branch T field U.stageRegion 1 h
         let back := branch (inverseTable T) field U.stageRegion (-1) h
         (∃! out, step (z x) out) ∧ (∃! pre, back (z x) pre) ∧
         (∀ out, step (z x) out → U.driftLo*h*r^2 ≤ out.1-x ∧ out.1-x ≤ U.driftHi*h*r^2 ∧
            (out.1 ∈ I → out = z out.1)) ∧
         (∀ pre, back (z x) pre → pre.1 ∈ I → pre = z pre.1)

def split (S : Selection) (r lam : ℝ) : ℝ :=
  S.u .repelling 0 (lam/r^2) - S.u .attracting 0 (lam/r^2)
def inWindow {ρ : Radii} (J : Data ρ) (r CW lam : ℝ) := |lam/r^2-center J| ≤ CW*r
def root {ρ : Radii} (J : Data ρ) (S : Selection) (r CW lam : ℝ) :=
  inWindow J r CW lam ∧ split S r lam = 0
def simple {ρ : Radii} (J : Data ρ) (S : Selection) (r CW c lam : ℝ) :=
  root J S r CW lam ∧ c*r ≤ deriv (split S r) lam ∧
  ∀ μ, root J S r CW μ → μ = lam

structure Rule (ρ : Radii) (F : Family) where
  flow : Data ρ → ℝ → Selection
  map : Data ρ → F.Param → ℝ → ℝ → Selection
  collarJet : Data ρ → F.Param → ℝ → Wing → Graph

def rect (r₀ h₀ r h : ℝ) := r ∈ Ioc 0 r₀ ∧ h ∈ Ioc 0 h₀

def enhanced {ρ : Radii} (U : Uniform) (φ : ℝ → ℝ) (J : Data ρ)
    (r B ℓ : ℝ) (S : Selection) : Prop :=
  admittedGraphs U φ r S 5 B ∧ ∀ w,
    let I := match w with
      | Wing.attracting => Icc (-U.δ) (ℓ*r) | Wing.repelling => Icc (-ℓ*r) U.δ
    ∃ v : Graph, (∀ x ∈ bridge U.δ w, ∀ L ∈ Icc U.Llo U.Lhi, v x L = S.u w x L) ∧
      jetBounds v I (Icc U.Llo U.Lhi) 5 2 (fun i => B/r^(i-2)) ∧
      ∀ x ∈ I, ∀ L ∈ Icc U.Llo U.Lhi,
        let f := parts J (r^2) (r^2*L) (x,v x L)
        r^2*f.2 = derivWithin (v · L) I x * f.1

def matched {ρ : Radii} (G : Set (Data ρ)) (F : Family) (U : Uniform)
    (φ : Data ρ → ℝ → ℝ) (r₀ h₀ : ℝ) (p : Rule ρ F) : Prop :=
  ∃ B > (0:ℝ), ∃ ℓ > (0:ℝ), ∀ J ∈ G, ∀ θ r h, rect r₀ h₀ r h →
    let f := p.flow J r; let m := p.map J θ r h
    flowOK U (φ J) J r f ∧ enhanced U (φ J) J r B ℓ f ∧
    mapOK U (φ J) J (F.atParam θ) r h m ∧
    ∀ w, let coeff := p.collarJet J θ r w; let I := collar U.δ w; let Λ := Icc U.Llo U.Lhi
         jetBounds coeff I Λ 3 1 (fun _ => B) ∧
         jetBounds (fun x L => m.m w x L-f.m w x L-h^2*r^4*coeff x L) I Λ 3 1
           (fun _ => B*h^3*r^4)

def tail (M : ℤ) (c r : ℝ) := r^(-M)*Real.exp (-c/r^2)

/-- Quantified target only. The uniformly small-step limit is in epsilon form. -/
def Statement : Prop :=
  ∀ Ω ρ : Radii, (∀ i, 0 < Ω i ∧ Ω i < ρ i) →
  ∀ G : Set (Data ρ), normalized G → ∀ F : Family,
  ∃ r₀ > (0:ℝ), ∃ h₀ > (0:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∃ CW > (0:ℝ), ∃ M : ℤ,
  ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ,
    U.valid ∧ (∀ r ∈ Ioc 0 r₀, ∀ L ∈ Icc U.Llo U.Lhi, ∀ X ∈ U.stageRegion,
      ![(X.1:ℂ),(X.2:ℂ),((r^2:ℝ):ℂ),((r^2*L:ℝ):ℂ)] ∈ disc Ω) ∧ (∀ J ∈ G, critical J U (φ J)) ∧
    (∀ J ∈ G, ∀ r ∈ Ioc 0 r₀, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
    (∀ J ∈ G, ∀ θ r h, rect r₀ h₀ r h →
      (∃ f, flowOK U (φ J) J r f) ∧ (∃ m, mapOK U (φ J) J (F.atParam θ) r h m) ∧
      ∀ f, flowOK U (φ J) J r f → ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
        ∃ lamf lamm, simple J f r CW c lamf ∧ simple J m r CW c lamm ∧
          |lamm-lamf-coefficient J (F.atParam θ)*h^2*r^4| ≤ C*(h^2*r^5+h^3*r^5+tail M c r)) ∧
    (∃ p, matched G F U φ r₀ h₀ p) ∧
    ∀ p, matched G F U φ r₀ h₀ p →
      ∃ R ∈ Ioc 0 r₀, ∃ H ∈ Ioc 0 h₀, ∃ Cₚ > (0:ℝ),
      ∃ lamf : Data ρ → ℝ → ℝ, ∃ lamm : Data ρ → F.Param → ℝ → ℝ → ℝ,
      (∀ J ∈ G, ∀ θ r h, rect R H r h →
        simple J (p.flow J r) r CW c (lamf J r) ∧ simple J (p.map J θ r h) r CW c (lamm J θ r h) ∧
        |lamm J θ r h-lamf J r-coefficient J (F.atParam θ)*h^2*r^4| ≤
          Cₚ*h^2*r^4*(r+h*r+tail M c r)) ∧
      (∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ J ∈ G, ∀ θ r h, rect R H r h → r < δ →
        |(lamm J θ r h-lamf J r)/(h^2*r^4)-coefficient J (F.atParam θ)| < ε) ∧
      ∀ r ∈ Ioc 0 R, ∃ hStar ∈ Ioc 0 H, ∃ Cᵣ > (0:ℝ), ∃ κ : Data ρ → F.Param → ℝ,
        ∀ J ∈ G, ∀ θ, |κ J θ-coefficient J (F.atParam θ)*r^4| ≤ Cₚ*(r^5+tail M c r) ∧
        ∀ h ∈ Ioc 0 hStar, |lamm J θ r h-lamf J r-h^2*κ J θ| ≤ Cᵣ*h^3

end
end RKPilot.SmallStep
end

@[expose] public section
/-- Frozen RK paper Theorem A. -/
theorem RKPilotRegistry.theorem_A : RKPilot.SmallStep.Statement := by sorry
