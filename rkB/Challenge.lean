module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! Theorem B. The zero set belongs to the physical displacement.
Existence and uniqueness of the selected thresholds are part of the conclusion. -/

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

def sourceU (w : Wing) (ξ : ℝ) := u - w.sign*width*ξ
def physicalPoint (w : Wing) (η a : ℝ) (X : Plane) : Plane :=
  (sourceU w X.1, prey (sourceU w X.1)/a + η*X.2)
def inChart (w : Wing) (η a : ℝ) (X : Plane) : Plane :=
  ((u-X.1)/(w.sign*width), (X.2-prey X.1/a)/η)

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

def capture (y L : ℝ) : Prop := |L-3/8| ≤ radius y
def heightSplit (height : Wing → ℝ → ℝ) (L : ℝ) := height .repelling L - height .attracting L

end
end Physical
end RKPilot

namespace RKPilot.SmallStep
noncomputable section
abbrev Table (n : ℕ) := Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × (Fin n → ℝ)
def inverseTable {n : ℕ} (T : Table n) : Table n :=
  (fun i j => T.2.1 j-T.1 i j, T.2.1, fun i => 1-T.2.2 i)
def orderTwo {n : ℕ} (T : Table n) : Prop :=
  (∀ i, ∑ j, T.1 i j = T.2.2 i) ∧ (∑ i, T.2.1 i) = 1 ∧
  (∑ i, T.2.1 i*T.2.2 i) = 1/2
end
end RKPilot.SmallStep

namespace RKPilot.Physical
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

abbrev Method := SmallStep.Table 3
def lift (q d t : ℝ) : Method := (tableau q d t, weights, nodes)
def orient (T : Method) (w : Wing) : Method :=
  match w with
  | .attracting => T
  | .repelling => SmallStep.inverseTable T

def flight (F : Plane → Plane) (k : ℝ) (γ : ℝ → Plane) : Prop :=
  0 ≤ k ∧ ∀ τ ∈ Icc 0 k, HasDerivWithinAt γ (F (γ τ)) (Icc 0 k) τ
def timeStep (F : Plane → Plane) (k : ℝ) (X Y : Plane) : Prop :=
  ∃ γ, flight F k γ ∧ γ 0 = X ∧ γ k = Y

/-- Stages vary from the coincident solution on the original positive-U
physical branch. Local isolation excludes a choice of a remote stage root. -/
def originalStep (T : Method) (w : Wing) (η a k : ℝ) (X Y : Plane) : Prop :=
  let C := orient T w
  ∃ S : ℝ → Fin 3 → Plane, ContinuousOn S (Icc 0 k) ∧ (∀ i, S 0 i = X) ∧
    (∀ τ ∈ Icc 0 k, Stages C.1 (field η a) (w.sign*τ) X (S τ) ∧
      (∀ i, 0 < (S τ i).1) ∧
      ∀ᶠ S' in 𝓝 (S τ), Stages C.1 (field η a) (w.sign*τ) X S' → S' = S τ) ∧
    Y = stepOutput C.2.1 (field η a) (w.sign*k) X (S k)

def circleStepBase (T : Method) (w : Wing) (η a k : ℝ) (X Y : Plane) : Prop :=
  ∃ C, timeStep (completedField w η a) k X C ∧
    ((ψ X.1 = 0 ∧ Y = C) ∨ (ψ X.1 ≠ 0 ∧ ∃ P Tphys,
      timeStep (inwardField w η a) k X P ∧ originalStep T w η a k (physicalPoint w η a X) Tphys ∧
      Y = C + ψ X.1 • (inChart w η a Tphys-P)))

/-- Lift the step on one fundamental interval to the entire circle. -/
def circleStep (T : Method) (w : Wing) (η a k : ℝ) (X Y : Plane) : Prop :=
  let offset := X.1-phase X.1
  circleStepBase T w η a k (phase X.1, X.2) (Y.1-offset, Y.2)

def stripGraph (v : ℝ → ℝ) : Prop :=
  Function.Periodic v 2 ∧ Continuous v ∧ ∀ ξ, v ξ ∈ Icc (4/100) (40/100)
def flowInlet (w : Wing) (η a : ℝ) (v : ℝ → ℝ) : Prop :=
  stripGraph v ∧ ∀ ξ,
    let F := completedField w η a (ξ,v ξ)
    HasDerivAt v (F.2/F.1) ξ ∧ 0 < F.1
def mapInlet (T : Method) (w : Wing) (η a k : ℝ) (v : ℝ → ℝ) : Prop :=
  stripGraph v ∧ (∀ ξ, (∃ Y, circleStep T w η a k (ξ,v ξ) Y) ∧
    ∀ Y, circleStep T w η a k (ξ,v ξ) Y → Y.2 = v Y.1) ∧
    ∀ ξ, ∃ pre, circleStep T w η a k (pre,v pre) (ξ,v ξ)

/-- The source is on the connected common plateau about −11/50. In the map
case the selected source step itself must agree with the original step. -/
def overlap (ξ : ℝ) := ξ ∈ Ioo (-51/100 : ℝ) (-11/100)

def flowReading (w : Wing) (η a V : ℝ) : Prop :=
  ∃ v, flowInlet w η a v ∧ ∃ ξ, overlap ξ ∧ ∃ T > (0:ℝ), ∃ γ,
    flight (fun X => w.sign • field η a X) T γ ∧
    γ 0 = physicalPoint w η a (ξ,v ξ) ∧ γ T = (u,V) ∧
    (∀ τ ∈ Icc 0 T, 0 < (γ τ).1) ∧
    ∀ τ ∈ Ico 0 T, 0 < w.sign*((γ τ).1-u)

def mapReading (A : Method) (w : Wing) (η a k V : ℝ) : Prop :=
  ∃ v, mapInlet A w η a k v ∧ ∃ ξ, overlap ξ ∧ ∃ n : ℕ, 0 < n ∧ ∃ X : ℕ → Plane,
    X 0 = physicalPoint w η a (ξ,v ξ) ∧ X n = (u,V) ∧
    circleStep A w η a k (ξ,v ξ) (inChart w η a (X 1)) ∧
    ∀ i < n, originalStep A w η a k (X i) (X (i+1)) ∧ 0 < w.sign*((X i).1-u)

def matchingAt (read : Wing → ℝ → ℝ → Prop) (y L : ℝ) : Prop :=
  capture y L ∧ ∃ V, read .repelling (attack (eta y) L) V ∧ read .attracting (attack (eta y) L) V

def flowMatch (y : ℝ) := matchingAt (fun w a V => flowReading w (eta y) a V) y
def mapMatch (T : Method) (y k : ℝ) :=
  matchingAt (fun w a V => mapReading T w (eta y) a k V) y

/-- Total selectors have physical meaning where the corresponding unique
matches have been established. This is a separate realization obligation. -/
def Lf (y : ℝ) := Classical.epsilon (flowMatch y)
def Lh (T : Method) (y k : ℝ) := Classical.epsilon (mapMatch T y k)

def displacement (T : Method) (y k : ℝ) := eta y*cp*(Lh T y k-Lf y)
def Φ (q d t η k : ℝ) := displacement (lift q d t) (2^19*η) k

def stepZeros (T : Method) (y K : ℝ) : Set ℝ :=
  {k | k ∈ Ioc 0 K ∧ displacement T y k = 0}
def stepSlope (T : Method) (y k : ℝ) := derivWithin (displacement T y) stepRange k
def stepCurvature (T : Method) (y k : ℝ) := derivWithin (stepSlope T y) stepRange k
def stationary (T : Method) (y k : ℝ) : Prop :=
  k ∈ stepRange ∧ displacement T y k = 0 ∧
    HasDerivWithinAt (displacement T y) 0 stepRange k
def pair (T : Method) (y : ℝ) : Prop :=
  ∃ l r : ℝ, l < r ∧ stepZeros T y (5/2) = {l,r} ∧
    0 < stepSlope T y l ∧ stepSlope T y r < 0

def signed (q d t y k : ℝ) : Prop :=
  let T := lift q d t
  let z := fun d q => displacement (lift q d t) y k
  let zk := fun d q => stepSlope (lift q d t) y k
  stationary T y k ∧ stepCurvature T y k < 0 ∧
  derivWithin (fun η => Φ q d t η k) (Icc (eta yMin) (eta yMax)) (eta y) < 0 ∧
  derivWithin (z · q) dRange d * derivWithin (zk d) qRange q -
    derivWithin (z d) qRange q * derivWithin (zk · q) dRange d ≠ 0

/-- Moving the two transverse controls along any smooth local chart of
order-two methods that restricts to (4.2) when the other coordinates vanish. -/
def retunes (q d t y k : ℝ) : Prop :=
  ∀ n : ℕ, ∀ chart : ((Fin n → ℝ) × (ℝ × ℝ)) → Method,
    ContDiffAt ℝ 2 chart (0,(d,q)) →
    (∀ᶠ x in 𝓝 (0,(d,q)), SmallStep.orderTwo (chart x)) →
    (∀ᶠ p in 𝓝 (d,q), chart (0,p) = lift p.2 p.1 t) →
    ∃ adjust : (Fin n → ℝ) → ℝ × ℝ, adjust 0 = (d,q) ∧ ContinuousAt adjust 0 ∧
      ∀ᶠ x in 𝓝 0,
        let T := chart (x,adjust x)
        (∃! L, mapMatch T y k L) ∧ stationary T y k

/-- In the increasing marked coordinate, the step derivative at the marked
slow match has the sign of V (Lemma 4.1). Both signs are local in controls. -/
def bothOrientations (q d t y k : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ s ∈ ({(-1:ℝ),1} : Set ℝ),
    ∃ d' ∈ dRange, ∃ q' ∈ qRange, |d'-d| < ε ∧ |q'-q| < ε ∧
      displacement (lift q' d' t) y k = 0 ∧ 0 < s*stepSlope (lift q' d' t) y k

def traceLaw : Prop :=
  ∃ B T : ℝ → ℝ, ∃ ρ < (2:ℝ)^(-(96000:ℤ))*|δ₀|, ∀ y ∈ yRange,
    let η := eta y
    (2:ℝ)^(-(66:ℤ))*η^2*Real.exp (-(133/1000)/η) < B η ∧
    B η < 2^128*Real.exp (-(131/1000)/η) ∧ η^2/32 < T η ∧ B η / T η ≤ ρ ∧
    ∀ q ∈ qRange, ∀ d ∈ dRange, ∀ t ∈ tRange,
      B η+δ₀*d*T η < 0 ∧
      Tendsto (fun k => displacement (lift q d t) y k / k^2) (𝓝[>] 0) (𝓝 (B η+δ₀*d*T η))

/-- Single-valued readings of both wings throughout the capture interval,
with a simple physical height splitting at its selected zero. -/
def simpleReadings (read : Wing → ℝ → ℝ → Prop) (y L₀ : ℝ) : Prop :=
  ∃ V : Wing → ℝ → ℝ,
    (∀ w L, capture y L → ∀ h, read w (attack (eta y) L) h ↔ h = V w L) ∧
    ∃ s < (0:ℝ), HasDerivWithinAt (heightSplit V) s
      (Icc (3/8-radius y) (3/8+radius y)) L₀

def realization : Prop :=
  (∀ y ∈ yRange, (∃! L, flowMatch y L) ∧
    simpleReadings (fun w a V => flowReading w (eta y) a V) y (Lf y)) ∧
  ∀ q ∈ qRange, ∀ d ∈ dRange, ∀ t ∈ tRange, ∀ y ∈ yRange, ∀ k ∈ stepRange,
    (∃! L, mapMatch (lift q d t) y k L) ∧
      simpleReadings (fun w a V => mapReading (lift q d t) w (eta y) a k V)
        y (Lh (lift q d t) y k)

/-- Regularity on the admitted physical faces, to be established by the
fixed-target continuation and implicit attack arguments in S6. -/
def sectionRegularity : Prop :=
  ContDiffOn ℝ 2 (fun x : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) =>
    displacement (lift x.1.1 x.1.2 x.2.1) x.2.2.1 x.2.2.2)
    ((qRange ×ˢ dRange) ×ˢ (tRange ×ˢ (yRange ×ˢ stepRange)))

def Statement : Prop :=
  realization ∧ sectionRegularity ∧ traceLaw ∧
  ∃ g Z : ℝ → ℝ → ℝ → ℝ,
  (∀ q ∈ qRange, ∀ t ∈ tRange, ∀ y ∈ yRange,
    let gc := g q t y; let zc := Z q t y; let kc := kStep y zc
    gc ∈ dRange ∧ stationary (lift q gc t) y kc ∧ stepCurvature (lift q gc t) y kc < 0 ∧
    stepZeros (lift q gc t) y (5/2) = {kc} ∧
    (∀ d ∈ dRange, (d < gc → pair (lift q d t) y) ∧
      (gc < d → stepZeros (lift q d t) y (5/2) = ∅) ∧
      (∀ k, stationary (lift q d t) y k → d = gc ∧ zStep y k = zc) ∧
      ∀ k ∈ stepZeros (lift q d t) y (5/2), zStep y k ∈ Ioo (1/4) 4) ∧
    y*derivWithin (g q t) yRange y ∈ Ioo (-1/9000) (-(1/10^6)) ∧
    derivWithin (fun q' => Z q' t y) qRange q ∈ Ioo (19/10) (21/10) ∧
    (q ∈ interior qRange → ∀ᶠ q' in 𝓝 q,
      (q' < q → stepZeros (lift q' gc t) y (5/2) = ∅) ∧ (q < q' → pair (lift q' gc t) y))) ∧
  (∀ q ∈ qRange, ∀ t ∈ tRange, ∀ d ∈ dRange,
    (g q t yMax < d ∧ d < g q t yMin →
      ∃! yc, yc ∈ Ioo yMin yMax ∧ g q t yc = d ∧
        ∀ y ∈ yRange, (y < yc → pair (lift q d t) y) ∧
          (yc < y → stepZeros (lift q d t) y (5/2) = ∅)) ∧
    ∀ y ∈ ({yMin,yMax} : Set ℝ), d = g q t y → stationary (lift q d t) y (kStep y (Z q t y))) ∧
  (∀ t ∈ tRange, ∀ kb ∈ Icc (19/200) (1/8),
    ∃ p : ℝ × ℝ, p ∈ dRange ×ˢ qRange ∧ signed p.2 p.1 t yMin kb ∧
      bothOrientations p.2 p.1 t yMin kb ∧ retunes p.2 p.1 t yMin kb ∧
      ∀ p' ∈ dRange ×ˢ qRange, stationary (lift p'.2 p'.1 t) yMin kb → p' = p) ∧
  ∀ q ∈ qRange, ∀ d ∈ dRange, ∀ t ∈ tRange, ∀ y ∈ yRange, ∀ h₀ ∈ Ioc (0:ℝ) 1,
    ∀ K ∈ Ioc (0:ℝ) (h₀/u), stepZeros (lift q d t) y K = stepZeros (lift q d t) y (5/2) ∩ Iic K ∧
      ∀ kb ∈ stepRange, (kb ∈ Ioc 0 K ∧ displacement (lift q d t) y kb = 0) ↔
        kb ≤ K ∧ kb ∈ stepZeros (lift q d t) y (5/2)

end
end RKPilot.Physical
/-- Step equalities over the slow interval for the specified three-stage lift. -/
theorem RKPilotRegistry.theorem_B : RKPilot.Physical.Statement := by sorry
