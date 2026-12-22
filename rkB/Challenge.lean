module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity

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

/-! The sign information of R65 §4.3 on a single normalized step slice. -/
@[expose] public section
namespace RKPilot

open Set

def IsStepRoot (F : ℝ → ℝ) (top z : ℝ) : Prop := z ∈ Ioc 0 top ∧ F z = 0

def TwoSimple (F : ℝ → ℝ) (top : ℝ) : Prop :=
  ∃ l r : ℝ, 1/4 < l ∧ l < r ∧ r < 4 ∧ 0 < deriv F l ∧ deriv F r < 0 ∧
    ∀ z, IsStepRoot F top z ↔ z = l ∨ z = r

def OneQuadratic (F : ℝ → ℝ) (top p : ℝ) : Prop :=
  p ∈ Ioo 1 (5/2) ∧ HasDerivAt F 0 p ∧ deriv (deriv F) p < 0 ∧
    ∀ z, IsStepRoot F top z ↔ z = p

structure StepSigns (F : ℝ → ℝ) (top : ℝ) : Prop where
  four_le : 4 ≤ top
  continuous : ContinuousOn F (Icc (1/4) 4)
  differentiableCore : ∀ z ∈ Ioo 1 (5/2), DifferentiableAt ℝ F z
  slopeContinuous : ContinuousOn (deriv F) (Icc 1 (5/2))
  leftTail : ∀ z ∈ Ioc 0 (1/4), F z < 0
  rightTail : ∀ z ∈ Icc 4 top, F z < 0
  leftSlope : ∀ z ∈ Icc (1/4) 1, 0 < deriv F z
  rightSlope : ∀ z ∈ Icc (5/2) 4, deriv F z < 0
  curvature : ∀ z ∈ Ioo 1 (5/2), deriv (deriv F) z < 0

theorem StepSigns.classify {F : ℝ → ℝ} {top : ℝ} (s : StepSigns F top) :
    ∃ p ∈ Ioo (1 : ℝ) (5/2), deriv F p = 0 ∧
      (∀ x ∈ Icc (1/4) 4, x ≠ p → F x < F p) ∧
      (0 < F p → TwoSimple F top) ∧
      (F p = 0 → OneQuadratic F top p) ∧
      (F p < 0 → ∀ z, ¬ IsStepRoot F top z) := by
  have fall : StrictAntiOn (deriv F) (Icc 1 (5/2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc ..) s.slopeContinuous
      (by simpa only [interior_Icc] using s.curvature)
  obtain ⟨p, hp, hp0⟩ := intermediate_value_Ioo' (by norm_num : (1:ℝ) ≤ 5/2)
    s.slopeContinuous (show 0 ∈ Ioo (deriv F (5/2)) (deriv F 1) from
      ⟨s.rightSlope _ (by constructor <;> norm_num), s.leftSlope _ (by constructor <;> norm_num)⟩)
  have pL : (1:ℝ)/4 < p := by linarith [hp.1]
  have pR : p < 4 := by linarith [hp.2]
  have left {x : ℝ} (h : x ∈ Ioo (1/4) p) : 0 < deriv F x := by
    by_cases hx : x ≤ 1
    · exact s.leftSlope _ ⟨h.1.le, hx⟩
    · simpa [hp0] using fall ⟨(not_le.mp hx).le, (h.2.trans hp.2).le⟩ ⟨hp.1.le, hp.2.le⟩ h.2
  have right {x : ℝ} (h : x ∈ Ioo p 4) : deriv F x < 0 := by
    by_cases hx : 5/2 ≤ x
    · exact s.rightSlope _ ⟨hx, h.2.le⟩
    · simpa [hp0] using fall ⟨hp.1.le, hp.2.le⟩ ⟨(hp.1.trans h.1).le, (not_le.mp hx).le⟩ h.1
  have cl := s.continuous.mono (Icc_subset_Icc le_rfl pR.le)
  have cr := s.continuous.mono (Icc_subset_Icc pL.le le_rfl)
  have up : StrictMonoOn F (Icc (1/4) p) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..) cl (by simpa only [interior_Icc] using fun x (hx : x ∈ Ioo (1/4) p) => left hx)
  have down : StrictAntiOn F (Icc p 4) :=
    strictAntiOn_of_deriv_neg (convex_Icc ..) cr (by simpa only [interior_Icc] using fun x (hx : x ∈ Ioo p 4) => right hx)
  have peak (x) (hx : x ∈ Icc (1/4) 4) (hne : x ≠ p) : F x < F p := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact up ⟨hx.1, h.le⟩ ⟨pL.le, le_rfl⟩ h
    · exact down ⟨le_rfl, pR.le⟩ ⟨h.le, hx.2⟩ h
  have loc {x} (h : IsStepRoot F top x) : x ∈ Ioo (1/4) 4 := by
    refine ⟨lt_of_not_ge ?_, lt_of_not_ge ?_⟩
    · intro hx
      exact (s.leftTail _ ⟨h.1.1, hx⟩).ne h.2
    · intro hx
      exact (s.rightTail _ ⟨hx, h.1.2⟩).ne h.2
  have root {x} (hx : x ∈ Ioo (1/4) 4) (hz : F x = 0) : IsStepRoot F top x :=
    ⟨⟨lt_trans (by norm_num) hx.1, hx.2.le.trans s.four_le⟩, hz⟩
  refine ⟨p, hp, hp0, peak, ?_, ?_, ?_⟩
  · intro pos
    obtain ⟨l, hl, hl0⟩ := intermediate_value_Ioo pL.le cl
      (show 0 ∈ Ioo (F (1/4)) (F p) from ⟨s.leftTail _ (by constructor <;> norm_num), pos⟩)
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' pR.le cr
      (show 0 ∈ Ioo (F 4) (F p) from ⟨s.rightTail _ ⟨le_rfl, s.four_le⟩, pos⟩)
    refine ⟨l, r, hl.1, hl.2.trans hr.1, hr.2, left hl, right hr, fun x => ⟨?_, ?_⟩⟩
    · intro h
      have hx := loc h
      rcases le_total x p with hxp | hpx
      · exact Or.inl (up.injOn ⟨hx.1.le, hxp⟩ ⟨hl.1.le, hl.2.le⟩ (h.2.trans hl0.symm))
      · exact Or.inr (down.injOn ⟨hpx, hx.2.le⟩ ⟨hr.1.le, hr.2.le⟩ (h.2.trans hr0.symm))
    · rintro (rfl | rfl)
      · exact root ⟨hl.1, hl.2.trans pR⟩ hl0
      · exact root ⟨pL.trans hr.1, hr.2⟩ hr0
  · intro zero
    refine ⟨hp, hp0 ▸ (s.differentiableCore _ hp).hasDerivAt, s.curvature _ hp, fun x => ⟨?_, ?_⟩⟩
    · intro h
      by_contra ne
      exact (peak x ⟨(loc h).1.le, (loc h).2.le⟩ ne).ne (h.2.trans zero.symm)
    · rintro rfl
      exact root ⟨pL, pR⟩ zero
  · intro neg x h
    by_cases eq : x = p
    · exact neg.ne (eq ▸ h.2)
    · exact ((peak x ⟨(loc h).1.le, (loc h).2.le⟩ eq).trans neg).ne h.2

/-- Apply to the height of the unique core maximum as the chain level varies. -/
theorem chain_threshold {height : ℝ → ℝ}
    (continuous : ContinuousOn height (Icc (1/2) (3/2)))
    (decreasing : StrictAntiOn height (Icc (1/2) (3/2)))
    (lo : 0 < height (1/2)) (hi : height (3/2) < 0) :
    ∃ g ∈ Ioo (1/2 : ℝ) (3/2), height g = 0 ∧
      ∀ d ∈ Icc (1/2) (3/2), (0 < height d ↔ d < g) ∧
        (height d = 0 ↔ d = g) ∧ (height d < 0 ↔ g < d) := by
  obtain ⟨g, hg, eq⟩ := intermediate_value_Ioo' (by norm_num : (1:ℝ)/2 ≤ 3/2)
    continuous (show 0 ∈ Ioo (height (3/2)) (height (1/2)) from ⟨hi, lo⟩)
  refine ⟨g, hg, eq, fun d hd => ?_⟩
  rw [← eq]
  exact ⟨decreasing.lt_iff_gt ⟨hg.1.le, hg.2.le⟩ hd, (decreasing.eq_iff_eq hd ⟨hg.1.le, hg.2.le⟩).trans eq_comm,
    decreasing.lt_iff_gt hd ⟨hg.1.le, hg.2.le⟩⟩

/-- Joint continuity is only needed on the compact core. Strict decrease in
the chain variable is needed there at fixed z. The maximizing z can move. -/
theorem family_classification {F : ℝ → ℝ → ℝ} {top : ℝ}
    (slices : ∀ d ∈ Icc (1/2) (3/2), StepSigns (F d) top)
    (joint : Continuous (fun p : Icc (1/2:ℝ) (3/2) × Icc (1:ℝ) (5/2) => F p.1 p.2))
    (decrease : ∀ z ∈ Icc 1 (5/2), StrictAntiOn (fun d => F d z) (Icc (1/2) (3/2)))
    (lo : ∃ z ∈ Icc 1 (5/2), 0 < F (1/2) z)
    (hi : ∀ z ∈ Icc 1 (5/2), F (3/2) z < 0) :
    ∃! g, g ∈ Ioo (1/2 : ℝ) (3/2) ∧
      (∃ p, OneQuadratic (F g) top p) ∧
      ∀ d ∈ Icc (1/2) (3/2), (d < g → TwoSimple (F d) top) ∧
        (g < d → ∀ z, ¬IsStepRoot (F d) top z) := by
  let core := Icc (1:ℝ) (5/2)
  let chain := Icc (1/2:ℝ) (3/2)
  let H := fun d : ℝ => sSup (F d '' core)
  have peak (d) (hd : d ∈ chain) : ∃ p ∈ core,
      F d p = H d ∧ (∀ z ∈ core, F d z ≤ H d) ∧
      (0 < H d → TwoSimple (F d) top) ∧ (H d = 0 → OneQuadratic (F d) top p) ∧
      (H d < 0 → ∀ z, ¬IsStepRoot (F d) top z) := by
    obtain ⟨p,hp,_,hmax,hpos,hzero,hneg⟩ := (slices d hd).classify
    have hp' : p ∈ core := ⟨hp.1.le,hp.2.le⟩
    have maxp (z) (hz : z ∈ core) : F d z ≤ F d p := by
      by_cases eq : z = p
      · simp [eq]
      · exact (hmax z ⟨by linarith [hz.1], by linarith [hz.2]⟩ eq).le
    have greatest : IsGreatest (F d '' core) (F d p) :=
      ⟨⟨p,hp',rfl⟩, fun _ ⟨z,hz,eq⟩ => eq ▸ maxp z hz⟩
    have eq : H d = F d p := greatest.csSup_eq
    exact ⟨p,hp',eq.symm,eq ▸ maxp,eq ▸ hpos,eq ▸ hzero,eq ▸ hneg⟩
  have cont : ContinuousOn H chain := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun d : chain => sSup (F d '' core))
    have heq (d : chain) : (fun z : core => F d z) '' univ = F d '' core := by
      ext x
      exact ⟨fun ⟨z,_,hz⟩ => ⟨z,z.2,hz⟩, fun ⟨z,hz,eq⟩ => ⟨⟨z,hz⟩,trivial,eq⟩⟩
    have hc := isCompact_univ.continuous_sSup (f := fun (d : chain) (z : core) => F d z) joint
    simpa only [heq] using hc
  have dec : StrictAntiOn H chain := by
    intro d hd d' hd' hlt
    obtain ⟨z,hz,eq,_⟩ := peak d' hd'
    obtain ⟨_,_,_,bounds,_⟩ := peak d hd
    exact eq ▸ lt_of_lt_of_le (decrease z hz hd hd' hlt) (bounds z hz)
  obtain ⟨z,hz,lpos⟩ := lo
  obtain ⟨_,_,_,bounds,_⟩ := peak (1/2) (by constructor <;> norm_num)
  obtain ⟨z',hz',eq',_⟩ := peak (3/2) (by constructor <;> norm_num)
  obtain ⟨g,hg,hg0,sign⟩ := chain_threshold cont dec (lpos.trans_le (bounds z hz)) (eq' ▸ hi z' hz')
  have hg' : g ∈ chain := ⟨hg.1.le,hg.2.le⟩
  obtain ⟨p,_,_,_,_,hquad,_⟩ := peak g hg'
  refine ⟨g, ⟨hg,⟨p,hquad hg0⟩, ?_⟩, ?_⟩
  · intro d hd
    obtain ⟨_,_,_,_,hpos,_,hneg⟩ := peak d hd
    exact ⟨fun lt => hpos ((sign d hd).1.mpr lt), fun gt => hneg ((sign d hd).2.2.mpr gt)⟩
  · rintro d ⟨hd,⟨z',hz'⟩,_⟩
    have hr := (hz'.2.2.2 z').mpr rfl
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · obtain ⟨_,_,_,_,hpos,_,_⟩ := peak d ⟨hd.1.le,hd.2.le⟩
      obtain ⟨l,r,_,hlr,_,_,_,equalities⟩ := hpos ((sign d ⟨hd.1.le,hd.2.le⟩).1.mpr lt)
      have el := (hz'.2.2.2 l).mp ((equalities l).mpr (Or.inl rfl))
      have er := (hz'.2.2.2 r).mp ((equalities r).mpr (Or.inr rfl))
      exact hlr.ne (el.trans er.symm)
    · obtain ⟨_,_,_,_,_,_,hneg⟩ := peak d ⟨hd.1.le,hd.2.le⟩
      exact hneg ((sign d ⟨hd.1.le,hd.2.le⟩).2.2.mpr gt) z' hr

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

section

/-! R65 B as a proposition about the selected physical readings. -/
@[expose] public section
namespace RKPilot.Physical
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

abbrev Method := SmallStep.Table 3
def lift (q d t : ℝ) : Method := (tableau q d t, weights, nodes)
theorem lift_orderTwo (q d t : ℝ) : SmallStep.orderTwo (lift q d t) :=
  ⟨(lift_moments q d t).1,(lift_moments q d t).2.1,(lift_moments q d t).2.2.1⟩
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

theorem selected_attacks {T : Method} {y k : ℝ}
    (f : ∃! L, flowMatch y L) (m : ∃! L, mapMatch T y k L) :
    flowMatch y (Lf y) ∧ mapMatch T y k (Lh T y k) ∧
    ∀ f' m', flowMatch y f' → mapMatch T y k m' →
      displacement T y k = attack (eta y) m' - attack (eta y) f' := by
  have hf := Classical.epsilon_spec f.exists
  have hm := Classical.epsilon_spec m.exists
  refine ⟨hf, hm, ?_⟩
  intro f' m' hf' hm'
  rw [f.unique hf' hf, m.unique hm' hm]
  unfold displacement attack Lh Lf
  ring

def normalizedFactor (y k : ℝ) :=
  (3/2048 : ℝ)^6*((2/3)/(9/20))*(u/(9/20))^4*(2539107/104857600000)*k^2*y*e^2
def normalized (q d t y z : ℝ) :=
  let k := kStep y z
  (Lh (lift q d t) y k-Lf y)/normalizedFactor y k

def physicalFactor (y k : ℝ) := eta y*cp*normalizedFactor y k

theorem physicalFactor_pos {y k : ℝ} (hy : 0 < y) (hk : 0 < k) :
    0 < physicalFactor y k := by
  unfold physicalFactor eta cp normalizedFactor u e
  positivity

theorem physical_normalization {q d t y k : ℝ} (hy : 0 < y) (hk : 0 < k) :
    displacement (lift q d t) y k = physicalFactor y k * normalized q d t y (zStep y k) := by
  have back : kStep y (zStep y k) = k := by unfold kStep zStep e; field_simp
  have hN : 0 < normalizedFactor y k := by unfold normalizedFactor u e; positivity
  simp only [physicalFactor, normalized, back, displacement]
  field_simp

/-- At a zero the derivative of the positive normalization drops out. -/
theorem crossing_at_root {q d t y k s : ℝ} (hy : 0 < y) (hk : 0 < k)
    (hz : normalized q d t y (zStep y k) = 0)
    (slope : HasDerivAt (normalized q d t y) s (zStep y k)) :
    HasDerivAt (displacement (lift q d t) y) (physicalFactor y k*(s*(y/e))) k ∧
      0 < physicalFactor y k * (y/e) := by
  have hz' : HasDerivAt (zStep y) (y/e) k := by
    change HasDerivAt (fun x : ℝ => y*x/e) (y/e) k
    simpa only [mul_one] using ((hasDerivAt_id' k).const_mul y).div_const e
  have hP : DifferentiableAt ℝ (physicalFactor y) k := by
    unfold physicalFactor normalizedFactor
    fun_prop
  have h := hP.hasDerivAt.mul (slope.comp k hz')
  simp only [Function.comp_apply,hz,mul_zero,zero_add] at h
  refine ⟨h.congr_of_eventuallyEq ?_,mul_pos (physicalFactor_pos hy hk) (div_pos hy (by norm_num [e]))⟩
  filter_upwards [lt_mem_nhds hk] with k' hk'
  exact physical_normalization hy hk'

theorem physical_zero_iff {q d t y k : ℝ} (hy : 0 < y) (hk : 0 < k) :
    displacement (lift q d t) y k = 0 ↔ normalized q d t y (zStep y k) = 0 := by
  rw [physical_normalization hy hk, mul_eq_zero]
  simp [(physicalFactor_pos hy hk).ne']

theorem normalized_domain {y k : ℝ} (hy : y ∈ yRange) :
    4 ≤ 80*y ∧ (k ∈ stepRange ↔ zStep y k ∈ Ioc 0 (80*y)) := by
  have half : 1/2 ≤ y := hy.1
  have pos : 0 < 32*y := by linarith
  have z : zStep y k = (32*y)*k := by unfold zStep e; ring
  have zmax : 80*y = (32*y)*(5/2) := by ring
  change 4 ≤ 80*y ∧ (0 < k ∧ k ≤ 5/2 ↔ 0 < zStep y k ∧ zStep y k ≤ 80*y)
  rw [z,zmax, mul_le_mul_iff_right₀ pos, mul_pos_iff_of_pos_left pos]
  exact ⟨by linarith, Iff.rfl⟩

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

/-- The two coefficients in the right trace are identifiable from the
specified lift on its admitted chain interval. -/
theorem trace_coefficients_unique {q t y B T B' T' : ℝ}
    (a : ∀ d ∈ dRange, Tendsto (fun k => displacement (lift q d t) y k / k^2)
      (𝓝[>] 0) (𝓝 (B+δ₀*d*T)))
    (b' : ∀ d ∈ dRange, Tendsto (fun k => displacement (lift q d t) y k / k^2)
      (𝓝[>] 0) (𝓝 (B'+δ₀*d*T'))) : B = B' ∧ T = T' := by
  have same (d) (hd : d ∈ dRange) := tendsto_nhds_unique (a d hd) (b' d hd)
  have lo := same (1/2) (by constructor <;> norm_num)
  have hi := same (3/2) (by constructor <;> norm_num)
  norm_num [δ₀] at lo hi
  constructor <;> linarith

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

/-- The display is a target with an explicit prerequisite for the selected
roots. No instance of realization, signed input or headline theorem is asserted. -/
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
end

@[expose] public section
/-- Frozen RK paper Theorem B. -/
theorem RKPilotRegistry.theorem_B : RKPilot.Physical.Statement := by sorry
