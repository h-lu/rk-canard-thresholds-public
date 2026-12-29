module
public import RKPilot.CommonTargetBridge
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A04 concrete inner cell for the canonical fold and implicit midpoint step.

This file instantiates the actual stage equation at the canonical inner fold
`(x^2-y,x)`.  It records the chosen quadratic stage branch, its C¹ tube, and
one pair of distinct sources with a common output abscissa.  No uniform fold
class or terminal-cell statement is asserted here.
-/
@[expose] public section
open Set Filter
open RKPilot
open RKPilot.SmallStep.CommonTarget
open scoped Topology
namespace RKPilot.SmallStep.A04
noncomputable section

abbrev Plane := RKPilot.Plane

/-- The canonical inner fold used in the manuscript's first local jet. -/
def canonicalField (X : Plane) : Plane := (X.1 ^ 2 - X.2, X.1)

def h₀ : ℝ := 1 / 10

def disc (x y : ℝ) : ℝ := (401 / 400) ^ 2 - x / 5 + y / 100

/-- The branch of the one-stage implicit midpoint equation issuing from the
small root.  The other quadratic root is outside this local tube. -/
def stageX (x y : ℝ) : ℝ :=
  (401 / 400 - Real.sqrt (disc x y)) / (1 / 10)

def stageY (x y : ℝ) : ℝ := y + stageX x y / 20

def stage (X : Plane) : Plane := (stageX X.1 X.2, stageY X.1 X.2)

def midpointMap (X : Plane) : Plane :=
  (2 * (stage X).1 - X.1, 2 * (stage X).2 - X.2)

def midpointRate (X : Plane) : Plane :=
  ((X.1 - (midpointMap X).1) / h₀, (midpointMap X).2)

def D : Set Plane := Set.Ioo (-1 / 100) (1 / 20) ×ˢ Set.Ioo (-1 / 100) (21 / 100)
def I : Set ℝ := Set.Ioo (-1 / 100) (1 / 20)

def p : Plane := (0, 0)
def q : Plane := (1 / 50, 499 / 2500)
def w : ℝ → ℝ := fun _ => 0
def e : ℝ → ℝ := fun _ => 499 / 2500
def target : ℝ := 0

lemma hsqrt : Real.sqrt ((401 / 400 : ℝ) ^ 2) = 401 / 400 := by
  rw [Real.sqrt_sq_eq_abs]
  norm_num

lemma disc_nonneg {x y : ℝ} (hx : |x| ≤ 1 / 10) (hy : |y| ≤ 1 / 4) :
    0 ≤ disc x y := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  dsimp [disc]
  nlinarith


lemma stage_equation {x y : ℝ} (hd : 0 ≤ disc x y) :
    (stage (x, y)).1 = x + (1 / 20) * (canonicalField (stage (x, y))).1 ∧
    (stage (x, y)).2 = y + (1 / 20) * (canonicalField (stage (x, y))).2 := by
  have hs : (Real.sqrt (disc x y)) ^ 2 = disc x y := Real.sq_sqrt hd
  have hs' : (Real.sqrt (disc x y)) ^ 2 =
      (401 / 400 : ℝ) ^ 2 - x / 5 + y / 100 := by
    simpa [disc] using hs
  have hroot : 0 ≤ Real.sqrt (disc x y) := Real.sqrt_nonneg _
  constructor
  · dsimp [stage, stageX, stageY, canonicalField]
    field_simp
    nlinarith [hs']
  · dsimp [stage, stageY, canonicalField]
    ring

lemma p_mem_D : p ∈ D := by
  constructor <;> norm_num [p, D]

lemma q_mem_D : q ∈ D := by
  constructor <;> norm_num [q, D]

lemma disc_pos_of_mem {X : Plane} (hX : X ∈ D) : 0 < disc X.1 X.2 := by
  rcases hX with ⟨hx, hy⟩
  change -1 / 100 < X.1 ∧ X.1 < 1 / 20 at hx
  change -1 / 100 < X.2 ∧ X.2 < 21 / 100 at hy
  dsimp [disc]
  nlinarith

def midpointTableau : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1 / 2

def midpointWeights : Fin 1 → ℝ := fun _ => 1

def midpointStages (X : Plane) : Fin 1 → Plane := fun _ => stage X

/-- The selected quadratic branch is an actual one-stage implicit-midpoint
stage for the canonical fold field. -/
lemma canonical_midpoint_stages {X : Plane} (hX : X ∈ D) :
    Stages midpointTableau canonicalField h₀ X (midpointStages X) := by
  intro i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  apply Prod.ext
  · simpa [midpointTableau, midpointStages, h₀, smul_eq_mul] using
      (by
        convert (stage_equation (x := X.1) (y := X.2)
          (le_of_lt (disc_pos_of_mem hX))).1 using 1
        ring)
  · simpa [midpointTableau, midpointStages, h₀, smul_eq_mul] using
      (by
        convert (stage_equation (x := X.1) (y := X.2)
          (le_of_lt (disc_pos_of_mem hX))).2 using 1
        ring)

/-- Its weighted RK output is exactly the explicit midpoint map used below. -/
lemma canonical_midpoint_output {X : Plane} (hX : X ∈ D) :
    stepOutput midpointWeights canonicalField h₀ X (midpointStages X) = midpointMap X := by
  have he := stage_equation (x := X.1) (y := X.2)
    (le_of_lt (disc_pos_of_mem hX))
  simp only [stepOutput, midpointWeights, midpointStages]
  rw [Fin.sum_univ_one]
  simp only [one_smul]
  change X + h₀ • canonicalField (stage X) = midpointMap X
  ext
  · change X.1 + h₀ * (canonicalField (stage X)).1 = (midpointMap X).1
    have hs : (stage X).1 = X.1 + (1 / 20) * (canonicalField (stage X)).1 := by
      simpa using he.1
    dsimp [h₀, midpointMap]
    nlinarith [hs]
  · change X.2 + h₀ * (canonicalField (stage X)).2 = (midpointMap X).2
    have hs : (stage X).2 = X.2 + (1 / 20) * (canonicalField (stage X)).2 := by
      simpa using he.2
    dsimp [h₀, midpointMap]
    nlinarith [hs]


def discDeriv : Plane →L[ℝ] ℝ :=
  (-1 / 5 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (1 / 100 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma disc_hasFDerivAt {X : Plane} :
    HasFDerivAt (fun Y : Plane => disc Y.1 Y.2) discDeriv X := by
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := X)).const_mul (-1 / 5 : ℝ)
  have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := X)).const_mul (1 / 100 : ℝ)
  have h := (h₁.add h₂).const_add ((401 / 400 : ℝ) ^ 2)
  convert h using 1
  · funext Y
    simp [disc]
    ring
  · apply ContinuousLinearMap.ext
    intro Y
    simp [discDeriv]

lemma stageX_hasFDerivAt {X : Plane} (hX : X ∈ D) :
    HasFDerivAt (fun Y : Plane => stageX Y.1 Y.2)
      ((10 : ℝ) • (-(1 / (2 * Real.sqrt (disc X.1 X.2))) • discDeriv)) X := by
  have hs := (disc_hasFDerivAt (X := X)).sqrt
    (ne_of_gt (disc_pos_of_mem hX))
  have hn := hs.const_sub (401 / 400 : ℝ)
  have hh := hn.const_mul (10 : ℝ)
  convert hh using 1
  · funext Y
    simp [stageX]
    ring
  · apply ContinuousLinearMap.ext
    intro Y
    simp [discDeriv]
    ring

lemma stageX_fderiv_apply {X : Plane} (hX : X ∈ D) (d : Plane) :
    fderiv ℝ (fun Y : Plane => stageX Y.1 Y.2) X d =
      (10 : ℝ) * (-(1 / (2 * Real.sqrt (disc X.1 X.2))) * (discDeriv) d) := by
  rw [(stageX_hasFDerivAt hX).fderiv]
  simp [smul_eq_mul]

lemma disc_c1 : ContDiffOn ℝ 1 (fun X : Plane => disc X.1 X.2) D := by
  unfold disc
  fun_prop

lemma sqrt_disc_c1 : ContDiffOn ℝ 1 (fun X : Plane => Real.sqrt (disc X.1 X.2)) D :=
  disc_c1.sqrt (fun _ hX => ne_of_gt (disc_pos_of_mem hX))

lemma stageX_c1 : ContDiffOn ℝ 1 (fun X : Plane => stageX X.1 X.2) D := by
  have hnum : ContDiffOn ℝ 1
      (fun X : Plane => (401 / 400 : ℝ) - Real.sqrt (disc X.1 X.2)) D :=
    contDiffOn_const.sub sqrt_disc_c1
  simpa [stageX] using hnum.div_const (1 / 10 : ℝ)

lemma stageY_c1 : ContDiffOn ℝ 1 (fun X : Plane => stageY X.1 X.2) D := by
  have hy : ContDiffOn ℝ 1 (fun X : Plane => X.2) D := contDiffOn_id.snd
  have h := hy.add (stageX_c1.div_const (20 : ℝ))
  simpa [stageY] using h

lemma stage_c1 : ContDiffOn ℝ 1 stage D := stageX_c1.prodMk stageY_c1

lemma midpoint_c1 : ContDiffOn ℝ 1 midpointMap D := by
  have hc : ContDiffOn ℝ 1 (fun _ : Plane => (2 : ℝ)) D := contDiffOn_const
  have hx : ContDiffOn ℝ 1 (fun X : Plane => 2 * (stage X).1) D := by
    convert hc.smul stage_c1.fst using 1
  have hy : ContDiffOn ℝ 1 (fun X : Plane => 2 * (stage X).2) D := by
    convert hc.smul stage_c1.snd using 1
  have hxf := hx.sub (contDiffOn_id.fst)
  have hyf := hy.sub (contDiffOn_id.snd)
  change ContDiffOn ℝ 1
    (fun X : Plane => (2 * (stage X).1 - X.1, 2 * (stage X).2 - X.2)) D
  exact hxf.prodMk hyf

lemma canonical_c1 : ContDiffOn ℝ 1 midpointRate D := by
  have hx : ContDiffOn ℝ 1
      (fun X : Plane => (X.1 - (midpointMap X).1) / h₀) D := by
    have h := (contDiffOn_id.fst.sub midpoint_c1.fst).div_const h₀
    simpa using h
  have hy : ContDiffOn ℝ 1 (fun X : Plane => (midpointMap X).2) D := midpoint_c1.snd
  change ContDiffOn ℝ 1
    (fun X : Plane => ((X.1 - (midpointMap X).1) / h₀, (midpointMap X).2)) D
  exact hx.prodMk hy

def mapP (X : Plane) : ℝ := (midpointRate X).1
def mapV (X : Plane) : ℝ := (midpointRate X).2

lemma stageY_hasFDerivAt {X : Plane} (hX : X ∈ D) :
    HasFDerivAt (fun Y : Plane => stageY Y.1 Y.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ +
        (1 / 20 : ℝ) • ((10 : ℝ) •
          (-(1 / (2 * Real.sqrt (disc X.1 X.2))) • discDeriv))) X := by
  have hy := (hasFDerivAt_snd (𝕜 := ℝ) (p := X)).add
    ((stageX_hasFDerivAt hX).const_mul (1 / 20 : ℝ))
  convert hy using 1
  · funext Y
    simp [stageY]
    ring

lemma midpointRate_fderiv_P {X : Plane} (hX : X ∈ D) (d : Plane) :
    fderiv ℝ mapP X d =
      (20 : ℝ) * (d.1 -
        (10 : ℝ) * (-(1 / (2 * Real.sqrt (disc X.1 X.2))) * (discDeriv) d)) := by
  have hp0 := (hasFDerivAt_fst (𝕜 := ℝ) (p := X)).sub (stageX_hasFDerivAt hX)
  have hp := hp0.const_mul (20 : ℝ)
  have hp' : HasFDerivAt mapP
      ((20 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ -
        (10 : ℝ) • (-(1 / (2 * Real.sqrt (disc X.1 X.2))) • discDeriv))) X := by
    convert hp using 1
    · funext Y
      simp [mapP, midpointRate, midpointMap, stage, h₀]
      ring
  rw [hp'.fderiv]
  simp [smul_eq_mul, discDeriv]
  ring

lemma midpointRate_fderiv_V {X : Plane} (hX : X ∈ D) (d : Plane) :
    fderiv ℝ mapV X d = d.2 +
      (1 / 10 : ℝ) *
        ((10 : ℝ) * (-(1 / (2 * Real.sqrt (disc X.1 X.2))) * (discDeriv) d)) := by
  have hv0 := (hasFDerivAt_snd (𝕜 := ℝ) (p := X)).add
    ((stageX_hasFDerivAt hX).const_mul (1 / 10 : ℝ))
  have hv : HasFDerivAt mapV
      (ContinuousLinearMap.snd ℝ ℝ ℝ +
        (1 / 10 : ℝ) • ((10 : ℝ) •
          (-(1 / (2 * Real.sqrt (disc X.1 X.2))) • discDeriv))) X := by
    convert hv0 using 1
    · funext Y
      simp [mapV, midpointRate, midpointMap, stage, stageY]
      ring
  rw [hv.fderiv]
  simp [smul_eq_mul, discDeriv]
  ring

lemma disc_bounds_of_mem {X : Plane} (hX : X ∈ D) :
    (81 / 100 : ℝ) ≤ disc X.1 X.2 ∧ disc X.1 X.2 ≤ 121 / 100 := by
  rcases hX with ⟨hx, hy⟩
  change -1 / 100 < X.1 ∧ X.1 < 1 / 20 at hx
  change -1 / 100 < X.2 ∧ X.2 < 21 / 100 at hy
  dsimp [disc]
  constructor <;> nlinarith

lemma sqrt_bounds_of_mem {X : Plane} (hX : X ∈ D) :
    (9 / 10 : ℝ) ≤ Real.sqrt (disc X.1 X.2) ∧
      Real.sqrt (disc X.1 X.2) ≤ 11 / 10 := by
  have hd := disc_bounds_of_mem hX
  constructor
  · rw [Real.le_sqrt' (by norm_num)]
    nlinarith [hd.1]
  · rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · nlinarith [hd.2]

lemma mapP_fderiv_x {X : Plane} (hX : X ∈ D) :
    fderiv ℝ mapP X (1, 0) =
      20 * (1 - (Real.sqrt (disc X.1 X.2))⁻¹) := by
  rw [midpointRate_fderiv_P hX]
  simp [discDeriv]
  ring

lemma mapP_fderiv_y {X : Plane} (hX : X ∈ D) :
    fderiv ℝ mapP X (0, 1) =
      (Real.sqrt (disc X.1 X.2))⁻¹ := by
  rw [midpointRate_fderiv_P hX]
  simp [discDeriv]
  ring

lemma derivative_margins_concrete :
    DerivativeMargins mapP e h₀
      (source q.1 (e q.1)) (source p.1 (w p.1)) q.1 p.1 := by
  have hconv : Convex ℝ D := (convex_Ioo _ _).prod (convex_Ioo _ _)
  have hx_bound : ∀ {X : Plane}, X ∈ D →
      |h₀ * fderiv ℝ mapP X (1, 0)| ≤ (1 : ℝ) / 4 := by
    intro X hX
    rw [mapP_fderiv_x hX]
    have hr := sqrt_bounds_of_mem hX
    have hrpos : 0 < Real.sqrt (disc X.1 X.2) :=
      lt_of_lt_of_le (by norm_num) hr.1
    have hlow : (10 / 11 : ℝ) ≤ (Real.sqrt (disc X.1 X.2))⁻¹ := by
      have h := (inv_le_inv₀ (show 0 < (11 / 10 : ℝ) by norm_num) hrpos).2 hr.2
      convert h using 1
      norm_num
    have hupp : (Real.sqrt (disc X.1 X.2))⁻¹ ≤ (10 / 9 : ℝ) := by
      have h := (inv_le_inv₀ hrpos (show 0 < (9 / 10 : ℝ) by norm_num)).2 hr.1
      convert h using 1
      norm_num
    have habs : |1 - (Real.sqrt (disc X.1 X.2))⁻¹| ≤ (1 / 8 : ℝ) := by
      rw [abs_le]
      constructor <;> nlinarith
    rw [abs_mul]
    norm_num [h₀]
    nlinarith
  have hy_bound : ∀ {X : Plane}, X ∈ D →
      |h₀ * fderiv ℝ mapP X (0, 1)| ≤ (1 : ℝ) / 4 := by
    intro X hX
    rw [mapP_fderiv_y hX]
    have hr := sqrt_bounds_of_mem hX
    have hrpos : 0 < Real.sqrt (disc X.1 X.2) :=
      lt_of_lt_of_le (by norm_num) hr.1
    have hupp : (Real.sqrt (disc X.1 X.2))⁻¹ ≤ (10 / 9 : ℝ) := by
      have h := (inv_le_inv₀ hrpos (show 0 < (9 / 10 : ℝ) by norm_num)).2 hr.1
      convert h using 1
      norm_num
    rw [abs_mul]
    norm_num [h₀]
    rw [abs_of_pos hrpos]
    nlinarith [hupp]
  constructor
  · intro s hs
    have hs0 : s ∈ Ioc (0 : ℝ) 1 := by
      simpa [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hs0.1, hs0.2⟩
    have hseg := hconv.lineMap_mem q_mem_D p_mem_D hs'
    have hX : segmentPoint (source q.1 (e q.1))
        (source p.1 (w p.1)) s ∈ D := by
      simpa [segmentPoint, AffineMap.lineMap_apply, source, q, p, e, w,
        sub_eq_add_neg, add_comm] using hseg
    exact hx_bound hX
  · intro s hs
    have hs0 : s ∈ Ioc (0 : ℝ) 1 := by
      simpa [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hs0.1, hs0.2⟩
    have hseg := hconv.lineMap_mem q_mem_D p_mem_D hs'
    have hX : segmentPoint (source q.1 (e q.1))
        (source p.1 (w p.1)) s ∈ D := by
      simpa [segmentPoint, AffineMap.lineMap_apply, source, q, p, e, w,
        sub_eq_add_neg, add_comm] using hseg
    exact hy_bound hX
  · intro s hs
    change |deriv (fun _ : ℝ => (499 / 2500 : ℝ)) _| ≤ 1
    simp only [deriv_const, abs_zero]
    norm_num

lemma D_open : IsOpen D := isOpen_Ioo.prod isOpen_Ioo

lemma D_convex : Convex ℝ D := (convex_Ioo _ _).prod (convex_Ioo _ _)

lemma disc_q : disc q.1 q.2 = (2003 / 2000 : ℝ) ^ 2 := by
  norm_num [disc, q]

lemma stage_q : stage q = (1 / 100, 2001 / 10000) := by
  change stage (1 / 50, 499 / 2500) = (1 / 100, 2001 / 10000)
  unfold stage stageY
  unfold stageX
  have h : Real.sqrt (disc (1 / 50) (499 / 2500)) = (2003 / 2000 : ℝ) := by
    have h' : disc (1 / 50) (499 / 2500) = (2003 / 2000 : ℝ) ^ 2 := by
      norm_num [disc]
    rw [h', Real.sqrt_sq_eq_abs]
    norm_num
  rw [h]
  norm_num

lemma map_p : midpointMap p = (0, 0) := by
  simp [midpointMap, p, stage, stageX, stageY, disc, hsqrt]

lemma map_q : midpointMap q = (0, 1003 / 5000) := by
  change (2 * (stage q).1 - q.1, 2 * (stage q).2 - q.2) = (0, 1003 / 5000)
  rw [stage_q]
  norm_num [q]

lemma common_abscissa :
    (midpointMap p).1 = target ∧ (midpointMap q).1 = target := by
  rw [map_p, map_q]
  norm_num [target]

namespace ConcreteComparison

lemma mapP_c1 : ContDiffOn ℝ 1 mapP D := by
  exact canonical_c1.fst

lemma mapV_c1 : ContDiffOn ℝ 1 mapV D := by
  exact canonical_c1.snd

lemma e_c1 : ContDiffOn ℝ 1 e I := by
  exact contDiffOn_const

lemma concrete_cell : C1Cell mapP mapV e D I := by
  exact ⟨D_open, D_convex, isOpen_Ioo, convex_Ioo _ _, mapP_c1, mapV_c1, e_c1⟩

lemma p_source : source p.1 (w p.1) = p := by
  rfl

lemma q_source : source q.1 (e q.1) = q := by
  rfl

lemma targetMap_eq_midpoint (X : Plane) :
    targetMap h₀ mapP mapV X = midpointMap X := by
  apply Prod.ext
  · dsimp [targetMap, mapP, midpointRate]
    field_simp [h₀]
    ring
  · rfl

lemma targetMap_eq_midpoint_output {X : Plane} (hX : X ∈ D) :
    targetMap h₀ mapP mapV X =
      stepOutput midpointWeights canonicalField h₀ X (midpointStages X) := by
  calc
    targetMap h₀ mapP mapV X = midpointMap X := targetMap_eq_midpoint X
    _ = stepOutput midpointWeights canonicalField h₀ X (midpointStages X) :=
      (canonical_midpoint_output hX).symm

lemma p_in_I : p.1 ∈ I := by
  norm_num [p, I]

lemma q_in_I : q.1 ∈ I := by
  norm_num [q, I]

lemma p_invariant : w target = mapV p := by
  simp [w, mapV, midpointRate, map_p]

lemma concrete_secant_data :
    SecantData mapP mapV w e q.1 p.1
      (partialAverage mapP (source q.1 (e q.1)) (source p.1 (w p.1)) (1, 0))
      (partialAverage mapP (source q.1 (e q.1)) (source p.1 (w p.1)) (0, 1))
      (partialAverage mapV (source q.1 (e q.1)) (source p.1 (w p.1)) (1, 0))
      (partialAverage mapV (source q.1 (e q.1)) (source p.1 (w p.1)) (0, 1))
      (graphAverage e q.1 p.1) := by
  exact secantData_of_c1 concrete_cell q_in_I p_in_I q_mem_D p_mem_D

lemma concrete_denominator_margins :
    (3 : ℝ) / 4 ≤ 1 - h₀ *
        partialAverage mapP (source q.1 (e q.1)) (source p.1 (w p.1)) (1, 0) ∧
      (2 : ℝ) / 3 ≤ 1 - h₀ *
        (partialAverage mapP (source q.1 (e q.1)) (source p.1 (w p.1)) (0, 1) /
          (1 - h₀ * partialAverage mapP (source q.1 (e q.1)) (source p.1 (w p.1)) (1, 0))) *
        graphAverage e q.1 p.1 := by
  exact derivative_denominator_margins derivative_margins_concrete

lemma concrete_residual : residual mapV e q.1 target = (1 : ℝ) / 1000 := by
  change (midpointMap q).2 - e target = (1 : ℝ) / 1000
  rw [map_q]
  norm_num [e, target]

/-- The exact A02 recurrence on the selected canonical interior cell.  The
sources are `q` on the constant comparison graph and `p` on the constant
invariant graph, and their actual midpoint outputs have the same abscissa. -/
theorem common_target_concrete :
    w target - e target =
      multiplier h₀
        (partialAverage mapP (source q.1 (e q.1)) (source p.1 (w p.1)) (1, 0))
        (partialAverage mapP (source q.1 (e q.1)) (source p.1 (w p.1)) (0, 1))
        (partialAverage mapV (source q.1 (e q.1)) (source p.1 (w p.1)) (1, 0))
        (partialAverage mapV (source q.1 (e q.1)) (source p.1 (w p.1)) (0, 1))
        (graphAverage e q.1 p.1) * (w p.1 - e p.1) +
      residual mapV e q.1 target := by
  have ht :
      (targetMap h₀ mapP mapV (source p.1 (w p.1))).1 = target ∧
        (targetMap h₀ mapP mapV (source q.1 (e q.1))).1 = target := by
    simpa [p_source, q_source, targetMap_eq_midpoint] using common_abscissa
  have hcell := common_target_cell_of_c1
    (P := mapP) (V := mapV) (w := w) (e := e)
    (ξ := q.1) (ζ := p.1) (t := target) (H := h₀)
    concrete_cell q_in_I p_in_I q_mem_D p_mem_D derivative_margins_concrete ht p_invariant
  simpa [p_source, q_source] using hcell

end ConcreteComparison

end
end RKPilot.SmallStep.A04
