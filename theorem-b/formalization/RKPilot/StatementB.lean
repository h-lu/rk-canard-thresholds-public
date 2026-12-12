module
public import RKPilot.StatementA
public import RKPilot.Scalar
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity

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
