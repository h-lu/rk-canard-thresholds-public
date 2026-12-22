module
public import RKPilot.FoldTableauFamily
public import RKPilot.WeightedStageJacobian
public import RKPilot.DividedFoldPartials
public import RKPilot.ParallelWeightedTransport
public import Mathlib.Analysis.Normed.Module.Convex

/-! Common-target transport for the actual coupled stages on the A06 polynomial fold. -/
@[expose] public section
namespace RKPilot.SmallStep.CoupledTransport
open Set A06 ParallelWeightedTransport
open CommonTarget (source targetMap)
open scoped ContDiff
noncomputable section
variable {n : ℕ} {T : Table n} {k l H Z : ℝ}

/-- Inward RK output in physical inner height. Only the input to the stage solver is straightened. -/
def step (T : Table n) (k l H : ℝ) (q : Plane) : Plane :=
  out T k l (-H, straighten k q)

def height (T : Table n) (k l H : ℝ) (q : Plane) : ℝ := (step T k l H q).2

theorem target_eq_step (T : Table n) (k l H : ℝ) (q : Plane) :
    targetMap H (physicalRate T k l (-H)) (height T k l H) q = step T k l H q := by
  apply Prod.ext
  · simpa only [targetMap, step, neg_mul, sub_eq_add_neg] using (physical_abscissa T k l (-H) q).2.symm
  · rfl

@[simp] theorem straighten_graph (k W z : ℝ) : straighten k (source z (A05.graph k W z)) = (z,W) := by
  apply Prod.ext
  · rfl
  · dsimp [straighten, source, A05.graph]
    ring

def schedule (T : Table n) (k l H : ℝ) (w : ℝ → ℝ) (u : ℝ) (z ξ : ℕ → ℝ) : Schedule :=
  ⟨H, physicalRate T k l (-H), height T k l H, w, A05.graph k u, z, ξ⟩

/-- Branch and weighted inverse at a source of the transport map in the original physical
variables. The output and the linearization use the same selected coupled stages. -/
def PhysicalSource (ρ : Radii) (T : Table n) (s r h c L : ℝ) (q : Plane) : Prop :=
  let k := s*r*c
  let l := s*r*L
  let H := h*r
  let p : Params := (-H,straighten k q)
  let R := 1+|q.1|
  let X := weightedIncrements q R (stages T.1 k l p)
  let E := weightedResidual T.1 (A05.field k l) q (-H) R
  branch T (vector (A05.datum ρ c) (r^2) (r^2*L))
      (scale s r '' stageTube k q.1 (straighten k q).2) (-s) h
      (scale s r q) (scale s r (step T k l H q)) ∧
    ‖X‖ < 1 ∧ E X = 0 ∧ ∃ J : Blocks n ≃L[ℝ] Blocks n,
      HasFDerivAt E J.toContinuousLinearMap X ∧ ‖J.symm.toContinuousLinearMap‖ ≤ 2

theorem physical_source (ρ : Radii) (T : Table n) {s r h c L δ : ℝ} (q : Plane)
    (hs : s = -1 ∨ s = 1) (hr : 0 < r) (hh : 0 ≤ h) (rows : RowBound T.1 1)
    (hk : |s*r*c| ≤ 1) (hl : |s*r*L| ≤ 1) (hz : |q.1| ≤ δ/r)
    (hw : |(straighten (s*r*c) q).2| ≤ 1/8) (small : 1*h*(r+δ) ≤ 1/64) :
    PhysicalSource ρ T s r h c L q := by
  let k := s*r*c
  let l := s*r*L
  let H := h*r
  let W := (straighten k q).2
  have baseEq : base k (-H,q.1,W) = q := (physical_abscissa T k l (-H) q).1
  have inner := weighted_branch T zero_le_one rows hl hr hh hz hk hw small
  change branch T (A05.field k l) (stageTube k q.1 W) (-1) H (base k (-H,q.1,W))
    (step T k l H q) at inner
  rw [baseEq] at inner
  have inv := selected_weighted_inverse zero_le_one rows hl hk hr hh hz
    (show |-H| ≤ h*r by rw [abs_neg,abs_of_nonneg (mul_nonneg hh hr.le)]) hw small
  dsimp only at inv
  rw [baseEq] at inv
  exact ⟨physical_branch ρ T hs hr inner,inv⟩

/-- The row, weight and small-step budgets of A06. The weight sum fixes the speed scale. -/
structure Box (T : Table n) (k l H Z : ℝ) : Prop where
  rows : RowBound T.1 1
  weights : (∑ i, |T.2.1 i|) ≤ 1
  consistent : (∑ i, T.2.1 i) = 1
  tilt : |k| ≤ 1
  parameter : |l| ≤ 1
  step_pos : 0 < H
  radius : 0 ≤ Z
  small : H * (1 + Z) ≤ 1/64

theorem twoStage_box {a k l H Z : ℝ} (ha : a ∈ Icc (1/16) (1/8)) (T : Table 2)
    (method : T = twoStage a ∨ T = inverseTable (twoStage a))
    (hk : |k| ≤ 1) (hl : |l| ≤ 1) (hH : 0 < H) (hZ : 0 ≤ Z) (small : H*(1+Z) ≤ 1/64) :
    Box T k l H Z := by
  obtain ⟨fwd,back,rows,inv,weights,_,_⟩ := twoStage_data ha
  rcases method with rfl | rfl
  · exact ⟨rows,weights.le,fwd.2.1,hk,hl,hH,hZ,small⟩
  · exact ⟨inv,weights.le,back.2.1,hk,hl,hH,hZ,small⟩

variable (b : Box T k l H Z)
include b

theorem Box.step_le : H ≤ 1/64 := by nlinarith only [b.small, mul_nonneg b.step_pos.le b.radius]

theorem Box.size_le {x : ℝ} (hx : |x| ≤ Z) : size 1 (-H) (2*x+k) ≤ 1/32 := by
  have slope : |2*x+k| ≤ 2*Z+1 := (abs_add_le ..).trans (by rw [abs_mul]; norm_num; linarith [b.tilt])
  dsimp [size]
  rw [abs_neg, abs_of_pos b.step_pos, mul_one]
  nlinarith only [b.small, mul_le_mul_of_nonneg_left slope b.step_pos.le]

theorem Box.mem_domain {x W : ℝ} (hx : |x| ≤ Z) (hW : |W| < 1/4) :
    (-H,x,W) ∈ domain 1 k := ⟨(b.size_le hx).trans_lt (by norm_num), hW⟩

theorem weighted_bound {f : Fin n → ℝ} {R : ℝ} (hR : 0 ≤ R) (hf : ∀ i, |f i| ≤ R) :
    |∑ i, T.2.1 i * f i| ≤ R := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i, |T.2.1 i| * R := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)
    _ ≤ R := by rw [← Finset.sum_mul]; simpa using mul_le_mul_of_nonneg_right b.weights hR

/-- Weighted horizontal displacement of the stages in the vertical output row. -/
def meanIncrement (T : Table n) (k l H : ℝ) (p : Plane) : ℝ :=
  ∑ i, T.2.1 i * (selected T.1 k l (-H,p)).1 i

theorem meanIncrement_le (p : Plane) : |meanIncrement T k l H p| ≤ ‖selected T.1 k l (-H,p)‖ :=
  weighted_bound b (norm_nonneg _) (fun i => (components_le _ i).1)

theorem step_graph_snd (x W : ℝ) :
    (step T k l H (source x (A05.graph k W x))).2 =
      A05.graph k W x - H * (x+k/2-l+meanIncrement T k l H (x,W)) := by
  rw [step, straighten_graph]
  simp only [out, stepOutput, Prod.snd_add, Prod.smul_snd, Prod.snd_sum, smul_eq_mul]
  have sumEq : (∑ i, T.2.1 i * (A05.field k l (stages T.1 k l (-H,x,W) i)).2) =
      x+k/2-l+meanIncrement T k l H (x,W) := by
    unfold meanIncrement
    rw [← one_mul (x+k/2-l), ← b.consistent, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [A05.field, stages, affine]
    ring
  rw [sumEq]
  change A05.graph k W x + -H * _ = _
  ring

/-- The error in the frozen fast speed is the weighted mean of the stage terms uᵢ²-vᵢ. -/
theorem rate_error {x W R : ℝ} (bound : ‖selected T.1 k l (-H,x,W)‖ ≤ R) :
    |rate T k l (-H) (x,W) - (1/2-W)| ≤ R^2 + R := by
  let X := selected T.1 k l (-H,x,W)
  have hR := (norm_nonneg _).trans bound
  have comp (i : Fin n) : |(X.1 i)^2 - X.2 i| ≤ R^2 + R := by
    obtain ⟨hu,hv⟩ := components_le X i
    have sqb := mul_self_le_mul_self (abs_nonneg _) (hu.trans bound)
    rw [← sq, sq_abs, ← sq] at sqb
    exact (abs_sub ..).trans (add_le_add (by rwa [abs_of_nonneg (sq_nonneg _)] :
      |(X.1 i)^2| ≤ R^2) (hv.trans bound))
  have hsum : rate T k l (-H) (x,W) - (1/2-W) = ∑ i, T.2.1 i * ((X.1 i)^2-X.2 i) := by
    unfold rate excess
    rw [← one_mul (1/2-W), ← b.consistent, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [X]
    ring
  rw [hsum]
  exact weighted_bound b (add_nonneg (sq_nonneg R) hR) comp

theorem speed {x W : ℝ} (hx : |x| ≤ Z) (hW : |W| ≤ 1/8) :
    1/4 ≤ rate T k l (-H) (x,W) ∧ rate T k l (-H) (x,W) ≤ 3/4 := by
  have hp := b.mem_domain hx (hW.trans_lt (by norm_num))
  have hs := (selected_spec zero_le_one b.rows b.parameter hp).1
  have bound : ‖selected T.1 k l (-H,x,W)‖ ≤ 3/32 := by linarith [b.size_le hx]
  have err := abs_le.mp (rate_error b bound)
  constructor <;> linarith [err.1, err.2, (abs_le.mp hW).1, (abs_le.mp hW).2]

theorem step_smooth {q : Plane} (hp : (-H,straighten k q) ∈ domain 1 k) :
    ContDiffAt ℝ ω (step T k l H) q ∧ ContDiffAt ℝ ω (physicalRate T k l (-H)) q := by
  have chart : ContDiff ℝ ω (straighten k) := by unfold straighten A05.graph; fun_prop
  have par : ContDiffAt ℝ ω (fun v : Plane => (-H,straighten k v)) q :=
    contDiffAt_const.prodMk chart.contDiffAt
  have S := (stages_analytic zero_le_one b.rows b.parameter hp).comp q par
  constructor
  · unfold step out stepOutput A05.field base A05.graph
    fun_prop (disch := assumption)
  · exact (rate_smooth T zero_le_one b.rows b.parameter hp).comp q chart.contDiffAt

/-- Projected output on a fixed translate of the reference parabola. -/
def projection (T : Table n) (k l H W x : ℝ) := x - H * rate T k l (-H) (x,W)

omit b in
theorem step_graph_fst (T : Table n) (k l H W x : ℝ) :
    (step T k l H (source x (A05.graph k W x))).1 = projection T k l H W x := by
  rw [step, straighten_graph, output_abscissa]
  simp only [projection, neg_mul, sub_eq_add_neg]

theorem projection_strictMono {W : ℝ} (hW : |W| ≤ 1/8) :
    StrictMonoOn (projection T k l H W) (Icc (-Z) Z) := by
  intro x hx y hy hxy
  have atNode {z : ℝ} (hz : z ∈ Icc (-Z) Z) := b.mem_domain (abs_le.mpr hz) (hW.trans_lt (by norm_num))
  have lip := rate_source_bound T zero_le_one b.rows b.weights b.parameter (atNode hx) (atNode hy)
  simp only [sub_self, abs_zero, mul_zero, zero_add, abs_neg, abs_of_pos b.step_pos,
    one_mul, mul_one, abs_of_pos (sub_pos.mpr hxy)] at lip
  have delta := mul_le_mul_of_nonneg_left ((le_abs_self _).trans lip) b.step_pos.le
  have coeff : 36*H^2 < 1 := by
    have := mul_self_le_mul_self b.step_pos.le b.step_le
    nlinarith only [this]
  unfold projection
  nlinarith only [delta, mul_pos (sub_pos.mpr coeff) (sub_pos.mpr hxy)]

/-- Existence and uniqueness on the box require room for the outward bracket [t,t+H]. -/
theorem comparison_preimage {W t : ℝ} (hW : |W| ≤ 1/8) (left : -Z ≤ t) (right : t+H ≤ Z) :
    ∃ x ∈ Icc t (t+H), projection T k l H W x = t ∧
      ∀ y ∈ Icc (-Z) Z, projection T k l H W y = t → y = x := by
  have ends : t ≤ t+H := by linarith [b.step_pos]
  have box {x : ℝ} (hx : x ∈ Icc t (t+H)) : x ∈ Icc (-Z) Z := ⟨left.trans hx.1,hx.2.trans right⟩
  have cont : ContinuousOn (projection T k l H W) (Icc t (t+H)) := by
    intro x hx
    have hr := (rate_smooth T zero_le_one b.rows b.parameter
      (b.mem_domain (abs_le.mpr (box hx)) (hW.trans_lt (by norm_num)))).continuousAt
    exact (continuousAt_id.sub (continuousAt_const.mul
      (hr.comp (f := fun z : ℝ => (z,W)) (continuousAt_id.prodMk continuousAt_const)))).continuousWithinAt
  have lo := (speed b (abs_le.mpr (box (left_mem_Icc.mpr ends))) hW).1
  have hi := (speed b (abs_le.mpr (box (right_mem_Icc.mpr ends))) hW).2
  have hit : t ∈ Icc (projection T k l H W t) (projection T k l H W (t+H)) := by
    unfold projection
    constructor <;> nlinarith only [b.step_pos, mul_le_mul_of_nonneg_left lo b.step_pos.le,
      mul_le_mul_of_nonneg_left hi b.step_pos.le]
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc ends cont hit
  exact ⟨x,hx,eq,fun y hy ey => (projection_strictMono b hW).injOn hy (box hx) (ey.trans eq.symm)⟩

/-- A06 contains the physical segment in its open analytic domain. A compact segment has
an open convex thickening there, including when its ends coincide. -/
theorem chord_c1 {ξ ζ u v : ℝ} (hx : |ξ| ≤ Z) (hy : |ζ| ≤ Z)
    (hu : |u| ≤ 1/8) (hv : |v| ≤ 1/8) (span : |ζ-ξ| ≤ 1/2) :
    let x := source ξ (A05.graph k u ξ)
    let y := source ζ (A05.graph k v ζ)
    ∃ D : Set Plane, x ∈ D ∧ y ∈ D ∧ CommonTarget.C1Cell
      (physicalRate T k l (-H)) (height T k l H) (A05.graph k u) D univ := by
  let x := source ξ (A05.graph k u ξ)
  let y := source ζ (A05.graph k v ζ)
  let U := (fun q : Plane => (-H,straighten k q)) ⁻¹' domain 1 k
  have op : IsOpen U := (domain_open 1 k).preimage (by dsimp [straighten,A05.graph]; fun_prop)
  have hc : Continuous (CommonTarget.segmentPoint x y) := by unfold CommonTarget.segmentPoint; fun_prop
  have seg : segment ℝ x y = CommonTarget.segmentPoint x y '' Icc 0 1 := segment_eq_image' ..
  have compact : IsCompact (segment ℝ x y) := seg ▸ isCompact_Icc.image hc
  have sub : segment ℝ x y ⊆ U := by
    rw [seg]
    rintro q ⟨s,hs,rfl⟩
    obtain ⟨hz,hW⟩ := short_chord (k := k) hx hy hu hv span hs
    exact b.mem_domain hz (hW.trans_lt (by norm_num))
  obtain ⟨d,hd,hD⟩ := compact.exists_thickening_subset_open op sub
  have inside := Metric.self_subset_thickening hd (segment ℝ x y)
  refine ⟨_, inside (left_mem_segment ..), inside (right_mem_segment ..),
    Metric.isOpen_thickening, (convex_segment x y).thickening d, isOpen_univ, convex_univ, ?_, ?_, ?_⟩
  · intro q hq
    exact ((step_smooth b (hD hq)).2.of_le (by decide)).contDiffWithinAt
  · intro q hq
    exact ((step_smooth b (hD hq)).1.snd.of_le (by decide)).contDiffWithinAt
  · unfold A05.graph
    fun_prop

theorem aligned_span {ξ ζ u v : ℝ} (hx : |ξ| ≤ Z) (hy : |ζ| ≤ Z)
    (hu : |u| ≤ 1/8) (hv : |v| ≤ 1/8)
    (same : projection T k l H u ξ = projection T k l H v ζ) : |ζ-ξ| ≤ H/2 := by
  obtain ⟨a₁,a₂⟩ := speed b hy hv
  obtain ⟨c₁,c₂⟩ := speed b hx hu
  unfold projection at same
  rw [abs_le]
  constructor <;> linarith only [same, mul_le_mul_of_nonneg_left a₁ b.step_pos.le,
    mul_le_mul_of_nonneg_left a₂ b.step_pos.le, mul_le_mul_of_nonneg_left c₁ b.step_pos.le,
    mul_le_mul_of_nonneg_left c₂ b.step_pos.le]

/-- Actual endpoint equations are the only dynamical inputs here. In particular the caller
supplies neither derivative averages nor regularity of an ambient convex tube. -/
theorem cell_of_step {w : ℝ → ℝ} {u : ℝ} {z ξ : ℕ → ℝ} {i : ℕ}
    (hx : |ξ (i+1)| ≤ Z) (hy : |z (i+1)| ≤ Z) (hu : |u| ≤ 1/8)
    (hv : |w (z (i+1)) - A05.graph k 0 (z (i+1))| ≤ 1/8)
    (numerical : step T k l H (source (z (i+1)) (w (z (i+1)))) = source (z i) (w (z i)))
    (comparison : (step T k l H (source (ξ (i+1)) (A05.graph k u (ξ (i+1))))).1 = z i) :
    (schedule T k l H w u z ξ).Cell i := by
  let v := w (z (i+1)) - A05.graph k 0 (z (i+1))
  have onGraph : A05.graph k v (z (i+1)) = w (z (i+1)) := by dsimp [v,A05.graph]; ring
  have projected := congrArg Prod.fst numerical
  rw [← onGraph, step_graph_fst] at projected
  have comp := comparison
  rw [step_graph_fst] at comp
  have span := (aligned_span b hx hy hu hv (comp.trans projected.symm)).trans
    (show H/2 ≤ 1/2 by linarith [b.step_le])
  obtain ⟨D,h₁,h₂,c₁⟩ := chord_c1 b hx hy hu hv span
  obtain ⟨_,_,d₁,d₂⟩ := chord_denominators T b.rows b.weights b.parameter b.tilt b.step_pos.le
    hx hy b.small hu hv span
  rw [onGraph] at h₂ d₁ d₂
  have sec := CommonTarget.secantData_of_c1 (w := w) c₁ (mem_univ _) (mem_univ _) h₁ h₂
  rw [← target_eq_step] at numerical comparison
  exact ⟨numerical, comparison, CommonTarget.common_target_cell sec
    ⟨congrArg Prod.fst numerical, comparison⟩ (congrArg Prod.snd numerical).symm
    (ne_of_gt (lt_of_lt_of_le (by norm_num) d₁)) (ne_of_gt (lt_of_lt_of_le (by norm_num) d₂))⟩

end
end RKPilot.SmallStep.CoupledTransport
