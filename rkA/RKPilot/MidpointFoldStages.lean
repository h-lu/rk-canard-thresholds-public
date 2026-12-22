module
public import RKPilot.CanonicalInteriorCell
public import RKPilot.FoldNormal
public import RKPilot.Enclosure

/-! Implicit midpoint on a polynomial subfamily of the normalized fold.
In oriented inner coordinates the signed step is `-H`. All stage equations
below are in affine coordinates. -/
@[expose] public section
namespace RKPilot.SmallStep.A05
open Set RKPilot.Enclosure LeanCert.Core
noncomputable section

def table : Table 1 := (A04.midpointTableau, A04.midpointWeights, fun _ => 1/2)

theorem midpoint_data : orderTwo table ∧ inverseTable table = table ∧
    (Cubic.alpha table - Cubic.beta table) / 2 = -(1/16 : ℝ) := by
  delta orderTwo
  norm_num [table, inverseTable, Cubic.alpha, Cubic.beta, A04.midpointTableau,
    A04.midpointWeights, Fin.sum_univ_one]
  rfl

/-- The only nonzero jet entries are the fast `x ε` and slow `ε` coefficients. -/
def datum (ρ : Radii) (c : ℝ) : Data ρ :=
  (![0, 0, c, 0, 0, 0, c/2], 0, 0)

theorem datum_vector (ρ : Radii) (c ε lam : ℝ) (p : Plane) :
    vector (datum ρ c) ε lam p =
      (p.1^2 - p.2 + c*p.1*ε, ε*(p.1-lam+c/2*ε)) := by
  delta vector parts extend
  simp [datum]

theorem normalized_family (ρ : Radii) : normalized (datum ρ '' Icc (-1) 1) := by
  have hcont : Continuous (datum ρ) := by
    unfold datum
    fun_prop
  have rem0 (n : ℕ) : remainder (ρ := ρ) 0 n := by
    have e0 : extend (ρ := ρ) 0 = 0 := by funext v; delta extend; simp
    delta remainder
    simp [e0]
    exact analyticOnNhd_const
  refine ⟨⟨_, 0, by norm_num, rfl⟩, isCompact_Icc.image hcont, ⟨1, by norm_num, ?_⟩, ?_⟩
  · rintro _ ⟨c, _, rfl⟩
    norm_num [datum]
  · rintro _ ⟨c, _, rfl⟩
    exact ⟨rem0 4, rem0 3⟩

theorem datum_center (ρ : Radii) (c : ℝ) : center (datum ρ c) = 0 := by
  delta center
  simp [datum]
  ring

def I : Set ℝ := Ioo (-1/4) (1/4)
def tube : Set Plane := I ×ˢ Ioo (-3/4) (-1/4)

theorem tube_open : IsOpen tube := isOpen_Ioo.prod isOpen_Ioo
theorem tube_convex : Convex ℝ tube := (convex_Ioo ..).prod (convex_Ioo ..)

/-- Bounds in the oriented coordinates, including the zero-step face. -/
structure Box (H k l : ℝ) : Prop where
  step : H ∈ box 0 (1/16)
  tilt : k ∈ box (-1/8) (1/8)
  offset : l ∈ box (-1/8) (1/8)

/-- For wing sign `s`, the inner parameters are `k=s*r*c` and `l=s*r*L`. -/
theorem parameter_box {s r h c L : ℝ} (hs : s = -1 ∨ s = 1)
    (hr : r ∈ Icc 0 (1/8)) (hh : h ∈ Icc 0 (1/2))
    (hc : c ∈ Icc (-1) 1) (hL : L ∈ Icc (-1) 1) :
    Box (h*r) (s*r*c) (s*r*L) := by
  have br : r ∈ box 0 (1/8) := by simpa [box, IntervalRat.mem_def] using hr
  have bh : h ∈ box 0 (1/2) := by simpa [box, IntervalRat.mem_def] using hh
  have bc : c ∈ box (-1) 1 := by simpa [box, IntervalRat.mem_def] using hc
  have bL : L ∈ box (-1) 1 := by simpa [box, IntervalRat.mem_def] using hL
  have bs : s ∈ box (-1) 1 := by rcases hs with rfl | rfl <;> norm_num [box, IntervalRat.mem_def]
  constructor <;> apply contains <;> first | rk_enclose | decide +kernel

def field (k l : ℝ) (p : Plane) : Plane := (p.1^2 + k*p.1 - p.2, p.1 + k/2 - l)

/- The abscissa S of the midpoint satisfies b S + H S²/2 = m. -/
def b (H k : ℝ) : ℝ := 1 + H*k/2 + H*H/4
def m (H k l : ℝ) (p : Plane) : ℝ := p.1 + H/2*p.2 - H*H/4*(k/2-l)
def disc (H k l : ℝ) (p : Plane) : ℝ := b H k ^ 2 + 2*H*m H k l p
def root (H k l : ℝ) (p : Plane) : ℝ := Real.sqrt (disc H k l p)

/-- Rationalizing the small root keeps the formula regular at zero step. -/
def stageX (H k l : ℝ) (p : Plane) : ℝ := 2*m H k l p / (b H k + root H k l p)
def stage (H k l : ℝ) (p : Plane) : Plane :=
  (stageX H k l p, p.2 - H/2*(stageX H k l p + k/2-l))
def rate (H k l : ℝ) (p : Plane) : ℝ := (field k l (stage H k l p)).1
def height (H k l : ℝ) (p : Plane) : ℝ := p.2 - H*(field k l (stage H k l p)).2

private theorem tube_boxes {p : Plane} (hp : p ∈ tube) :
    p.1 ∈ box (-1/4) (1/4) ∧ p.2 ∈ box (-3/4) (-1/4) := by
  obtain ⟨⟨hz, hz'⟩, ⟨hy, hy'⟩⟩ := hp
  exact ⟨by norm_num [box, IntervalRat.mem_def]; exact ⟨by linarith, hz'.le⟩,
    by norm_num [box, IntervalRat.mem_def]; exact ⟨by linarith, by linarith⟩⟩

private theorem quadratic_bounds {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube) :
    b H k ∈ box (99/100) (101/100) ∧ m H k l p ∈ box (-7/25) (7/25) := by
  obtain ⟨hH,hk,hl⟩ := a
  obtain ⟨hz,hy⟩ := tube_boxes hp
  constructor <;> dsimp only [b, m] <;> apply contains <;> first | rk_enclose | decide +kernel

theorem root_bounds {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube) :
    root H k l p ∈ box (9/10) (11/10) := by
  obtain ⟨hb,hm⟩ := quadratic_bounds a hp
  have hH := a.step
  have hd : disc H k l p ∈ box (9/10) (11/10) := by
    unfold disc
    rw [sq]
    apply contains <;> first | rk_enclose | decide +kernel
  norm_num [box, IntervalRat.mem_def] at hd ⊢
  have hdpos : 0 ≤ disc H k l p := by linarith [hd.1]
  unfold root
  have hs := Real.sq_sqrt hdpos
  have hn := Real.sqrt_nonneg (disc H k l p)
  constructor <;> nlinarith [hd.1, hd.2]

theorem root_pos {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube) :
    0 < root H k l p := lt_of_lt_of_le (by norm_num [box]) (root_bounds a hp).1

private theorem divisor_pos {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube) :
    0 < b H k + root H k l p :=
  add_pos (lt_of_lt_of_le (by norm_num [box]) (quadratic_bounds a hp).1.1) (root_pos a hp)

theorem stage_bounds {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube) :
    stageX H k l p ∈ box (-1/3) (1/3) := by
  obtain ⟨hb,hm⟩ := quadratic_bounds a hp
  have hs := root_bounds a hp
  unfold stageX
  apply contains <;> first | rk_enclose | decide +kernel

theorem rate_bounds {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube) :
    rate H k l p ∈ box (1/16) 1 := by
  have hS := stage_bounds a hp
  obtain ⟨_,hy⟩ := tube_boxes hp
  obtain ⟨hH,hk,hl⟩ := a
  change stageX H k l p ^ 2 + k * stageX H k l p -
    (p.2 - H/2*(stageX H k l p+k/2-l)) ∈ _
  rw [sq]
  apply contains <;> first | rk_enclose | decide +kernel

theorem stage_jacobian {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube) :
    b H k + H*stageX H k l p = root H k l p := by
  have hd := Real.sqrt_pos.mp (root_pos a hp)
  have hs : root H k l p ^ 2 = b H k ^ 2 + 2*H*m H k l p := Real.sq_sqrt hd.le
  unfold stageX
  field_simp [(divisor_pos a hp).ne']
  nlinarith only [hs]

theorem stage_quadratic {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube) :
    b H k * stageX H k l p + H/2 * stageX H k l p ^ 2 = m H k l p := by
  have he : stageX H k l p * (b H k + root H k l p) = 2*m H k l p :=
    div_mul_cancel₀ _ (divisor_pos a hp).ne'
  rw [← stage_jacobian a hp] at he
  linarith only [he]

/-- The positive-Jacobian root is unique throughout the tube, including H = 0. -/
theorem stageX_unique {H k l x : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube)
    (eqn : b H k*x + H/2*x^2 = m H k l p) (pos : 0 < b H k + H*x) :
    x = stageX H k l p := by
  have hp' : 0 < b H k + H*stageX H k l p := (stage_jacobian a hp).trans_gt (root_pos a hp)
  have hprod : (x-stageX H k l p)*((b H k+H*x)+(b H k+H*stageX H k l p)) = 0 := by
    linear_combination 2*eqn - 2*stage_quadratic a hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (add_pos pos hp').ne')

@[simp] theorem stage_zero (k l : ℝ) (p : Plane) : stage 0 k l p = p := by
  ext <;> norm_num [stage, stageX, root, disc, b, m]

theorem stage_analytic_step {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube) :
    AnalyticAt ℝ (fun t => stage t k l p) H := by
  apply ContDiffAt.analyticAt
  have hd : disc H k l p ≠ 0 := (Real.sqrt_pos.mp (root_pos a hp)).ne'
  have den := (divisor_pos a hp).ne'
  unfold stage stageX
  fun_prop (disch := assumption) [root, disc, b, m]

theorem stage_continuous_step {k l : ℝ} (hk : k ∈ box (-1/8) (1/8))
    (hl : l ∈ box (-1/8) (1/8)) {p : Plane} (hp : p ∈ tube) :
    ContinuousOn (fun H => stage H k l p) (Icc 0 (1/16)) := by
  intro H hH
  have a : Box H k l := ⟨by simpa [box, IntervalRat.mem_def] using hH, hk, hl⟩
  exact (stage_analytic_step a hp).continuousAt.continuousWithinAt

theorem stage_c1 {H k l : ℝ} (a : Box H k l) : ContDiffOn ℝ 1 (stage H k l) tube := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hd : disc H k l p ≠ 0 := (Real.sqrt_pos.mp (root_pos a hp)).ne'
  have den := (divisor_pos a hp).ne'
  unfold stage stageX
  fun_prop (disch := assumption) [root, disc, b, m]

theorem stage_horizontal {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube) :
    stageX H k l p = p.1 - H/2*rate H k l p := by
  have hq := stage_quadratic a hp
  unfold b m at hq
  change stageX H k l p = p.1 - H/2*(stageX H k l p ^ 2 + k*stageX H k l p -
    (p.2 - H/2*(stageX H k l p + k/2-l)))
  linear_combination hq

/-- Both signed wings use midpoint, which is its own adjoint. -/
theorem oriented_stages {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube) :
    Stages A04.midpointTableau (field k l) (-H) p (fun _ => stage H k l p) := by
  intro i
  simp only [A04.midpointTableau, Fin.sum_univ_one]
  apply Prod.ext
  · change stageX H k l p = p.1 + -H*(1/2*rate H k l p)
    rw [stage_horizontal a hp]
    ring
  · change p.2 - H/2*(stageX H k l p+k/2-l) = p.2 + -H*(1/2*(stageX H k l p+k/2-l))
    ring

theorem stages_unique {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube)
    {S : Fin 1 → Plane} (hS : Stages A04.midpointTableau (field k l) (-H) p S)
    (hx : (S 0).1 ∈ box (-1/2) (1/2)) : S = fun _ => stage H k l p := by
  have row := hS 0
  simp only [A04.midpointTableau, Fin.sum_univ_one] at row
  have xrow := congrArg Prod.fst row
  have yrow := congrArg Prod.snd row
  change (S 0).1 = p.1 + -H*(1/2*((S 0).1^2+k*(S 0).1-(S 0).2)) at xrow
  change (S 0).2 = p.2 + -H*(1/2*((S 0).1+k/2-l)) at yrow
  have hb := (quadratic_bounds a hp).1
  have hH := a.step
  have hj : b H k+H*(S 0).1 ∈ box (9/10) (11/10) := by
    apply contains
    · rk_enclose
    · decide +kernel
  have hX : (S 0).1 = stageX H k l p := by
    apply stageX_unique a hp _ (lt_of_lt_of_le (by norm_num [box]) hj.1)
    unfold b m
    rw [yrow] at xrow
    linear_combination xrow
  funext i
  rw [Fin.eq_zero i]
  apply Prod.ext hX
  change (S 0).2 = p.2-H/2*(stageX H k l p+k/2-l)
  rw [← hX, yrow]
  ring

theorem oriented_output (H k l : ℝ) (p : Plane) :
    stepOutput A04.midpointWeights (field k l) (-H) p (fun _ => stage H k l p) =
      CommonTarget.targetMap H (rate H k l) (height H k l) p := by
  simp only [stepOutput, A04.midpointWeights, Fin.sum_univ_one, one_smul]
  ext <;> simp [CommonTarget.targetMap, rate, height, sub_eq_add_neg]

def stageTube : Set Plane := Ioo (-1/2) (1/2) ×ˢ Ioo (-1) 0

private theorem stage_mem {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube) :
    stage H k l p ∈ stageTube := by
  have hS := stage_bounds a hp
  obtain ⟨_,hy⟩ := tube_boxes hp
  obtain ⟨hH,hk,hl⟩ := a
  have hU : (stage H k l p).2 ∈ box (-4/5) (-1/5) := by
    change p.2-H/2*(stageX H k l p+k/2-l) ∈ _
    apply contains
    · rk_enclose
    · decide +kernel
  change stageX H k l p ∈ Ioo (-1/2) (1/2) ∧ (stage H k l p).2 ∈ Ioo (-1) 0
  norm_num [box, IntervalRat.mem_def] at hS hU
  exact ⟨⟨by linarith [hS.1], by linarith [hS.2]⟩, ⟨by linarith [hU.1], by linarith [hU.2]⟩⟩

/-- The project's zero-step continuation predicate, with local uniqueness
among all nearby stage tuples at each intermediate step. -/
theorem selected_branch {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube) :
    branch table (field k l) stageTube (-1) H p
      (CommonTarget.targetMap H (rate H k l) (height H k l) p) := by
  have hH : H ≤ 1/16 := by simpa [box] using a.step.2
  refine ⟨fun τ _ => stage τ k l p, continuousOn_pi.mpr (fun _ =>
    (stage_continuous_step a.tilt a.offset hp).mono (Icc_subset_Icc_right hH)), by simp, ?_, ?_⟩
  · intro τ hτ
    have aτ : Box τ k l := ⟨by norm_num [box, IntervalRat.mem_def]; exact ⟨hτ.1, hτ.2.trans hH⟩,
      a.tilt, a.offset⟩
    have hm := stage_mem aτ hp
    refine ⟨by simpa [table] using oriented_stages aτ hp, fun _ => hm, ?_⟩
    have ho : IsOpen ((fun S : Fin 1 → Plane => S 0) ⁻¹' stageTube) :=
      (isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_apply 0)
    filter_upwards [ho.mem_nhds (show (fun _ : Fin 1 => stage τ k l p) ∈ _ from hm)] with S hS row
    have ha := (show S 0 ∈ stageTube from hS).1
    apply stages_unique aτ hp (by simpa [table] using row)
    norm_num [box, IntervalRat.mem_def]
    exact ⟨by linarith [ha.1], ha.2.le⟩
  · simpa only [neg_one_mul, table] using (oriented_output H k l p).symm

/-- At the output, the same stage solves the reverse row and recovers the
input, by the project's complementary-tableau endpoint identity. -/
theorem reverse_at_output {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube) :
    let q := CommonTarget.targetMap H (rate H k l) (height H k l) p
    let S := fun _ : Fin 1 => stage H k l p
    Stages A04.midpointTableau (field k l) H q S ∧
      stepOutput A04.midpointWeights (field k l) H q S = p := by
  have rows := Physical.inverse_stages (w := A04.midpointWeights) (oriented_stages a hp)
  have out := Physical.inverse_output A04.midpointWeights (field k l) (-H) p (fun _ : Fin 1 => stage H k l p)
  rw [oriented_output, neg_neg] at rows out
  have adj : (fun i j => A04.midpointWeights j - A04.midpointTableau i j) = A04.midpointTableau :=
    congrArg (fun T : Table 1 => T.1) midpoint_data.2.1
  exact ⟨adj ▸ rows, out⟩

def physicalPoint (s r : ℝ) (p : Plane) : Plane := (s*r*p.1, r^2*p.2)

/-- Evaluation of the actual normalized field after the signed linear scaling. -/
private theorem physical_field (ρ : Radii) (s r c L : ℝ) (hs : s^2=1) (p : Plane) :
    vector (datum ρ c) (r^2) (r^2*L) (physicalPoint s r p) =
      (r^2*(field (s*r*c) (s*r*L) p).1, s*r^3*(field (s*r*c) (s*r*L) p).2) := by
  rw [datum_vector]
  ext <;> dsimp [physicalPoint, field] <;> ring_nf <;> rw [hs] <;> ring

/-- The divided map, including its vertical output, comes from RK on the
original polynomial field with physical step `-s*h` and `H=h*r`. -/
theorem physical_step (ρ : Radii) {s r h c L : ℝ} (hs : s = -1 ∨ s = 1)
    (hr : r ∈ Icc 0 (1/8)) (hh : h ∈ Icc 0 (1/2))
    (hc : c ∈ Icc (-1) 1) (hL : L ∈ Icc (-1) 1) {p : Plane} (hp : p ∈ tube) :
    let H := h*r
    let k := s*r*c
    let l := s*r*L
    let S := fun _ : Fin 1 => physicalPoint s r (stage H k l p)
    let F := vector (datum ρ c) (r^2) (r^2*L)
    Stages A04.midpointTableau F (-s*h) (physicalPoint s r p) S ∧
      stepOutput A04.midpointWeights F (-s*h) (physicalPoint s r p) S =
        physicalPoint s r (CommonTarget.targetMap H (rate H k l) (height H k l) p) := by
  dsimp only
  have hs2 : s^2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hrow := oriented_stages (parameter_box hs hr hh hc hL) hp (0 : Fin 1)
  have hout := oriented_output (h*r) (s*r*c) (s*r*L) p
  simp only [stepOutput, A04.midpointTableau, A04.midpointWeights, Fin.sum_univ_one, one_smul]
    at hrow hout ⊢
  constructor
  · intro i
    simp only [A04.midpointTableau, Fin.sum_univ_one, physical_field ρ s r c L hs2]
    conv_lhs => rw [hrow]
    apply Prod.ext <;> simp [physicalPoint] <;> ring_nf
    rw [hs2]
    ring
  · rw [← hout, physical_field ρ s r c L hs2]
    apply Prod.ext <;> simp [physicalPoint] <;> ring_nf
    rw [hs2]
    ring

end
end RKPilot.SmallStep.A05
