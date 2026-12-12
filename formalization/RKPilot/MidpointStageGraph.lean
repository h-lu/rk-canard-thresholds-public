module
public import RKPilot.StoppedFoldChain
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A target-aligned graph transform for the A05 implicit midpoint step.
The graph variable is the deficit of the fast rate at the actual midpoint stage.
At a common node the preceding and following midpoint equations have opposite
linear terms and the same quadratic term. -/
@[expose] public section
namespace RKPilot.SmallStep.MidpointGraph
open MeasureTheory Set A06 CoupledTransport BoundedContinuousFunction
open scoped BoundedContinuousFunction NNReal ContDiff Topology
noncomputable section

/-- The two endpoint charts for a stage deficit, after adding H²/16 to W.
The sign of H distinguishes the endpoints. -/
def chart (H a e : ℝ) := (1+H*a)*e + H^2*e^2/4

private structure Strip (H b l : ℝ) (a : ℝ → ℝ) : Prop where
  step : 0 < H
  step_le : H ≤ 1/64
  slope : 0 < b
  slope_le : b ≤ 1/16
  gap : ∀ t, 8*b ≤ a t
  size : ∀ t, H*a t ≤ 1/16
  force : |l| ≤ 16*b*b^2
  spatial : LipschitzWith 1 a

variable {H b l : ℝ} {a : ℝ → ℝ}

private theorem chart_diff (H a x y : ℝ) :
    chart H a x - chart H a y = (1+H*a+H^2*(x+y)/4)*(x-y) := by unfold chart; ring

private theorem Strip.small (s : Strip H b l a) : H*b ≤ 1/16 :=
  (mul_le_mul_of_nonneg_right (s.step_le.trans (by norm_num : (1:ℝ)/64 ≤ 1)) s.slope.le).trans
    (by simpa using s.slope_le)

private theorem Strip.quadratic (s : Strip H b l a) {x y : ℝ}
    (hx : |x| ≤ b^2) (hy : |y| ≤ b^2) : |H^2*(x+y)/4| ≤ H*b := by
  have sum := (abs_add_le x y).trans (add_le_add hx hy)
  rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg H),show |(4:ℝ)|=4 by norm_num]
  have small := mul_le_mul_of_nonneg_left s.small (mul_nonneg s.step.le s.slope.le)
  nlinarith only [mul_le_mul_of_nonneg_left sum (sq_nonneg H),small,mul_nonneg s.step.le s.slope.le]

private theorem Strip.factors (s : Strip H b l a) (t : ℝ) {x y : ℝ}
    (hx : |x| ≤ b^2) (hy : |y| ≤ b^2) :
    1 ≤ 1+H*a t+H^2*(x+y)/4 ∧
    |1-H*a t+H^2*(x+y)/4| ≤ 1-4*H*b := by
  obtain ⟨lo,hi⟩ := abs_le.mp (s.quadratic hx hy)
  have g := mul_le_mul_of_nonneg_left (s.gap t) s.step.le
  have hb := mul_nonneg s.step.le s.slope.le
  constructor
  · linarith
  · rw [abs_of_nonneg (by linarith only [lo,s.size t,s.small])]
    linarith

/-- Scalar inversion in the strip at the new target. -/
private theorem Strip.solve (s : Strip H b l a) (t e : ℝ) (he : |e| ≤ b^2) :
    ∃ d, |d| ≤ b^2 ∧ chart H (a t) d = chart (-H) (a t) e + H*l := by
  let R := b^2
  have ends : -R ≤ R := by dsimp [R]; linarith only [sq_nonneg b]
  have negR : |-R| ≤ b^2 := by simp [R,abs_of_nonneg (sq_nonneg b)]
  have posR : |R| ≤ b^2 := by simp [R,abs_of_nonneg (sq_nonneg b)]
  have mono {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) (order : x ≤ y) :
      chart (-H) (a t) x ≤ chart (-H) (a t) y := by
    have lower := (abs_le.mp (s.quadratic hy hx)).1
    have pos : 0 ≤ 1+(-H)*a t+(-H)^2*(y+x)/4 := by
      rw [neg_sq]; linarith only [s.size t,lower,s.small]
    exact sub_nonneg.mp ((chart_diff (-H) (a t) y x).symm ▸ mul_nonneg pos (sub_nonneg.mpr order))
  have bd := abs_le.mp he
  have hl := abs_le.mp s.force
  have g := mul_le_mul_of_nonneg_right (s.gap t) (sq_nonneg b)
  have f1 : -(2*a t*R) ≤ l := by dsimp [R]; linarith only [g,hl.1]
  have f2 : l ≤ 2*a t*R := by dsimp [R]; linarith only [g,hl.2]
  have br : chart (-H) (a t) e + H*l ∈ Icc (chart H (a t) (-R)) (chart H (a t) R) := by
    constructor
    · have m := mono negR he bd.1
      unfold chart at m ⊢
      linarith only [m,mul_le_mul_of_nonneg_left f1 s.step.le]
    · have m := mono he posR bd.2
      unfold chart at m ⊢
      linarith only [m,mul_le_mul_of_nonneg_left f2 s.step.le]
  obtain ⟨d,hd,eq⟩ := intermediate_value_Icc ends
    (show ContinuousOn (chart H (a t)) _ by unfold chart; fun_prop) br
  exact ⟨d,abs_le.mpr hd,eq⟩

/-- Comparing two inversions keeps the true loss from re-evaluating the damping
at a different target. In particular this term vanishes for a common target. -/
private theorem Strip.secant (s : Strip H b l a) {t u e f d g : ℝ}
    (he : |e| ≤ b^2) (hf : |f| ≤ b^2) (hd : |d| ≤ b^2) (hg : |g| ≤ b^2)
    (et : chart H (a t) d = chart (-H) (a t) e + H*l)
    (eu : chart H (a u) g = chart (-H) (a u) f + H*l) :
    |d-g| ≤ (1-4*H*b)*|e-f| + 2*H*b^2*|t-u| := by
  have eq : (1+H*a t+H^2*(d+g)/4)*(d-g) =
      (1-H*a t+H^2*(e+f)/4)*(e-f) - H*(a t-a u)*(f+g) := by
    unfold chart at et eu
    linarith only [et,eu]
  have lhs := mul_le_mul_of_nonneg_right (s.factors t hd hg).1 (abs_nonneg (d-g))
  rw [one_mul,← abs_of_nonneg (by linarith only [(s.factors t hd hg).1] :
    0 ≤ 1+H*a t+H^2*(d+g)/4),← abs_mul,eq] at lhs
  apply lhs.trans ((abs_sub ..).trans _)
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos s.step]
  have lip : |a t-a u| ≤ |t-u| := by simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using s.spatial.dist_le_mul t u
  have sum := (abs_add_le f g).trans (add_le_add hf hg)
  apply add_le_add (mul_le_mul_of_nonneg_right (s.factors t he hf).2 (abs_nonneg _))
  calc
    _ ≤ (H*|t-u|)*(b^2+b^2) := mul_le_mul (mul_le_mul_of_nonneg_left lip s.step.le) sum
      (abs_nonneg _) (mul_nonneg s.step.le (abs_nonneg _))
    _ = _ := by ring

private def graphs (b : ℝ) : Set (ℝ →ᵇ ℝ) :=
  {f | (∀ x, |f x| ≤ b^2) ∧ ∀ x y, |f x-f y| ≤ b*|x-y|}

private theorem graphs_closed (b : ℝ) : IsClosed (graphs b) := by
  have ev (x : ℝ) := (BoundedContinuousFunction.lipschitz_eval_const (β := ℝ) x).continuous
  have allClosed {P : ℝ → (ℝ →ᵇ ℝ) → Prop} (hc : ∀ x, IsClosed {f | P x f}) :
      IsClosed {f | ∀ x, P x f} := by rw [ofPred_forall]; exact isClosed_iInter hc
  change IsClosed ({f : ℝ →ᵇ ℝ | ∀ x, |f x| ≤ b^2} ∩ {f | ∀ x y, |f x-f y| ≤ b*|x-y|})
  apply IsClosed.inter
  · exact allClosed fun x => isClosed_le (ev x).abs continuous_const
  · exact allClosed fun x => allClosed fun y => isClosed_le ((ev x).sub (ev y)).abs continuous_const

private abbrev StageGraph (b : ℝ) := ↥(graphs b)
private instance (b : ℝ) : CompleteSpace (StageGraph b) := (graphs_closed b).isComplete.completeSpace_coe

private theorem Strip.predecessor (s : Strip H b l a) (f : StageGraph b) (t : ℝ) :
    ∃! x : ℝ, t = x-H/2+H*f.val x := by
  let solve := fun x : ℝ => t+H/2-H*f.val x
  let K : ℝ≥0 := ⟨H*b,mul_nonneg s.step.le s.slope.le⟩
  have hc : ContractingWith K solve := by
    refine ⟨show H*b < 1 by linarith only [s.small],LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change |(t+H/2-H*f.val x)-(t+H/2-H*f.val y)| ≤ H*b*|x-y|
    rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos s.step,abs_sub_comm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (f.property.2 x y) s.step.le
  let x := hc.fixedPoint solve
  have eq : t+H/2-H*f.val x = x := hc.fixedPoint_isFixedPt
  refine ⟨x,by linarith,fun y ey => hc.fixedPoint_unique ?_⟩
  change t+H/2-H*f.val y = y
  linarith

private def foot (s : Strip H b l a) (f : StageGraph b) (t : ℝ) := (s.predecessor f t).choose
private theorem foot_eq (s : Strip H b l a) (f : StageGraph b) (t : ℝ) :
    t = foot s f t-H/2+H*f.val (foot s f t) := (s.predecessor f t).choose_spec.1

private def next (s : Strip H b l a) (f : StageGraph b) (t : ℝ) :=
  (s.solve t _ (f.property.1 (foot s f t))).choose

private theorem next_spec (s : Strip H b l a) (f : StageGraph b) (t : ℝ) :
    |next s f t| ≤ b^2 ∧ chart H (a t) (next s f t) =
      chart (-H) (a t) (f.val (foot s f t)) + H*l :=
  (s.solve t _ (f.property.1 (foot s f t))).choose_spec

/-- Pay for horizontal inversion before applying the normal damping. -/
private theorem absorb {D E u : ℝ} (small : u ≤ 1/16) (hD : 0 ≤ D)
    (h : D ≤ E+u*D) : (1-4*u)*D ≤ (1-3*u)*E := by
  have h' : (1-u)*D ≤ E := by linarith
  have prod := mul_le_mul_of_nonneg_left h' (by linarith : 0 ≤ 1-3*u)
  nlinarith only [prod,mul_nonneg (sq_nonneg u) hD]

private theorem next_lip (s : Strip H b l a) (f : StageGraph b) (t u : ℝ) :
    |next s f t-next s f u| ≤ b*|t-u| := by
  let x := foot s f t
  let y := foot s f u
  have diff : x-y = (t-u)-H*(f.val x-f.val y) := by
    linarith only [foot_eq s f t,foot_eq s f u]
  have tri := abs_sub (t-u) (H*(f.val x-f.val y))
  rw [← diff,abs_mul,abs_of_pos s.step] at tri
  have lost := (f.property.2 x y).trans (mul_le_mul_of_nonneg_left tri s.slope.le)
  have gain := absorb s.small (abs_nonneg (f.val x-f.val y))
    (E := b*|t-u|) (by linarith only [lost])
  have bound := s.secant (f.property.1 x) (f.property.1 y)
    (next_spec s f t).1 (next_spec s f u).1 (next_spec s f t).2 (next_spec s f u).2
  have spare := mul_nonneg (mul_nonneg s.step.le (sq_nonneg b)) (abs_nonneg (t-u))
  change |next s f t-next s f u| ≤ (1-4*H*b)*|f.val x-f.val y|+_ at bound
  linarith only [gain,bound,spare]

private def transform (s : Strip H b l a) (f : StageGraph b) : StageGraph b := by
  let lip : LipschitzWith ⟨b,s.slope.le⟩ (next s f) :=
    LipschitzWith.of_dist_le_mul (next_lip s f)
  let G := BoundedContinuousFunction.mkOfBound ⟨next s f,lip.continuous⟩ (b^2+b^2) (fun x y =>
    (abs_sub ..).trans (add_le_add (next_spec s f x).1 (next_spec s f y).1))
  exact ⟨G,fun x => (next_spec s f x).1,next_lip s f⟩

private theorem Strip.fixed_graph (s : Strip H b l a) :
    ∃ e : ℝ → ℝ, (∀ x, |e x| ≤ b^2) ∧ (∀ x y, |e x-e y| ≤ b*|x-y|) ∧
      ∀ x, let t := x-H/2+H*e x
           chart H (a t) (e t) = chart (-H) (a t) (e x)+H*l := by
  let K : ℝ≥0 := ⟨1-3*(H*b),by linarith only [s.small]⟩
  have contraction : ContractingWith K (transform s) := by
    refine ⟨show 1-3*(H*b) < 1 by linarith only [mul_pos s.step s.slope],
      LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    change dist (transform s f).val (transform s g).val ≤ (K:ℝ)*dist f.val g.val
    apply (BoundedContinuousFunction.dist_le (mul_nonneg K.coe_nonneg dist_nonneg)).mpr
    intro t
    let x := foot s f t
    let y := foot s g t
    have diff : x-y = -(H*(f.val x-g.val y)) := by
      linarith only [foot_eq s f t,foot_eq s g t]
    have eq : |x-y| = H*|f.val x-g.val y| := by rw [diff,abs_neg,abs_mul,abs_of_pos s.step]
    have comp : |f.val x-g.val x| ≤ dist f.val g.val :=
      BoundedContinuousFunction.dist_coe_le_dist (f := f.val) (g := g.val) x
    have lip := g.property.2 x y
    rw [eq] at lip
    have gain := absorb s.small (abs_nonneg (f.val x-g.val y))
      (E := dist f.val g.val) (by linarith only [abs_sub_le (f.val x) (g.val x) (g.val y),comp,lip])
    have bound := s.secant (f.property.1 x) (g.property.1 y) (next_spec s f t).1
      (next_spec s g t).1 (next_spec s f t).2 (next_spec s g t).2
    change |next s f t-next s g t| ≤ (1-3*(H*b))*dist f.val g.val
    rw [sub_self,abs_zero,mul_zero,add_zero] at bound
    exact bound.trans (by simpa only [mul_assoc] using gain)
  let _ : Nonempty (StageGraph b) := ⟨⟨BoundedContinuousFunction.const ℝ 0,
    fun _ => by simpa using sq_nonneg b,
    fun x y => by simpa using mul_nonneg s.slope.le (abs_nonneg (x-y))⟩⟩
  let f := contraction.fixedPoint (transform s)
  have fixed : transform s f = f := contraction.fixedPoint_isFixedPt
  refine ⟨f.val,f.property.1,f.property.2,fun x => ?_⟩
  let t := x-H/2+H*f.val x
  have eq : next s f t = f.val t := congrArg (fun v : StageGraph b => v.val t) fixed
  have src : x = foot s f t := (s.predecessor f t).choose_spec.2 x rfl
  simpa only [eq,← src] using (next_spec s f t).2

/-- A smooth completion of the damping. Its derivative is one throughout the
physical interval and vanishes beyond the two buffers. -/
def cutoff (k Z u : ℝ) :=
  Real.smoothTransition (1+4*u/k) * (1-Real.smoothTransition (u-Z))

def damping (k Z t : ℝ) := (∫ u in (0:ℝ)..t, cutoff k Z u) + k/2

private theorem cutoff_mem (k Z u : ℝ) : cutoff k Z u ∈ Icc 0 1 := by
  unfold cutoff
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (Real.smoothTransition.le_one _))
  · apply (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
        (sub_nonneg.mpr (Real.smoothTransition.le_one _))).trans
    rw [one_mul]; linarith only [Real.smoothTransition.nonneg (u-Z)]

private theorem damping_diff (k Z t u : ℝ) :
    damping k Z t - damping k Z u = ∫ x in u..t, cutoff k Z x := by
  have cont : Continuous (cutoff k Z) := by unfold cutoff; fun_prop
  simp only [damping,add_sub_add_right_eq_sub]
  exact intervalIntegral.integral_interval_sub_left (cont.intervalIntegrable (μ := volume) 0 t) (cont.intervalIntegrable (μ := volume) 0 u)

private theorem damping_lip (k Z : ℝ) : LipschitzWith 1 (damping k Z) := by
  apply LipschitzWith.of_dist_le_mul
  intro t u
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,damping_diff]
  simpa only [Real.norm_eq_abs,one_mul] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u) (b := t) (f := cutoff k Z) (C := 1) (fun x _ => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (cutoff_mem k Z x).1] using (cutoff_mem k Z x).2)

theorem damping_on {k Z t : ℝ} (hk : 0 < k) (ht : t ∈ Icc 0 Z) : damping k Z t = t+k/2 := by
  have point (u : ℝ) (hu : u ∈ uIcc 0 t) : cutoff k Z u = 1 := by
    rw [uIcc_of_le ht.1] at hu
    have lo := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hu.1) hk.le
    simp [cutoff,Real.smoothTransition.one_of_one_le (by linarith only [lo] : 1 ≤ 1+4*u/k),
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (hu.2.trans ht.2))]
  simp [damping,intervalIntegral.integral_congr point]

theorem damping_bounds {k Z : ℝ} (hk : 0 < k) (hZ : 0 ≤ Z) (t : ℝ) :
    k/4 ≤ damping k Z t ∧ damping k Z t ≤ Z+1+k/2 := by
  let left := -k/4
  let right := Z+1
  let u := min (max t left) right
  have lr : left ≤ right := by dsimp [left,right]; linarith
  have hu : u ∈ Icc left right := ⟨le_min (le_max_right ..) lr,min_le_right ..⟩
  have flat : damping k Z t = damping k Z u := by
    rcases le_total t left with ht | ht
    · have eu : u = left := by simp [u,max_eq_right ht,min_eq_left lr]
      rw [eu,← sub_eq_zero,damping_diff]
      have zero (x : ℝ) (hx : x ∈ uIcc left t) : cutoff k Z x = 0 := by
        rw [uIcc_of_ge ht] at hx
        have d : 4*x/k ≤ -1 := (div_le_iff₀ hk).mpr (by dsimp [left] at hx; linarith only [hx.2])
        simp [cutoff,Real.smoothTransition.zero_of_nonpos (by linarith : 1+4*x/k ≤ 0)]
      simp [intervalIntegral.integral_congr zero]
    · rcases le_total t right with hi | hi
      · simp [u,max_eq_left ht,min_eq_left hi]
      · have eu : u = right := by simp [u,max_eq_left ht,min_eq_right hi]
        rw [eu,← sub_eq_zero,damping_diff]
        have zero (x : ℝ) (hx : x ∈ uIcc right t) : cutoff k Z x = 0 := by
          rw [uIcc_of_le hi] at hx
          simp [cutoff,Real.smoothTransition.one_of_one_le (by dsimp [right] at hx; linarith only [hx.1] : 1 ≤ x-Z)]
        simp [intervalIntegral.integral_congr zero]
  rw [flat]
  have lip := (damping_lip k Z).dist_le_mul u 0
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,sub_zero,
    damping_on hk (show (0:ℝ) ∈ Icc 0 Z from ⟨le_rfl,hZ⟩),zero_add] at lip
  by_cases pos : 0 ≤ u
  · rw [abs_of_nonneg pos] at lip
    have lo := intervalIntegral.integral_nonneg_of_forall (μ := volume) pos (fun x => (cutoff_mem k Z x).1)
    constructor
    · dsimp [damping]; linarith
    · dsimp [right] at hu; linarith only [(abs_le.mp lip).2,hu.2]
  · have sign := le_of_not_ge pos
    rw [abs_of_nonpos sign] at lip
    have hi := intervalIntegral.integral_nonneg_of_forall (μ := volume) sign (fun x => (cutoff_mem k Z x).1)
    rw [intervalIntegral.integral_symm] at hi
    constructor
    · dsimp [left] at hu; linarith only [(abs_le.mp lip).1,hu.1]
    · dsimp [damping]; linarith

private theorem stage_strip {k l H Z : ℝ} (box : Box A05.table k l H Z) (hk : 0 < k)
    (force : |l| ≤ (k/2)*(k/32)^2) : Strip H (k/32) l (damping k Z) := by
  have k1 := (le_abs_self k).trans box.tilt
  refine ⟨box.step_pos,box.step_le,by positivity,by linarith only [k1],fun t => ?_,fun t => ?_,
    by linarith only [force],damping_lip k Z⟩
  · linarith only [(damping_bounds hk box.radius t).1]
  · linarith only [mul_le_mul_of_nonneg_left (damping_bounds hk box.radius t).2 box.step_pos.le,
      box.small, mul_le_mul_of_nonneg_left k1 box.step_pos.le,box.step_le]

/-- Uniform for an expanding retained wing and a nonzero forcing interval.
The fixed graph variable e is the midpoint stage's excess over the parabola. -/
theorem stage_graph {k l H Z : ℝ} (box : Box A05.table k l H Z) (hk : 0 < k)
    (force : |l| ≤ (k/2)*(k/32)^2) :
    ∃ e : ℝ → ℝ, (∀ x, |e x| ≤ (k/32)^2) ∧
      (∀ x y, |e x-e y| ≤ (k/32)*|x-y|) ∧
      ∀ x, let t := x-H/2+H*e x
           chart H (damping k Z t) (e t) = chart (-H) (damping k Z t) (e x)+H*l :=
  (stage_strip box hk force).fixed_graph

private def boundedStage {k l H Z : ℝ} (box : Box A05.table k l H Z) (hk : 0 < k)
    (force : |l| ≤ (k/2)*(k/32)^2) : StageGraph (k/32) :=
  let e := (stage_graph box hk force).choose
  let bound := (stage_graph box hk force).choose_spec.1
  let lip := (stage_graph box hk force).choose_spec.2.1
  ⟨BoundedContinuousFunction.mkOfBound
    ⟨e,(show LipschitzWith ⟨k/32,by positivity⟩ e from LipschitzWith.of_dist_le_mul lip).continuous⟩
    _ (fun x y => (abs_sub ..).trans (add_le_add (bound x) (bound y))),bound,lip⟩

/-- The stage deficit vanishes at zero forcing. Its sup norm tracks the
forcing divided by the normal gap, uniformly in the step and wing length. -/
theorem stage_forcing_bound {k l H Z : ℝ} (box : Box A05.table k l H Z) (hk : 0 < k)
    (force : |l| ≤ (k/2)*(k/32)^2) (t : ℝ) :
    |(stage_graph box hk force).choose t| ≤ 8*|l|/k := by
  let e := (stage_graph box hk force).choose
  let s := stage_strip box hk force
  let M := ⨆ x, |e x|
  obtain ⟨bound,_,law⟩ := (stage_graph box hk force).choose_spec
  have bdd : BddAbove (range (fun x => |e x|)) := ⟨_,by rintro _ ⟨x,rfl⟩; exact bound x⟩
  have leM (x : ℝ) : |e x| ≤ M := le_ciSup bdd x
  have gain : 0 ≤ 1-4*H*(k/32) := by linarith only [s.small]
  have Mle : M ≤ (1-4*H*(k/32))*M + H*|l| := by
    apply ciSup_le
    intro u
    obtain ⟨x,eq,_⟩ := s.predecessor (boundedStage box hk force) u
    change u = x-H/2+H*e x at eq
    have step := law x
    change chart H (damping k Z (x-H/2+H*e x)) (e (x-H/2+H*e x)) = _ at step
    rw [← eq] at step
    have zero : |(0:ℝ)| ≤ (k/32)^2 := by rw [abs_zero]; exact sq_nonneg _
    have fact (D v : ℝ) : chart D (damping k Z u) v =
        (1+D*damping k Z u+D^2*(v+0)/4)*v := by unfold chart; ring
    rw [fact,fact] at step
    have lo := mul_le_mul_of_nonneg_right (s.factors u (bound u) zero).1 (abs_nonneg (e u))
    rw [one_mul,← abs_of_nonneg (by linarith only [(s.factors u (bound u) zero).1] :
      0 ≤ 1+H*damping k Z u+H^2*(e u+0)/4),← abs_mul,step] at lo
    apply lo.trans ((abs_add_le ..).trans _)
    rw [abs_mul,abs_mul,abs_of_pos box.step_pos,neg_sq,neg_mul,← sub_eq_add_neg]
    exact add_le_add (mul_le_mul (s.factors u (bound x) zero).2 (leM x) (abs_nonneg _) gain) le_rfl
  apply (leM t).trans
  apply (le_div_iff₀ hk).mpr
  apply le_of_mul_le_mul_left (a := H) _ box.step_pos
  linarith only [Mle]

theorem damping_smooth (k Z : ℝ) : ContDiff ℝ ∞ (damping k Z) := by
  have cut : ContDiff ℝ ∞ (cutoff k Z) := by unfold cutoff; fun_prop
  let f := fun t : ℝ => ∫ u in (0:ℝ)..t, cutoff k Z u
  have d (t : ℝ) : HasDerivAt f (cutoff k Z t) t :=
    intervalIntegral.integral_hasDerivAt_right (cut.continuous.intervalIntegrable ..)
      cut.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter cut.continuous.continuousAt
  have fd : deriv f = cutoff k Z := funext fun t => (d t).deriv
  have sf : ContDiff ℝ ∞ f := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (d t).differentiableAt,fd.symm ▸ cut⟩
  exact sf.add contDiff_const

theorem damping_outer {k Z t : ℝ} (ht : Z+1 ≤ t) :
    damping k Z t = damping k Z (Z+1) := by
  rw [← sub_eq_zero,damping_diff]
  have vanish (x : ℝ) (hx : x ∈ uIcc (Z+1) t) : cutoff k Z x = 0 := by
    rw [uIcc_of_le ht] at hx
    simp [cutoff,Real.smoothTransition.one_of_one_le (by linarith only [hx.1] : 1 ≤ x-Z)]
  simp [intervalIntegral.integral_congr vanish]

/-- The graph selected by the transform has a prescribed exterior collar
datum. Its value follows from the constant completed damping and boundedness. -/
theorem stage_outer {k l H Z : ℝ} (box : Box A05.table k l H Z) (hk : 0 < k)
    (force : |l| ≤ (k/2)*(k/32)^2) {t : ℝ} (ht : Z+1 ≤ t) :
    (stage_graph box hk force).choose t = l/(2*damping k Z (Z+1)) := by
  let e := (stage_graph box hk force).choose
  let b := k/32
  let a := damping k Z (Z+1)
  let g := l/(2*a)
  have s := stage_strip box hk force
  obtain ⟨bound,lip,law⟩ := (stage_graph box hk force).choose_spec
  have gpos : 0 < 2*a := by linarith only [(damping_bounds hk box.radius (Z+1)).1,hk]
  have gbound : |g| ≤ b^2 := by
    dsimp only [g]; rw [abs_div,abs_of_pos gpos,div_le_iff₀ gpos]
    have lo := mul_le_mul_of_nonneg_right (damping_bounds hk box.radius (Z+1)).1 (sq_nonneg (k/32))
    exact force.trans (by dsimp [b,a]; linarith only [lo])
  have geq : chart H a g = chart (-H) a g + H*l := by
    have cancel := div_mul_cancel₀ l gpos.ne'
    change g*(2*a) = l at cancel
    unfold chart
    linarith only [congrArg (H*·) cancel]
  let K := 1-4*H*b
  have K0 : 0 ≤ K := by dsimp [K,b]; linarith only [s.small]
  have K1 : K < 1 := by dsimp [K,b]; linarith only [mul_pos s.step s.slope]
  have iterate (j : ℕ) : ∀ u, Z+1 ≤ u → |e u-g| ≤ K^j*(b^2+b^2) := by
    induction j with
    | zero => intro u _; simpa only [pow_zero,one_mul] using (abs_sub ..).trans (add_le_add (bound u) gbound)
    | succ j ih =>
      intro u hu
      obtain ⟨x,eq,_⟩ := s.predecessor (boundedStage box hk force) u
      change u = x-H/2+H*e x at eq
      have tiny : |e x| ≤ 1/64 := by
        have k2 := mul_self_le_mul_self hk.le ((le_abs_self k).trans box.tilt)
        have eb : |e x| ≤ (k/32)^2 := bound x
        nlinarith only [eb,k2]
      have beyond : u ≤ x := by linarith only [eq,mul_le_mul_of_nonneg_left (abs_le.mp tiny).2 s.step.le,s.step]
      have ex := law x
      change chart H (damping k Z (x-H/2+H*e x)) (e (x-H/2+H*e x)) = _ at ex
      rw [← eq] at ex
      have gg : chart H (damping k Z u) g = chart (-H) (damping k Z u) g + H*l := by
        rw [damping_outer hu]; exact geq
      have decay := s.secant (bound x) gbound (bound u) gbound ex gg
      simp only [sub_self,abs_zero,mul_zero,add_zero] at decay
      exact decay.trans ((mul_le_mul_of_nonneg_left (ih x (hu.trans beyond)) K0).trans_eq
        (by rw [pow_succ]; ring))
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one K0 K1).mul_const (b^2+b^2)
  rw [zero_mul] at lim
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' lim (fun j => iterate j t ht)))

end
end RKPilot.SmallStep.MidpointGraph
