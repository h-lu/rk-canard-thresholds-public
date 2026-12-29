module
public import RKPilot.MidpointFoldStages
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Fixed-step derivatives and common-target transfer in the physical inner height.
The reference height is `z²+kz-1/2`. Straightening it is a change of input to
the already computed RK map. -/
@[expose] public section
namespace RKPilot.SmallStep.A05
open Set Filter CommonTarget RKPilot.Enclosure LeanCert.Core
open scoped Topology
noncomputable section

def graph (k u z : ℝ) : ℝ := z^2+k*z-1/2+u

theorem graph_derivative (k u z : ℝ) : HasDerivAt (graph k u) (2*z+k) z := by
  unfold graph
  convert ((((hasDerivAt_id z).pow 2).add ((hasDerivAt_id z).const_mul k)).sub_const (1/2)
    |>.add_const u) using 1 <;> simp

theorem cell_c1 {H k l : ℝ} (a : Box H k l) (u : ℝ) :
    C1Cell (rate H k l) (height H k l) (graph k u) tube I := by
  have hx := (stage_c1 a).fst
  have hy := (stage_c1 a).snd
  refine ⟨tube_open, tube_convex, isOpen_Ioo, convex_Ioo .., ?_, ?_, ?_⟩
  · unfold rate field
    fun_prop
  · unfold height field
    fun_prop
  · unfold graph
    fun_prop

private theorem stageX_diff {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube) :
    DifferentiableAt ℝ (stageX H k l) p :=
  ((stage_c1 a).fst.differentiableOn (by norm_num)).differentiableAt (tube_open.mem_nhds hp)

/-- Differentiate the scalar stage equation at fixed H in an arbitrary state direction. -/
theorem stageX_derivative {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube) (d : Plane) :
    fderiv ℝ (stageX H k l) p d = (d.1 + H/2*d.2) / root H k l p := by
  let S := stageX H k l
  have hS := (stageX_diff a hp).hasFDerivAt
  have hq := (hS.const_mul (b H k)).add ((hS.mul hS).const_mul (H/2))
  have hm := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul (H/2))).sub_const (H*H/4*(k/2-l))
  have heq : EqOn (m H k l) (fun q => b H k*S q + H/2*(S q*S q)) tube := by
    intro q hq'
    simpa only [S, sq] using (stage_quadratic a hq').symm
  have he := (hq.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (tube_open.mem_nhds hp))).unique hm
  have hd := congrArg (fun f : Plane →L[ℝ] ℝ => f d) he
  simp [smul_eq_mul] at hd
  apply (eq_div_iff (root_pos a hp).ne').2
  rw [← stage_jacobian a hp]
  linarith only [hd]

theorem rate_derivative {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube) (d : Plane) :
    fderiv ℝ (rate H k l) p d =
      (2*stageX H k l p+k+H/2)*((d.1+H/2*d.2)/root H k l p) - d.2 := by
  have hS := (stageX_diff a hp).hasFDerivAt
  have hY := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub
    (((hS.add_const (k/2)).sub_const l).const_mul (H/2))
  have hP := ((hS.mul hS).add (hS.const_mul k)).sub hY
  have hf : rate H k l = fun q => stageX H k l q * stageX H k l q + k*stageX H k l q -
      (q.2 - H/2*(stageX H k l q+k/2-l)) := by funext q; simp [rate, field, stage, sq]
  rw [hf]
  calc
    _ = _ := congrArg (fun f : Plane →L[ℝ] ℝ => f d) hP.fderiv
    _ = _ := by simp [smul_eq_mul, stageX_derivative a hp]; ring

/-- Horizontal and vertical partials in (z,Y) with the RK step held fixed. -/
theorem physical_partials {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube) :
    H * fderiv ℝ (rate H k l) p (1,0) = 2*(root H k l p-1)/root H k l p ∧
    fderiv ℝ (rate H k l) p (0,1) = -1/root H k l p := by
  have hj := stage_jacobian a hp
  unfold b at hj
  constructor <;> rw [rate_derivative a hp] <;> dsimp <;>
    field_simp [(root_pos a hp).ne'] <;> linarith only [hj]

/-- The z derivative at fixed W includes B'(z) times the physical Y partial. -/
theorem fixedW_derivative {H k l z W : ℝ} (a : Box H k l) (hp : (z, graph k W z) ∈ tube) :
    HasDerivAt (fun x => rate H k l (x, graph k W x))
      (H*(1/2-rate H k l (z,graph k W z))/root H k l (z,graph k W z)) z := by
  let p : Plane := (z, graph k W z)
  have hd := ((cell_c1 a W).P_c1.differentiableOn (by norm_num)).differentiableAt
    (tube_open.mem_nhds hp)
  have hcurve : HasDerivAt (fun x => (x, graph k W x)) (1,2*z+k) z :=
    HasDerivAt.prodMk (hasDerivAt_id z) (graph_derivative k W z)
  have hc := hd.hasFDerivAt.comp_hasDerivAt z hcurve
  apply hc.congr_deriv
  rw [rate_derivative a hp]
  change (2*stageX H k l p + k + H/2)*((1+H/2*(2*z+k))/root H k l p) -
    (2*z+k) = H*(1/2-rate H k l p)/root H k l p
  have hj := stage_jacobian a hp
  change b H k + H*stageX H k l p = root H k l p at hj
  have hrow : stageX H k l p = z-H/2*rate H k l p := stage_horizontal a hp
  apply (eq_div_iff (root_pos a hp).ne').2
  rw [sub_mul, mul_assoc, div_mul_cancel₀ _ (root_pos a hp).ne']
  unfold b at hj
  linear_combination (2*z+k)*hj + 2*hrow

theorem fixedW_bound {H k l z W : ℝ} (a : Box H k l) (hp : (z, graph k W z) ∈ tube) :
    |deriv (fun x => rate H k l (x,graph k W x)) z| ≤ H := by
  have hs := root_bounds a hp
  have hP := rate_bounds a hp
  norm_num [box, IntervalRat.mem_def] at hs hP
  have habs : |(1/2-rate H k l (z,graph k W z))/root H k l (z,graph k W z)| ≤ 1 := by
    rw [abs_div, abs_of_pos (root_pos a hp), div_le_iff₀ (root_pos a hp), abs_le]
    constructor <;> linarith [hs.1, hP.1, hP.2]
  have hH : 0 ≤ H := by simpa [box] using a.step.1
  rw [(fixedW_derivative a hp).deriv, mul_div_assoc, abs_mul, abs_of_nonneg hH]
  simpa using mul_le_mul_of_nonneg_left habs hH

theorem physical_partial_bounds {H k l : ℝ} (a : Box H k l) {p : Plane} (hp : p ∈ tube) :
    |H*fderiv ℝ (rate H k l) p (1,0)| ≤ 1/4 ∧
    |H*fderiv ℝ (rate H k l) p (0,1)| ≤ 1/4 := by
  obtain ⟨hz,hy⟩ := physical_partials a hp
  have hs := root_bounds a hp
  have hH := a.step
  norm_num [box, IntervalRat.mem_def] at hs hH
  rw [hz,hy, ← mul_div_assoc]
  constructor <;> rw [abs_div, abs_of_pos (root_pos a hp), div_le_iff₀ (root_pos a hp), abs_le] <;>
    constructor <;> linarith [hs.1, hs.2, hH.1, hH.2]

theorem graph_mem {k u z : ℝ} (hk : k ∈ box (-1/8) (1/8))
    (hu : u ∈ box (-1/8) (1/8)) (hz : z ∈ I) : source z (graph k u z) ∈ tube := by
  have bz : z ∈ box (-1/4) (1/4) := by
    obtain ⟨hz,hz'⟩ := hz
    norm_num [box, IntervalRat.mem_def]
    exact ⟨by linarith, hz'.le⟩
  refine ⟨hz, ?_⟩
  change (-3/4 : ℝ) < graph k u z ∧ graph k u z < -1/4
  have hg : graph k u z ∈ box (-23/32) (-9/32) := by
    unfold graph
    rw [sq]
    apply contains
    · rk_enclose
    · decide +kernel
  norm_num [IntervalRat.mem_def, box] at hg
  constructor <;> linarith [hg.1,hg.2]

private theorem margins_of_graph_slope {H k l : ℝ} (a : Box H k l) {e : ℝ → ℝ}
    (slope : ∀ z ∈ I, |deriv e z| ≤ 1) {x y : Plane} (hx : x ∈ tube) (hy : y ∈ tube) :
    DerivativeMargins (rate H k l) e H x y x.1 y.1 := by
  have seg (s : ℝ) (hs : s ∈ uIoc (0:ℝ) 1) : segmentPoint x y s ∈ tube := by
    have hs' : s ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self (by simpa using hs)
    simpa [segmentPoint, AffineMap.lineMap_apply, sub_eq_add_neg, add_comm] using
      tube_convex.lineMap_mem hx hy hs'
  refine ⟨fun s hs => (physical_partial_bounds a (seg s hs)).1,
    fun s hs => (physical_partial_bounds a (seg s hs)).2, ?_⟩
  intro s hs
  let v := x.1+s*(y.1-x.1)
  exact slope v (seg s hs).1

/-- The A03 certificate on the actual straight segment in (z,Y) for any
two heights in the tube and a translated comparison parabola. -/
theorem segment_margins {H k l u : ℝ} (a : Box H k l) {x y : Plane}
    (hx : x ∈ tube) (hy : y ∈ tube) :
    DerivativeMargins (rate H k l) (graph k u) H x y x.1 y.1 := by
  apply margins_of_graph_slope a _ hx hy
  intro v hv
  have hk := a.tilt
  norm_num [box, IntervalRat.mem_def] at hk
  obtain ⟨vlo,vhi⟩ := hv
  rw [(graph_derivative ..).deriv]
  change |2*v+k| ≤ 1
  exact abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩

/-- Both bounds in (3.39), both normalized denominator margins, and the
undivided second nonvanishing hypothesis of Lemma 3.8. -/
theorem secant_bounds {H k l u ξ ζ v : ℝ} (a : Box H k l)
    (hx : source ξ (graph k u ξ) ∈ tube) (hy : source ζ v ∈ tube) :
    let x := source ξ (graph k u ξ)
    let y := source ζ v
    let pz := partialAverage (rate H k l) x y (1,0)
    let pv := partialAverage (rate H k l) x y (0,1)
    let es := graphAverage (graph k u) ξ ζ
    |H*pz| ≤ 1/4 ∧ |H*pv*es| ≤ 1/4 ∧ 3/4 ≤ 1-H*pz ∧
      2/3 ≤ 1-H*(pv/(1-H*pz))*es ∧ 1/2 ≤ 1-H*pz-H*pv*es := by
  have hm := segment_margins (u := u) a hx hy
  obtain ⟨hz,hv⟩ := derivative_margins (w := fun _ => v) hm
  obtain ⟨h₁,h₂⟩ := derivative_denominator_margins (w := fun _ => v) hm
  exact ⟨hz,hv,h₁,h₂,by linarith only [(abs_le.mp hz).2, (abs_le.mp hv).2]⟩

abbrev output (H k l : ℝ) := targetMap H (rate H k l) (height H k l)

theorem projected_strictMono {H k l u : ℝ} (a : Box H k l) (hu : u ∈ box (-1/8) (1/8)) :
    StrictMonoOn (fun z => (output H k l (source z (graph k u z))).1) I := by
  intro ξ hξ ζ hζ hlt
  let e := graph k u
  let x := source ξ (e ξ)
  let y := source ζ (e ζ)
  let P := rate H k l
  have hx := graph_mem a.tilt hu hξ
  have hy := graph_mem a.tilt hu hζ
  have sec := secantData_of_c1 (w := e) (cell_c1 a u) hξ hζ hx hy
  have eg : e ζ-e ξ = graphAverage e ξ ζ * (ζ-ξ) := by simpa [e] using sec.graph
  have he : P y-P x = (ζ-ξ)*partialAverage P x y (1,0) +
      (e ζ-e ξ)*partialAverage P x y (0,1) := sec.horizontal
  rw [eg] at he
  have hb := (secant_bounds a hx hy).2.2.2.2
  have hd : 0 < 1-H*partialAverage P x y (1,0)-H*partialAverage P x y (0,1)*graphAverage e ξ ζ :=
    lt_of_lt_of_le (by norm_num) hb
  change ξ-H*P x < ζ-H*P y
  have heq : (ζ-H*P y)-(ξ-H*P x) = (ζ-ξ)*
      (1-H*partialAverage P x y (1,0)-H*partialAverage P x y (0,1)*graphAverage e ξ ζ) := by
    linear_combination -H*he
  exact sub_pos.mp (heq.symm ▸ mul_pos (sub_pos.mpr hlt) hd)

/-- The two vertical RK outputs at a common abscissa. The line through the second
source in its actual midpoint stage direction supplies the two endpoint values
used in the A02 identity. -/
theorem common_output_transfer {H k l u ξ ζ v : ℝ} (a : Box H k l)
    (hx : source ξ (graph k u ξ) ∈ tube) (hy : source ζ v ∈ tube)
    (aligned : (output H k l (source ξ (graph k u ξ))).1 = (output H k l (source ζ v)).1) :
    let e := graph k u
    let x := source ξ (e ξ)
    let y := source ζ v
    let t := (output H k l y).1
    height H k l y - e t = multiplier H
        (partialAverage (rate H k l) x y (1,0)) (partialAverage (rate H k l) x y (0,1))
        (partialAverage (height H k l) x y (1,0)) (partialAverage (height H k l) x y (0,1))
        (graphAverage e ξ ζ) * (v-e ζ) + residual (height H k l) e ξ t := by
  let y := source ζ v
  let t := (output H k l y).1
  let w := fun z => v + (z-ζ)*((field k l (stage H k l y)).2 / rate H k l y)
  have hv : w ζ = v := by simp [w]
  have hsrc : source ζ (w ζ) = y := by rw [hv]
  have hp : 0 < rate H k l y := lt_of_lt_of_le (by norm_num [box]) (rate_bounds a hy).1
  have ht : w t = height H k l y := by
    change v + ((ζ-H*rate H k l y)-ζ)*((field k l (stage H k l y)).2/rate H k l y) =
      v-H*(field k l (stage H k l y)).2
    field_simp [hp.ne']
    ring
  have ha := common_target_cell_of_c1 (w := w) (t := t) (ξ := ξ) (ζ := ζ) (cell_c1 a u) hx.1 hy.1 hx
    (hsrc ▸ hy) (hsrc ▸ segment_margins a hx hy) ⟨by rw [hsrc], aligned⟩ (by rw [hsrc, ht])
  simpa only [hv, ht] using ha

def shift (H : ℝ) : ℝ := -(H^2/16)

private theorem shift_bounds {H k l : ℝ} (a : Box H k l) : shift H ∈ box (-1/16) 0 := by
  have hH := a.step
  unfold shift
  rw [sq]
  apply contains
  · rk_enclose
  · decide +kernel

theorem shift_mem {H k l : ℝ} (a : Box H k l) : shift H ∈ box (-1/8) (1/8) := by
  have hs := shift_bounds a
  apply contains hs
  decide +kernel

/-- For an actual tangent flow graph in the narrower height strip the fast
speed bounds its slope. Its midpoint shift fits the full physical tube. -/
private theorem flow_graph_bounds {H k l : ℝ} (a : Box H k l) {f : ℝ → ℝ}
    (cf : ContDiffOn ℝ 1 f I) (z : ℝ) (hz : z ∈ I)
    (nearby : |f z-graph k 0 z| ≤ 1/16)
    (tangent : (z^2+k*z-f z)*deriv f z = z+k/2-l) :
    source z (f z+shift H) ∈ tube ∧ |deriv (fun x => f x+shift H) z| ≤ 1 := by
  obtain ⟨hn,hn'⟩ := abs_le.mp nearby
  have hs := shift_bounds a
  norm_num [box, IntervalRat.mem_def] at hs
  have hu : f z - graph k 0 z + shift H ∈ box (-1/8) (1/8) := by
    norm_num [box, IntervalRat.mem_def]
    constructor <;> linarith [hs.1,hs.2]
  have hg := graph_mem a.tilt hu hz
  have he : graph k (f z-graph k 0 z+shift H) z = f z+shift H := by unfold graph; ring
  rw [he] at hg
  refine ⟨hg, ?_⟩
  have hfd := (cf.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hz)
  rw [(hfd.hasDerivAt.add_const (shift H)).deriv]
  have speed : 7/16 ≤ z^2+k*z-f z := by unfold graph at hn'; linarith
  have pos : 0 < z^2+k*z-f z := lt_of_lt_of_le (by norm_num) speed
  rw [show deriv f z = (z+k/2-l)/(z^2+k*z-f z) from
    (eq_div_iff pos.ne').2 ((mul_comm ..).trans tangent)]
  rw [abs_div, abs_of_pos pos, div_le_iff₀ pos, one_mul, abs_le]
  obtain ⟨_,hk,hl⟩ := a
  norm_num [box, IntervalRat.mem_def] at hk hl
  obtain ⟨hz,hz'⟩ := hz
  constructor <;> linarith [hk.1,hk.2,hl.1,hl.2]

/-- A general flow comparator in this fold family. The hypotheses specify the
flow arc, the numerical endpoint, and their shared abscissa. The stage, graph
slope, segment and denominator estimates are all discharged here. -/
theorem shifted_flow_cell {H k l ξ ζ t : ℝ} (a : Box H k l) {f w : ℝ → ℝ}
    (cf : ContDiffOn ℝ 1 f I)
    (nearby : ∀ z ∈ I, |f z-graph k 0 z| ≤ 1/16)
    (tangent : ∀ z ∈ I, (z^2+k*z-f z)*deriv f z = z+k/2-l)
    (hξ : ξ ∈ I) (hy : source ζ (w ζ) ∈ tube)
    (aligned : (output H k l (source ζ (w ζ))).1 = t ∧
      (output H k l (source ξ (f ξ+shift H))).1 = t)
    (invariant : w t = height H k l (source ζ (w ζ))) :
    let e := fun z => f z+shift H
    let x := source ξ (e ξ)
    let y := source ζ (w ζ)
    let pz := partialAverage (rate H k l) x y (1,0)
    let pv := partialAverage (rate H k l) x y (0,1)
    let es := graphAverage e ξ ζ
    3/4 ≤ 1-H*pz ∧ 2/3 ≤ 1-H*(pv/(1-H*pz))*es ∧
      w t-e t = multiplier H pz pv
        (partialAverage (height H k l) x y (1,0)) (partialAverage (height H k l) x y (0,1))
        es * (w ζ-e ζ) + residual (height H k l) e ξ t := by
  let e := fun z => f z+shift H
  have bounds (z : ℝ) (hz : z ∈ I) := flow_graph_bounds a cf z hz (nearby z hz) (tangent z hz)
  have hx := (bounds ξ hξ).1
  have hm := margins_of_graph_slope (e := e) a (fun z hz => (bounds z hz).2) hx hy
  have den := derivative_denominator_margins (w := w) (e := e) (ξ := ξ) (ζ := ζ) hm
  have C : C1Cell (rate H k l) (height H k l) e tube I :=
    {cell_c1 a 0 with e_c1 := cf.add contDiffOn_const}
  exact ⟨den.1, den.2, common_target_cell_of_c1 C hξ hy.1 hx hy hm aligned invariant⟩

theorem center_flow (k z : ℝ) :
    field k 0 (source z (graph k 0 z)) = (1/2, deriv (graph k 0) z * (1/2)) := by
  rw [(graph_derivative ..).deriv]
  ext <;> dsimp [field, source, graph] <;> ring

/-- At the response center the shifted flow parabola is exactly invariant
under this midpoint step. -/
theorem centered_step {H k z : ℝ} (a : Box H k 0) (hz : z ∈ I) :
    let p := source z (graph k (shift H) z)
    rate H k 0 p = 1/2 ∧ output H k 0 p = (z-H/2, graph k (shift H) (z-H/2)) := by
  let p := source z (graph k (shift H) z)
  have hp : p ∈ tube := graph_mem a.tilt (shift_mem a) hz
  have bz : z ∈ box (-1/4) (1/4) := by
    obtain ⟨hz,hz'⟩ := hz
    norm_num [box, IntervalRat.mem_def]
    exact ⟨by linarith, hz'.le⟩
  have hk := a.tilt
  have hH := a.step
  have hj : b H k+H*(z-H/4) ∈ box (9/10) (11/10) := by
    unfold b
    apply contains
    · rk_enclose
    · decide +kernel
  have hS : stageX H k 0 p = z-H/4 := by
    symm
    apply stageX_unique a hp _ (lt_of_lt_of_le (by norm_num [box]) hj.1)
    dsimp [p,b,m,source,graph,shift]
    ring
  have hP : rate H k 0 p = 1/2 := by
    change stageX H k 0 p ^ 2 + k*stageX H k 0 p -
      (p.2 - H/2*(stageX H k 0 p + k/2-0)) = 1/2
    rw [hS]
    dsimp [p, source, graph, shift]
    ring
  refine ⟨hP, ?_⟩
  change (z-H*rate H k 0 p, p.2 - H*(stageX H k 0 p+k/2-0)) = _
  rw [hP,hS]
  ext <;> dsimp [p, source, graph] <;> ring

/-- Distinct input translates have distinct source abscissae at the common
target for positive H. Equal horizontal speeds force the midpoint translate. -/
private theorem shift_of_half_rate {H k u z : ℝ} (a : Box H k 0) (hu : u ∈ box (-1/8) (1/8))
    (hz : z ∈ I) (half : rate H k 0 (source z (graph k u z)) = 1/2) : u = shift H := by
  let p := source z (graph k u z)
  have hrow : stageX H k 0 p = z-H/2*(1/2) := (stage_horizontal a (graph_mem a.tilt hu hz)).trans
    (by rw [half]; rfl)
  change stageX H k 0 p ^ 2 + k*stageX H k 0 p -
    (p.2 - H/2*(stageX H k 0 p + k/2-0)) = 1/2 at half
  rw [hrow] at half
  dsimp only [p,source,graph,shift] at half ⊢
  linear_combination -half

/-- A continuum of actual two-height cells at L = 0. The comparator is the
published shifted flow graph. The second height supplies a single numerical
step, and its endpoint is read at precisely the comparator's target. -/
theorem two_height_cell {H k u ζ : ℝ} (a : Box H k 0) (hH : 0 < H)
    (hu : u ∈ box (-1/8) (1/8)) (hζ : ζ ∈ Icc (1/8) (3/16)) :
    let e := graph k (shift H)
    let y := source ζ (graph k u ζ)
    let t := (output H k 0 y).1
    let ξ := t+H/2
    let x := source ξ (e ξ)
    0 < t ∧ ξ ∈ I ∧ output H k 0 x = (t,e t) ∧ (u ≠ shift H → ξ ≠ ζ) ∧
      height H k 0 y - height H k 0 x = multiplier H
        (partialAverage (rate H k 0) x y (1,0)) (partialAverage (rate H k 0) x y (0,1))
        (partialAverage (height H k 0) x y (1,0)) (partialAverage (height H k 0) x y (0,1))
        (graphAverage e ξ ζ) * (u-shift H) := by
  let e := graph k (shift H)
  let y := source ζ (graph k u ζ)
  let t := (output H k 0 y).1
  let ξ := t+H/2
  let x := source ξ (e ξ)
  have hI : ζ ∈ I := ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
  have hy : y ∈ tube := graph_mem a.tilt hu hI
  have hP := rate_bounds a hy
  have hs := a.step
  have bz : ζ ∈ box (1/8) (3/16) := by simpa [box, IntervalRat.mem_def] using hζ
  have bt : t ∈ box (1/16) (3/16) := by
    change ζ-H*rate H k 0 y ∈ _
    apply contains
    · rk_enclose
    · decide +kernel
  have bξ : ξ ∈ box (1/16) (7/32) := by
    change t+H/2 ∈ _
    apply contains
    · rk_enclose
    · decide +kernel
  norm_num [box, IntervalRat.mem_def] at bξ bt
  have hξ : ξ ∈ I := ⟨by linarith [bξ.1], by linarith [bξ.2]⟩
  have hx : x ∈ tube := graph_mem a.tilt (shift_mem a) hξ
  have to_t : ξ-H/2 = t := by dsimp [ξ]; ring
  have he : output H k 0 x = (t,e t) := by
    simpa only [x, e, to_t] using (centered_step a hξ).2
  have halign : (output H k 0 x).1 = t := by rw [he]
  have hvert : height H k 0 x = e t := congrArg Prod.snd he
  refine ⟨lt_of_lt_of_le (by norm_num) bt.1, hξ, he, ?_, ?_⟩
  · intro hne same
    have hprod : H*(rate H k 0 y-1/2) = 0 := by
      change ζ-H*rate H k 0 y+H/2 = ζ at same
      linarith only [same]
    exact hne (shift_of_half_rate a hu hI (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hH.ne')))
  · have ha := common_output_transfer a hx hy halign
    have hres : residual (height H k 0) e ξ t = 0 := sub_eq_zero.mpr hvert
    have gap : graph k u ζ - e ζ = u-shift H := by dsimp [graph,e]; ring
    change height H k 0 y - height H k 0 x = _
    rw [hvert]
    change height H k 0 y - e t = _ * (graph k u ζ - e ζ) + residual (height H k 0) e ξ t at ha
    simpa only [hres, add_zero, gap] using ha

end
end RKPilot.SmallStep.A05
