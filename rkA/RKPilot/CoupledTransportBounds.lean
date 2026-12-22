module
public import RKPilot.CoupledTransport

/-! A signed bound on the aligned A02 multiplier on the A06 polynomial tube.
The estimates below concern the physical chord and include coincident sources. -/
@[expose] public section
namespace RKPilot.SmallStep.CoupledTransport
open Set Filter A06 ParallelWeightedTransport
open CommonTarget (source partialAverage segmentPoint graphAverage multiplier)
open scoped Topology ContDiff
noncomputable section
variable {n : ℕ} {T : Table n} {k l H Z : ℝ}
variable (b : Box T k l H Z)
include b

private theorem inc_smooth {p : Plane} (hp : (-H,p) ∈ domain 1 k) :
    ContDiffAt ℝ ω (meanIncrement T k l H) p := by
  have S : ContDiffAt ℝ ω (fun q : Plane => selected T.1 k l (-H,q)) p :=
    (selected_smooth zero_le_one b.rows b.parameter hp).comp p (contDiffAt_const.prodMk contDiffAt_id)
  unfold meanIncrement
  fun_prop

private theorem inc_sub (p q : Plane) :
    |meanIncrement T k l H q - meanIncrement T k l H p| ≤
      ‖selected T.1 k l (-H,q) - selected T.1 k l (-H,p)‖ := by
  unfold meanIncrement
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact weighted_bound b (norm_nonneg _) (fun i => (components_le
    (selected T.1 k l (-H,q) - selected T.1 k l (-H,p)) i).1)

/-- At fixed abscissa the leading change of the fast rate is minus the height change.
Only the stage-dependent part of the excess enters the error. -/
private theorem rate_add_height_sub {z W V : ℝ}
    (hp : (-H,z,W) ∈ domain 1 k) (hq : (-H,z,V) ∈ domain 1 k) :
    |(rate T k l (-H) (z,V)+V) - (rate T k l (-H) (z,W)+W)| ≤ (3/8)*|V-W| := by
  let X := selected T.1 k l (-H,z,W)
  let Y := selected T.1 k l (-H,z,V)
  have ball {v : ℝ} (h : (-H,z,v) ∈ domain 1 k) : ‖selected T.1 k l (-H,z,v)‖ ≤ 1 := by
    have hs := (selected_spec zero_le_one b.rows b.parameter h).1
    linarith [h.1]
  have eq : (rate T k l (-H) (z,V)+V) - (rate T k l (-H) (z,W)+W) =
      ∑ i, T.2.1 i * (excess W X i - excess W Y i) := by
    unfold rate
    rw [show ∀ (a c : ℝ), (a+V)-(c+W) = (a-c)+(V-W) by intros; ring,
      ← Finset.sum_sub_distrib, ← one_mul (V-W), ← b.consistent, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [X,Y,excess]
    ring
  have diff := stage_source_bound zero_le_one b.rows b.parameter hp hq
  simp only [sub_self,abs_zero,mul_zero,add_zero] at diff
  rw [eq]
  apply (weighted_bound b (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (norm_nonneg (X-Y)))
    (fun i => excess_sub_bound W (ball hp) (ball hq) i)).trans
  rw [norm_sub_rev]
  change ‖Y-X‖ ≤ _ at diff
  linarith only [diff]

private theorem straight_columns {z W : ℝ} (hp : (-H,z,W) ∈ domain 1 k) :
    let D := fderiv ℝ (meanIncrement T k l H) (z,W)
    |D (1,0)| ≤ 12*H ∧ |D (0,1)| ≤ 1/8 ∧ |fderiv ℝ (rate T k l (-H)) (z,W) (0,1) + 1| ≤ 3/8 := by
  let U := meanIncrement T k l H
  let P := rate T k l (-H)
  have hu := (inc_smooth b hp).differentiableAt (by decide)
  have hr := (rate_smooth T zero_le_one b.rows b.parameter hp).differentiableAt (by decide)
  have zline := (hasDerivAt_id z).prodMk (hasDerivAt_const z W)
  have wline := (hasDerivAt_const W z).prodMk (hasDerivAt_id W)
  have dz : HasDerivAt (fun x => U (x,W)) (fderiv ℝ U (z,W) (1,0)) z :=
    hu.hasFDerivAt.comp_hasDerivAt (f := fun x => (x,W)) z zline
  have dw : HasDerivAt (fun v => U (z,v)) (fderiv ℝ U (z,W) (0,1)) W :=
    hu.hasFDerivAt.comp_hasDerivAt (f := fun v => (z,v)) W wline
  have dr : HasDerivAt (fun v => P (z,v)+v) (fderiv ℝ P (z,W) (0,1)+1) W :=
    (hr.hasFDerivAt.comp_hasDerivAt (f := fun v => (z,v)) W wline).add (hasDerivAt_id W)
  have near := (domain_open 1 k).mem_nhds hp
  have hz : ContinuousAt (fun x : ℝ => (-H,x,W)) z := by fun_prop
  have hw : ContinuousAt (fun v : ℝ => (-H,z,v)) W := by fun_prop
  refine ⟨dz.le_of_lip' (mul_nonneg (by norm_num) b.step_pos.le) ?_,
    dw.le_of_lip' (by norm_num) ?_, dr.le_of_lip' (by norm_num) ?_⟩
  · filter_upwards [hz.tendsto near] with x hx
    have est := (inc_sub b (z,W) (x,W)).trans (stage_source_bound zero_le_one b.rows b.parameter hp hx)
    simpa only [U,sub_self,abs_zero,zero_div,zero_add,abs_neg,abs_of_pos b.step_pos,mul_one,Real.norm_eq_abs] using est
  · filter_upwards [hw.tendsto near] with v hv
    have est := (inc_sub b (z,W) (z,v)).trans (stage_source_bound zero_le_one b.rows b.parameter hp hv)
    simpa only [U,sub_self,abs_zero,mul_zero,add_zero,div_eq_inv_mul,mul_one,Real.norm_eq_abs] using est
  · filter_upwards [hw.tendsto near] with v hv
    exact rate_add_height_sub b hp hv

private theorem height_formula (q : Plane) :
    height T k l H q = q.2-H*(q.1+k/2-l+meanIncrement T k l H (straighten k q)) := by
  obtain ⟨z,y⟩ := q
  let W := y - A05.graph k 0 z
  have eq : A05.graph k W z = y := by dsimp [W,A05.graph]; ring
  change (step T k l H (z,y)).2 = y - H*(z+k/2-l+meanIncrement T k l H (z,W))
  simpa only [eq,source] using step_graph_snd b z W

private theorem height_derivative {q : Plane} (hp : (-H,straighten k q) ∈ domain 1 k) (d : Plane) :
    fderiv ℝ (height T k l H) q d = d.2 - H*(d.1 +
      fderiv ℝ (meanIncrement T k l H) (straighten k q) (d.1,d.2-(2*q.1+k)*d.1)) := by
  have hz := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
  have hg := (A05.graph_derivative k 0 q.1).hasFDerivAt.comp q hz
  have hc := hz.prodMk (hy.sub hg)
  have hU := (inc_smooth b hp).differentiableAt (by decide)
  have h := hy.sub ((((hz.add_const (k/2)).sub_const l).add
    (hU.hasFDerivAt.comp (f := straighten k) q hc)).const_mul H)
  have hf := h.fderiv
  change fderiv ℝ (fun x : Plane => x.2 - H*(x.1+k/2-l+meanIncrement T k l H (straighten k x))) q = _ at hf
  rw [show height T k l H = _ from funext (height_formula b), hf]
  change d.2 - H*(d.1+fderiv ℝ (meanIncrement T k l H) (straighten k q) (d.1,d.2-d.1*(2*q.1+k))) = _
  rw [mul_comm d.1]

/-- Signed vertical column of the physical fast rate and both columns of the actual height.
All three are at the same point of the physical chord. -/
theorem physical_columns {q : Plane} (hz : |q.1| ≤ Z) (hw : |(straighten k q).2| < 1/4) :
    let P := fderiv ℝ (physicalRate T k l (-H)) q
    let V := fderiv ℝ (height T k l H) q
    |P (0,1)+1| ≤ 3/8 ∧ |V (0,1)-1| ≤ H/8 ∧ |V (1,0)| ≤ 1 := by
  have hp := b.mem_domain hz hw
  let D := fderiv ℝ (meanIncrement T k l H) (straighten k q)
  obtain ⟨dz,dw,pr⟩ := straight_columns b hp
  change |D (1,0)| ≤ 12*H at dz
  change |D (0,1)| ≤ 1/8 at dw
  have py := (physical_partials T zero_le_one b.rows b.parameter hp).2
  have vy := height_derivative b hp (0,1)
  have vx := height_derivative b hp (1,0)
  change _ = 1-H*(0+D (0,1-(2*q.1+k)*0)) at vy
  change _ = 0-H*(1+D (1,0-(2*q.1+k)*1)) at vx
  rw [mul_zero,sub_zero,zero_add] at vy
  rw [mul_one,zero_sub,zero_sub] at vx
  dsimp only
  refine ⟨py ▸ pr,?_,?_⟩
  · rw [vy,sub_sub_cancel_left,abs_neg,abs_mul,abs_of_pos b.step_pos]
    linarith only [mul_le_mul_of_nonneg_left dw b.step_pos.le]
  · rw [vx,abs_neg,abs_mul,abs_of_pos b.step_pos,
      show ((1,-(2*q.1+k)) : Plane) = (1,0)-(2*q.1+k) • ((0,1) : Plane) by ext <;> simp,
      map_sub,map_smul,smul_eq_mul]
    have slope : |2*q.1+k| ≤ 2*Z+1 := (abs_add_le ..).trans (by rw [abs_mul]; norm_num; linarith [b.tilt])
    have bound : |1+(D (1,0)-(2*q.1+k)*D (0,1))| ≤ 1+12*H+(2*Z+1)/8 := by
      apply (abs_add_le ..).trans
      norm_num only [abs_one]
      have tri := abs_sub (D (1,0)) ((2*q.1+k)*D (0,1))
      rw [abs_mul] at tri
      linarith only [tri,dz,mul_le_mul slope dw (abs_nonneg _) (by linarith [b.radius])]
    apply (mul_le_mul_of_nonneg_left bound b.step_pos.le).trans
    nlinarith only [b.step_le,b.small,mul_self_le_mul_self b.step_pos.le b.step_le]

omit b in
private theorem average_close {f : ℝ → ℝ} {c R : ℝ} (hc : ContinuousOn f (Icc 0 1))
    (bound : ∀ s ∈ Icc 0 1, |f s-c| ≤ R) :
    |(∫ s in (0:ℝ)..1, f s)-c| ≤ R := by
  have hf : IntervalIntegrable f MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa using hc
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s => f s-c)
    (C := R) (a := (0:ℝ)) (b := 1) (fun s hs => bound s (Ioc_subset_Icc_self (by simpa using hs)))
  rw [intervalIntegral.integral_sub hf intervalIntegrable_const] at h
  simpa using h

omit b in
theorem graph_average (k u ξ ζ : ℝ) : graphAverage (A05.graph k u) ξ ζ = ξ+ζ+k := by
  unfold graphAverage
  simp_rw [(A05.graph_derivative ..).deriv,
    show ∀ s : ℝ, 2*(ξ+s*(ζ-ξ))+k = (2*ξ+k)+(2*(ζ-ξ))*s by intro s; ring]
  have hc : Continuous (fun s : ℝ => (2*(ζ-ξ))*s) := by fun_prop
  rw [intervalIntegral.integral_add (f := fun _ : ℝ => 2*ξ+k) (g := fun s => 2*(ζ-ξ)*s)
    intervalIntegrable_const (hc.intervalIntegrable ..),intervalIntegral.integral_const_mul,
    integral_id,intervalIntegral.integral_const]
  simp
  ring

private theorem averaged_columns {ξ ζ u v : ℝ} (hx : |ξ| ≤ Z) (hy : |ζ| ≤ Z)
    (hu : |u| ≤ 1/8) (hv : |v| ≤ 1/8) (span : |ζ-ξ| ≤ 1/2) :
    let x := source ξ (A05.graph k u ξ)
    let y := source ζ (A05.graph k v ζ)
    let P := physicalRate T k l (-H)
    let V := height T k l H
    |partialAverage P x y (0,1)+1| ≤ 3/8 ∧
    |partialAverage V x y (0,1)-1| ≤ H/8 ∧ |partialAverage V x y (1,0)| ≤ 1 := by
  let line := segmentPoint (source ξ (A05.graph k u ξ)) (source ζ (A05.graph k v ζ))
  have path (s : ℝ) (hs : s ∈ Icc 0 1) := short_chord (k := k) hx hy hu hv span hs
  have cols (s : ℝ) (hs : s ∈ Icc 0 1) :=
    physical_columns b (path s hs).1 ((path s hs).2.trans_lt (by norm_num))
  have smooth (s : ℝ) (hs : s ∈ Icc 0 1) :=
    step_smooth b (b.mem_domain (path s hs).1 ((path s hs).2.trans_lt (by norm_num)))
  have lineCont : Continuous line := by unfold line segmentPoint; fun_prop
  have colCont {F : Plane → ℝ} (d : Plane) (h : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ω F (line s)) :
      ContinuousOn (fun s => fderiv ℝ F (line s) d) (Icc 0 1) := by
    intro s hs
    exact (((h s hs).continuousAt_fderiv (by decide)).comp lineCont.continuousAt
      |>.clm_apply continuousAt_const).continuousWithinAt
  have V : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ω (height T k l H) (line s) :=
    fun s hs => (smooth s hs).1.snd
  refine ⟨?_,average_close (colCont _ V) (fun s hs => (cols s hs).2.1),?_⟩
  · simpa only [sub_neg_eq_add,partialAverage,line] using average_close (c := -1)
      (colCont (0,1) (fun s hs => (smooth s hs).2))
      (fun s hs => by simpa only [sub_neg_eq_add, line, source] using (cols s hs).1)
  · simpa only [sub_zero,partialAverage,line] using average_close (c := 0) (colCont (1,0) V)
      (fun s hs => by simpa only [sub_zero, line, source] using (cols s hs).2.2)

/-- Coarse S4 damping of the physical A02 multiplier, including the diagonal chord.
The graph is a translate of the A06 parabola and the numerical source is on the outward half-line. -/
theorem aligned_damping {ξ ζ u v : ℝ} (hx : |ξ| ≤ Z) (hy : |ζ| ≤ Z) (outward : 0 ≤ ζ)
    (hu : |u| ≤ 1/8) (hv : |v| ≤ 1/8) (span : |ζ-ξ| ≤ 1/2) :
    let x := source ξ (A05.graph k u ξ)
    let y := source ζ (A05.graph k v ζ)
    let P := physicalRate T k l (-H)
    let V := height T k l H
    let M := multiplier H (partialAverage P x y (1,0)) (partialAverage P x y (0,1))
      (partialAverage V x y (1,0)) (partialAverage V x y (0,1)) (graphAverage (A05.graph k u) ξ ζ)
    1/2 ≤ M ∧ Real.log M ≤ -(1/2)*H*ζ + 9*H := by
  let x := source ξ (A05.graph k u ξ)
  let y := source ζ (A05.graph k v ζ)
  let pz := partialAverage (physicalRate T k l (-H)) x y (1,0)
  let pv := partialAverage (physicalRate T k l (-H)) x y (0,1)
  let vz := partialAverage (height T k l H) x y (1,0)
  let vv := partialAverage (height T k l H) x y (0,1)
  let es := graphAverage (A05.graph k u) ξ ζ
  let a := pv/(1-H*pz)
  let den := 1-H*a*es
  let M := (vv+H*a*vz)/den
  change 1/2 ≤ M ∧ Real.log M ≤ _
  obtain ⟨p,_,d₁,d₂⟩ := chord_denominators T b.rows b.weights b.parameter b.tilt b.step_pos.le
    hx hy b.small hu hv span
  obtain ⟨py,vy,vx⟩ := averaged_columns b hx hy hu hv span
  change |H*pz| ≤ 1/4 at p
  change 3/4 ≤ 1-H*pz at d₁
  change 2/3 ≤ den at d₂
  change |pv+1| ≤ 3/8 at py
  change |vv-1| ≤ H/8 at vy
  change |vz| ≤ 1 at vx
  have dpos : 0 < 1-H*pz := by linarith only [d₁]
  have aLo : -2 ≤ a := (le_div_iff₀ dpos).mpr (by linarith only [(abs_le.mp py).1,d₁])
  have aHi : a ≤ -(1/2) := (div_le_iff₀ dpos).mpr (by linarith only [(abs_le.mp py).2,(abs_le.mp p).1])
  have aAbs : |a| ≤ 2 := abs_le.mpr ⟨aLo,by linarith only [aHi]⟩
  have slope : es = ξ+ζ+k := graph_average k u ξ ζ
  have sAbs : |es| ≤ 2*Z+1 := by
    rw [slope]
    exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (by linarith)) b.tilt)
  have correction : |H*a*es| ≤ 1/3 := by
    rw [abs_mul,abs_mul,abs_of_pos b.step_pos]
    have bound := mul_le_mul (mul_le_mul_of_nonneg_left aAbs b.step_pos.le) sAbs
      (abs_nonneg _) (mul_nonneg b.step_pos.le (by norm_num))
    nlinarith only [bound,b.small,b.step_pos]
  have denTop : den ≤ 4/3 := by dsimp only [den]; linarith only [(abs_le.mp correction).1]
  have denPos : 0 < den := by linarith only [d₂]
  have cross : |a*vz| ≤ 2 := by rw [abs_mul]; simpa using mul_le_mul aAbs vx (abs_nonneg _) (by norm_num)
  have lo : 1/2 ≤ M := (le_div_iff₀ denPos).mpr (by
    linarith only [(abs_le.mp vy).1, mul_le_mul_of_nonneg_left (abs_le.mp cross).1 b.step_pos.le,
      denTop, b.step_le])
  have offset : |ξ-ζ+k| ≤ 3/2 := (abs_add_le ..).trans (by rw [abs_sub_comm]; linarith [b.tilt])
  have damping : a*es ≤ -ζ+3 := by
    have loss : a*(ξ-ζ+k) ≤ 3 := (le_abs_self _).trans (by
      rw [abs_mul]
      linarith only [mul_le_mul aAbs offset (abs_nonneg _) (by norm_num)])
    rw [slope]
    linarith only [mul_le_mul_of_nonneg_right aHi outward,loss]
  have value : M ≤ 1 + (-(1/2)*H*ζ + 9*H) := by
    apply (div_le_iff₀ denPos).mpr
    have decay := mul_le_mul_of_nonneg_left (show den ≤ 2 by linarith only [denTop])
      (mul_nonneg b.step_pos.le outward)
    have loss := mul_le_mul_of_nonneg_left d₂ b.step_pos.le
    have normal := mul_le_mul_of_nonneg_left damping b.step_pos.le
    have numerator := mul_le_mul_of_nonneg_left (abs_le.mp cross).2 b.step_pos.le
    have deq : den = 1-H*a*es := rfl
    linarith only [deq,(abs_le.mp vy).2,numerator,normal,decay,loss,b.step_pos]
  exact ⟨lo,(Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) lo)).trans (by linarith only [value])⟩


def rates : Rates := ⟨1/4,3/4,1/2,9,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem bounds_of_cell {w : ℝ → ℝ} {u : ℝ} {z ξ : ℕ → ℝ} {i : ℕ}
    (hx : |ξ (i+1)| ≤ Z) (hy : |z (i+1)| ≤ Z) (outward : 0 ≤ z (i+1))
    (hu : |u| ≤ 1/8) (hv : |w (z (i+1))-A05.graph k 0 (z (i+1))| ≤ 1/8)
    (cell : (schedule T k l H w u z ξ).Cell i) :
    (schedule T k l H w u z ξ).StepBounds rates i := by
  let v := w (z (i+1))-A05.graph k 0 (z (i+1))
  have e : A05.graph k v (z (i+1)) = w (z (i+1)) := by dsimp [v,A05.graph]; ring
  have nu := congrArg Prod.fst cell.numerical
  have co := cell.comparison
  change (CommonTarget.targetMap H (physicalRate T k l (-H)) (height T k l H) (source (z (i+1)) (w (z (i+1))))).1 = z i at nu
  change (CommonTarget.targetMap H (physicalRate T k l (-H)) (height T k l H) (source (ξ (i+1)) (A05.graph k u (ξ (i+1))))).1 = z i at co
  rw [target_eq_step, ← e, step_graph_fst] at nu
  rw [target_eq_step, step_graph_fst] at co
  have span := (aligned_span b hx hy hu hv (co.trans nu.symm)).trans (show H/2 ≤ 1/2 by linarith [b.step_le])
  obtain ⟨lo,logM⟩ := aligned_damping b hx hy outward hu hv span
  rw [e] at lo logM
  refine ⟨?_,lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) lo, logM⟩
  change 1/4 ≤ rate T k l (-H) (straighten k (source (z (i+1)) (w (z (i+1))))) ∧ _ ≤ 3/4
  rw [← e, straighten_graph]
  exact speed b hy hv

/-- An actual numerical prefix with room to search outward from each target.
The caller fixes its length and the numerical heights at its nodes. -/
structure NumericalPrefix (T : Table n) (k l H Z : ℝ) (w : ℝ → ℝ) (z : ℕ → ℝ) (N : ℕ) : Prop where
  section_node : z 0 = 0
  source_box : ∀ i < N, |z (i+1)| ≤ Z ∧ |w (z (i+1))-A05.graph k 0 (z (i+1))| ≤ 1/8
  room : ∀ i < N, z i + H ≤ Z
  numerical : ∀ i < N, step T k l H (source (z (i+1)) (w (z (i+1)))) = source (z i) (w (z i))

/-- Choose the actual comparator preimages. Numerical endpoints, tube containment and room
are the geometric inputs. Speed, aligned log decay and both denominator tests are discharged. -/
theorem realize_prefix {w : ℝ → ℝ} {u : ℝ} {z : ℕ → ℝ} {N : ℕ} (hu : |u| ≤ 1/8)
    (p : NumericalPrefix T k l H Z w z N) :
    ∃ ξ : ℕ → ℝ, ∀ i < N, let s := schedule T k l H w u z ξ
      ξ (i+1) ∈ Icc (z i) (z i+H) ∧ s.Cell i ∧ s.StepBounds rates i := by
  have increasing (i : ℕ) (hi : i < N) : z i < z (i+1) := by
    let W := w (z (i+1))-A05.graph k 0 (z (i+1))
    have e : A05.graph k W (z (i+1)) = w (z (i+1)) := by dsimp [W,A05.graph]; ring
    have v := (speed b (p.source_box i hi).1 (p.source_box i hi).2).1
    have num := congrArg Prod.fst (p.numerical i hi)
    rw [← e,step_graph_fst] at num
    change z (i+1)-H*rate T k l (-H) (z (i+1),W) = z i at num
    change 1/4 ≤ rate T k l (-H) (z (i+1),W) at v
    linarith only [num,mul_le_mul_of_nonneg_left v b.step_pos.le,b.step_pos]
  have nonneg (i : ℕ) (hi : i ≤ N) : 0 ≤ z i := by
    induction i with
    | zero => rw [p.section_node]
    | succ i ih => exact (ih (by omega)).trans (increasing i (by omega)).le
  have search (i : ℕ) : ∃ x, i < N →
      x ∈ Icc (z i) (z i+H) ∧ projection T k l H u x = z i := by
    by_cases hi : i < N
    · obtain ⟨x,hx,eq,_⟩ := comparison_preimage b hu ((neg_nonpos.mpr b.radius).trans (nonneg i hi.le))
        (p.room i hi)
      exact ⟨x,fun _ => ⟨hx,eq⟩⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose pre hpre using search
  let ξ := fun j => pre (j-1)
  refine ⟨ξ,?_⟩
  intro i hi
  have spec : ξ (i+1) ∈ Icc (z i) (z i+H) ∧ projection T k l H u (ξ (i+1)) = z i := by
    simpa only [ξ,Nat.add_sub_cancel] using hpre i hi
  have hx : |ξ (i+1)| ≤ Z := abs_le.mpr ⟨(neg_nonpos.mpr b.radius).trans ((nonneg i hi.le).trans spec.1.1),
    spec.1.2.trans (p.room i hi)⟩
  obtain ⟨hy,hv⟩ := p.source_box i hi
  have cell := cell_of_step b hx hy hu hv (p.numerical i hi) ((step_graph_fst ..).trans spec.2)
  exact ⟨spec.1,cell,bounds_of_cell b hx hy (nonneg _ hi) hu hv cell⟩

/-- Value transport through the section. The signed local residual budget and the terminal
gap budget concern this same realized schedule and are still arguments of the inequality. -/
theorem prefix_transport {w : ℝ → ℝ} {u : ℝ} {z : ℕ → ℝ} {N : ℕ} (hu : |u| ≤ 1/8)
    (p : NumericalPrefix T k l H Z w z N) :
    ∃ ξ : ℕ → ℝ, let s := schedule T k l H w u z ξ
      (∀ i < N, ξ (i+1) ∈ Icc (z i) (z i+H) ∧ s.Cell i ∧ s.StepBounds rates i) ∧
      s.gap 0 = s.weight N * s.gap N + ∑ i ∈ Finset.range N, s.weight i * s.defect i ∧
      (∀ j ≤ N, 0 < s.weight j ∧ s.weight j ≤ rates.envelope 0 (z j)) ∧
      ∀ (side : ℝ) (Q : ℝ → ℝ) (E : ℕ → ℝ) (terminal : ℝ),
        |s.gap N| ≤ H^2 * terminal →
        (∀ i < N, |s.defect i + side*H^3*Q (ξ (i+1))| ≤ H^3*E i) →
        |(w 0-s.e 0)/H^2 + side*H*∑ i ∈ Finset.range N, s.weight i * Q (ξ (i+1))| ≤
          rates.envelope 0 (z N)*terminal + H*∑ i ∈ Finset.range N, rates.envelope 0 (z i)*E i := by
  obtain ⟨ξ,data⟩ := realize_prefix b hu p
  let s := schedule T k l H w u z ξ
  have cells (i : ℕ) (hi : i < N) : s.Cell i := (data i hi).2.1
  have bounds (i : ℕ) (hi : i < N) : s.StepBounds rates i := (data i hi).2.2
  exact ⟨ξ,data,s.finite_green cells,fun _ hj => s.weight_le b.step_pos p.section_node cells bounds hj,
    s.matched_section_error b.step_pos p.section_node cells bounds⟩

end
end RKPilot.SmallStep.CoupledTransport
