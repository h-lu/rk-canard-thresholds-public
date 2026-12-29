module
public import RKPilot.StoppedFoldChain

/-! Aligned transport for a spatially varying comparator on a stopped fold chain. -/
@[expose] public section
namespace RKPilot.SmallStep.CoupledTransport
open Set A06 ParallelWeightedTransport
open CommonTarget (source partialAverage graphAverage multiplier)
noncomputable section

variable {n : ℕ} {T : Table n} {k l H Z A : ℝ} {I : Set ℝ} {W V : ℝ → ℝ}

/-- Only the comparator excess needs a classical derivative for its physical chord average.
The open interval specifies where the same graph is available for evaluation. -/
structure ComparisonProfile (Z : ℝ) (V : ℝ → ℝ) (I : Set ℝ) : Prop where
  isOpen : IsOpen I
  convex : Convex ℝ I
  contains : Icc 0 Z ⊆ I
  regular : ContDiffOn ℝ 1 V I
  bound : ∀ x ∈ Icc 0 Z, |V x| ≤ 1/8
  derivative : ∀ x ∈ Icc 0 Z, |deriv V x| ≤ 1

theorem ComparisonProfile.tube (v : ComparisonProfile Z V I) : TubeProfile Z V :=
  ⟨v.bound, Convex.lipschitzOnWith_of_nnNorm_deriv_le
    (fun x hx => (v.regular.contDiffAt (v.isOpen.mem_nhds (v.contains hx))).differentiableAt one_ne_zero)
    (fun x hx => by exact_mod_cast (show ‖deriv V x‖ ≤ (1:ℝ) from v.derivative x hx))
    (convex_Icc ..)⟩

/-- The slope correction has the same bound on a point chord as on a nondegenerate chord. -/
theorem ComparisonProfile.average_error (v : ComparisonProfile Z V I)
    {ξ ζ : ℝ} (hx : ξ ∈ Icc 0 Z) (hy : ζ ∈ Icc 0 Z) :
    |graphAverage (graphHeight k V) ξ ζ - graphAverage (A05.graph k (V ξ)) ξ ζ| ≤ 1 := by
  let x := fun s : ℝ => ξ+s*(ζ-ξ)
  have arg (s : ℝ) (hs : s ∈ Icc 0 1) : x s ∈ Icc 0 Z := by
    have h := (convex_Icc (0:ℝ) Z) hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    simpa only [smul_eq_mul,show (1-s)*ξ+s*ζ = x s by dsimp [x]; ring] using h
  have cx : Continuous x := by unfold x; fun_prop
  have regular (s : ℝ) (hs : s ∈ Icc 0 1) :=
    v.regular.contDiffAt (v.isOpen.mem_nhds (v.contains (arg s hs)))
  have split (s : ℝ) (hs : s ∈ Icc 0 1) :
      deriv (graphHeight k V) (x s) = deriv (A05.graph k (V ξ)) (x s) + deriv V (x s) := by
    have d := ((A05.graph_derivative k 0 (x s)).add
      ((regular s hs).differentiableAt one_ne_zero).hasDerivAt).deriv
    rw [(A05.graph_derivative ..).deriv]
    convert d using 2
    funext y
    simp [graphHeight, A05.graph]
  have dV : ContinuousOn (fun s => deriv V (x s)) (Icc 0 1) :=
    (v.regular.continuousOn_deriv_of_isOpen v.isOpen (by decide)).comp cx.continuousOn
      fun s hs => v.contains (arg s hs)
  have base : Continuous (fun s => deriv (A05.graph k (V ξ)) (x s)) := by
    simp_rw [(A05.graph_derivative ..).deriv]
    fun_prop
  have iv : IntervalIntegrable (fun s => deriv V (x s)) MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable (by simpa using dV)
  unfold graphAverage
  change |(∫ s in (0:ℝ)..1, deriv (graphHeight k V) (x s)) - (∫ s in (0:ℝ)..1, deriv (A05.graph k (V ξ)) (x s))| ≤ 1
  rw [intervalIntegral.integral_congr (fun s hs => split s (by simpa using hs)),
    intervalIntegral.integral_add (base.intervalIntegrable ..)
      iv, add_sub_cancel_left]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s => deriv V (x s))
    (C := 1) (a := (0:ℝ)) (b := 1)
    (fun s hs => v.derivative (x s) (arg s (Ioc_subset_Icc_self (by simpa using hs))))

def profileSchedule (T : Table n) (k l H : ℝ) (W V : ℝ → ℝ) (z ξ : ℕ → ℝ) : Schedule :=
  ⟨H, physicalRate T k l (-H), height T k l H, graphHeight k W, graphHeight k V, z, ξ⟩

def profileRates : Rates := ⟨1/4,3/4,1/2,13,by norm_num,by norm_num,by norm_num,by norm_num⟩

/-- Replacing the constant translate by the actual graph changes only the slope in
the normalized denominator. The partial averages still use the identical two inputs. -/
private theorem change_slope {pz pv vz vv m m₀ ζ H : ℝ}
    (hH : 0 < H) (d₁ : 3/4 ≤ 1-H*pz) (pvBound : |pv| ≤ 2)
    (dm : |m-m₀| ≤ 1) (den : 2/3 ≤ 1-H*(pv/(1-H*pz))*m)
    (old : 1/2 ≤ multiplier H pz pv vz vv m₀ ∧
      Real.log (multiplier H pz pv vz vv m₀) ≤ -(1/2)*H*ζ+9*H)
    (den₀ : 2/3 ≤ 1-H*(pv/(1-H*pz))*m₀) :
    0 < multiplier H pz pv vz vv m ∧ Real.log (multiplier H pz pv vz vv m) ≤ -(1/2)*H*ζ+13*H := by
  let a := pv/(1-H*pz)
  let D := 1-H*a*m
  let D₀ := 1-H*a*m₀
  have hD : 0 < D := by linarith only [den]
  have hD₀ : 0 < D₀ := by linarith only [den₀]
  have hfirst : 0 < 1-H*pz := by linarith only [d₁]
  have ha : |a| ≤ 8/3 := by
    rw [abs_div, abs_of_pos hfirst, div_le_iff₀ hfirst]
    linarith only [d₁,pvBound]
  have diff : |a*(m-m₀)| ≤ 8/3 := by
    rw [abs_mul]
    simpa using mul_le_mul ha dm (abs_nonneg _) (by norm_num)
  have ratio : D₀/D ≤ 1+4*H := (div_le_iff₀ hD).mpr (by
    have eq : D₀-D = H*(a*(m-m₀)) := by dsimp [D,D₀]; ring
    change 2/3 ≤ D at den
    linarith only [eq, mul_le_mul_of_nonneg_left ((le_abs_self _).trans diff) hH.le,
      mul_le_mul_of_nonneg_left den hH.le])
  have value : multiplier H pz pv vz vv m = multiplier H pz pv vz vv m₀ * (D₀/D) := by
    change _/D = _/D₀*(D₀/D)
    field_simp
  have oldpos : 0 < multiplier H pz pv vz vv m₀ := by linarith only [old.1]
  have rpos := div_pos hD₀ hD
  rw [value,Real.log_mul oldpos.ne' rpos.ne']
  exact ⟨mul_pos oldpos rpos, by linarith only [old.2,Real.log_le_sub_one_of_pos rpos,ratio]⟩

variable (b : Box T k l H Z)
include b

/-- At fixed abscissa the physical vertical column is negative, so raising the input
height increases the projected abscissa of the inward RK step. -/
theorem projection_strictMono_height {x : ℝ} (hx : |x| ≤ Z) :
    StrictMonoOn (fun v => projection T k l H v x) (Icc (-(1/8)) (1/8)) := by
  let P := rate T k l (-H)
  have dom {v : ℝ} (hv : v ∈ Icc (-(1/8)) (1/8)) :=
    b.mem_domain hx ((abs_le.mpr hv).trans_lt (by norm_num : (1:ℝ)/8 < 1/4))
  have anti : StrictAntiOn (fun v => P (x,v)) (Icc (-(1/8)) (1/8)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..)
    · intro v hv
      exact ((rate_smooth T zero_le_one b.rows b.parameter (dom hv)).continuousAt.comp
        (f := fun v => (x,v)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    · intro v hv
      have mem := interior_subset hv
      have d := (rate_smooth T zero_le_one b.rows b.parameter (dom mem)).differentiableAt (by decide)
      have line := d.hasFDerivAt.comp_hasDerivAt v ((hasDerivAt_const v x).prodMk (hasDerivAt_id' v))
      let q := source x (A05.graph k v x)
      have w : |(straighten k q).2| < 1/4 := by
        simpa only [q,straighten_graph] using (dom mem).2
      have py := (physical_columns (q := q) b hx w).1
      have par := (physical_partials T zero_le_one b.rows b.parameter (by simpa only [q,straighten_graph] using dom mem : (-H,straighten k q) ∈ domain 1 k)).2
      rw [par,show straighten k q = (x,v) from straighten_graph ..] at py
      rw [show deriv (fun t => P (x,t)) v = _ from line.deriv]
      linarith only [(abs_le.mp py).2]
  intro a ha d hd had
  have drop := mul_lt_mul_of_pos_left (anti ha hd had) b.step_pos
  change H*rate T k l (-H) (x,d) < H*rate T k l (-H) (x,a) at drop
  unfold projection
  linarith only [drop]

/-- The S4.1 cell for a varying comparator, including both original denominator margins
and the logarithmic estimate on the aligned multiplier. -/
theorem profile_cell {z ξ : ℕ → ℝ} {i : ℕ} (w : TubeProfile Z W) (v : ComparisonProfile Z V I)
    (hx : ξ (i+1) ∈ Icc 0 Z) (hy : z (i+1) ∈ Icc 0 Z)
    (numerical : step T k l H (source (z (i+1)) (graphHeight k W (z (i+1)))) =
      source (z i) (graphHeight k W (z i)))
    (comparison : graphBase T k l H V (ξ (i+1)) = z i) :
    let s := profileSchedule T k l H W V z ξ
    let x := s.comparisonInput (i+1)
    let y := s.numericalInput (i+1)
    let pz := partialAverage s.rate x y (1,0)
    let pv := partialAverage s.rate x y (0,1)
    let m := graphAverage s.e (ξ (i+1)) (z (i+1))
    s.Cell i ∧ s.StepBounds profileRates i ∧ 3/4 ≤ 1-H*pz ∧ 2/3 ≤ 1-H*(pv/(1-H*pz))*m := by
  let s := profileSchedule T k l H W V z ξ
  let c := ξ (i+1)
  let d := z (i+1)
  let x := s.comparisonInput (i+1)
  let y := s.numericalInput (i+1)
  let pz := partialAverage s.rate x y (1,0)
  let pv := partialAverage s.rate x y (0,1)
  let m := graphAverage s.e c d
  let m₀ := graphAverage (A05.graph k (V c)) c d
  have hc : |c| ≤ Z := (abs_of_nonneg hx.1).le.trans hx.2
  have hd : |d| ≤ Z := (abs_of_nonneg hy.1).le.trans hy.2
  have hv := v.bound c hx
  have hw := w.bound d hy
  have target : graphBase T k l H W d = z i := (step_graph_fst ..).symm.trans (congrArg Prod.fst numerical)
  have span := (aligned_span b hc hd hv hw (comparison.trans target.symm)).trans
    (show H/2 ≤ 1/2 by linarith only [b.step_le])
  obtain ⟨D,xc,yc,oldC⟩ := chord_c1 b hc hd hv hw span
  have chart : CommonTarget.C1Cell s.rate s.height s.e D I := by
    refine ⟨oldC.tube_open,oldC.tube_convex,v.isOpen,v.convex,oldC.P_c1,oldC.V_c1,?_⟩
    change ContDiffOn ℝ 1 (fun x => x^2+k*x-1/2+V x) I
    exact ContDiffOn.add (by fun_prop) v.regular
  obtain ⟨hp,_,d₁,d₀⟩ := chord_denominators T b.rows b.weights b.parameter b.tilt b.step_pos.le
    hc hd b.small hv hw span
  change |H*pz| ≤ 1/4 at hp
  change 3/4 ≤ 1-H*pz at d₁
  change 2/3 ≤ 1-H*(pv/(1-H*pz))*m₀ at d₀
  have col : |pv| ≤ 2 := by
    apply (show |pv| ≤ 2*|1-(0:ℝ)| from ?_).trans_eq (by norm_num)
    apply intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => fderiv ℝ s.rate (CommonTarget.segmentPoint x y t) (0,1))
    intro t ht
    obtain ⟨hz,heightBound⟩ := short_chord (k := k) hc hd hv hw span (Ioc_subset_Icc_self (by simpa using ht))
    exact (pointwise_margins T b.rows b.weights b.parameter b.tilt b.step_pos.le hz b.small
      (heightBound.trans_lt (by norm_num))).2
  have dm : |m-m₀| ≤ 1 := v.average_error hx hy
  have slope : |m| ≤ 2*Z+2 := by
    have base : |m₀| ≤ 2*Z+1 := by
      rw [show m₀ = c+d+k from graph_average ..]
      exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (by linarith)) b.tilt)
    have tri := abs_add_le (m-m₀) m₀
    rw [sub_add_cancel] at tri
    linarith only [tri,dm,base]
  have small : |H*pv*m| ≤ 1/4 := by
    rw [abs_mul,abs_mul,abs_of_pos b.step_pos]
    have est := mul_le_mul (mul_le_mul_of_nonneg_left col b.step_pos.le) slope
      (abs_nonneg _) (mul_nonneg b.step_pos.le (by norm_num))
    nlinarith only [est,b.small]
  have den := (CommonTarget.denominator_margins hp small).2
  have num : CommonTarget.targetMap H s.rate s.height y = s.numericalInput i :=
    (target_eq_step ..).trans numerical
  have comp : (CommonTarget.targetMap H s.rate s.height x).1 = z i :=
    (congrArg Prod.fst (target_eq_step ..)).trans ((step_graph_fst ..).trans comparison)
  have cell := s.cell_of_c1 chart (v.contains hx) (v.contains hy) xc yc num comp hp small
  have old := aligned_damping b hc hd hy.1 hv hw span
  have factor := change_slope b.step_pos d₁ col dm den old d₀
  have sp := speed b hd hw
  refine ⟨cell,⟨?_,factor.1,factor.2⟩,d₁,den⟩
  change 1/4 ≤ physicalRate T k l (-H) (source d (A05.graph k (W d) d)) ∧
    physicalRate T k l (-H) (source d (A05.graph k (W d) d)) ≤ 3/4
  simpa only [physicalRate,Function.comp_apply,straighten_graph] using
    (show 1/4 ≤ rate T k l (-H) (d,W d) ∧ rate T k l (-H) (d,W d) ≤ 3/4 from sp)

/-- A stopped numerical orbit with a separately aligned comparator input at each target. -/
structure ComparedChain (T : Table n) (k l H Z A : ℝ) (W V : ℝ → ℝ) (z ξ : ℕ → ℝ)
    (N : ℕ) : Prop extends StoppedChain T k l H Z A W z N where
  comparison : ∀ i < N, ξ (i+1) ∈ Icc 0 Z ∧ graphBase T k l H V (ξ (i+1)) = z i ∧
    ξ (i+1)-z i ∈ Icc (H/4) (3*H/4) ∧
    ∀ x ∈ Icc 0 Z, graphBase T k l H V x = z i → x = ξ (i+1)
  cells : ∀ i < N, (profileSchedule T k l H W V z ξ).Cell i
  bounds : ∀ i < N, (profileSchedule T k l H W V z ξ).StepBounds profileRates i

/-- Realize the S4.1 geometry from a retained invariant graph and a comparator. -/
theorem stopped_comparison (w : TubeProfile Z W) (inv : InwardInvariant T k l H Z W)
    (v : ComparisonProfile Z V I) (hA : 0 < A) (room : A+H ≤ Z) :
    ∃ (z ξ : ℕ → ℝ) (N : ℕ), ComparedChain T k l H Z A W V z ξ N := by
  obtain ⟨z,N,c⟩ := exists_stopped_chain b w inv hA room
  let pre := fun i : ℕ => if hi : i < N then
    (graph_predecessor b v.tube (c.nodes i hi.le).1 (c.room i hi)).choose else 0
  let ξ := fun j => pre (j-1)
  have spec (i : ℕ) (hi : i < N) : ξ (i+1) ∈ Icc 0 Z ∧
      graphBase T k l H V (ξ (i+1)) = z i ∧ ξ (i+1)-z i ∈ Icc (H/4) (3*H/4) ∧
      ∀ x ∈ Icc 0 Z, graphBase T k l H V x = z i → x = ξ (i+1) := by
    simpa only [ξ,Nat.add_sub_cancel,pre,dite_eq_left hi] using
      (graph_predecessor b v.tube (c.nodes i hi.le).1 (c.room i hi)).choose_spec
  have cell (i : ℕ) (hi : i < N) := profile_cell (ξ := ξ) b w v (spec i hi).1
    (c.nodes (i+1) hi) (c.numerical i hi) (spec i hi).2.1
  exact ⟨z,ξ,N,c,spec,fun i hi => (cell i hi).1,fun i hi => (cell i hi).2.1⟩

variable {z ξ : ℕ → ℝ} {N : ℕ}
variable (c : ComparedChain T k l H Z A W V z ξ N)
include c

/-- Common-target inputs are separated precisely when the heights at the numerical
source are separated, with the sign determined by the physical vertical column. -/
theorem ComparedChain.preimage_lt_iff (w : TubeProfile Z W) (v : TubeProfile Z V)
    (i : ℕ) (hi : i < N) :
    ξ (i+1) < z (i+1) ↔ W (z (i+1)) < V (z (i+1)) := by
  let x := z (i+1)
  have hx := c.nodes (i+1) hi
  have ec := (c.comparison i hi).2.1
  have en : graphBase T k l H W x = z i :=
    (step_graph_fst ..).symm.trans (congrArg Prod.fst (c.numerical i hi))
  rw [← (graphBase_strictMono b v).lt_iff_lt (c.comparison i hi).1 hx,ec,← en]
  exact (projection_strictMono_height b (c.source_box i hi).1).lt_iff_lt
    (abs_le.mp (w.bound x hx)) (abs_le.mp (v.bound x hx))

omit b in
/-- The two graph heights at zero equal the transported terminal difference and signed
local defects. Each defect is evaluated at its comparator predecessor. -/
theorem ComparedChain.section_formula :
    let s := profileSchedule T k l H W V z ξ
    graphHeight k W 0 - graphHeight k V 0 =
      s.weight N*(W (z N)-V (z N)) + ∑ i ∈ Finset.range N, s.weight i*s.defect i := by
  let s := profileSchedule T k l H W V z ξ
  have g (i : ℕ) : s.gap i = W (z i) - V (z i) := by dsimp [s,Schedule.gap,profileSchedule,graphHeight,A05.graph]; ring
  have eq := s.finite_green c.cells
  rw [g N] at eq
  simpa only [s,Schedule.gap,profileSchedule,c.section_node] using eq

/-- S4.22 at value level. The numerical and comparator heights are taken at the same
terminal abscissa, even when their preimages on the last cell differ. -/
theorem ComparedChain.independent_terminal (w : TubeProfile Z W) (v : TubeProfile Z V)
    (hA : 0 ≤ A) :
    let s := profileSchedule T k l H W V z ξ
    |s.weight N * s.gap N| ≤ Real.exp (4056-A^2/6)/4 := by
  let s := profileSchedule T k l H W V z ξ
  obtain ⟨pos,upper⟩ := s.weight_le b.step_pos c.section_node c.cells c.bounds (j := N) le_rfl
  have diff : s.gap N = W (z N) - V (z N) := by dsimp [s,Schedule.gap,profileSchedule,graphHeight,A05.graph]; ring
  have gap : |s.gap N| ≤ 1/4 := by
    rw [diff]
    linarith only [abs_sub (W (z N)) (V (z N)),w.bound _ (c.nodes N le_rfl),v.bound _ (c.nodes N le_rfl)]
  have gaussian : profileRates.envelope 0 (z N) ≤ Real.exp (4056-A^2/6) := by
    apply Real.exp_le_exp.mpr
    have sq := mul_self_le_mul_self hA c.terminal.1
    dsimp [profileRates,Rates.envelope,Rates.exponent]
    nlinarith only [sq]
  change |s.weight N * s.gap N| ≤ _
  rw [abs_mul,abs_of_pos pos]
  exact (mul_le_mul (upper.trans gaussian) gap (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)

/-- Two invariant RK selections in the tube (S2.5, at a fixed parameter).
Invariance removes the comparator defects on these same aligned cells. -/
theorem ComparedChain.invariant_gap (w : TubeProfile Z W) (v : TubeProfile Z V)
    (inv : InwardInvariant T k l H Z V) (hA : 0 ≤ A) :
    let s := profileSchedule T k l H W V z ξ
    (∀ i < N, s.defect i = 0) ∧
    W 0-V 0 = s.weight N*(W (z N)-V (z N)) ∧
    |W 0-V 0| ≤ Real.exp (4056-A^2/6)/4 := by
  let s := profileSchedule T k l H W V z ξ
  have zero (i : ℕ) (hi : i < N) : s.defect i = 0 := by
    obtain ⟨hx,eq,_⟩ := c.comparison i hi
    have out := inv _ hx (eq ▸ c.nodes i hi.le)
    rw [eq] at out
    exact sub_eq_zero.mpr out
  have vanish : ∑ i ∈ Finset.range N, s.weight i*s.defect i = 0 := Finset.sum_eq_zero
    fun i hi => by rw [zero i (Finset.mem_range.mp hi),mul_zero]
  have green := c.section_formula
  change graphHeight k W 0-graphHeight k V 0 = _ + ∑ i ∈ Finset.range N, s.weight i*s.defect i at green
  rw [vanish,add_zero] at green
  have gap (x : ℝ) : graphHeight k W x-graphHeight k V x = W x-V x := by dsimp [graphHeight,A05.graph]; ring
  rw [gap] at green
  refine ⟨zero,green,?_⟩
  rw [green,← gap (z N)]
  exact c.independent_terminal b w v hA

/-- S4.23 at value level. The terminal budget is required only on the stopping collar.
The source estimate retains the wing sign and the actual comparator abscissae. -/
theorem ComparedChain.matched_bound (side : ℝ) (Q : ℝ → ℝ) (E : ℕ → ℝ) (B : ℝ)
    (terminal : ∀ x ∈ Ico A (A+3*H/4), |W x-V x| ≤ H^2*B)
    (localError : ∀ i < N, |(profileSchedule T k l H W V z ξ).defect i +
      side*H^3*Q (ξ (i+1))| ≤ H^3*E i) :
    let s := profileSchedule T k l H W V z ξ
    |(s.w 0-s.e 0)/H^2 + side*H*∑ i ∈ Finset.range N, s.weight i * Q (ξ (i+1))| ≤
      profileRates.envelope 0 (z N)*B + H*∑ i ∈ Finset.range N, profileRates.envelope 0 (z i)*E i := by
  let s := profileSchedule T k l H W V z ξ
  apply s.matched_section_error b.step_pos c.section_node c.cells c.bounds side Q E B _ localError
  change |A05.graph k (W (z N)) (z N)-A05.graph k (V (z N)) (z N)| ≤ H^2*B
  simpa only [A05.graph,add_sub_add_left_eq_sub] using terminal (z N) c.terminal

end
end RKPilot.SmallStep.CoupledTransport
