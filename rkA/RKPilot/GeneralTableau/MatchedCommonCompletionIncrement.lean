module
public import RKPilot.GeneralTableau.MatchedCommonCompletionField
import all RKPilot.GeneralTableau.StageMap

/-! The new exact-flow completion on its actual reference graph:
uniform physical RK-minus-flow difference followed by the anchored
extension. The proof keeps the full detuning buffer, both
orientations, and the original physical stage solve. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

theorem canonical_buffer_room {δ d : ℝ} (δp : 0<δ)
    (room : ‖((2*δ,(2*δ)^2):Plane)‖<d/2) :
    ∃ m>0, m≤δ/512 ∧ ∃ b>0, ∀ x : ℝ, |x|≤2*δ+3*m →
      ‖((x,x^2):Plane)‖≤d/2-b := by
  let f := fun s : ℝ => max (2*δ+3*s) ((2*δ+3*s)^2)
  have fcont : Continuous f := by dsimp [f]; fun_prop
  have f0 : f 0<d/2 := by
    convert room using 1
    simp [f,Prod.norm_def,Real.norm_eq_abs,abs_of_pos δp]
  let b := (d/2-f 0)/2
  have bp : 0<b := by dsimp [b]; linarith
  have near : ∀ᶠ s in 𝓝 (0:ℝ), f s<d/2-b :=
    fcont.continuousAt.eventually_lt continuousAt_const (by dsimp [b]; linarith)
  obtain ⟨ε,ep,near⟩ := Metric.mem_nhds_iff.mp near
  let m := min (δ/512) (ε/2)
  have mp : 0<m := lt_min (by positivity) (half_pos ep)
  have mm : m≤δ/512 := min_le_left ..
  have vm : f m<d/2-b := near (by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos mp]
    exact (min_le_right .. : m≤ε/2).trans_lt (half_lt_self ep))
  refine ⟨m,mp,mm,b,bp,fun x hx => ?_⟩
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg x)]
  apply max_le
  · exact hx.trans ((le_max_left _ _ : 2*δ+3*m≤f m).trans vm.le)
  · rw [← sq_abs x]
    exact (pow_le_pow_left₀ (abs_nonneg x) hx 2).trans ((le_max_right _ _ : (2*δ+3*m)^2≤f m).trans vm.le)

/-- Uniform physical analytic jets of the genuine canonical polynomial
field on the fixed stage ball, with the entire bounded L interval. -/
theorem canonical_uniform_physical_jets {ρ : Radii} (d W : ℝ) (_W0 : 0≤W) :
    ∃ K≥(1:ℝ), ∀ ν∈Icc (0:ℝ) 1, ∀ L : ℝ, |L|≤W →
      ∀ p : Plane, ‖p‖≤d → JetBound (𝕜:=ℝ) 4 K (vector (canonicalDatum ρ) ν (ν*L)) p := by
  let V := fun q : Plane × Plane => vector (canonicalDatum ρ) q.2.1 q.2.2 q.1
  have reg : ContDiff ℝ ω V := by
    have eq : V=fun q : Plane × Plane => (q.1.1^2-q.1.2,q.2.1*(q.1.1-q.2.2)) := by
      funext q; exact canonical_vector _ _ _
    rw [eq]; fun_prop
  let box := closedBall (0:Plane) d ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (-W) W)
  have compact : IsCompact box := isCompact_closedBall .. |>.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨K,K1,j⟩ := compact_finite_jet_bound compact (fun _ _ => (reg.of_le (by simp)).contDiffAt) 4
  refine ⟨K,K1,fun ν hn L hL p hp => ?_⟩
  have lam : |ν*L|≤W := by
    rw [abs_mul,abs_of_nonneg hn.1]
    exact (mul_le_mul hn.2 hL (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have mem : (p,(ν,ν*L))∈box := ⟨by simpa using hp,hn,abs_le.mp lam⟩
  have regp : ContDiffAt ℝ ω (fun p : Plane => V (p,(ν,ν*L))) p :=
    reg.contDiffAt.comp p (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨regp,fun k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k (fun p : Plane => V (p,(ν,ν*L))) p‖≤K
  rw [slice_jet (reg.contDiffAt : ContDiffAt ℝ ω V (p,(ν,ν*L))) k]
  apply ContinuousMultilinearMap.opNorm_le_bound (zero_le_one.trans K1)
  intro u
  let ins := ContinuousLinearMap.inl ℝ Plane Plane
  change ‖iteratedFDeriv ℝ k V (p,(ν,ν*L)) (fun i => ins (u i))‖≤_
  have b := (iteratedFDeriv ℝ k V (p,(ν,ν*L))).le_of_opNorm_le ((j _ mem).bound k hk) (fun i => ins (u i))
  simpa [ins,Prod.norm_def] using b

/-- Both physical vector scales on the actual graph, obtained here
from canonical tangency, rather than assumed as estimates for the
completed numerical map. -/
theorem canonical_reference_slow_scales {ρ : Radii} {φ : ℝ→ℝ} {ν x L A B X W : ℝ}
    {Sf : Plane→ℝ} (ν0 : 0≤ν) (ν1 : ν≤1)
    (A0 : 0≤A) (B0 : 0≤B)
    (φ0 : φ x=x^2) (vx : |x|≤X) (vl : |L|≤W)
    (v : |Sf (x,L)|≤A) (s : |axisPartial (1,0) Sf (x,L)|≤B)
    (tang : x-ν*L+2*x*Sf (x,L)+ν*Sf (x,L)*axisPartial (1,0) Sf (x,L)=0) :
    let q := chartInput φ ν (Sf (x,L)) (x,L)
    let V := vector (canonicalDatum ρ) ν (ν*L)
    ‖V q‖≤(A+X+W)*ν ∧ ‖fderiv ℝ V q (V q)‖≤A*(B+1)*ν^2 := by
  dsimp only
  let q := chartInput φ ν (Sf (x,L)) (x,L)
  let V := vector (canonicalDatum ρ) ν (ν*L)
  have Ve : V q=(-ν*Sf (x,L),ν*(x-ν*L)) := by
    unfold V q
    rw [canonical_vector]
    apply Prod.ext
    · change x^2-(φ x+ν*Sf (x,L))=-ν*Sf (x,L)
      rw [φ0]; ring
    · rfl
  have De : fderiv ℝ V q (V q)=(ν^2*Sf (x,L)*axisPartial (1,0) Sf (x,L),-ν^2*Sf (x,L)) := by
    unfold V
    rw [canonical_vector_derivative]
    change _=(ν^2*Sf (x,L)*axisPartial (1,0) Sf (x,L),-ν^2*Sf (x,L))
    have vq : vector (canonicalDatum ρ) ν (ν*L) q=(-ν*Sf (x,L),ν*(x-ν*L)) := Ve
    rw [vq]
    dsimp only [q,chartInput,liftHeight]
    apply Prod.ext
    · dsimp only; linear_combination -ν*tang
    · dsimp only; ring
  change ‖V q‖≤_ ∧ ‖fderiv ℝ V q (V q)‖≤_
  have X0 := (abs_nonneg _).trans vx
  have W0 := (abs_nonneg _).trans vl
  constructor
  · rw [Ve,norm_prod_le_iff]
    constructor
    · rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg ν0]
      calc ν*|Sf (x,L)|≤ν*A := mul_le_mul_of_nonneg_left v ν0
           _≤_ := by nlinarith only [mul_nonneg X0 ν0,mul_nonneg W0 ν0]
    · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ν0]
      have b : |x-ν*L|≤X+W := (abs_sub ..).trans (by
        rw [abs_mul,abs_of_nonneg ν0]
        exact add_le_add vx ((mul_le_mul ν1 vl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
      exact (mul_le_mul_of_nonneg_left b ν0).trans (by nlinarith only [mul_nonneg A0 ν0])
  · rw [De,norm_prod_le_iff]
    constructor
    · rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ν)]
      have b := mul_le_mul v s (abs_nonneg _) A0
      have b' := mul_le_mul_of_nonneg_left b (sq_nonneg ν)
      nlinarith only [b',mul_nonneg A0 (sq_nonneg ν)]
    · rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg ν)]
      have b := mul_le_mul_of_nonneg_left v (sq_nonneg ν)
      nlinarith only [b,mul_nonneg (mul_nonneg A0 B0) (sq_nonneg ν)]

/-- The restriction of the anchored extended increment to the
completed reference graph. The whole base is covered, not only
a boundary value at the outer endpoint. -/
def referenceIncrement {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ)
    (φ : ℝ→ℝ) (w : Wing) (d ν h : ℝ) (χ Sf : Plane→ℝ) (g : Plane→ℝ→Plane)
    (z : Plane) : State :=
  χ z • (originalMap T J φ w d ν h (z,Sf z)-referenceTimeMap Sf g h z)

def referenceCommonStep {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ)
    (φ : ℝ→ℝ) (w : Wing) (d ν h : ℝ) (χ Sf : Plane→ℝ) (g : Plane→ℝ→Plane)
    (z : Plane) : State :=
  referenceTimeMap Sf g h z+referenceIncrement T J φ w d ν h χ Sf g z

/-- This is exactly the graph restriction of the paper's anchored
formula for any ambient exact time map having these graph values. -/
theorem reference_common_readback {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ}
    {φ : ℝ→ℝ} {w : Wing} {d ν h : ℝ} {χ Sf : Plane→ℝ}
    {g : Plane→ℝ→Plane} {F : State→State} {z : Plane}
    (literal : F (z,Sf z)=referenceTimeMap Sf g h z) :
    commonMap F (anchoredDifference χ Sf (localDifference (originalMap T J φ w d ν h) F)) (z,Sf z)=
      referenceCommonStep T J φ w d ν h χ Sf g z := by
  simp [commonMap,anchored_on_graph,maskedDifference,localDifference,referenceCommonStep,referenceIncrement,literal]

set_option maxHeartbeats 1400000 in
/-- Sharp uniform value increment on the actual completed reference.
The local exact-flow trajectory is the restriction of the new field
time paths; it is not an independently prescribed boundary height. -/
theorem canonical_reference_increment_bound {ρ : Radii} {n : ℕ} {T : Table n}
    {U : Uniform} {w : Wing} {φ : ℝ→ℝ} {m d r H K Kf Bt α B A W : ℝ}
    {buf : CompletionBuffer U w m} {κ : ℝ} {Sf : Plane→ℝ} {g : Plane→ℝ→Plane}
    (valid : U.valid) (ms : m≤U.δ/512) (rp : 0<r) (r1 : r≤1) (Hp : 0<H)
    (dp : 0<d) (K0 : 0≤K) (Kf1 : 1≤Kf) (Bt1 : 1≤Bt) (α0 : 0≤α)
    (A0 : 0≤A) (B0 : 0≤B) (W0 : 0≤W)
    (curve : ∀ x, |x|≤3*U.δ → φ x=x^2)
    (room : ∀ x v, |x|≤2*U.δ+3*m → |v|≤A → ‖((x,x^2+r^2*v):Plane)‖≤d/2)
    (jet : ∀ L, |L|≤W → ∀ p, ‖p‖≤d → JetBound (𝕜:=ℝ) 4 Kf (vector (canonicalDatum ρ) (r^2) (r^2*L)) p)
    (det : ∀ L∈Icc (U.Llo-1) (U.Lhi+1), |L|≤W)
    (ref : boundedJointJet 6 B Sf) (strip : ∀ z, |Sf z|≤A)
    (tangent : ∀ z, buf.χ₁ z≠0 →
      z.1-r^2*z.2+2*z.1*Sf z+r^2*Sf z*axisPartial (1,0) Sf z=0)
    (path : ReferenceTimePaths w (r^2) κ H K buf.χ₁ Sf g)
    (move : 2*H*K≤min m (1/32:ℝ))
    (small : 2*H*Bt*Kf≤1/2) (stay : 2*H*Bt*Kf≤d/4) (flSmall : H*Kf≤1/2)
    (outRoom : H*Bt*Kf≤U.δ/4)
    (ord : orderTwo (oriented T w)) (row : A06.RowBound (oriented T w).1 Bt)
    (wt : ∑ i, |(oriented T w).2.1 i|≤Bt)
    (ca : |Cubic.alpha (oriented T w)|≤α) (cb : |Cubic.beta (oriented T w)|≤α) :
    let C := physicalIncrementBudget Kf Bt H (A+3*U.δ+W) (A*(B+1)) α
    ∀ h∈Ioc 0 H, ∀ z : Plane,
      ‖(referenceIncrement T (canonicalDatum ρ) φ w d (r^2) h buf.χ₀ Sf g z).1‖≤C*h^3*r^4 ∧
      |(referenceIncrement T (canonicalDatum ρ) φ w d (r^2) h buf.χ₀ Sf g z).2|≤(1+6*U.δ)*C*h^3*r^2 ∧
      (buf.χ₀ z≠0 → branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*z.2)) (ball 0 d)
        w.sign h (chartInput φ (r^2) (Sf z) z)
          (chartOutput (oriented T w) (canonicalDatum ρ) φ d (r^2) (w.sign*h) (Sf z) z)) := by
  let ν := r^2
  let C := physicalIncrementBudget Kf Bt H (A+3*U.δ+W) (A*(B+1)) α
  have νp : 0<ν := sq_pos_of_pos rp
  have ν1 : ν≤1 := pow_le_one₀ rp.le r1
  have δp := valid.1
  have C0 : 0≤C := by
    have b : 0≤cubicDefectBound Kf Bt H (A+3*U.δ+W) (A*(B+1)) := (zero_le_one.trans (le_max_left ..))
    unfold C physicalIncrementBudget
    positivity
  dsimp only
  intro h hh z
  have hp := hh.1
  by_cases hz : buf.χ₀ z=0
  · simp [referenceIncrement,hz]
    change 0≤C*h^3*r^4 ∧ 0≤(1+6*U.δ)*C*h^3*r^2
    constructor <;> positivity
  have support := buf.support₀ z hz
  have lbd := det _ support.2
  have sign : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have sq : w.sign^2=1 := by cases w <;> norm_num [Wing.sign]
  have m0 : 0≤m := (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) Hp.le) K0).trans (move.trans (min_le_left ..))
  have src : buf.χ₁ z=1 := buf.buffer z hz z (by rw [sub_self,norm_zero]; exact le_min m0 (by norm_num))
  have travel {t : ℝ} (ht : t∈Icc (-2*H) (2*H)) :
      ‖g z t-z‖≤min m (1/32:ℝ) :=
    ((path.travel z t ht).trans (mul_le_mul_of_nonneg_left
      (show |t|≤2*H from abs_le.mpr ⟨by linarith only [ht.1],ht.2⟩) K0)).trans (by linarith only [move])
  have xRoom {t : ℝ} (ht : t∈Icc (-2*H) (2*H)) : |(g z t).1|≤2*U.δ+3*m := by
    have b := abs_add_le ((g z t).1-z.1) z.1
    rw [sub_add_cancel] at b
    have d := (norm_fst_le (g z t-z)).trans ((travel ht).trans (min_le_left ..))
    change |(g z t).1-z.1|≤m at d
    linarith only [b,d,support.1]
  have one {t : ℝ} (ht : t∈Icc (-2*H) (2*H)) : buf.χ₁ (g z t)=1 := buf.buffer z hz _ (travel ht)
  have sbd : |axisPartial (1,0) Sf z|≤B := by
    have a := axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) ref
    simpa [norm_iteratedFDeriv_zero] using a.2 z 0 (by decide)
  let q := chartInput φ ν (Sf z) z
  let V := vector (canonicalDatum ρ) ν (ν*z.2)
  have φq := curve z.1 (by linarith only [support.1,ms,δp])
  have qroom : ‖q‖≤d/2 := by
    unfold q chartInput liftHeight; rw [φq]
    exact room z.1 (Sf z) (by linarith only [support.1,m0]) (strip z)
  have rates := canonical_reference_slow_scales (ρ:=ρ) (φ:=φ) (ν:=ν) (Sf:=Sf)
    νp.le ν1 A0 B0 φq (show |z.1|≤3*U.δ by linarith only [support.1,ms,δp]) lbd
    (strip z) sbd (tangent z (by rw [src]; norm_num))
  let γ := fun t : ℝ =>
    let p := g z (w.sign*t)
    (p.1,p.1^2+ν*Sf p)
  have γ0 : γ 0=q := by simp [γ,path.initial,q,chartInput,liftHeight,φq]
  have γode (t : ℝ) (ht : t∈Icc (-2*H) (2*H)) :
      ‖γ t‖≤3*d/4 ∧ HasDerivAt γ (V (γ t)) t := by
    have st : w.sign*t∈Icc (-2*H) (2*H) := by
      have b : |w.sign*t|≤2*H := by rw [abs_mul,sign,one_mul]; exact abs_le.mpr ⟨by linarith only [ht.1],ht.2⟩
      exact ⟨by linarith only [(abs_le.mp b).1],(abs_le.mp b).2⟩
    let p := g z (w.sign*t)
    have val := room p.1 (Sf p) (xRoom st) (strip p)
    refine ⟨val.trans (by linarith only [dp]),?_⟩
    have b := path.base z (w.sign*t) st
    have a := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ b
    have af : HasDerivAt (fun s : ℝ => (g z (w.sign*s)).1) (-ν*Sf p) t := by
      have a' := a.comp t ((hasDerivAt_id t).const_mul w.sign)
      convert a' using 1
      · rfl
      · dsimp [completedGraphBase,p] 
        rw [one st]; dsimp [ν]; cases w <;> simp [Wing.sign]
    have n := (path.normal z (w.sign*t) st).comp t ((hasDerivAt_id t).const_mul w.sign)
    have nf : HasDerivAt (fun s : ℝ => Sf (g z (w.sign*s)))
        (p.1-ν*p.2+2*p.1*Sf p) t := by
      convert n using 1
      · rfl
      · dsimp [canonicalCompletedField,p]
        rw [one st]; dsimp [ν]; cases w <;> simp [Wing.sign]
    have der := af.prodMk ((af.fun_pow 2).add (nf.const_mul ν))
    rw [show V (γ t)=(-ν*Sf p,ν*(p.1-ν*z.2)) by
      unfold V; rw [canonical_vector]; dsimp [γ,p]
      apply Prod.ext
      · dsimp; ring
      · rfl]
    convert der using 1
    rw [show p.2=z.2 from path.frozen z (w.sign*t) st]
    dsimp [p]
    apply Prod.ext
    · rfl
    · dsimp; ring
  let τ := w.sign*h
  have τabs : |τ|=h := by rw [show τ=w.sign*h from rfl,abs_mul,sign,one_mul,abs_of_pos hh.1]
  have τH : τ∈Icc (-H) H := abs_le.mp (τabs ▸ hh.2)
  have phy := physical_rk_minus_flow_bound (T:=oriented T w) ord dp Kf1 Bt1 Hp rp.le r1
    (by positivity : 0≤A+3*U.δ+W) (by positivity : 0≤A*(B+1)) α0 row wt ca cb
    (fun u hu => (jet z.2 lbd u hu).regular) (jet z.2 lbd)
    small stay flSmall q qroom rates.1 (by simpa [ν,show (r^2)^2=r^4 by ring] using rates.2) γ γ0 γode τ τH
  rw [τabs] at phy
  let out := chartOutput (oriented T w) (canonicalDatum ρ) φ d ν τ (Sf z) z
  have raw : ‖out-γ τ‖≤C*h^3*r^4 := phy
  -- Both endpoint abscissae remain in the original critical buffer.
  have fbd (u : Plane) (hu : ‖u‖≤d) : ‖V u‖≤Kf := by
    simpa [norm_iteratedFDeriv_zero] using (jet z.2 lbd u hu).2 0 (by decide)
  have flip (u v : Plane) (hu : ‖u‖≤d) (hv : ‖v‖≤d) : ‖V u-V v‖≤Kf*‖u-v‖ := by
    exact (convex_closedBall (0:Plane) d).norm_image_sub_le_of_norm_fderiv_le
      (fun p hp => ((jet z.2 lbd p (by simpa using hp)).regular.differentiableAt (by decide)))
      (fun p hp => by rw [← norm_iteratedFDeriv_one]; exact (jet z.2 lbd p (by simpa using hp)).2 1 (by decide))
      (by simpa using hv) (by simpa using hu)
  obtain ⟨s⟩ := stage_path (oriented T w) V dp (show 0≤H from Hp.le) Bt1 Kf1 row
    (by nlinarith only [small,mul_nonneg (mul_nonneg Hp.le (zero_le_one.trans Bt1)) (zero_le_one.trans Kf1)])
    (by nlinarith only [stay,mul_nonneg (mul_nonneg Hp.le (zero_le_one.trans Bt1)) (zero_le_one.trans Kf1)])
    fbd flip q qroom
  have oe : out=s.out τ := by
    unfold out chartOutput chartStages StagePath.out q V
    rw [boxStages_path s (τabs ▸ hh.2)]
  have bd : ‖out-q‖≤h*Bt*Kf := by
    rw [oe,StagePath.out,stepOutput,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,τabs]
    have a := weighted_sum (oriented T w).2.1 (fun i => V (s.stages τ i)) wt
      (zero_le_one.trans Kf1) (fun i => fbd _ ((norm_le_pi_norm _ i).trans (s.inside _ (τabs ▸ hh.2)).le))
    exact (mul_le_mul_of_nonneg_left a hh.1.le).trans_eq (by ring)
  have outx : |out.1|≤3*U.δ := by
    have b := abs_add_le (out.1-z.1) z.1
    rw [sub_add_cancel] at b
    have c : |out.1-z.1|≤h*Bt*Kf := (norm_fst_le (out-q)).trans bd
    have bsmall := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.2 (zero_le_one.trans Bt1)) (zero_le_one.trans Kf1)
    linarith only [b,c,bsmall,outRoom,support.1,ms,δp]
  have fτ : γ τ=((g z h).1,(g z h).1^2+ν*Sf (g z h)) := by
    dsimp [γ,τ]; rw [show w.sign*(w.sign*h)=h by rw [← mul_assoc,← pow_two,sq,one_mul]]
  have fh : h∈Icc (-2*H) (2*H) := ⟨by linarith only [hh.1,Hp],by linarith only [hh.2,Hp]⟩
  have flx : |(γ τ).1|≤3*U.δ := by rw [fτ]; dsimp only; linarith only [xRoom fh,ms,δp]
  have fle : dividedEndpoint φ ν z (γ τ)=referenceTimeMap Sf g h z := by
    rw [fτ]
    unfold dividedEndpoint referenceTimeMap dividedHeight
    dsimp only
    rw [curve _ (by linarith only [xRoom fh,ms,δp])]
    apply Prod.ext
    · exact Prod.ext rfl (path.frozen z h fh).symm
    · dsimp only; field_simp [νp.ne']; ring
  have lipφ : |φ out.1-φ (γ τ).1|≤6*U.δ*|out.1-(γ τ).1| := by
    rw [curve _ outx,curve _ flx,show out.1^2-(γ τ).1^2=(out.1-(γ τ).1)*(out.1+(γ τ).1) by ring,abs_mul]
    have b := (abs_add_le out.1 (γ τ).1).trans (by linarith only [outx,flx] : |out.1|+|(γ τ).1|≤6*U.δ)
    nlinarith only [mul_le_mul_of_nonneg_left b (abs_nonneg (out.1-(γ τ).1))]
  obtain ⟨base,normal⟩ := divided_endpoint_increment_bound νp
    (show 0≤C*h^3*r^4 by positivity) (by positivity : 0≤6*U.δ) lipφ raw
  rw [fle] at base normal
  have re : referenceIncrement T (canonicalDatum ρ) φ w d ν h buf.χ₀ Sf g z =
      buf.χ₀ z • (dividedEndpoint φ ν z out-referenceTimeMap Sf g h z) := rfl
  rw [re]
  have cr := buf.range₀ z
  refine ⟨?_,?_,?_⟩
  · rw [Prod.smul_fst,norm_smul,Real.norm_eq_abs,abs_of_nonneg cr.1]
    exact (mul_le_mul cr.2 base (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_nonneg cr.1]
    change _≤(1+6*U.δ)*C*h^3*r^2
    calc _≤1*((1+6*U.δ)*(C*h^3*r^4)/ν) := mul_le_mul cr.2 normal (abs_nonneg _) zero_le_one
         _=_ := by dsimp [ν]; field_simp [rp.ne']
  · intro _
    exact (s.branch_iff sign hh.1.le hh.2 out).mpr oe

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
