module
public import RKPilot.DividedFoldBranch

/-! Source sensitivity of the actual weighted fast output of the coupled solve.
The two height conventions differ by the derivative of the reference graph. -/
@[expose] public section
namespace RKPilot.SmallStep.A06
open Set Filter
open scoped Topology ContDiff
noncomputable section
variable {n : ℕ}

/-- Change of the stage map at a frozen stage candidate. The only explicit
abscissa dependence after the affine shear is in the last term. -/
theorem update_source_sub (A : Matrix (Fin n) (Fin n) ℝ) (k l t z Z W V : ℝ) (X : Blocks n) :
    update A k l (t,Z,V) X-update A k l (t,z,W) X =
    coupling A t (2*Z+k) (fun _ => -(V-W)) 0 (fun _ => V-W) +
      (0,(2*t*(Z-z)) • row A (excess W X)) := by
  let d : Vec n := fun _ => V-W
  have he : excess V X = excess W X + d := by ext; dsimp [excess,d]; ring
  have hf : (fun i => 1/2-excess V X i) = (fun i => 1/2-excess W X i) + (-d) := by
    ext; dsimp [excess,d]; ring
  change coupling A t (2*Z+k) _ _ _ - coupling A t (2*z+k) _ _ _ =
    coupling A t (2*Z+k) (-d) 0 d + _
  rw [hf,he]
  unfold coupling
  ext i <;> simp [map_add,smul_eq_mul]
  ring

/-- Perturbing the source of a contraction costs at most twice the change
of its update at the old fixed point. -/
theorem selected_sub {A : Matrix (Fin n) (Fin n) ℝ} {B k l : ℝ} {p q : Params}
    (hB : 0 ≤ B) (hA : RowBound A B) (hl : |l| ≤ 1) (hp : p ∈ domain B k) (hq : q ∈ domain B k) :
    let X := selected A k l p
    let Y := selected A k l q
    ‖Y-X‖ ≤ 2*‖update A k l q X-update A k l p X‖ := by
  let X := selected A k l p
  let Y := selected A k l q
  obtain ⟨bx,fx,_⟩ := selected_spec hB hA hl hp
  obtain ⟨by',fy,_⟩ := selected_spec hB hA hl hq
  have hx : X ∈ stageBall n := mem_stageBall.mpr (by linarith [hp.1])
  have hy : Y ∈ stageBall n := mem_stageBall.mpr (by linarith [hq.1])
  have lip := (contraction (l := l) hB hA hq).norm_sub_le hy hx
  have triangle := dist_triangle (update A k l q Y) (update A k l q X) (update A k l p X)
  simp only [dist_eq_norm] at triangle
  change ‖Y-X‖ ≤ 2*‖update A k l q X-update A k l p X‖
  change update A k l p X = X at fx
  change update A k l q Y = Y at fy
  rw [fy,fx] at triangle
  rw [fy] at lip
  rw [fx]
  norm_num at lip
  linarith only [triangle,lip]

theorem stage_source_bound {A : Matrix (Fin n) (Fin n) ℝ} {B k l t z Z W V : ℝ}
    (hB : 0 ≤ B) (hA : RowBound A B) (hl : |l| ≤ 1)
    (hp : (t,z,W) ∈ domain B k) (hq : (t,Z,V) ∈ domain B k) :
    ‖selected A k l (t,Z,V)-selected A k l (t,z,W)‖ ≤
      |V-W|/8 + 12*|t| * B*|Z-z| := by
  let X := selected A k l (t,z,W)
  have bx := (selected_spec hB hA hl hp).1
  have hx : ‖X‖ ≤ 1 := by linarith [hp.1]
  have he : ‖excess W X‖ ≤ 3 := (pi_norm_le_iff_of_nonneg (by norm_num)).2
    (fun i => (excess_bound hp.2.le hx i).trans (by norm_num))
  have cu := coupling_bound (n := n) hB hA t (2*Z+k)
    (f := fun _ => -(V-W)) (g := 0) (e := fun _ => V-W) (M := |V-W|)
    (by simpa only [Real.norm_eq_abs, abs_neg] using (pi_norm_const_le (ι := Fin n) (-(V-W))))
    (by simp) (pi_norm_const_le _)
  have c : ‖((0,(2*t*(Z-z)) • row A (excess W X)) : Blocks n)‖ ≤ 6*|t| * B*|Z-z| := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have bound := (row_norm hB hA (excess W X)).trans (mul_le_mul_of_nonneg_left he hB)
    calc
      _ ≤ 2*|t| * |Z-z| * (B*3) := by gcongr
      _ = _ := by ring
  have changed := selected_sub hB hA hl hp hq
  change ‖selected A k l (t,Z,V)-X‖ ≤ 2*‖update A k l (t,Z,V) X-update A k l (t,z,W) X‖ at changed
  rw [update_source_sub] at changed
  have small : size B t (2*Z+k) < 1/16 := hq.1
  have small' := mul_le_mul_of_nonneg_right small.le (abs_nonneg (V-W))
  have tri := (norm_add_le _ _).trans (add_le_add cu c)
  change ‖selected A k l (t,Z,V)-X‖ ≤ _ at changed ⊢
  linarith only [changed,tri,small']

def rate (T : Table n) (k l t : ℝ) (p : Plane) : ℝ :=
  ∑ i, T.2.1 i*(1/2-excess p.2 (selected T.1 k l (t,p)) i)

theorem output_abscissa (T : Table n) (k l t : ℝ) (p : Plane) :
    (out T k l (t,p)).1 = p.1+t*rate T k l t p := by
  simp [out,stepOutput,stages,affine_field,Prod.fst_sum,rate,base]

theorem rate_smooth (T : Table n) {B k l t : ℝ} {p : Plane}
    (hB : 0 ≤ B) (hA : RowBound T.1 B) (hl : |l| ≤ 1) (hp : (t,p) ∈ domain B k) :
    ContDiffAt ℝ ω (rate T k l t) p := by
  have hs : ContDiffAt ℝ ω (fun q : Plane => selected T.1 k l (t,q)) p :=
    (selected_smooth hB hA hl hp).comp p (contDiffAt_const.prodMk contDiffAt_id)
  unfold rate excess
  fun_prop

/-- Uniform two-input estimate for the weighted mean of the true divided fast rates. -/
theorem rate_source_bound (T : Table n) {B C k l t z Z W V : ℝ}
    (hB : 0 ≤ B) (hA : RowBound T.1 B) (hb : ∑ i, |T.2.1 i| ≤ C) (hl : |l| ≤ 1)
    (hp : (t,z,W) ∈ domain B k) (hq : (t,Z,V) ∈ domain B k) :
    |rate T k l t (Z,V)-rate T k l t (z,W)| ≤ C*(2*|V-W| + 36*|t| * B*|Z-z|) := by
  let X := selected T.1 k l (t,z,W)
  let Y := selected T.1 k l (t,Z,V)
  have hs := stage_source_bound hB hA hl hp hq
  have hx : ‖X‖ ≤ 1 := by linarith [(selected_spec hB hA hl hp).1,hp.1]
  have hy : ‖Y‖ ≤ 1 := by linarith [(selected_spec hB hA hl hq).1,hq.1]
  have component (i : Fin n) : |excess V Y i-excess W X i| ≤ 2*|V-W| + 36*|t| * B*|Z-z| := by
    rw [show excess V Y i-excess W X i = (V-W)+(excess W Y i-excess W X i) by unfold excess; ring]
    apply (abs_add_le ..).trans
    change ‖Y-X‖ ≤ _ at hs
    linarith only [hs,excess_sub_bound W hy hx i,abs_nonneg (V-W)]
  unfold rate
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i, |T.2.1 i| * (2*|V-W| + 36*|t| * B*|Z-z|) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, sub_sub_sub_cancel_left, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (component i) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; gcongr

/-- The fixed-step derivatives in the straightened height coordinates. -/
theorem straight_partials (T : Table n) {B C k l t z W : ℝ}
    (hB : 0 ≤ B) (hA : RowBound T.1 B) (hb : ∑ i, |T.2.1 i| ≤ C) (hl : |l| ≤ 1)
    (hp : (t,z,W) ∈ domain B k) :
    |fderiv ℝ (rate T k l t) (z,W) (1,0)| ≤ 36*C*|t| * B ∧
    |fderiv ℝ (rate T k l t) (z,W) (0,1)| ≤ 2*C := by
  let P := rate T k l t
  have hC : 0 ≤ C := (Finset.sum_nonneg fun i _ => abs_nonneg (T.2.1 i)).trans hb
  have diff : DifferentiableAt ℝ P (z,W) := (rate_smooth T hB hA hl hp).differentiableAt (by decide)
  have dz : HasDerivAt (fun Z => P (Z,W)) (fderiv ℝ P (z,W) (1,0)) z :=
    diff.hasFDerivAt.comp_hasDerivAt (f := fun Z => (Z,W)) z ((hasDerivAt_id z).prodMk (hasDerivAt_const z W))
  have dw : HasDerivAt (fun V => P (z,V)) (fderiv ℝ P (z,W) (0,1)) W :=
    diff.hasFDerivAt.comp_hasDerivAt (f := fun V => (z,V)) W ((hasDerivAt_const W z).prodMk (hasDerivAt_id W))
  have near := (domain_open B k).mem_nhds hp
  constructor
  · apply dz.le_of_lip' (by positivity)
    have cont : ContinuousAt (fun Z : ℝ => (t,Z,W)) z := by fun_prop
    filter_upwards [cont.tendsto near] with Z hZ
    have bound := rate_source_bound T hB hA hb hl hp hZ
    simp only [sub_self, abs_zero, mul_zero, zero_add] at bound
    simpa [P, mul_assoc, mul_left_comm, mul_comm] using bound
  · apply dw.le_of_lip' (by positivity)
    have cont : ContinuousAt (fun V : ℝ => (t,z,V)) W := by fun_prop
    filter_upwards [cont.tendsto near] with V hV
    have bound := rate_source_bound T hB hA hb hl hp hV
    simp only [sub_self, abs_zero, mul_zero, add_zero] at bound
    simpa [P, mul_assoc, mul_left_comm, mul_comm] using bound

def straighten (k : ℝ) (q : Plane) : Plane := (q.1,q.2-A05.graph k 0 q.1)

def physicalRate (T : Table n) (k l t : ℝ) := rate T k l t ∘ straighten k

theorem physical_abscissa (T : Table n) (k l t : ℝ) (q : Plane) :
    base k (t,straighten k q) = q ∧
    (out T k l (t,straighten k q)).1 = q.1+t*physicalRate T k l t q := by
  constructor
  · apply Prod.ext
    · rfl
    · dsimp [base,straighten,A05.graph]
      ring
  · exact output_abscissa T k l t _

/-- Holding physical inner height Y fixed adds the negative reference-graph
slope times the vertical column. Holding W fixed gives just the first column. -/
theorem physical_partials (T : Table n) {B k l t : ℝ} {q : Plane}
    (hB : 0 ≤ B) (hA : RowBound T.1 B) (hl : |l| ≤ 1) (hp : (t,straighten k q) ∈ domain B k) :
    let D := fderiv ℝ (rate T k l t) (straighten k q)
    let J := fderiv ℝ (physicalRate T k l t) q
    J (1,0) = D (1,0)-(2*q.1+k)*D (0,1) ∧ J (0,1) = D (0,1) := by
  let D := fderiv ℝ (rate T k l t) (straighten k q)
  have hg := (A05.graph_derivative k 0 q.1).hasFDerivAt.comp q
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have hc := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk (hasFDerivAt_snd.sub hg)
  have hP := (rate_smooth T hB hA hl hp).differentiableAt (by decide)
  have h := (hP.hasFDerivAt.comp (f := straighten k) q hc).fderiv
  change fderiv ℝ (rate T k l t ∘ straighten k) q = _ at h
  dsimp only
  unfold physicalRate
  rw [h]
  change D (1,0-1*(2*q.1+k)) = D (1,0)-(2*q.1+k)*D (0,1) ∧
    D (0,1-0*(2*q.1+k)) = D (0,1)
  simp only [one_mul,zero_sub,zero_mul,sub_zero]
  refine ⟨?_,trivial⟩
  rw [show ((1,-(2*q.1+k)) : Plane) = (1,0)-(2*q.1+k) • ((0,1) : Plane) by ext <;> simp,
    map_sub, map_smul, smul_eq_mul]

theorem physical_bounds (T : Table n) {B C k l t : ℝ} {q : Plane}
    (hB : 0 ≤ B) (hA : RowBound T.1 B) (hb : ∑ i, |T.2.1 i| ≤ C) (hl : |l| ≤ 1)
    (hp : (t,straighten k q) ∈ domain B k) :
    let J := fderiv ℝ (physicalRate T k l t) q
    |J (1,0)| ≤ 36*C*|t| * B + |2*q.1+k| * (2*C) ∧ |J (0,1)| ≤ 2*C := by
  obtain ⟨a,b⟩ := straight_partials T hB hA hb hl hp
  obtain ⟨hx,hy⟩ := physical_partials T hB hA hl hp
  dsimp only
  rw [hx,hy]
  exact ⟨(abs_sub ..).trans (add_le_add a (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left b (abs_nonneg _))),b⟩

private theorem slope_bound {k z Z : ℝ} (hk : |k| ≤ 1) (hz : |z| ≤ Z) :
    |2*z+k| ≤ 2*Z+1 := (abs_add_le ..).trans (by rw [abs_mul]; norm_num; linarith)

/-- Explicit pointwise physical bounds on a weighted abscissa range for
row and weight bounds of one. -/
theorem pointwise_margins (T : Table n) {k l H Z : ℝ} {q : Plane}
    (hA : RowBound T.1 1) (hb : ∑ i, |T.2.1 i| ≤ 1) (hl : |l| ≤ 1) (hk : |k| ≤ 1)
    (hH : 0 ≤ H) (hz : |q.1| ≤ Z) (small : H*(1+Z) ≤ 1/64)
    (hW : |(straighten k q).2| < 1/4) :
    let J := fderiv ℝ (physicalRate T k l (-H)) q
    |H*J (1,0)| ≤ 1/4 ∧ |J (0,1)| ≤ 2 := by
  have hm := slope_bound hk hz
  have hZ := (abs_nonneg q.1).trans hz
  have hp : (-H,straighten k q) ∈ domain 1 k := by
    refine ⟨?_,hW⟩
    change |-H| * 1 * (1+|2*q.1+k|) < 1/16
    rw [abs_neg,abs_of_nonneg hH]
    nlinarith only [mul_le_mul_of_nonneg_left hm hH,small]
  obtain ⟨a,b⟩ := physical_bounds T zero_le_one hA hb hl hp
  rw [abs_neg, abs_of_nonneg hH] at a
  have ht : H ≤ 1/64 := by nlinarith [mul_nonneg hH hZ]
  dsimp only
  rw [abs_mul,abs_of_nonneg hH]
  refine ⟨?_,by simpa using b⟩
  have bound := mul_le_mul_of_nonneg_left a hH
  have sq := mul_le_mul ht ht hH (by norm_num : (0:ℝ) ≤ 1/64)
  nlinarith only [bound,sq,mul_le_mul_of_nonneg_left hm hH,small]

private theorem convex_abs {u v M s : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) (hs : s ∈ Icc 0 1) :
    |(1-s)*u+s*v| ≤ M := by
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]
  linarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hs.2),mul_le_mul_of_nonneg_left hv hs.1]

/-- A straight chord in physical inner height has a parabolic correction
s(1-s)(ζ-ξ)² to its interpolated straightened height. -/
theorem short_chord {k ξ ζ u v Z s : ℝ} (hx : |ξ| ≤ Z) (hy : |ζ| ≤ Z)
    (hu : |u| ≤ 1/8) (hv : |v| ≤ 1/8) (span : |ζ-ξ| ≤ 1/2) (hs : s ∈ Icc 0 1) :
    let q := CommonTarget.segmentPoint (ξ,A05.graph k u ξ) (ζ,A05.graph k v ζ) s
    |q.1| ≤ Z ∧ |(straighten k q).2| ≤ 3/16 := by
  let q := CommonTarget.segmentPoint (ξ,A05.graph k u ξ) (ζ,A05.graph k v ζ) s
  have xeq : q.1 = (1-s)*ξ+s*ζ := by dsimp [q,CommonTarget.segmentPoint]; ring
  have weq : (straighten k q).2 = ((1-s)*u+s*v) + s*(1-s)*(ζ-ξ)^2 := by
    dsimp [q,straighten,CommonTarget.segmentPoint,A05.graph]
    ring
  have wt : 0 ≤ s*(1-s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  have wt' : s*(1-s) ≤ 1/4 := by nlinarith [sq_nonneg (s-1/2)]
  have gap : (ζ-ξ)^2 ≤ 1/4 := by
    have h := mul_le_mul span span (abs_nonneg (ζ-ξ)) (by norm_num : (0:ℝ) ≤ 1/2)
    rwa [← sq, sq_abs, show (1:ℝ)/2*(1/2) = 1/4 by norm_num] at h
  change |q.1| ≤ Z ∧ |(straighten k q).2| ≤ 3/16
  rw [xeq,weq]
  refine ⟨convex_abs hx hy hs,(abs_add_le ..).trans ?_⟩
  rw [abs_of_nonneg (mul_nonneg wt (sq_nonneg _))]
  linarith [convex_abs hu hv hs,mul_le_mul wt' gap (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)]

private theorem integral_bound (f : ℝ → ℝ) (M : ℝ) (bound : ∀ s ∈ uIoc (0:ℝ) 1, |f s| ≤ M) :
    |∫ s in (0:ℝ)..1, f s| ≤ M := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (C := M)
    (a := (0:ℝ)) (b := 1) bound
  simpa using h

/-- The two published denominator margins on an actual short physical chord
of translated reference heights. The graph slope may grow with Z. -/
theorem chord_denominators (T : Table n) {k l H Z ξ ζ u v : ℝ}
    (hA : RowBound T.1 1) (hb : ∑ i, |T.2.1 i| ≤ 1) (hl : |l| ≤ 1) (hk : |k| ≤ 1)
    (hH : 0 ≤ H) (hx : |ξ| ≤ Z) (hy : |ζ| ≤ Z) (small : H*(1+Z) ≤ 1/64)
    (hu : |u| ≤ 1/8) (hv : |v| ≤ 1/8) (span : |ζ-ξ| ≤ 1/2) :
    let P := physicalRate T k l (-H)
    let x : Plane := (ξ,A05.graph k u ξ)
    let y : Plane := (ζ,A05.graph k v ζ)
    let pz := CommonTarget.partialAverage P x y (1,0)
    let pv := CommonTarget.partialAverage P x y (0,1)
    let es := CommonTarget.graphAverage (A05.graph k u) ξ ζ
    |H*pz| ≤ 1/4 ∧ |H*pv*es| ≤ 1/4 ∧ 3/4 ≤ 1-H*pz ∧ 2/3 ≤ 1-H*(pv/(1-H*pz))*es := by
  let P := physicalRate T k l (-H)
  let x : Plane := (ξ,A05.graph k u ξ)
  let y : Plane := (ζ,A05.graph k v ζ)
  let q := CommonTarget.segmentPoint x y
  have unit {s : ℝ} (hs : s ∈ uIoc (0:ℝ) 1) : s ∈ Icc (0:ℝ) 1 :=
    Ioc_subset_Icc_self (uIoc_of_le (zero_le_one : (0:ℝ) ≤ 1) ▸ hs)
  have atPoint (s) (hs : s ∈ uIoc (0:ℝ) 1) :
      |H*fderiv ℝ P (q s) (1,0)| ≤ 1/4 ∧ |fderiv ℝ P (q s) (0,1)| ≤ 2 := by
    obtain ⟨hz,hW⟩ := short_chord (k := k) hx hy hu hv span (unit hs)
    exact pointwise_margins T hA hb hl hk hH hz small (hW.trans_lt (by norm_num))
  have a : |H*CommonTarget.partialAverage P x y (1,0)| ≤ 1/4 := by
    unfold CommonTarget.partialAverage
    rw [← intervalIntegral.integral_const_mul]
    exact integral_bound _ _ (fun s hs => (atPoint s hs).1)
  have b : |CommonTarget.partialAverage P x y (0,1)| ≤ 2 :=
    integral_bound _ _ (fun s hs => (atPoint s hs).2)
  have g : |CommonTarget.graphAverage (A05.graph k u) ξ ζ| ≤ 2*Z+1 := by
    apply integral_bound
    intro s hs
    rw [(A05.graph_derivative ..).deriv]
    apply slope_bound hk
    rw [show ξ+s*(ζ-ξ) = (1-s)*ξ+s*ζ by ring]
    exact convex_abs hx hy (unit hs)
  have c : |H*CommonTarget.partialAverage P x y (0,1)*CommonTarget.graphAverage (A05.graph k u) ξ ζ| ≤ 1/4 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hH]
    have bound := mul_le_mul (mul_le_mul_of_nonneg_left b hH) g
      (abs_nonneg _) (mul_nonneg hH (by norm_num))
    nlinarith only [bound,small,hH]
  exact ⟨a,c,CommonTarget.denominator_margins a c⟩

end
end RKPilot.SmallStep.A06
