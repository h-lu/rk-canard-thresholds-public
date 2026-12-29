module
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Compactness.Compact

/-! A closed-rectangle first-jet limit. Pointwise compactness is used
on one ultrafilter for all heights and jets; the uniform quadratic
remainder then proves differentiability of the limit, including faces. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section

abbrev P := ℝ × ℝ
abbrev Jet := P →L[ℝ] ℝ

theorem derivative_lipschitz {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {f : E → F} {K : ℝ} (conv : Convex ℝ s)
    (uni : UniqueDiffOn ℝ s) (reg : ContDiffOn ℝ 2 f s)
    (bound : ∀ x ∈ s, ‖iteratedFDerivWithin ℝ 2 f s x‖ ≤ K) :
    ∀ x ∈ s, ∀ y ∈ s, ‖fderivWithin ℝ f s y-fderivWithin ℝ f s x‖ ≤ K*‖y-x‖ := by
  have df := reg.fderivWithin (m := 1) uni (by norm_num)
  intro x hx y hy
  apply conv.norm_image_sub_le_of_norm_fderivWithin_le (df.differentiableOn (by norm_num)) _ hx hy
  intro z hz
  rw [← norm_iteratedFDerivWithin_one _ (uni z hz),norm_iteratedFDerivWithin_fderivWithin uni hz]
  exact bound z hz

theorem quadratic_remainder {s : Set P} {f : P → ℝ} {D : P → Jet} {K : ℝ}
    (conv : Convex ℝ s) (kp : 0 ≤ K)
    (der : ∀ x ∈ s, HasFDerivWithinAt f (D x) s x)
    (lip : ∀ x ∈ s, ∀ y ∈ s, ‖D y-D x‖ ≤ K*‖y-x‖)
    {x y : P} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y-f x-D x (y-x)‖ ≤ K*‖y-x‖^2 := by
  have sub : segment ℝ x y ⊆ s := conv.segment_subset hx hy
  have seg : Convex ℝ (segment ℝ x y) := convex_segment ..
  have b := seg.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := D x) (C := K*‖y-x‖) (fun z hz => (der z (sub hz)).mono sub)
    (fun z hz => (lip x hx z (sub hz)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) kp))
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  exact b.trans_eq (by ring)

theorem hasFDerivWithinAt_of_quadratic {s : Set P} {f : P → ℝ} {D : Jet} {x : P} {K : ℝ}
    (_kp : 0 ≤ K) (b : ∀ y ∈ s, ‖f y-f x-D (y-x)‖ ≤ K*‖y-x‖^2) :
    HasFDerivWithinAt f D s x := by
  rw [hasFDerivWithinAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro c cp
  have tend : Tendsto (fun y : P => K*‖y-x‖) (𝓝[s] x) (𝓝 (K*‖x-x‖)) :=
    (show ContinuousAt (fun y : P => K*‖y-x‖) x by fun_prop).continuousWithinAt
  simp only [sub_self,norm_zero,mul_zero] at tend
  filter_upwards [self_mem_nhdsWithin,tend.eventually (gt_mem_nhds cp)] with y hy hs
  calc
    _ ≤ K*‖y-x‖^2 := b y hy
    _ = (K*‖y-x‖)*‖y-x‖ := by ring
    _ ≤ c*‖y-x‖ := mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)

/-- Compact range yields a pointwise limit on a *given* ultrafilter. -/
theorem exists_bounded_limit {ι E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (u : Ultrafilter ι) {f : ι → E} {M : ℝ}
    (b : ∀ᶠ i in (u : Filter ι), ‖f i‖ ≤ M) :
    ∃ y, ‖y‖ ≤ M ∧ Tendsto f (u : Filter ι) (𝓝 y) := by
  obtain ⟨y,hy,lim⟩ := (isCompact_closedBall (0:E) M).ultrafilter_le_nhds (u.map f)
    (by
      rw [Ultrafilter.coe_map,Filter.le_principal_iff]
      change ∀ᶠ i in (u : Filter ι), f i ∈ closedBall 0 M
      simpa [Metric.mem_closedBall,dist_zero_right] using b)
  exact ⟨y,by simpa [Metric.mem_closedBall,dist_zero_right] using hy,lim⟩

/-- Bounded values and a uniform Lipschitz modulus for the derivative on
a nondegenerate rectangle bound that derivative itself. -/
theorem rectangle_jet_bound {a lo hi M K : ℝ} (ap : 0 < a) (width : lo < hi)
    (Mp : 0 ≤ M) (Kp : 0 ≤ K) {f : P → ℝ} {D : P → Jet}
    (val : ∀ x ∈ Icc 0 a ×ˢ Icc lo hi, |f x| ≤ M)
    (rem : ∀ x ∈ Icc 0 a ×ˢ Icc lo hi, ∀ y ∈ Icc 0 a ×ˢ Icc lo hi,
      |f y-f x-D x (y-x)| ≤ K*‖y-x‖^2) :
    ∀ x ∈ Icc 0 a ×ˢ Icc lo hi,
      ‖D x‖ ≤ (4*M/a+K*a)+(4*M/(hi-lo)+K*(hi-lo)) := by
  intro x hx
  have column {v : P} (w : ℝ) (wp : 0 < w) (vn : ‖v‖ = 1)
      (q : P) (hq : q ∈ Icc 0 a ×ˢ Icc lo hi)
      (t₀ : ℝ) (eq : q-x = t₀ • v) (large : w/2 ≤ |t₀|) (small : |t₀| ≤ w) :
      |D x v| ≤ 4*M/w+K*w := by
    have e := rem x hx q hq
    rw [eq,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,vn,mul_one] at e
    have tri : |t₀*D x v| ≤ 2*M+K* |t₀|^2 := by
      have b := abs_sub_le (t₀*D x v) (f q-f x) 0
      rw [sub_zero,sub_zero,abs_sub_comm] at b
      linarith only [b,e,abs_sub (f q) (f x),val q hq,val x hx]
    have lpos : 0 < |t₀| := (half_pos wp).trans_le large
    rw [abs_mul] at tri
    have bd : 2*M ≤ |t₀| *(4*M/w) := by
      have m := mul_le_mul_of_nonneg_right large (show 0 ≤ 4*M/w by positivity)
      have k : w/2*(4*M/w) = 2*M := by field_simp; ring
      rwa [k] at m
    apply le_of_mul_le_mul_left (a := |t₀|)
    · nlinarith only [tri,bd,mul_le_mul_of_nonneg_left small (mul_nonneg Kp (abs_nonneg t₀))]
    · exact lpos
  have fst : |D x (1,0)| ≤ 4*M/a+K*a := by
    let t := if x.1 ≤ a/2 then a else 0
    have tb : t ∈ Icc 0 a := by dsimp [t]; split_ifs <;> constructor <;> linarith
    have big : a/2 ≤ |t-x.1| := by
      dsimp [t]; split_ifs with h
      · rw [abs_of_nonneg (sub_nonneg.mpr hx.1.2)]; linarith
      · rw [zero_sub,abs_neg,abs_of_nonneg hx.1.1]; linarith
    have sml : |t-x.1| ≤ a := by
      exact abs_le.mpr ⟨by linarith only [tb.1,hx.1.2],by linarith only [tb.2,hx.1.1]⟩
    exact column a ap (by norm_num [Prod.norm_def]) (t,x.2) ⟨tb,hx.2⟩ (t-x.1)
      (by ext <;> simp) big sml
  have snd : |D x (0,1)| ≤ 4*M/(hi-lo)+K*(hi-lo) := by
    let t := if x.2 ≤ (lo+hi)/2 then hi else lo
    have tb : t ∈ Icc lo hi := by dsimp [t]; split_ifs <;> constructor <;> linarith
    have big : (hi-lo)/2 ≤ |t-x.2| := by
      dsimp [t]; split_ifs with h
      · rw [abs_of_nonneg (sub_nonneg.mpr hx.2.2)]; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hx.2.1)]; linarith
    have sml : |t-x.2| ≤ hi-lo := abs_le.mpr
      ⟨by linarith only [tb.1,hx.2.2],by linarith only [tb.2,hx.2.1]⟩
    exact column (hi-lo) (sub_pos.mpr width) (by norm_num [Prod.norm_def])
      (x.1,t) ⟨hx.1,tb⟩ (t-x.2) (by ext <;> simp) big sml
  have b1 := (abs_nonneg _).trans fst
  have b2 := (abs_nonneg _).trans snd
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg b1 b2)
  intro v
  have split : v = v.1 • ((1,0):P)+v.2 • ((0,1):P) := by ext <;> simp
  conv_lhs => rw [split]
  rw [map_add,map_smul,map_smul]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  have v1 : |v.1| ≤ ‖v‖ := norm_fst_le v
  have v2 : |v.2| ≤ ‖v‖ := norm_snd_le v
  nlinarith only [mul_le_mul v1 fst (abs_nonneg _) (norm_nonneg _),
    mul_le_mul v2 snd (abs_nonneg _) (norm_nonneg _)]

/-- The limit retains a genuine first derivative and its Lipschitz
modulus. Neither continuity of the choices of approximating graphs
nor uniqueness of their limit is assumed. -/
theorem closed_rectangle_limit {ι : Type*} (u : Ultrafilter ι)
    {a lo hi M K : ℝ} (ap : 0 < a) (width : lo < hi) (Mp : 0 ≤ M) (Kp : 0 ≤ K)
    {f : ι → P → ℝ} {D : ι → P → Jet}
    (val : ∀ i, ∀ x ∈ Icc 0 a ×ˢ Icc lo hi, |f i x| ≤ M)
    (der : ∀ i, ∀ x ∈ Icc 0 a ×ˢ Icc lo hi, HasFDerivWithinAt (f i) (D i x) (Icc 0 a ×ˢ Icc lo hi) x)
    (lip : ∀ i, ∀ x ∈ Icc 0 a ×ˢ Icc lo hi, ∀ y ∈ Icc 0 a ×ˢ Icc lo hi,
      ‖D i y-D i x‖ ≤ K*‖y-x‖) :
    ∃ g : P → ℝ, ∃ E : P → Jet,
      let s := Icc 0 a ×ˢ Icc lo hi
      (∀ x ∈ s, Tendsto (fun i => f i x) (u : Filter ι) (𝓝 (g x)) ∧
        Tendsto (fun i => D i x) (u : Filter ι) (𝓝 (E x)) ∧
        HasFDerivWithinAt g (E x) s x ∧ |g x| ≤ M) ∧
      (∀ x ∈ s, ∀ y ∈ s, ‖E y-E x‖ ≤ K*‖y-x‖) := by
  classical
  let s := Icc 0 a ×ˢ Icc lo hi
  have conv : Convex ℝ s := (convex_Icc ..).prod (convex_Icc ..)
  have rem i : ∀ x ∈ s, ∀ y ∈ s, |f i y-f i x-D i x (y-x)| ≤ K*‖y-x‖^2 :=
    fun x hx y hy => quadratic_remainder conv Kp (der i) (lip i) hx hy
  let C := (4*M/a+K*a)+(4*M/(hi-lo)+K*(hi-lo))
  have jets (i) : ∀ x ∈ s, ‖D i x‖ ≤ C := rectangle_jet_bound ap width Mp Kp (val i) (rem i)
  have chosen (x : P) : ∃ g E, x ∈ s → Tendsto (fun i => f i x) (u : Filter ι) (𝓝 g) ∧
      Tendsto (fun i => D i x) (u : Filter ι) (𝓝 E) ∧ |g| ≤ M := by
    by_cases hx : x ∈ s
    · obtain ⟨g,gb,gl⟩ := exists_bounded_limit u (f := fun i => f i x) (M := M)
        (Eventually.of_forall fun i => val i x hx)
      obtain ⟨E,_,el⟩ := exists_bounded_limit u (f := fun i => D i x) (M := C)
        (Eventually.of_forall fun i => jets i x hx)
      exact ⟨g,E,fun _ => ⟨gl,el,gb⟩⟩
    · exact ⟨0,0,fun h => (hx h).elim⟩
  choose g E convg using chosen
  have rlim (x : P) (hx : x ∈ s) (y : P) (hy : y ∈ s) :
      |g y-g x-E x (y-x)| ≤ K*‖y-x‖^2 := by
    have dl := ((ContinuousLinearMap.apply ℝ ℝ (y-x)).continuous.tendsto (E x)).comp (convg x hx).2.1
    have t := (((convg y hy).1.sub (convg x hx).1).sub dl).abs
    exact le_of_tendsto t (Eventually.of_forall fun i => rem i x hx y hy)
  refine ⟨g,E,fun x hx => ⟨(convg x hx).1,(convg x hx).2.1,
    hasFDerivWithinAt_of_quadratic Kp (rlim x hx),(convg x hx).2.2⟩,?_⟩
  intro x hx y hy
  exact le_of_tendsto (((convg y hy).2.1.sub (convg x hx).2.1).norm)
    (Eventually.of_forall fun i => lip i x hx y hy)

/-- Only smoothness at the smaller rectangle is required when restricting a
within-domain second derivative from the larger one. -/
theorem restrict_hessian {s t : Set P} {f : P → ℝ}
    (sub : s ⊆ t) (us : UniqueDiffOn ℝ s) (ut : UniqueDiffOn ℝ t)
    (reg : ∀ x ∈ s, ContDiffWithinAt ℝ 2 f t x) {x : P} (hx : x ∈ s) :
    iteratedFDerivWithin ℝ 2 f s x = iteratedFDerivWithin ℝ 2 f t x := by
  have first : EqOn (fderivWithin ℝ f s) (fderivWithin ℝ f t) s := fun y hy =>
    fderivWithin_subset sub (us y hy) ((reg y hy).differentiableWithinAt (by norm_num))
  have smooth := (reg x hx).fderivWithin_right (m := 1) ut (by norm_num) (sub hx)
  have second :
      fderivWithin ℝ (fderivWithin ℝ f s) s x =
        fderivWithin ℝ (fderivWithin ℝ f t) t x :=
    (fderivWithin_congr first (first hx)).trans
      (fderivWithin_subset sub (us x hx) (smooth.differentiableWithinAt (by norm_num)))
  ext m
  rw [iteratedFDerivWithin_two_apply f us hx,iteratedFDerivWithin_two_apply f ut (sub hx)]
  exact
    congrArg (fun A : P →L[ℝ] Jet => A (m 0) (m 1)) second

theorem regular_of_jet {s : Set P} {f : P → ℝ} {D : P → Jet} {K : ℝ}
    (uni : UniqueDiffOn ℝ s) (Kp : 0 ≤ K)
    (der : ∀ x ∈ s, HasFDerivWithinAt f (D x) s x)
    (lip : ∀ x ∈ s, ∀ y ∈ s, ‖D y-D x‖ ≤ K*‖y-x‖) :
    ContDiffOn ℝ 1 f s := by
  have equal : EqOn (fderivWithin ℝ f s) D s := fun x hx => (der x hx).fderivWithin (uni x hx)
  have cont : ContinuousOn D s := by
    apply (LipschitzOnWith.of_dist_le_mul (K := ⟨K,Kp⟩) (f := D) (s := s) ?_).continuousOn
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    change ‖D x-D y‖ ≤ K*‖x-y‖
    exact lip y hy x hx
  rw [show (1 : ℕ∞ω) = 0+1 by norm_num,contDiffOn_succ_iff_fderivWithin uni]
  exact ⟨fun x hx => (der x hx).differentiableWithinAt,by simp,by
    rw [contDiffOn_zero]; exact cont.congr equal⟩


end
end RKPilot.SmallStep.CompactFold.FlowLimit
