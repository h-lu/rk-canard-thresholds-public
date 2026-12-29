module
public import RKPilot.GeneralTableau.NormalContraction
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The normal component of the cutoff completion in (S2.14)–(S2.15). -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section
variable {ρ Ω : Radii} {G : Set (Data ρ)} {n : ℕ}

def normalTaper (A : ℝ) (a1 : 1 ≤ A) : ContDiffBump (0:ℝ) :=
  ⟨A+1/4,A+1/2,by linarith,by linarith⟩

/-- Cut off the derivative before integrating. The affine tails preserve
both derivative inequalities, including across the two cutoff annuli. -/
private theorem extend_normal {N : ℝ → ℝ} {A lo hi : ℝ} (a1 : 1 ≤ A) (gap : lo ≤ hi)
    (localJet : ∀ v, |v| ≤ A+1 → ContDiffAt ℝ ω N v ∧ deriv N v ∈ Icc lo hi) :
    ∃ E : ℝ → ℝ, ContDiff ℝ ∞ E ∧ (∀ v, deriv E v ∈ Icc lo hi) ∧
      (∀ v, deriv E v = hi+normalTaper A a1 v*(deriv N v-hi)) ∧
      ∀ v, |v| ≤ A+1/4 → E v = N v := by
  let ζ := normalTaper A a1
  let m := fun v => hi+ζ v*(deriv N v-hi)
  have taper {v : ℝ} (hv : A+1/2 ≤ |v|) : ζ v = 0 :=
    ζ.zero_of_le_dist (by simpa [Real.dist_eq,ζ,normalTaper] using hv)
  have smooth : ContDiff ℝ ∞ m := by
    apply contDiff_iff_contDiffAt.mpr
    intro v
    by_cases hv : |v| < A+1
    · have d := (localJet v hv.le).1.analyticAt.deriv.contDiffAt (n := ∞)
      exact contDiffAt_const.add (ζ.contDiffAt.mul (d.sub contDiffAt_const))
    · apply (contDiffAt_const (c := hi)).congr_of_eventuallyEq
      have near := continuousAt_const.eventually_lt (continuous_abs.continuousAt (x := v))
        (by push Not at hv; linarith : A+1/2 < |v|)
      filter_upwards [near] with u hu; simp [m,taper hu.le]
  have bounds (v : ℝ) : m v ∈ Icc lo hi := by
    by_cases hv : |v| ≤ A+1
    · obtain ⟨l,r⟩ := (localJet v hv).2
      have z₀ := ζ.nonneg' v
      have z₁ : ζ v ≤ 1 := ζ.le_one
      constructor <;> dsimp [m]
      · nlinarith only [mul_le_mul_of_nonneg_left l z₀,mul_nonneg (sub_nonneg.mpr z₁) (sub_nonneg.mpr gap)]
      · nlinarith only [mul_le_mul_of_nonneg_left r z₀]
    · rw [show m v = hi by simp [m,taper (by push Not at hv; linarith : A+1/2 ≤ |v|)]]
      exact ⟨gap,le_rfl⟩
  let E := fun v => N 0 + ∫ t in (0:ℝ)..v, m t
  have derivE (v : ℝ) : HasDerivAt E (m v) v :=
    (intervalIntegral.integral_hasDerivAt_right (smooth.continuous.intervalIntegrable 0 v)
      smooth.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter smooth.continuous.continuousAt).const_add _
  refine ⟨E,contDiff_infty_iff_deriv.mpr ⟨fun v => (derivE v).differentiableAt,
    (show deriv E = m by funext v; exact (derivE v).deriv) ▸ smooth⟩,
    fun v => (derivE v).deriv ▸ bounds v,fun v => (derivE v).deriv,?_⟩
  intro v hv
  have inStrip {t : ℝ} (ht : t ∈ uIcc 0 v) : |t| ≤ A+1/4 :=
    abs_le.mpr (uIcc_subset_Icc (abs_le.mp (by rw [abs_zero]; linarith : |(0:ℝ)| ≤ A+1/4)) (abs_le.mp hv) ht)
  have eq (t : ℝ) (ht : t ∈ uIcc 0 v) : m t = deriv N t := by
    have one := ζ.one_of_mem_closedBall (by simpa [Real.dist_eq,ζ,normalTaper] using inStrip ht)
    dsimp [m]; rw [one]; ring
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := m) (a := 0) (b := v)
    (fun t ht => (eq t ht) ▸ ((localJet t (by linarith [inStrip ht])).1.differentiableAt (by decide)).hasDerivAt)
    (smooth.continuous.intervalIntegrable 0 v)
  dsimp [E]; rw [ft]; ring

/-- Fixed open base neighbourhood on which the completion agrees with the
continued branch. It depends only on the uniform domains and the wing. -/
def normalBase (U : Uniform) (w : Wing) : Set Plane :=
  ball (-w.sign*(5*U.δ/4)) (49*U.δ/64) ×ˢ
    ball ((U.Llo+U.Lhi)/2) ((U.Lhi-U.Llo)/2+1/4)

/-- The base cutoff equals one on an open neighbourhood of the paper's closed
base rectangle. Its support lies in the domain of the proved local estimates. -/
private theorem base_cutoff {U : Uniform} (valid : U.valid) (w : Wing) :
    ∃ χ : Plane → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, χ z ∈ Icc 0 1) ∧
      (∀ z, χ z ≠ 0 → nearCollar U.δ w z.1 ∧ z.2 ∈ Icc (U.Llo-1) (U.Lhi+1)) ∧
      IsOpen (normalBase U w) ∧ collar U.δ w ×ˢ Icc U.Llo U.Lhi ⊆ normalBase U w ∧
      ∀ z ∈ normalBase U w, χ z = 1 := by
  have dp := valid.1
  have width := valid.2.1
  let c := -w.sign*(5*U.δ/4)
  let m := (U.Llo+U.Lhi)/2
  let a := (U.Lhi-U.Llo)/2
  let bx : ContDiffBump c := ⟨49*U.δ/64,51*U.δ/64,by positivity,by linarith⟩
  let bL : ContDiffBump m := ⟨a+1/4,a+1/2,by dsimp [a]; linarith,by linarith⟩
  refine ⟨fun z => bx z.1*bL z.2,(bx.contDiff.comp contDiff_fst).mul (bL.contDiff.comp contDiff_snd),
    fun z => ⟨mul_nonneg bx.nonneg bL.nonneg,(mul_le_mul bx.le_one bL.le_one bL.nonneg zero_le_one).trans_eq (one_mul 1)⟩,?_,
    isOpen_ball.prod isOpen_ball,?_,?_⟩
  · intro z hn
    have xb := lt_of_not_ge (fun h => (mul_ne_zero_iff.mp hn).1 (bx.zero_of_le_dist h))
    have lb := lt_of_not_ge (fun h => (mul_ne_zero_iff.mp hn).2 (bL.zero_of_le_dist h))
    rw [Real.dist_eq] at xb lb
    obtain ⟨xl,xh⟩ := abs_lt.mp xb
    obtain ⟨ll,lh⟩ := abs_lt.mp lb
    refine ⟨?_,⟨by dsimp [m,a,bL] at ll lh; linarith,by dsimp [m,a,bL] at ll lh; linarith⟩⟩
    cases w <;> dsimp [c,bx,Wing.sign,nearCollar] at * <;>
      exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith⟩
  · rintro ⟨x,L⟩ ⟨hx,hL⟩
    obtain ⟨l,r⟩ := hL
    constructor <;> rw [mem_ball,Real.dist_eq]
    · cases w <;> obtain ⟨l',r'⟩ := hx <;> dsimp [bx,c,collar,Wing.sign] at * <;>
        exact abs_lt.mpr ⟨by linarith,by linarith⟩
    · dsimp [bL,m,a] at *; exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · intro z hz
    change bx z.1*bL z.2 = 1
    change z ∈ (ball c bx.rIn) ×ˢ (ball m bL.rIn) at hz
    rw [bx.one_of_mem_closedBall (ball_subset_closedBall hz.1),
      bL.one_of_mem_closedBall (ball_subset_closedBall hz.2),one_mul]

/-- Global conclusion for the normal component. Smoothness and the two
derivative bounds refer to each normal fibre. The equality with the actual
step holds on an open base neighbourhood and beyond both normal faces. -/
def normalProperties (U : Uniform) (φ : ℝ → ℝ) (J : Data ρ) (T : Table n)
    (ν h A κ : ℝ) (w : Wing) (P : Plane → ℝ → ℝ) : Prop :=
  let O := normalBase U w
  IsOpen O ∧ collar U.δ w ×ˢ Icc U.Llo U.Lhi ⊆ O ∧
    (∀ z ∈ O, ∀ v, |v| ≤ A+1/4 →
      ∃ p, branch (oriented T w) (vector J ν (ν*z.2)) U.stageRegion w.sign h (liftHeight φ ν z.1 v) p ∧
        P z v = dividedHeight φ ν p) ∧
    ∀ z, ContDiff ℝ ∞ (P z) ∧
      (∀ v, deriv (P z) v ∈ Icc (1-3*h) (1-κ*h)) ∧
      (∀ v u, |P z v-P z u| ≤ (1-κ*h)*|v-u|) ∧ ∀ v, |v| ≤ A → |P z v| ≤ A-h

def completedNormal (U : Uniform) (φ : ℝ → ℝ) (J : Data ρ) (T : Table n)
    (ν h A κ : ℝ) (w : Wing) : Prop :=
  ∃ P, normalProperties U φ J T ν h A κ w P

/-- The plateau and derivative formula for the physical cutoff (S2.14)–(S2.15).
The affine normal slope is uniform on the two infinite tails. -/
def normalCutoffFiber (A hi χ : ℝ) (a1 : 1 ≤ A) (N P : ℝ → ℝ) : Prop :=
  let G := fun t => χ*(N t-hi*t)
  (∀ t, |t| ≤ A+1/4 → P t = hi*t+G t) ∧
  (∀ t, |t| < A+1 → DifferentiableAt ℝ G t) ∧
  ∀ t, deriv P t = hi+normalTaper A a1 t*deriv G t

theorem complete_normal_cutoff {U : Uniform} {φ : ℝ → ℝ} {J : Data ρ} {T : Table n}
    {ν h A κ C : ℝ} (w : Wing) (a1 : 1 ≤ A) (hh : h ∈ Icc 0 (1/4:ℝ))
    (kgap : κ ≤ 3) (ka : 1 ≤ κ*A)
    (cell : ∀ x, nearCollar U.δ w x → ∀ L ∈ Icc (U.Llo-1) (U.Lhi+1),
      normalCell T J φ U.stageRegion ν L h x A κ C w)
    (χ : Plane → ℝ) (χb : ∀ z, χ z ∈ Icc 0 1)
    (support : ∀ z, χ z ≠ 0 → nearCollar U.δ w z.1 ∧ z.2 ∈ Icc (U.Llo-1) (U.Lhi+1))
    (op : IsOpen (normalBase U w)) (sub : collar U.δ w ×ˢ Icc U.Llo U.Lhi ⊆ normalBase U w)
    (one : ∀ z ∈ normalBase U w, χ z = 1) (N₀ : Plane → ℝ → ℝ)
    (actual : ∀ z, χ z ≠ 0 → ∀ v, |v| ≤ A+1 → ∀ p,
      branch (oriented T w) (vector J ν (ν*z.2)) U.stageRegion w.sign h (liftHeight φ ν z.1 v) p →
      N₀ z v = dividedHeight φ ν p) :
    ∃ P, normalProperties U φ J T ν h A κ w P ∧
      ∀ z, normalCutoffFiber A (1-κ*h) (χ z) a1 (N₀ z) (P z) := by
  classical
  let O := normalBase U w
  let lo := 1-3*h
  let hi := 1-κ*h
  have gap : lo ≤ hi := by dsimp [lo,hi]; nlinarith only [mul_le_mul_of_nonneg_right kgap hh.1]
  have lpos : 0 ≤ lo := by dsimp [lo]; linarith [hh.2]
  have hp := lpos.trans gap
  have linear (v : ℝ) (hv : |v| ≤ A) : |hi*v| ≤ A-h := by
    rw [abs_mul,abs_of_nonneg hp]
    have b := mul_le_mul_of_nonneg_left hv hp
    dsimp [hi] at b; nlinarith only [b,mul_le_mul_of_nonneg_right ka hh.1]
  suffices fibres : ∀ z : Plane, ∃ f : ℝ → ℝ,
      (z ∈ O → ∀ v, |v| ≤ A+1/4 →
        ∃ p, branch (oriented T w) (vector J ν (ν*z.2)) U.stageRegion w.sign h (liftHeight φ ν z.1 v) p ∧
          f v = dividedHeight φ ν p) ∧
      ContDiff ℝ ∞ f ∧ (∀ v, deriv f v ∈ Icc lo hi) ∧ (∀ v, |v| ≤ A → |f v| ≤ A-h) ∧
      normalCutoffFiber A hi (χ z) a1 (N₀ z) f by
    choose P matchLocal reg b strip formula using fibres
    refine ⟨P,⟨op,sub,matchLocal,fun z => ⟨reg z,b z,?_,strip z⟩⟩,formula⟩
    intro v u
    exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun t _ => (reg z).differentiable (by decide) t)
      (fun t _ => by simpa [Real.norm_eq_abs,abs_of_nonneg (lpos.trans (b z t).1)] using (b z t).2)
      (mem_univ u) (mem_univ v)
  intro z
  by_cases hχ : χ z = 0
  · refine ⟨fun v => hi*v,fun hz => (zero_ne_one (hχ.symm.trans (one z hz))).elim,by fun_prop,?_,linear,?_⟩
    · intro v; simpa using (show hi ∈ Icc lo hi from ⟨gap,le_rfl⟩)
    · simp [normalCutoffFiber,hχ]
  obtain ⟨base,detune⟩ := support z hχ
  obtain ⟨S,jets,_,strip⟩ := cell z.1 base z.2 detune
  let p := fun v => stepOutput (oriented T w).2.1 (vector J ν (ν*z.2)) (w.sign*h) (liftHeight φ ν z.1 v) (S v)
  let N := fun v => dividedHeight φ ν (p v)
  obtain ⟨E,reg,eb,taper,eq⟩ := extend_normal (N := N) a1 gap (fun v hv => (jets v hv).2.2.2.2.2)
  let f := fun v => χ z*E v+(1-χ z)*(hi*v)
  have cz := χb z
  have cp : 0 ≤ 1-χ z := by linarith [cz.2]
  have df (v : ℝ) : deriv f v = χ z*deriv E v+(1-χ z)*hi := by
    exact (((reg.differentiable (by decide) v).hasDerivAt.const_mul (χ z)).fun_add
      (((hasDerivAt_id v).const_mul hi).const_mul (1-χ z))).deriv.trans (by simp)
  have same (v : ℝ) (hv : |v| ≤ A+1) : N₀ z v = N v :=
    actual z hχ v hv (p v) (((jets v hv).2.2.2.2.1 _).2 rfl)
  refine ⟨f,?_,by dsimp [f]; fun_prop,?_,?_,?_⟩
  · intro hz v hv
    refine ⟨p v,((jets v (by linarith)).2.2.2.2.1 _).2 rfl,?_⟩
    simp [f,one z hz,eq v hv,N]
  · intro v
    rw [df]
    exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left (eb v).1 cz.1,mul_le_mul_of_nonneg_left gap cp],
      by nlinarith only [mul_le_mul_of_nonneg_left (eb v).2 cz.1]⟩
  · intro v hv
    change |χ z*E v+(1-χ z)*(hi*v)| ≤ _
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul (1-χ z),abs_of_nonneg cz.1,abs_of_nonneg cp,eq v (by linarith)]
    change χ z*|N v|+_ ≤ _
    have small : |N v| ≤ A-h := strip v hv
    nlinarith only [mul_le_mul_of_nonneg_left small cz.1,mul_le_mul_of_nonneg_left (linear v hv) cp]

  · have dG (t : ℝ) (ht : |t| < A+1) : HasDerivAt (fun u => χ z*(N₀ z u-hi*u))
        (χ z*(deriv N t-hi)) t := by
      have dr := ((jets t ht.le).2.2.2.2.2.1.differentiableAt (by decide)).hasDerivAt
      have dh := (dr.fun_sub ((hasDerivAt_id t).const_mul hi)).const_mul (χ z)
      apply (show HasDerivAt (fun u => χ z*(N u-hi*u)) (χ z*(deriv N t-hi)) t by simpa using dh).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with u hu
      rw [same u hu.le]
    refine ⟨fun t ht => ?_,fun t ht => (dG t ht).differentiableAt,fun t => ?_⟩
    · change χ z*E t+(1-χ z)*(hi*t) = hi*t+χ z*(N₀ z t-hi*t)
      rw [eq t ht,same t (by linarith)]
      ring
    · rw [df,taper]
      by_cases ht : |t| < A+1
      · rw [(dG t ht).deriv]; ring
      · have zero : normalTaper A a1 t = 0 := (normalTaper A a1).zero_of_le_dist
          (by simp only [normalTaper,Real.dist_eq,sub_zero]; push Not at ht; linarith)
        rw [zero]; ring

private theorem complete_normal {U : Uniform} {φ : ℝ → ℝ} {J : Data ρ} {T : Table n}
    {ν h A κ C : ℝ} (w : Wing) (valid : U.valid) (a1 : 1 ≤ A) (hh : h ∈ Icc 0 (1/4:ℝ))
    (kgap : κ ≤ 3) (ka : 1 ≤ κ*A)
    (cell : ∀ x, nearCollar U.δ w x → ∀ L ∈ Icc (U.Llo-1) (U.Lhi+1),
      normalCell T J φ U.stageRegion ν L h x A κ C w) :
    completedNormal U φ J T ν h A κ w := by
  classical
  obtain ⟨χ,_,χb,support,op,sub,one⟩ := base_cutoff valid w
  let pred := fun (z : Plane) (v : ℝ) (p : Plane) =>
    branch (oriented T w) (vector J ν (ν*z.2)) U.stageRegion w.sign h (liftHeight φ ν z.1 v) p
  let N := fun z v => dividedHeight φ ν (Classical.epsilon (pred z v))
  obtain ⟨P,props,_⟩ := complete_normal_cutoff w a1 hh kgap ka cell χ χb support op sub one N (by
    intro z hz v hv p hp
    obtain ⟨hx,hL⟩ := support z hz
    obtain ⟨_,jets,_,_⟩ := cell _ hx _ hL
    have unique := (jets v hv).2.2.2.2.1
    have chosen := Classical.epsilon_spec (p := pred z v) ⟨p,hp⟩
    exact congrArg (dividedHeight φ ν) (((unique _).mp chosen).trans ((unique p).mp hp).symm))
  exact ⟨P,props⟩

/-- The completed normal row of (S2.10), with constants common to all
data, tableaux and independent radius/step pairs, together with the local
normal column on the very same physical branches. -/
theorem uniform_normal_strip (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (F : Family) (CW A₀ : ℝ) :
    ∃ r₀ > (0:ℝ), ∃ h₀ > (0:ℝ), ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∃ A > max 1 A₀,
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, U.valid ∧
      (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ w x, nearCollar U.δ w x → reducedNormalSlope J (φ J) w x ≤ -5*κ) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 r₀, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 r₀, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 r₀ → ∀ h ∈ Icc 0 h₀, ∀ w,
        (∀ x, nearCollar U.δ w x → ∀ L ∈ Icc (U.Llo-1) (U.Lhi+1),
          normalCell (F.atParam θ) J (φ J) U.stageRegion (r^2) L h x A κ C w) ∧
        completedNormal U (φ J) J (F.atParam θ) (r^2) h A κ w := by
  obtain ⟨R,rp,H,hp,κ,kp,C,cp,A,ap,U,φ,valid,h4,ke,d8,ka,critical,neg,win,dom,localCells⟩ :=
    uniform_normal_contraction hΩ hn F CW A₀
  refine ⟨R,rp,H,hp,κ,kp,C,cp,A,ap,U,φ,valid,critical,neg,win,dom,?_⟩
  intro J hJ θ r hr h hh w
  have cells := localCells J hJ θ r hr h hh w
  exact ⟨cells,complete_normal w valid ((le_max_left ..).trans ap.le) ⟨hh.1,hh.2.trans h4⟩
    (by linarith) ka cells⟩

end
end RKPilot.SmallStep.CompactFold
