module
public import RKPilot.FoldTableauFamily

/-! The zero-step RK branch on a common physical stage box, for signed steps
and signed quadrature weights. Only field bounds on that box enter the solve. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter
open scoped Topology NNReal ContDiff
noncomputable section

/-- Banach selection on one closed ball. The residual at any trial point
bounds its distance from the selected point. -/
theorem ball_selection {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (I : Set ℝ) (f : ℝ → E → E) {d A : ℝ} (hd : 0 ≤ d) (hA : 0 ≤ A)
    (maps : ∀ p ∈ I, ∀ u, ‖u‖ ≤ d → ‖f p u‖ ≤ d)
    (con : ∀ p ∈ I, ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖f p u-f p v‖ ≤ (1/2)*‖u-v‖)
    (param : ∀ p ∈ I, ∀ q ∈ I, ∀ u, ‖u‖ ≤ d → ‖f p u-f q u‖ ≤ A*|p-q|) :
    ∃ s : ℝ → E, LipschitzOnWith ⟨2*A,by positivity⟩ s I ∧
      ∀ p ∈ I, ‖s p‖ ≤ d ∧ f p (s p) = s p ∧
        ∀ u, ‖u‖ ≤ d → ‖s p-u‖ ≤ 2*‖f p u-u‖ := by
  classical
  have sol (p : ℝ) : ∃ v : E, p ∈ I → ‖v‖ ≤ d ∧ f p v = v := by
    by_cases hp : p ∈ I
    · let D := closedBall (0:E) d
      have mem (u : E) : u ∈ D ↔ ‖u‖ ≤ d := by simp [D]
      have map : MapsTo (f p) D D := fun u hu => (mem _).2 (maps _ hp _ ((mem _).1 hu))
      have hc : ContractingWith (1/2) (map.restrict (f p) D D) := by
        refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun u v => ?_⟩
        simpa only [MapsTo.val_restrict_apply, Subtype.dist_eq, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
          using con _ hp _ _ ((mem _).1 u.property) ((mem _).1 v.property)
      obtain ⟨v,hv,hfv,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete map hc
        ((mem 0).2 (by simpa using hd)) (edist_ne_top 0 (f p 0))
      exact ⟨v,fun _ => ⟨(mem _).1 hv,hfv⟩⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose s hs using sol
  have trial (p : ℝ) (hp : p ∈ I) (u : E) (hu : ‖u‖ ≤ d) : ‖s p-u‖ ≤ 2*‖f p u-u‖ := by
    have diff := con p hp (s p) u (hs p hp).1 hu
    rw [(hs p hp).2] at diff
    linarith [norm_sub_le_norm_sub_add_norm_sub (s p) (f p u) u]
  refine ⟨s,LipschitzOnWith.of_dist_le_mul (fun p hp q hq => ?_),fun p hp =>
    ⟨(hs p hp).1,(hs p hp).2,trial p hp⟩⟩
  have step := param p hp q hq (s q) (hs q hq).1
  rw [(hs q hq).2] at step
  rw [dist_eq_norm,Real.dist_eq]
  change ‖s p-s q‖ ≤ (2*A)*|p-q|
  linarith [trial p hp (s q) (hs q hq).1]

variable {n : ℕ}

private theorem weighted_sum (b : Fin n → ℝ) (v : Fin n → Plane) {B M : ℝ}
    (hb : ∑ i, |b i| ≤ B) (hm : 0 ≤ M) (hv : ∀ i, ‖v i‖ ≤ M) :
    ‖∑ i, b i • v i‖ ≤ B*M := by
  calc
    _ ≤ ∑ i, ‖b i • v i‖ := norm_sum_le _ _
    _ ≤ ∑ i, |b i| *M := Finset.sum_le_sum fun i _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hb hm

private theorem rates_sub {V : Plane → Plane} {B K d : ℝ} (hK : 0 ≤ K)
    (lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u-V v‖ ≤ K*‖u-v‖)
    {b : Fin n → ℝ} (hb : ∑ i, |b i| ≤ B) {s u : Fin n → Plane} (hs : ‖s‖ ≤ d) (hu : ‖u‖ ≤ d) :
    ‖(∑ j, b j • V (s j))-(∑ j, b j • V (u j))‖ ≤ B*(K*‖s-u‖) := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  exact weighted_sum _ _ hb (mul_nonneg hK (norm_nonneg _)) fun j =>
    (lip _ _ ((norm_le_pi_norm s j).trans hs) ((norm_le_pi_norm u j).trans hu)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (s-u) j) hK)

def stageUpdate (A : Matrix (Fin n) (Fin n) ℝ) (V : Plane → Plane) (p : ℝ × Plane)
    (s : Fin n → Plane) (i : Fin n) := p.2+p.1 • ∑ j, A i j • V (s j)

private theorem update_contraction {A : Matrix (Fin n) (Fin n) ℝ} {V : Plane → Plane}
    {p : ℝ × Plane} {B K d : ℝ} (hK : 0 ≤ K) (row : A06.RowBound A B)
    (lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u-V v‖ ≤ K*‖u-v‖)
    (small : |p.1| * B*K ≤ 1/2) {s u : Fin n → Plane} (hs : ‖s‖ ≤ d) (hu : ‖u‖ ≤ d) :
    ‖stageUpdate A V p s-stageUpdate A V p u‖ ≤ (1/2)*‖s-u‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  change ‖(p.2+p.1 • _) - (p.2+p.1 • _)‖ ≤ _
  rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |p.1| * (B*(K*‖s-u‖)) := mul_le_mul_of_nonneg_left (rates_sub hK lip (row i) hs hu) (abs_nonneg _)
    _ = (|p.1| * B*K)*‖s-u‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right small (norm_nonneg _)

/-- The simultaneous physical residual and its local analytic solution as
functions of signed time and affine initial state. -/
def stageGerm (T : Table n) (V : Plane → Plane) (D : Set Plane) (t : ℝ) (q : Plane) (s : Fin n → Plane) : Prop :=
  (∃ J : (Fin n → Plane) ≃L[ℝ] (Fin n → Plane),
    HasFDerivAt (fun u => u-stageUpdate T.1 V (t,q) u) J.toContinuousLinearMap s ∧
      ‖J.symm.toContinuousLinearMap‖ ≤ 2) ∧
  ∃ g : ℝ × Plane → Fin n → Plane, ContDiffAt ℝ ω g (t,q) ∧ g (t,q) = s ∧
    ContDiffAt ℝ ω (fun p : ℝ × Plane => stepOutput T.2.1 V p.1 p.2 (g p)) (t,q) ∧
    ∀ᶠ p in 𝓝 (t,q), Stages T.1 V p.1 p.2 (g p) ∧ ∀ i, g p i ∈ D

theorem stage_germ {T : Table n} {V : Plane → Plane} {d t B K : ℝ} {q : Plane}
    {s : Fin n → Plane} (inside : ‖s‖ < d) (rows : Stages T.1 V t q s)
    (hK : 0 ≤ K) (row : A06.RowBound T.1 B)
    (lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u-V v‖ ≤ K*‖u-v‖)
    (small : |t| * B*K ≤ 1/2) (reg : ∀ i, ContDiffAt ℝ ω V (s i)) :
    stageGerm T V (ball 0 d) t q s := by
  let p := (t,q)
  let U := stageUpdate T.1 V
  let F := fun a : (ℝ × Plane) × (Fin n → Plane) => a.2-U a.1 a.2
  have smooth : ContDiffAt ℝ ω (fun a : (ℝ × Plane) × (Fin n → Plane) => U a.1 a.2) (p,s) := by
    apply contDiffAt_pi.mpr
    intro i
    have dj (j : Fin n) : ContDiffAt ℝ ω (fun a : (ℝ × Plane) × (Fin n → Plane) => V (a.2 j)) (p,s) :=
      (reg j).comp (f := fun a : (ℝ × Plane) × (Fin n → Plane) => a.2 j) (p,s) (by fun_prop)
    exact (contDiffAt_snd.comp _ contDiffAt_fst).add ((contDiffAt_fst.comp _ contDiffAt_fst).smul
      (ContDiffAt.sum (fun j _ => (dj j).const_smul (T.1 i j))))
  have hf : ContDiffAt ℝ ω F (p,s) := contDiffAt_snd.sub smooth
  have du : DifferentiableAt ℝ (U p) s :=
    (smooth.comp s (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
  have nh : closedBall (0 : Fin n → Plane) d ∈ 𝓝 s := by
    exact mem_of_superset (isOpen_lt continuous_norm continuous_const |>.mem_nhds inside) (fun u hu => by simpa using hu.le)
  have con : LipschitzOnWith (1/2) (U p) (closedBall 0 d) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact update_contraction hK row lip small (by simpa using hx) (by simpa using hy)
  obtain ⟨J,hJ,bound⟩ := A06.inverse_of_half _ (norm_fderiv_le_of_lipschitzOn ℝ nh con)
  have derivative : HasFDerivAt (fun u => u-U p u) J.toContinuousLinearMap s :=
    hJ ▸ (hasFDerivAt_id s).sub du.hasFDerivAt
  have ins : HasFDerivAt (fun u : Fin n → Plane => (p,u)) (.inr ℝ (ℝ × Plane) (Fin n → Plane)) s :=
    (hasFDerivAt_const p s).prodMk (hasFDerivAt_id s)
  have inv : ((fderiv ℝ F (p,s)).comp (.inr ℝ (ℝ × Plane) (Fin n → Plane))).IsInvertible :=
    ⟨J,derivative.unique ((hf.differentiableAt (by decide)).hasFDerivAt.comp s ins)⟩
  let g := hf.implicitFunction (by decide) inv
  have hg : ContDiffAt ℝ ω g p := hf.contDiffAt_implicitFunction (by decide) inv
  have g0 : g p = s := hf.implicitFunction_apply_self (by decide) inv
  have near : ∀ᶠ a in 𝓝 p, ‖g a‖ < d := hg.continuousAt.norm.eventually_lt continuousAt_const (g0 ▸ inside)
  have rate (i : Fin n) : ContDiffAt ℝ ω (fun a => V (g a i)) p :=
    (show ContDiffAt ℝ ω V (g p i) by rw [g0]; exact reg i).comp p (contDiffAt_pi.mp hg i)
  refine ⟨⟨J,derivative,bound⟩,g,hg,g0,contDiffAt_snd.add (contDiffAt_fst.smul
    (ContDiffAt.sum fun i _ => (rate i).const_smul (T.2.1 i))),?_⟩
  filter_upwards [near,hf.eventually_apply_implicitFunction (by decide) inv] with a ha hsol
  have zero : F (p,s) = 0 := sub_eq_zero.mpr (funext rows)
  refine ⟨fun i => congrFun (sub_eq_zero.mp (hsol.trans zero)) i,fun i => ?_⟩
  rw [mem_ball,dist_zero_right]
  exact (norm_le_pi_norm _ i).trans_lt ha

/-- Difference of two true output increments in the same stage box. -/
theorem increment_secant {T : Table n} {V : Plane → Plane} {d t B K : ℝ} {q p : Plane}
    {s u : Fin n → Plane} (hs : ‖s‖ ≤ d) (hu : ‖u‖ ≤ d) (rs : Stages T.1 V t q s)
    (ru : Stages T.1 V t p u) (hK : 0 ≤ K) (row : A06.RowBound T.1 B) (wt : ∑ i, |T.2.1 i| ≤ B)
    (lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u-V v‖ ≤ K*‖u-v‖) (small : |t| * B*K ≤ 1/2) :
    ‖(stepOutput T.2.1 V t q s-q)-(stepOutput T.2.1 V t p u-p)‖ ≤ 2*|t| * B*K*‖q-p‖ := by
  have diff := update_contraction (p := (t,q)) hK row lip small hs hu
  have base : ‖stageUpdate T.1 V (t,q) u-stageUpdate T.1 V (t,p) u‖ ≤ ‖q-p‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    simp [stageUpdate]
  have tri := norm_sub_le_norm_sub_add_norm_sub (stageUpdate T.1 V (t,q) s) (stageUpdate T.1 V (t,q) u)
    (stageUpdate T.1 V (t,p) u)
  rw [show stageUpdate T.1 V (t,q) s = s from (funext rs).symm,
      show stageUpdate T.1 V (t,p) u = u from (funext ru).symm] at tri
  rw [show stageUpdate T.1 V (t,q) s = s from (funext rs).symm] at diff
  rw [show stageUpdate T.1 V (t,p) u = u from (funext ru).symm] at base
  have dis : ‖s-u‖ ≤ 2*‖q-p‖ := by linarith only [tri,diff,base]
  simp only [stepOutput,add_sub_cancel_left,← smul_sub,norm_smul,Real.norm_eq_abs]
  have hb : 0 ≤ B := (show 0 ≤ ∑ i, |T.2.1 i| by positivity).trans wt
  calc
    _ ≤ |t| * (B*(K*‖s-u‖)) := mul_le_mul_of_nonneg_left (rates_sub hK lip wt hs hu) (abs_nonneg _)
    _ ≤ |t| * (B*(K*(2*‖q-p‖))) := by gcongr
    _ = _ := by ring

/-- One stage path for all signed substeps. Uniqueness is among all solutions
in the stage box and the displacement is relative to the actual input speed. -/
structure StagePath (T : Table n) (V : Plane → Plane) (d H B : ℝ) (q : Plane) where
  stages : ℝ → Fin n → Plane
  continuous : ContinuousOn stages (Icc (-H) H)
  rows : ∀ t, |t| ≤ H → Stages T.1 V t q (stages t)
  inside : ∀ t, |t| ≤ H → ‖stages t‖ < d
  unique : ∀ t, |t| ≤ H → ∀ S, ‖S‖ ≤ d → Stages T.1 V t q S → S = stages t
  travel : ∀ t, |t| ≤ H → ∀ i, ‖stages t i-q‖ ≤ 2*B*|t| *‖V q‖

/-- The simultaneous-row contraction in the sup norm, restricted to a
closed ball in the original field domain. Compare PaperLib's
`ButcherTableau.contractingWith_stageMap` for a globally Lipschitz field. -/
theorem stage_path (T : Table n) (V : Plane → Plane) {d H B K : ℝ}
    (hd : 0 < d) (hH : 0 ≤ H) (hB : 1 ≤ B) (hK : 1 ≤ K)
    (rows : A06.RowBound T.1 B) (small : H*B*K ≤ 1/2) (stay : H*B*K ≤ d/4)
    (bound : ∀ u, ‖u‖ ≤ d → ‖V u‖ ≤ K)
    (lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u-V v‖ ≤ K*‖u-v‖)
    (q : Plane) (hq : ‖q‖ ≤ d/2) : Nonempty (StagePath T V d H B q) := by
  have bpos : 0 ≤ B := by linarith
  have kpos : 0 ≤ K := by linarith
  let U := fun t => stageUpdate T.1 V (t,q)
  let I := Icc (-H) H
  have size {s : Fin n → Plane} (hs : ‖s‖ ≤ d) (i : Fin n) :
      ‖∑ j, T.1 i j • V (s j)‖ ≤ B*K :=
    weighted_sum _ _ (rows i) kpos (fun j => bound _ ((norm_le_pi_norm s j).trans hs))
  have image (t : ℝ) (ht : t ∈ I) (s : Fin n → Plane) (hs : ‖s‖ ≤ d) : ‖U t s‖ ≤ 3*d/4 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs]
    have inc := mul_le_mul (abs_le.mpr ht) (size hs i) (norm_nonneg _) hH
    linarith
  have con (t : ℝ) (ht : t ∈ I) (s u : Fin n → Plane) (hs : ‖s‖ ≤ d) (hu : ‖u‖ ≤ d) :
      ‖U t s-U t u‖ ≤ (1/2)*‖s-u‖ := by
    apply update_contraction kpos rows lip _ hs hu
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_le.mpr ht) bpos) kpos).trans small
  have par (t : ℝ) (_ : t ∈ I) (v : ℝ) (_ : v ∈ I) (s : Fin n → Plane) (hs : ‖s‖ ≤ d) :
      ‖U t s-U v s‖ ≤ B*K*|t-v| := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    change ‖(q+t • _) - (q+v • _)‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← sub_smul,norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (size hs i) (abs_nonneg _)
  obtain ⟨s,cont,ss⟩ := ball_selection I U hd.le (mul_nonneg bpos kpos)
    (fun t ht u hu => (image t ht u hu).trans (by linarith)) con par
  refine ⟨⟨s,cont.continuousOn,fun t ht i => (congrFun (ss t (abs_le.mp ht)).2.1 i).symm,
    fun t ht => ?_,fun t ht v hv eq => ?_,fun t ht i => ?_⟩⟩
  · have h := ss t (abs_le.mp ht)
    exact h.2.1 ▸ (image t (abs_le.mp ht) _ h.1).trans_lt (by linarith)
  · have h := (ss t (abs_le.mp ht)).2.2 v hv
    rw [show U t v = v from (funext eq).symm,sub_self,norm_zero,mul_zero] at h
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp h)).symm
  · let base : Fin n → Plane := fun _ => q
    have hb : ‖base‖ ≤ d := (pi_norm_le_iff_of_nonneg hd.le).2 fun _ => hq.trans (by linarith)
    have res : ‖U t base-base‖ ≤ |t| *(B*‖V q‖) := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro j
      change ‖(q+t • _)-q‖ ≤ _
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (weighted_sum _ _ (rows j) (norm_nonneg (V q)) (fun _ => le_rfl)) (abs_nonneg _)
    have h := (norm_le_pi_norm (s t-base) i).trans ((ss t (abs_le.mp ht)).2.2 base hb)
    change ‖s t i-q‖ ≤ _ at h
    linarith only [h, res, show 2*(|t| *(B*‖V q‖)) = 2*B*|t| *‖V q‖ by ring]

namespace StagePath
variable {T : Table n} {V : Plane → Plane} {d H B : ℝ} {q : Plane}

def out (s : StagePath T V d H B q) (t : ℝ) : Plane :=
  stepOutput T.2.1 V t q (s.stages t)

/-- Equality with the output of the continued branch in the frozen definition.
The competitors in that definition may use any continuous locally unique path. -/
theorem branch_iff (s : StagePath T V d H B q) {σ h : ℝ}
    (hs : |σ| = 1) (hh : 0 ≤ h) (hH : h ≤ H) (p : Plane) :
    branch T V (ball 0 d) σ h q p ↔ p = s.out (σ*h) := by
  have side (t : ℝ) (ht : t ∈ Icc 0 h) : |σ*t| ≤ H := by
    simpa [abs_mul,hs,abs_of_nonneg ht.1] using ht.2.trans hH
  have last := side h ⟨hh,le_rfl⟩
  constructor
  · rintro ⟨S,_,_,spec,out⟩
    obtain ⟨rows,inside,_⟩ := spec h ⟨hh,le_rfl⟩
    have hd : 0 ≤ d := (norm_nonneg _).trans (s.inside _ last).le
    have hb : ‖S h‖ ≤ d := (pi_norm_le_iff_of_nonneg hd).2 fun i => by
      have hi := inside i
      rw [mem_ball,dist_zero_right] at hi
      exact hi.le
    rw [out,s.unique _ last _ hb rows]
    rfl
  · rintro rfl
    refine ⟨fun t => s.stages (σ*t),s.continuous.comp (by fun_prop) (fun t ht => abs_le.mp (side t ht)),?_,?_,rfl⟩
    · intro i
      simpa using s.rows (σ*0) (side 0 ⟨le_rfl,hh⟩) i
    · intro t ht
      have inside := s.inside _ (side t ht)
      refine ⟨s.rows _ (side t ht),fun i => ?_,?_⟩
      · rw [mem_ball,dist_zero_right]
        exact (norm_le_pi_norm _ i).trans_lt inside
      · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds inside] with S hS
        exact s.unique _ (side t ht) S hS.le

theorem output_bound (s : StagePath T V d H B q) {K t : ℝ} (ht : |t| ≤ H)
    (hK : 0 ≤ K) (weights : ∑ i, |T.2.1 i| ≤ B) (bound : ∀ u, ‖u‖ ≤ d → ‖V u‖ ≤ K) :
    ‖s.out t-q‖ ≤ |t| * (B*K) := by
  rw [out,stepOutput,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (weighted_sum _ _ weights hK (fun i =>
    bound _ ((norm_le_pi_norm _ i).trans (s.inside _ ht).le))) (abs_nonneg _)

/-- Signed-weight consistency at this same numerical endpoint. -/
theorem output_error (s : StagePath T V d H B q) {K t : ℝ} (ht : |t| ≤ H)
    (hq : ‖q‖ ≤ d) (hK : 0 ≤ K) (hB : 0 ≤ B) (weights : ∑ i, |T.2.1 i| ≤ B)
    (sum_one : ∑ i, T.2.1 i = 1)
    (lip : ∀ u v, ‖u‖ ≤ d → ‖v‖ ≤ d → ‖V u-V v‖ ≤ K*‖u-v‖) :
    ‖s.out t-q-t • V q‖ ≤ 2*B^2*K*t^2*‖V q‖ := by
  have wt : (∑ i, T.2.1 i • V q) = V q := by rw [← Finset.sum_smul,sum_one,one_smul]
  have diff : s.out t-q-t • V q = t • ∑ i, T.2.1 i • (V (s.stages t i)-V q) := by
    simp only [out,stepOutput,add_sub_cancel_left,smul_sub,Finset.sum_sub_distrib,wt]
  rw [diff,norm_smul,Real.norm_eq_abs]
  have est := weighted_sum T.2.1 (fun i => V (s.stages t i)-V q) weights
    (show 0 ≤ K*(2*B*|t| * ‖V q‖) by positivity) fun i =>
      (lip _ _ ((norm_le_pi_norm _ i).trans (s.inside _ ht).le) hq).trans
        (mul_le_mul_of_nonneg_left (s.travel _ ht i) hK)
  calc
    _ ≤ |t| * (B*(K*(2*B*|t| * ‖V q‖))) := mul_le_mul_of_nonneg_left est (abs_nonneg _)
    _ = _ := by rw [show t^2 = |t|^2 by simp]; ring

/-- At a contained endpoint the continued complementary branch returns to
the input. The affine rows used to identify its endpoint are the original rows. -/
theorem reverse (s : StagePath T V d H B q) {σ h : ℝ} (hs : |σ| = 1)
    (hh : 0 ≤ h) (hH : h ≤ H) (u : StagePath (inverseTable T) V d H B (s.out (σ*h))) :
    branch (inverseTable T) V (ball 0 d) (-σ) h (s.out (σ*h)) q := by
  have ht : |σ*h| ≤ H := by simpa [abs_mul,hs,abs_of_nonneg hh] using hH
  have ht' : |-(σ*h)| ≤ H := by simpa using ht
  have rows : Stages (inverseTable T).1 V (-(σ*h)) (s.out (σ*h)) (s.stages (σ*h)) :=
    Physical.inverse_stages (s.rows _ ht)
  have eq := u.unique _ ht' _ (s.inside _ ht).le rows
  apply (u.branch_iff (by simpa using hs : |-σ| = 1) hh hH q).2
  rw [neg_mul,StagePath.out,← eq]
  exact (Physical.inverse_output ..).symm

end StagePath

end
end RKPilot.SmallStep.CompactFold
