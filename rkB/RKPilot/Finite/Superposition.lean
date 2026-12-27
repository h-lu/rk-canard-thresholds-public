module
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.ContinuousMap.Compact

/-! Pointwise substitution on curves. Only a neighborhood of the given compact image needs to be smooth. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Operator
open scoped ContDiff
variable {K E F P : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem compact_eventually {X : Type} [TopologicalSpace X] {x : X} {A : X → K → Prop}
    (h : ∀ t, ∀ᶠ z : X × K in 𝓝 (x,t), A z.1 z.2) : ∀ᶠ y in 𝓝 x, ∀ t, A y t := by
  have g : {z : X × K | A z.1 z.2} ∈ 𝓝 x ×ˢ 𝓝ˢ (univ : Set K) :=
    isCompact_univ.mem_prod_nhdsSet_of_forall fun t _ => by rw [← nhds_prod_eq]; exact h t
  rw [nhdsSet_univ] at g
  obtain ⟨s,hs,e⟩ := mem_prod_iff_right.mp g
  exact e.mono fun _ v t => v t (show t ∈ s from (mem_top.mp hs).symm ▸ mem_univ t)

def substPath (f : E → F) (x : C(K,E)) : C(K,F) := by
  classical
  exact if h : Continuous (f ∘ x) then ⟨_,h⟩ else 0

omit [CompactSpace K] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem subst_eval {f : E → F} {x : C(K,E)} (h : ∀ t, ContinuousAt f (x t)) (t : K) :
    substPath f x t = f (x t) := by
  have c : Continuous (f ∘ x) := continuous_iff_continuousAt.mpr fun v =>
    (h v).comp (x := v) x.continuous.continuousAt
  rw [substPath,dite_eq_left c]; rfl

omit [NormedSpace ℝ E] in
theorem near_path {x : C(K,E)} {A : E → Prop}
    (h : ∀ t, ∀ᶠ v in 𝓝 (x t), A v) : ∀ᶠ y in 𝓝 x, ∀ t, A (y t) := by
  apply compact_eventually
  intro t
  exact (continuous_eval.continuousAt (x := (x,t))).eventually (h t)

def act (A : C(K,E →L[ℝ] F)) : C(K,E) →L[ℝ] C(K,F) :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun t => A t (x t),A.continuous.clm_apply x.continuous⟩
      map_add' := fun x y => by ext t; exact map_add (A t) (x t) (y t)
      map_smul' := fun a x => by ext t; exact map_smul (A t) a (x t) }
    ‖A‖ (fun x => (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
      ((A t).le_opNorm (x t)).trans (mul_le_mul (A.norm_coe_le_norm t)
        (x.norm_coe_le_norm t) (norm_nonneg (x t)) (norm_nonneg A)))

def action : C(K,E →L[ℝ] F) →L[ℝ] (C(K,E) →L[ℝ] C(K,F)) :=
  LinearMap.mkContinuous
    { toFun := act (K := K) (E := E) (F := F)
      map_add' := fun _ _ => by ext x t; rfl
      map_smul' := fun _ _ => by ext x t; rfl }
    1 (fun A => by
      rw [one_mul]
      exact (act A).opNorm_le_bound (norm_nonneg A) fun x =>
        (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
          ((A t).le_opNorm (x t)).trans (mul_le_mul (A.norm_coe_le_norm t)
            (x.norm_coe_le_norm t) (norm_nonneg (x t)) (norm_nonneg A)))

def constPath : E →L[ℝ] C(K,E) :=
  LinearMap.mkContinuous
    { toFun := fun x => ContinuousMap.const K x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl)

def withParam : (P × C(K,E)) →L[ℝ] C(K,P × E) :=
  LinearMap.mkContinuous
    { toFun := fun x => (ContinuousMap.const K x.1).prodMk x.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
        max_le_max le_rfl (x.2.norm_coe_le_norm t))

variable {f : E → F} {x : C(K,E)}

theorem subst_near {n : ℕ} (h : ∀ t, ContDiffAt ℝ n f (x t)) :
    ∀ᶠ y in 𝓝 x, ∀ t, ContDiffAt ℝ n f (y t) :=
  near_path fun t => (h t).eventually (by simp)

theorem subst_cont (h : ∀ t, ContDiffAt ℝ 0 f (x t)) : ContinuousAt (substPath f) x := by
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have u : ∀ᶠ y in 𝓝 x, ∀ t, ‖f (y t) - f (x t)‖ < ε/2 := by
    apply compact_eventually
    intro t
    have c : ContinuousAt (fun s : C(K,E) × K => ‖f (s.1 s.2)-f (x s.2)‖) (x,t) :=
      (((h t).continuousAt.comp (x := (x,t)) (f := fun s : C(K,E) × K => s.1 s.2) continuous_eval.continuousAt).sub
        ((h t).continuousAt.comp (x := (x,t)) (f := (x ∘ Prod.snd)) (x.continuous.comp continuous_snd).continuousAt)).norm
    exact c.eventually_lt continuousAt_const (by simp; positivity)
  have g : ∀ᶠ y in 𝓝 x, dist (substPath f y) (substPath f x) < ε := by
    filter_upwards [u,subst_near (n := 0) h] with y hy cy
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    rw [ContinuousMap.sub_apply,subst_eval (fun t => (cy t).continuousAt),
      subst_eval (fun t => (h t).continuousAt)]
    exact (hy t).le
  exact Metric.eventually_nhds_iff.mp g

omit [TopologicalSpace K] [CompactSpace K] in
theorem point_bound {z : E} (h : ContDiffAt ℝ 1 f z) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : E × E in 𝓝 (z,z),
      ‖f p.1-f p.2-fderiv ℝ f p.2 (p.1-p.2)‖ ≤ ε*‖p.1-p.2‖ := by
  have dh := h.hasStrictFDerivAt (h.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have g := Asymptotics.isLittleO_iff.mp (hasStrictFDerivAt_iff_isLittleO.mp dh) (half_pos he)
  have c : ContinuousAt (fun p : E × E => ‖fderiv ℝ f z-fderiv ℝ f p.2‖) (z,z) :=
    (continuousAt_const.sub ((h.continuousAt_fderiv one_ne_zero).comp
      (x := (z,z)) (f := Prod.snd) continuous_snd.continuousAt)).norm
  have e := c.eventually_lt (continuousAt_const (y := ε/2)) (by simp; positivity)
  filter_upwards [g,e] with p hp ep
  have a := (fderiv ℝ f z-fderiv ℝ f p.2).le_opNorm (p.1-p.2)
  rw [sub_apply] at a
  have b := a.trans (mul_le_mul_of_nonneg_right ep.le (norm_nonneg _))
  have eq : f p.1-f p.2-fderiv ℝ f p.2 (p.1-p.2) =
      (f p.1-f p.2-fderiv ℝ f z (p.1-p.2)) +
      (fderiv ℝ f z (p.1-p.2)-fderiv ℝ f p.2 (p.1-p.2)) := by abel
  rw [eq]
  refine (norm_add_le ..).trans ((add_le_add hp b).trans_eq ?_)
  rw [← add_mul,add_halves]

theorem subst_deriv (h : ∀ t, ContDiffAt ℝ 1 f (x t)) :
    HasFDerivAt (substPath f) (action (substPath (fderiv ℝ f) x)) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  have a : ∀ᶠ y in 𝓝 x, ∀ t, ‖f (y t)-f (x t)-fderiv ℝ f (x t) (y t-x t)‖ ≤
      ε*‖y t-x t‖ := by
    apply compact_eventually
    intro t
    have c : Continuous (fun p : C(K,E) × K => (p.1 p.2,x p.2)) :=
      continuous_eval.prodMk (x.continuous.comp continuous_snd)
    exact (c.continuousAt (x := (x,t))).eventually (point_bound (h t) he)
  filter_upwards [a,subst_near (n := 1) h] with y hy cy
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖substPath f y t-substPath f x t-substPath (fderiv ℝ f) x t (y t-x t)‖ ≤ _
  rw [subst_eval (fun t => (cy t).continuousAt),subst_eval (fun t => (h t).continuousAt),
    subst_eval (fun t => (h t).continuousAt_fderiv one_ne_zero)]
  exact (hy t).trans (mul_le_mul_of_nonneg_left ((y-x).norm_coe_le_norm t) he.le)

theorem subst_smooth (n : ℕ) (h : ∀ t, ContDiffAt ℝ n f (x t)) :
    ContDiffAt ℝ n (substPath f) x := by
  induction n generalizing F with
  | zero =>
    refine contDiffAt_zero.mpr ⟨{y : C(K,E) | ∀ t, ContDiffAt ℝ 0 f (y t)},subst_near h,?_⟩
    exact fun _ hy => (subst_cont hy).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ] at h ⊢
    have a : ∀ t, ContDiffAt ℝ 1 f (x t) :=
      fun t => (h t).of_le (by exact le_add_self)
    refine contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨fun y => action (substPath (fderiv ℝ f) y),⟨_,subst_near (n := 1) a,?_⟩,?_⟩
    · exact fun _ hy => subst_deriv hy
    · exact action.contDiff.contDiffAt.comp x (ih fun t => (h t).fderiv_right le_rfl)

end Operator

end
end RKPilot.Physical.Finite
