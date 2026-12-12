module
public import RKPilot.GeneralTableau.BaseField
import all RKPilot.GeneralTableau.StageMap

/-! The implicit simultaneous stages with the field parameter varying in the base. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section
variable {n : ℕ}

/-- A single physical stage selector. The fallback is used only outside the domain
of the solve. All local assertions identify it with the zero-step continuation. -/
def boxStages (T : Table n) (V : Plane → Plane) (d τ : ℝ) (q : Plane) : Fin n → Plane := by
  classical
  exact if h : ∃ s, ‖s‖ < d ∧ Stages T.1 V τ q s then h.choose else 0

private theorem boxStages_eq {T : Table n} {V : Plane → Plane} {d τ : ℝ} {q : Plane}
    {s : Fin n → Plane} (inside : ‖s‖ < d) (rows : Stages T.1 V τ q s)
    (unique : ∀ u, ‖u‖ < d → Stages T.1 V τ q u → u = s) :
    boxStages T V d τ q = s := by
  classical
  have h : ∃ u, ‖u‖ < d ∧ Stages T.1 V τ q u := ⟨s,inside,rows⟩
  simpa [boxStages,h] using unique h.choose h.choose_spec.1 h.choose_spec.2

theorem boxStages_path {T : Table n} {V : Plane → Plane} {d h B τ : ℝ} {q : Plane}
    (s : StagePath T V d h B q) (ht : |τ| ≤ h) :
    boxStages T V d τ q = s.stages τ :=
  boxStages_eq (s.inside _ ht) (s.rows _ ht) fun u hu => s.unique _ ht u hu.le

/-- The same physical stage Jacobian inverts the residual when the field varies
with a base parameter. Uniqueness in the stage box identifies the resulting germ. -/
theorem parameter_stage_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : Table n} {V : E × Plane → Plane} {q : E → Plane} {d τ B K : ℝ} {z : E}
    {s : Fin n → Plane} (inside : ‖s‖ < d) (rows : Stages T.1 (fun y => V (z,y)) τ (q z) s)
    (regQ : ContDiffAt ℝ ω q z) (regV : ∀ i, ContDiffAt ℝ ω V (z,s i))
    (kp : 0 ≤ K) (row : A06.RowBound T.1 B) (small : |τ| *B*K ≤ 1/2)
    (lip : ∀ᶠ a in 𝓝 z, ∀ y u, ‖y‖ ≤ d → ‖u‖ ≤ d → ‖V (a,y)-V (a,u)‖ ≤ K*‖y-u‖) :
    let S := fun a => boxStages T (fun y => V (a,y)) d τ (q a)
    ContDiffAt ℝ ω S z ∧ ∀ᶠ a in 𝓝 z, Stages T.1 (fun y => V (a,y)) τ (q a) (S a) := by
  let U := fun (a : E) (u : Fin n → Plane) => stageUpdate T.1 (fun y => V (a,y)) (τ,q a) u
  let F := fun p : E × (Fin n → Plane) => p.2-U p.1 p.2
  have regular : ContDiffAt ℝ ω F (z,s) := by
    apply contDiffAt_snd.sub
    apply contDiffAt_pi.mpr
    intro i
    exact (regQ.comp _ contDiffAt_fst).add ((ContDiffAt.sum fun j _ =>
      ((regV j).comp (f := fun p : E × (Fin n → Plane) => (p.1,p.2 j)) (z,s)
        (by fun_prop)).const_smul (T.1 i j)).const_smul τ)
  obtain ⟨⟨A,hA,_⟩,_⟩ := stage_germ (T := T) inside rows kp row lip.self_of_nhds small
    (fun i => (regV i).comp (s i) (contDiffAt_const.prodMk contDiffAt_id))
  have insert : HasFDerivAt (fun u : Fin n → Plane => (z,u)) (.inr ℝ E _) s :=
    (hasFDerivAt_const z s).prodMk (hasFDerivAt_id s)
  have inv : ((fderiv ℝ F (z,s)).comp (.inr ℝ E _)).IsInvertible :=
    ⟨A,hA.unique ((regular.differentiableAt (by decide)).hasFDerivAt.comp s insert)⟩
  let g := regular.implicitFunction (by decide) inv
  have hg : ContDiffAt ℝ ω g z := regular.contDiffAt_implicitFunction (by decide) inv
  have g0 : g z = s := regular.implicitFunction_apply_self (by decide) inv
  have near := hg.continuousAt.norm.eventually_lt continuousAt_const (g0 ▸ inside)
  have zero : F (z,s) = 0 := sub_eq_zero.mpr (funext rows)
  have eq : ∀ᶠ a in 𝓝 z, boxStages T (fun y => V (a,y)) d τ (q a) = g a ∧
      Stages T.1 (fun y => V (a,y)) τ (q a) (g a) := by
    filter_upwards [near,regular.eventually_apply_implicitFunction (by decide) inv,lip] with a ha hs hl
    have r : Stages T.1 (fun y => V (a,y)) τ (q a) (g a) :=
      fun i => congrFun (sub_eq_zero.mp (hs.trans zero)) i
    refine ⟨boxStages_eq ha r (fun u hu ru => ?_),r⟩
    have con := update_contraction (p := (τ,q a)) kp row hl small hu.le ha.le
    change ‖U a u-U a (g a)‖ ≤ _ at con
    rw [show U a u = u from (funext ru).symm,show U a (g a) = g a from (funext r).symm] at con
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [con]))
  exact ⟨hg.congr_of_eventuallyEq (eq.mono fun _ h => h.1),eq.mono fun a h => by dsimp only; rw [h.1]; exact h.2⟩

def slowScale (ν : ℝ) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ν • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem slowScale_bound {ν : ℝ} (hν : ν ∈ Icc 0 1) (y : Plane) : ‖slowScale ν y‖ ≤ ‖y‖ := by
  refine norm_prod_le_iff.mpr ⟨norm_fst_le y,?_⟩
  change |ν*y.2| ≤ _
  rw [abs_mul,abs_of_nonneg hν.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hν.2).trans (norm_snd_le y)

/-- Solve the differentiated simultaneous rows in the physical stage sup norm.
The forcing is the differentiated field on the *input* tangent, including par.
Both the stage and the weight row retain its small factor. -/
theorem coupled_base_variation {T : Table n} {τ B K M : ℝ}
    {e par : Plane} {l : Fin n → Plane} (D : Fin n → (Plane × Plane →L[ℝ] Plane))
    (kp : 0 ≤ K) (bp : 0 ≤ B) (mp : 0 ≤ M) (small : |τ| *B*K ≤ 1/2)
    (row : A06.RowBound T.1 B) (weight : ∑ i, |T.2.1 i| ≤ B)
    (db : ∀ i u, ‖D i (u,0)‖ ≤ K*‖u‖) (seed : ∀ i, ‖D i (e,par)‖ ≤ M)
    (rows : ∀ i, l i = e+τ • ∑ j, T.1 i j • D j (l j,par)) :
    (∀ i, ‖l i-e‖ ≤ 2*|τ| *B*M) ∧
      ‖τ • ∑ j, T.2.1 j • D j (l j,par)‖ ≤ 2*|τ| *B*M := by
  let err := fun i => l i-e
  have b (j : Fin n) : ‖D j (l j,par)‖ ≤ K*‖err‖+M := by
    have eq : (l j,par) = (err j,0)+(e,par) := by simp [err]
    rw [eq,map_add]
    exact (norm_add_le ..).trans (add_le_add
      ((db j (err j)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm err j) kp)) (seed j))
  have est (a : Fin n → ℝ) (ha : ∑ i, |a i| ≤ B) :
      ‖τ • ∑ j, a j • D j (l j,par)‖ ≤ |τ| *(B*(K*‖err‖+M)) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (weighted_sum _ _ ha (by positivity) b) (abs_nonneg _)
  have bd : ‖err‖ ≤ |τ| *(B*(K*‖err‖+M)) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change ‖l i-e‖ ≤ _
    rw [rows,add_sub_cancel_left]
    exact est _ (row i)
  have close : ‖err‖ ≤ 2*|τ| *B*M := by
    linarith only [bd,mul_le_mul_of_nonneg_right small (norm_nonneg err)]
  exact ⟨fun i => (norm_le_pi_norm err i).trans close,(est _ weight).trans
    (by linarith only [close,mul_le_mul_of_nonneg_right small (norm_nonneg err)])⟩

end
end RKPilot.SmallStep.CompactFold
