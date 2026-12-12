module
public import RKPilot.GeneralTableau.StageMap
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Module
import all RKPilot.GeneralTableau.StageMap

/-! Two estimates for a contained order-two RK cell. Neither one
constructs another stage branch. In particular the estimates allow
signed rows and are applicable to the adjoint tableau. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot
open Set Metric Physical
noncomputable section

/-- Taylor's first-order estimate on a convex set, in a form which does
not require a second derivative on the boundary. -/
theorem vector_quadratic_remainder {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {V : E → F} {D : E → E →L[ℝ] F} {K : ℝ}
    (conv : Convex ℝ s) (kp : 0 ≤ K)
    (der : ∀ x ∈ s, HasFDerivWithinAt V (D x) s x)
    (lip : ∀ x ∈ s, ∀ y ∈ s, ‖D y-D x‖ ≤ K*‖y-x‖)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖V y-V x-D x (y-x)‖ ≤ K*‖y-x‖^2 := by
  have sub : segment ℝ x y ⊆ s := conv.segment_subset hx hy
  have b := (show Convex ℝ (segment ℝ x y) from convex_segment ..).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := D x) (C := K*‖y-x‖) (fun z hz => (der z (sub hz)).mono sub)
    (fun z hz => (lip x hx z (sub hz)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) kp))
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  exact b.trans_eq (by ring)

/-- A stage estimate on a physical Lipschitz box, for the stages already
present in the continued branch. -/
theorem actual_stage_travel {n : ℕ} {T : Table n} {V : Plane → Plane}
    {p : Plane} {Z : Fin n → Plane} {τ B K d : ℝ}
    (_B0 : 0 ≤ B) (K0 : 0 ≤ K) (small : |τ| *B*K ≤ 1/2)
    (rows : A06.RowBound T.1 B) (eq : Stages T.1 V τ p Z)
    (hp : ‖p‖ ≤ d) (hz : ∀ i, ‖Z i‖ ≤ d)
    (lip : ∀ x y, ‖x‖ ≤ d → ‖y‖ ≤ d → ‖V x-V y‖ ≤ K*‖x-y‖) :
    ∀ i, ‖Z i-p‖ ≤ 2*|τ| *B*‖V p‖ := by
  let m := ‖Z-(fun _ : Fin n => p)‖
  have rate (j : Fin n) : ‖V (Z j)‖ ≤ ‖V p‖+K*m :=
    (norm_le_norm_sub_add (V (Z j)) (V p)).trans (by
      have e := (lip _ _ (hz j) hp).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Z-(fun _ : Fin n => p)) j) K0)
      change ‖V (Z j)-V p‖ ≤ K*m at e
      linarith only [e])
  have row (i : Fin n) : ‖Z i-p‖ ≤ |τ| *(B*(‖V p‖+K*m)) := by
    rw [eq i,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (weighted_sum _ _ (rows i) (by positivity) rate) (abs_nonneg _)
  have mm : m ≤ |τ| *(B*(‖V p‖+K*m)) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr row
  have bound : m ≤ 2*|τ| *B*‖V p‖ := by
    nlinarith only [mm,mul_le_mul_of_nonneg_right small (norm_nonneg (Z-(fun _ : Fin n => p)))]
  intro i
  exact (norm_le_pi_norm (Z-(fun _ : Fin n => p)) i).trans bound

def trapezoidBudget (B U M : ℝ) : ℝ :=
  (B+1)*(U*B*(U^2+M*U^2)+M*U^2)

theorem trapezoidBudget_nonneg {B U M : ℝ} (b : 0 ≤ B) (u : 0 ≤ U) (m : 0 ≤ M) :
    0 ≤ trapezoidBudget B U M := by unfold trapezoidBudget; positivity

/-- Order-two consistency with the endpoint trapezoid, on the same
actual finite stage sample. The estimates of the first-order Taylor
remainders can be supplied directly in scaled coordinates. -/
theorem rk_trapezoid_defect {n : ℕ} {T : Table n} {V : Plane → Plane}
    {p q : Plane} {Z : Fin n → Plane} {D : Plane →L[ℝ] Plane} {H B U M : ℝ}
    (ord : orderTwo T) (hp : 0 ≤ H) (h1 : H ≤ 1) (B0 : 0 ≤ B) (U0 : 0 ≤ U) (M0 : 0 ≤ M)
    (rows : A06.RowBound T.1 B) (weights : ∑ j, |T.2.1 j| ≤ B)
    (eq : Stages T.1 V H p Z) (out : q = stepOutput T.2.1 V H p Z)
    (dD : ‖D‖ ≤ U)
    (move : ∀ i, ‖Z i-p‖ ≤ U*H) (moveq : ‖q-p‖ ≤ U*H)
    (tay : ∀ i, ‖V (Z i)-V p-D (Z i-p)‖ ≤ M*‖Z i-p‖^2)
    (tayq : ‖V q-V p-D (q-p)‖ ≤ M*‖q-p‖^2) :
    ‖q-p-(H/2) • (V p+V q)‖ ≤ trapezoidBudget B U M*H^3 := by
  let Q := U^2+M*U^2
  let E := U*B*Q+M*U^2
  have Q0 : 0 ≤ Q := by dsimp [Q]; positivity
  have E0 : 0 ≤ E := by dsimp [E]; positivity
  have hsq : H^2 ≤ H := by nlinarith only [mul_le_of_le_one_right hp h1]
  have stageR (i : Fin n) : ‖V (Z i)-V p-D (Z i-p)‖ ≤ M*U^2*H^2 :=
    (tay i).trans (by
      have b := mul_le_mul (move i) (move i) (norm_nonneg _) (mul_nonneg U0 hp)
      nlinarith only [mul_le_mul_of_nonneg_left b M0])
  have val (i : Fin n) : ‖V (Z i)-V p‖ ≤ Q*H := by
    calc
      _ ≤ ‖D (Z i-p)‖+‖V (Z i)-V p-D (Z i-p)‖ := by
        rw [norm_sub_rev (V (Z i)-V p)]
        exact norm_le_norm_add_norm_sub _ _
      _ ≤ U*(U*H)+M*U^2*H^2 := add_le_add
        ((D.le_of_opNorm_le dD _).trans (mul_le_mul_of_nonneg_left (move i) U0)) (stageR i)
      _ ≤ Q*H := by dsimp [Q]; nlinarith only [mul_le_mul_of_nonneg_left hsq (mul_nonneg M0 (sq_nonneg U))]
  have rowError (i : Fin n) : ‖Z i-p-(H*T.2.2 i) • V p‖ ≤ B*Q*H^2 := by
    have e : Z i-p-(H*T.2.2 i) • V p = H • ∑ j, T.1 i j • (V (Z j)-V p) := by
      rw [eq i,add_sub_cancel_left]
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,ord.1,smul_smul]
    rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (weighted_sum _ _ (rows i) (by positivity) val) hp).trans_eq (by ring)
  have outError : ‖q-p-H • V p‖ ≤ B*Q*H^2 := by
    have e : q-p-H • V p = H • ∑ j, T.2.1 j • (V (Z j)-V p) := by
      rw [out,stepOutput,add_sub_cancel_left]
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,ord.2.1,one_smul]
    rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (weighted_sum _ _ weights (by positivity) val) hp).trans_eq (by ring)
  have stageSecond (i : Fin n) : ‖V (Z i)-V p-(H*T.2.2 i) • D (V p)‖ ≤ E*H^2 := by
    have id : V (Z i)-V p-(H*T.2.2 i) • D (V p) =
        (V (Z i)-V p-D (Z i-p))+D (Z i-p-(H*T.2.2 i) • V p) := by simp only [map_sub,map_smul]; abel
    rw [id]
    exact ((norm_add_le ..).trans (add_le_add (stageR i)
      ((D.le_of_opNorm_le dD _).trans (mul_le_mul_of_nonneg_left (rowError i) U0)))).trans_eq (by dsimp [E]; ring)
  have outSecond : ‖V q-V p-H • D (V p)‖ ≤ E*H^2 := by
    have id : V q-V p-H • D (V p) = (V q-V p-D (q-p))+D (q-p-H • V p) := by
      simp only [map_sub,map_smul]; abel
    rw [id]
    have b := mul_le_mul moveq moveq (norm_nonneg _) (mul_nonneg U0 hp)
    exact ((norm_add_le ..).trans (add_le_add (tayq.trans (show M*‖q-p‖^2 ≤ M*U^2*H^2 by
      nlinarith only [mul_le_mul_of_nonneg_left b M0]))
      ((D.le_of_opNorm_le dD _).trans (mul_le_mul_of_nonneg_left outError U0)))).trans_eq (by dsimp [E]; ring)
  have second : ‖q-p-H • V p-(H^2/2) • D (V p)‖ ≤ B*E*H^3 := by
    have e : q-p-H • V p-(H^2/2) • D (V p) =
        H • ∑ j, T.2.1 j • (V (Z j)-V p-(H*T.2.2 j) • D (V p)) := by
      rw [out,stepOutput,add_sub_cancel_left]
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,ord.2.1,one_smul,smul_smul]
      rw [show (∑ j, T.2.1 j*(H*T.2.2 j)) = H/2 by
        simp_rw [show ∀ j, T.2.1 j*(H*T.2.2 j) = H*(T.2.1 j*T.2.2 j) by intro j; ring]
        rw [← Finset.mul_sum,ord.2.2]; ring]
      module
    rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (weighted_sum _ _ weights (by positivity) stageSecond) hp).trans_eq (by ring)
  have e : q-p-(H/2) • (V p+V q) =
      (q-p-H • V p-(H^2/2) • D (V p))-(H/2) • (V q-V p-H • D (V p)) := by module
  rw [e]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ H/2)]
  exact (add_le_add second (mul_le_mul_of_nonneg_left outSecond (by positivity))).trans (by
    change B*E*H^3+H/2*(E*H^2) ≤ (B+1)*E*H^3
    nlinarith only [mul_nonneg E0 (pow_nonneg hp 3)])

end
end RKPilot.SmallStep.CompactFold.NumericRoot
