module
public import RKPilot.GeneralTableau.SharpLocalField
import all RKPilot.GeneralTableau.StageMap

/-! Divided endpoint-trapezoid expansion on a finite sample of the
actual RK stage equations. The division is exact, before estimating
any remainders. All bounds below have polynomial dependence on W;
H may be arbitrarily smaller than r. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Finset Physical CoupledTransport.SelectedWing
noncomputable section

abbrev PlaneBilinear := Plane →L[ℝ] (Plane →L[ℝ] Plane)

def planeMean {n : ℕ} (T : Table n) (u : Fin n → Plane) : Plane :=
  ∑ i,T.2.1 i • u i

def planeRow {n : ℕ} (T : Table n) (u : Fin n → Plane) (i : Fin n) : Plane :=
  ∑ j,T.1 i j • u j

def planeContrast {n : ℕ} (T : Table n) (u : Fin n → Plane) : Plane :=
  planeMean T (planeRow T u)-(1/2:ℝ) • planeMean T u

def planeTrap {n : ℕ} (T : Table n) (u : Fin n → Plane) (q : Plane) : Plane :=
  planeMean T u-(1/2:ℝ) • q

variable {n : ℕ} {T : Table n}

theorem planeMean_fst (u : Fin n → Plane) :
    (planeMean T u).1 = stageMean T (fun i => (u i).1) := by
  simp [planeMean,stageMean,Prod.fst_sum,Prod.smul_fst]

theorem planeMean_snd (u : Fin n → Plane) :
    (planeMean T u).2 = stageMean T (fun i => (u i).2) := by
  simp [planeMean,stageMean,Prod.snd_sum,Prod.smul_snd]

theorem planeRow_fst (u : Fin n → Plane) (i : Fin n) :
    (planeRow T u i).1 = stageRow T (fun j => (u j).1) i := by
  simp [planeRow,stageRow,Prod.fst_sum,Prod.smul_fst]

theorem planeRow_snd (u : Fin n → Plane) (i : Fin n) :
    (planeRow T u i).2 = stageRow T (fun j => (u j).2) i := by
  simp [planeRow,stageRow,Prod.snd_sum,Prod.smul_snd]

theorem planeContrast_fst (u : Fin n → Plane) :
    (planeContrast T u).1 = rowContrast T (fun i => (u i).1) := by
  simp only [planeContrast,rowContrast,Prod.fst_sub,Prod.smul_fst,smul_eq_mul,planeMean_fst,planeRow_fst]
  ring

theorem planeContrast_snd (u : Fin n → Plane) :
    (planeContrast T u).2 = rowContrast T (fun i => (u i).2) := by
  simp only [planeContrast,rowContrast,Prod.snd_sub,Prod.smul_snd,smul_eq_mul,planeMean_snd,planeRow_snd]
  ring

theorem planeMean_add (u v : Fin n → Plane) :
    planeMean T (fun i => u i+v i) = planeMean T u+planeMean T v := by
  simp [planeMean,smul_add,sum_add_distrib]

theorem planeMean_sub (u v : Fin n → Plane) :
    planeMean T (fun i => u i-v i) = planeMean T u-planeMean T v := by
  simp [planeMean,smul_sub,sum_sub_distrib]

theorem planeMean_smul (a : ℝ) (u : Fin n → Plane) :
    planeMean T (fun i => a • u i) = a • planeMean T u := by
  simp_rw [planeMean,smul_comm (T.2.1 _) a,Finset.smul_sum]

theorem planeRow_add (u v : Fin n → Plane) (i : Fin n) :
    planeRow T (fun j => u j+v j) i = planeRow T u i+planeRow T v i := by
  simp [planeRow,smul_add,sum_add_distrib]

theorem planeRow_sub (u v : Fin n → Plane) (i : Fin n) :
    planeRow T (fun j => u j-v j) i = planeRow T u i-planeRow T v i := by
  simp [planeRow,smul_sub,sum_sub_distrib]

theorem planeRow_smul (a : ℝ) (u : Fin n → Plane) (i : Fin n) :
    planeRow T (fun j => a • u j) i = a • planeRow T u i := by
  simp_rw [planeRow,smul_comm (T.1 i _) a,Finset.smul_sum]

theorem planeMean_factor (c : Fin n → ℝ) (v : Plane) :
    planeMean T (fun i => c i • v) = stageMean T c • v := by
  simp [planeMean,stageMean,smul_smul,sum_smul]

theorem planeRow_factor (c : Fin n → ℝ) (v : Plane) (i : Fin n) :
    planeRow T (fun j => c j • v) i = stageRow T c i • v := by
  simp [planeRow,stageRow,smul_smul,sum_smul]

theorem planeContrast_add (u v : Fin n → Plane) :
    planeContrast T (fun i => u i+v i) = planeContrast T u+planeContrast T v := by
  rw [planeContrast,show planeRow T (fun i => u i+v i) = fun i => planeRow T u i+planeRow T v i from funext (planeRow_add u v)]
  simp only [planeContrast,planeMean_add,smul_add]
  abel

theorem planeContrast_sub (u v : Fin n → Plane) :
    planeContrast T (fun i => u i-v i) = planeContrast T u-planeContrast T v := by
  rw [planeContrast,show planeRow T (fun i => u i-v i) = fun i => planeRow T u i-planeRow T v i from funext (planeRow_sub u v)]
  simp only [planeContrast,planeMean_sub,smul_sub]
  abel

theorem planeContrast_smul (a : ℝ) (u : Fin n → Plane) :
    planeContrast T (fun i => a • u i) = a • planeContrast T u := by
  rw [planeContrast,show planeRow T (fun i => a • u i) = fun i => a • planeRow T u i from funext (planeRow_smul a u)]
  simp only [planeContrast,planeMean_smul,smul_sub]
  module

theorem planeContrast_factor (c : Fin n → ℝ) (v : Plane) :
    planeContrast T (fun i => c i • v) = rowContrast T c • v := by
  rw [planeContrast,show planeRow T (fun i => c i • v) = fun i => stageRow T c i • v from funext (planeRow_factor c v)]
  simp only [planeMean_factor,rowContrast]
  module

theorem planeMean_norm {B M : ℝ} (b : ∑ i, |T.2.1 i| ≤ B) (M0 : 0 ≤ M)
    {u : Fin n → Plane} (ub : ∀ i, ‖u i‖ ≤ M) :
    ‖planeMean T u‖ ≤ B*M := weighted_sum _ _ b M0 ub

theorem planeRow_norm {B M : ℝ} (b : A06.RowBound T.1 B) (M0 : 0 ≤ M)
    {u : Fin n → Plane} (ub : ∀ i, ‖u i‖ ≤ M) (i : Fin n) :
    ‖planeRow T u i‖ ≤ B*M := weighted_sum _ _ (b i) M0 ub

theorem planeContrast_norm {B M : ℝ} (B0 : 0 ≤ B) (row : A06.RowBound T.1 B)
    (wt : ∑ i, |T.2.1 i| ≤ B) (M0 : 0 ≤ M)
    {u : Fin n → Plane} (ub : ∀ i, ‖u i‖ ≤ M) :
    ‖planeContrast T u‖ ≤ B*(B+1/2)*M := by
  unfold planeContrast
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have a := planeMean_norm wt (mul_nonneg B0 M0) (planeRow_norm row M0 ub)
  have b := mul_le_mul_of_nonneg_left (planeMean_norm wt M0 ub) (by norm_num : (0:ℝ)≤1/2)
  nlinarith only [a,b]

theorem planeContrast_linear (D : Plane →L[ℝ] Plane) (u : Fin n → Plane) :
    planeContrast T (fun i => D (u i)) = D (planeContrast T u) := by
  simp [planeContrast,planeMean,planeRow,map_sub,map_smul,map_sum]

theorem bilinear_norm (C : PlaneBilinear) (v u : Plane) :
    ‖C v u‖ ≤ ‖C‖*‖v‖*‖u‖ :=
  ((C v).le_opNorm u).trans (mul_le_mul_of_nonneg_right (C.le_opNorm v) (norm_nonneg _))

theorem bilinear_square_difference (C : PlaneBilinear) (v u : Plane) :
    ‖C v v-C u u‖ ≤ ‖C‖*(‖v‖+‖u‖)*‖v-u‖ := by
  have eq : C v v-C u u = C (v-u) v+C u (v-u) := by
    simp only [map_sub,sub_apply]
    abel
  rw [eq]
  exact ((norm_add_le ..).trans (add_le_add (bilinear_norm C _ _) (bilinear_norm C _ _))).trans_eq (by ring)

def squareX : PlaneBilinear :=
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let e : ℝ →L[ℝ] Plane := (ContinuousLinearMap.id ℝ ℝ).prod 0
  -- v ↦ vx • (u ↦ (ux,0)).
  (ContinuousLinearMap.smulRight x (e.comp x))

theorem squareX_apply (v u : Plane) : squareX v u = (v.1*u.1,0) := by
  ext <;> simp [squareX,smul_eq_mul]

/-- The canonical bilinear form has only a horizontal square. Its
difference therefore uses the *horizontal* increment, not the full
stage displacement. This is the cancellation needed at quartic order. -/
theorem squareX_difference (v u : Plane) :
    ‖squareX v v-squareX u u‖ ≤ |v.1-u.1| * (‖v‖+‖u‖) := by
  rw [squareX_apply,squareX_apply]
  change max |v.1*v.1-u.1*u.1| |(0:ℝ)-0| ≤ _
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _),show v.1*v.1-u.1*u.1=(v.1-u.1)*(v.1+u.1) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add (norm_fst_le v) (norm_fst_le u))) (abs_nonneg _)

/-- The unshifted canonical stage coefficient; its row contrast is
the mean of the row of the shifted mode in the frozen paper. -/
def unshiftedMode (T : Table n) (i : Fin n) : ℝ :=
  (T.2.2 i)^2/4-stageRow T T.2.2 i/2

theorem contrast_unshifted_mode (o : orderTwo T) :
    rowContrast T (unshiftedMode T) = -FoldResidual.gamma T/4 := by
  have mode : FoldResidual.mode T = fun i => unshiftedMode T i-heightShift T := by
    funext i
    simp [FoldResidual.mode,FoldResidual.shift,heightShift,unshiftedMode,A06.row_apply,stageRow]
    ring
  have mean : stageMean T (unshiftedMode T) = heightShift T := by
    have e := FoldResidual.mean_mode o
    rw [mode,FoldResidual.mean_apply,show (∑ i,T.2.1 i*(unshiftedMode T i-heightShift T)) =
      stageMean T (fun i => unshiftedMode T i-heightShift T) by rfl,mean_sub,mean_const o] at e
    linarith only [e]
  have row : stageRow T (FoldResidual.mode T) =
      fun i => stageRow T (unshiftedMode T) i-heightShift T*T.2.2 i := by
    rw [mode,row_sub]
    funext i
    change stageRow T (unshiftedMode T) i-stageRow T (fun _ => heightShift T) i = _
    unfold stageRow
    rw [← sum_mul,o.1 i,mul_comm (T.2.2 i)]
  rw [FoldResidual.gamma,show FoldResidual.mean T (A06.row T.1 (FoldResidual.mode T)) =
    stageMean T (stageRow T (FoldResidual.mode T)) by
      simp [FoldResidual.mean_apply,stageMean,stageRow,A06.row_apply],row,mean_sub,mean_scale,
    show stageMean T T.2.2=1/2 from o.2.2,rowContrast,mean]
  ring

theorem contrast_nodes (o : orderTwo T) :
    rowContrast T T.2.2 = Cubic.beta T-1/12 := by
  unfold rowContrast stageMean stageRow Cubic.beta
  rw [o.2.2]
  ring

theorem trap_square_nodes :
    stageMean T (fun i => (T.2.2 i)^2)-1/2 = 2*Cubic.alpha T-1/6 := by
  unfold stageMean Cubic.alpha
  ring

def dividedStageRate (V : Plane → Plane) (H : ℝ) (X Q : Plane) : Plane :=
  H⁻¹ • (V Q-V X)

def dividedStageMove (H : ℝ) (X Q : Plane) : Plane := H⁻¹ • (Q-X)

def dividedStageTaylor (V : Plane → Plane) (H : ℝ) (X Q : Plane)
    (D : Plane →L[ℝ] Plane) (C : PlaneBilinear) : Plane :=
  (H^2)⁻¹ • (V Q-V X-D (Q-X)-C (Q-X) (Q-X))

/-- The second divided increment and the actual Taylor residual
appear with their correct powers, even at arbitrarily small H. -/
theorem divided_stage_rate_eq {V : Plane → Plane} {H : ℝ} (Hp : 0 < H)
    (X Q : Plane) (D : Plane →L[ℝ] Plane) (C : PlaneBilinear) :
    dividedStageRate V H X Q = D (dividedStageMove H X Q)+
      H • (C (dividedStageMove H X Q) (dividedStageMove H X Q)+dividedStageTaylor V H X Q D C) := by
  have hi : H ≠ 0 := Hp.ne'
  have eq : D (H⁻¹ • (Q-X)) = H⁻¹ • D (Q-X) := map_smul D _ _
  have eq' : C (H⁻¹ • (Q-X)) (H⁻¹ • (Q-X)) = (H⁻¹*H⁻¹) • C (Q-X) (Q-X) := by
    simp [map_smul,smul_smul]
  rw [dividedStageRate,dividedStageMove,dividedStageTaylor,eq,eq']
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> field_simp [hi] <;> ring

/-- The real stage equations imply these exact normalized increments.
No inverse of the stage Jacobian is used in the coefficient proof. -/
theorem divided_stage_moves (o : orderTwo T) {V : Plane → Plane} {H : ℝ}
    (Hp : 0 < H) {X Q : Plane} {Z : Fin n → Plane}
    (eq : Stages T.1 V H X Z) (out : Q = stepOutput T.2.1 V H X Z) :
    let g := fun i => dividedStageRate V H X (Z i)
    (∀ i, dividedStageMove H X (Z i) = T.2.2 i • V X+H • planeRow T g i) ∧
    dividedStageMove H X Q=V X+H • planeMean T g := by
  dsimp only
  let g := fun i => dividedStageRate V H X (Z i)
  have v (i : Fin n) : V (Z i) = V X+H • g i := by
    simp only [g,dividedStageRate,smul_smul,mul_inv_cancel₀ Hp.ne',one_smul]
    abel
  have mov (b : Fin n → ℝ) (u : Plane) (hu : u = stepOutput b V H X Z) :
      dividedStageMove H X u = (∑ j,b j) • V X+H • ∑ j,b j • g j := by
    rw [dividedStageMove,hu,stepOutput,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ Hp.ne',one_smul]
    simp_rw [v,smul_add,sum_add_distrib,← sum_smul,smul_comm _ H,← smul_sum]
  refine ⟨?_,?_⟩
  · intro i
    rw [mov _ _ (eq i),o.1 i]
    rfl
  · rw [mov _ _ out,o.2.1,one_smul]
    rfl

/-- Exact trapezoid defect after division by H³. The order-two
conditions cancel the entire linear-in-H term, including the
analytic remainder's derivative at the *numerical* source. -/
theorem divided_trap_identity (o : orderTwo T) {V : Plane → Plane} {H : ℝ}
    (Hp : 0 < H) {X Q : Plane} {Z : Fin n → Plane}
    (eq : Stages T.1 V H X Z) (out : Q = stepOutput T.2.1 V H X Z)
    (D : Plane →L[ℝ] Plane) (C : PlaneBilinear) :
    let g := fun i => dividedStageRate V H X (Z i)
    let d := fun i => dividedStageMove H X (Z i)
    let ds := dividedStageMove H X Q
    let R := fun i => dividedStageTaylor V H X (Z i) D C
    let Rs := dividedStageTaylor V H X Q D C
    (H^3)⁻¹ • (Q-X-(H/2) • (V X+V Q)) =
      D (planeContrast T g)+planeTrap T (fun i => C (d i) (d i)+R i) (C ds ds+Rs) := by
  dsimp only
  let g := fun i => dividedStageRate V H X (Z i)
  let d := fun i => dividedStageMove H X (Z i)
  let ds := dividedStageMove H X Q
  let R := fun i => dividedStageTaylor V H X (Z i) D C
  let Rs := dividedStageTaylor V H X Q D C
  have ⟨move,moves⟩ := divided_stage_moves o Hp eq out
  change (∀ i, d i=T.2.2 i • V X+H • planeRow T g i) at move
  change ds=V X+H • planeMean T g at moves
  have m : planeMean T d = (1/2:ℝ) • V X+H • planeMean T (planeRow T g) := by
    rw [show d=fun i => T.2.2 i • V X+H • planeRow T g i from funext move,
      planeMean_add,planeMean_factor,planeMean_smul,show stageMean T T.2.2=1/2 from o.2.2]
  have md : planeMean T d-(1/2:ℝ) • ds = H • planeContrast T g := by
    rw [m,moves,planeContrast]
    module
  have dg (i : Fin n) : g i = D (d i)+H • (C (d i) (d i)+R i) :=
    divided_stage_rate_eq Hp X (Z i) D C
  have dsr : dividedStageRate V H X Q = D ds+H • (C ds ds+Rs) :=
    divided_stage_rate_eq Hp X Q D C
  have gm : planeMean T g=D (planeMean T d)+H • planeMean T (fun i => C (d i) (d i)+R i) := by
    rw [show g=fun i => D (d i)+H • (C (d i) (d i)+R i) from funext dg,
      planeMean_add,planeMean_smul]
    congr 1
    simp [planeMean,map_sum,map_smul]
  have mr : planeMean T g-(1/2:ℝ) • dividedStageRate V H X Q =
      H • (D (planeContrast T g)+planeTrap T (fun i => C (d i) (d i)+R i) (C ds ds+Rs)) := by
    rw [gm,dsr]
    have k := congrArg D md
    simp only [map_sub,map_smul] at k
    unfold planeTrap
    calc
      _ = (D (planeMean T d)-(1/2:ℝ) • D ds)+H •
          (planeMean T (fun i => C (d i) (d i)+R i)-(1/2:ℝ) • (C ds ds+Rs)) := by module
      _ = _ := by rw [k]; module
  have ex : Q-X-(H/2) • (V X+V Q) =
      H^2 • (planeMean T g-(1/2:ℝ) • dividedStageRate V H X Q) := by
    have e : Q-X=H • planeMean T (fun i => V (Z i)) := by
      rw [out,stepOutput,add_sub_cancel_left,planeMean]
    have v (i : Fin n) : V (Z i) = V X+H • g i := by
      simp only [g,dividedStageRate,smul_smul,mul_inv_cancel₀ Hp.ne',one_smul]
      abel
    have vq : V Q = V X+H • dividedStageRate V H X Q := by
      simp only [dividedStageRate,smul_smul,mul_inv_cancel₀ Hp.ne',one_smul]
      abel
    rw [e,show (fun i => V (Z i))=fun i => V X+H • g i from funext v,
      planeMean_add,planeMean_smul,show planeMean T (fun _ => V X)=V X by
        simp [planeMean,← sum_smul,o.2.1]]
    nth_rw 1 [vq]
    module
  change (H^3)⁻¹ • (Q-X-(H/2) • (V X+V Q)) =
    D (planeContrast T g)+planeTrap T (fun i => C (d i) (d i)+R i) (C ds ds+Rs)
  rw [ex,mr,smul_smul,smul_smul]
  rw [show (H^3)⁻¹*H^2*H=1 by field_simp [Hp.ne'],one_smul]

def canonicalJacobian (t : ℝ) : Plane →L[ℝ] Plane :=
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  ((2*t) • x-y).prod x

theorem canonicalJacobian_apply (t : ℝ) (v : Plane) :
    canonicalJacobian t v = (2*t*v.1-v.2,v.1) := rfl

theorem canonicalJacobian_flow (t : ℝ) :
    canonicalJacobian t (1/2,t) = (0,1/2) := by
  rw [canonicalJacobian_apply]
  congr 1
  ring

theorem linear_apply_difference {A B : Plane →L[ℝ] Plane} (x y : Plane) :
    ‖A x-B y‖ ≤ ‖A-B‖*‖x‖+‖B‖*‖x-y‖ := by
  have e : A x-B y=(A-B) x+B (x-y) := by
    simp only [sub_apply,map_sub]; abel
  rw [e]
  exact (norm_add_le ..).trans (add_le_add ((A-B).le_opNorm x) (B.le_opNorm (x-y)))

theorem bilinear_apply_difference {A B : PlaneBilinear} (x y : Plane) :
    ‖A x x-B y y‖ ≤ ‖A-B‖*‖x‖*‖x‖+‖B‖*(‖x‖+‖y‖)*‖x-y‖ := by
  have e : A x x-B y y=(A-B) x x+(B x x-B y y) := by
    simp only [sub_apply]; abel
  rw [e]
  exact (norm_add_le ..).trans (add_le_add (bilinear_norm (A-B) _ _) (bilinear_square_difference B _ _))

/-- Q depends on the actual Jacobian and quadratic state jet at the
numerical source, not on a Jacobian at a synthetic comparator. -/
def trapCubic {n : ℕ} (T : Table n) (D : Plane →L[ℝ] Plane) (C : PlaneBilinear) (v : Plane) : Plane :=
  (Cubic.beta T-1/12) • D (D v)+(2*Cubic.alpha T-1/6) • C v v

def trapQuartic {n : ℕ} (T : Table n) (t : ℝ) : Plane :=
  (-FoldResidual.gamma T/4) • ((2*t,1):Plane)

-- The local budgets are polynomials; they are chosen here before
-- any tableau or sample is read. W is a polynomial state majorant.
def dividedRateBudget (W : ℝ) : ℝ := W^2+W^3+W
def dividedFirstBudget (W : ℝ) : ℝ := W^2*dividedRateBudget W+W^3+W
def dividedCanonicalBudget (W : ℝ) : ℝ := dividedFirstBudget W+2*W^3
def dividedMoveBudget (W : ℝ) : ℝ := W*dividedRateBudget W+W^2
def dividedSecondBudget (W : ℝ) : ℝ :=
  W^2*(dividedRateBudget W+dividedCanonicalBudget W)+W^3+
    W*(W+W^2)*dividedMoveBudget W+W
def dividedQuadraticBudget (W : ℝ) : ℝ :=
  (W*dividedCanonicalBudget W+W^2*dividedRateBudget W)*(W+W^2)
def dividedTrapBudget (W : ℝ) : ℝ :=
  W^2*(W+1/2)*dividedSecondBudget W+
    W^2*(W+1/2)*(2*W^5)+(W+1/2)*(dividedQuadraticBudget W+W)

set_option maxHeartbeats 2000000 in
/-- Actual-sample cubic and canonical quartic endpoint-trapezoid
expansion. The Taylor hypothesis is on *actual* stage evaluations,
including the nonlinear field remainder. The first radius
correction to the cubic coefficient has not been discarded.
The proof uses one exact division followed by norm estimates. -/
theorem divided_trap_expansion (o : orderTwo T) {V : Plane → Plane}
    {r H W t : ℝ} (Hp : 0 < H) (Hr : H ≤ r) (r1 : r ≤ 1) (W1 : 1 ≤ W)
    (row : A06.RowBound T.1 W) (wt : ∑ i, |T.2.1 i| ≤ W)
    {X Q : Plane} {Z : Fin n → Plane}
    (eq : Stages T.1 V H X Z) (out : Q = stepOutput T.2.1 V H X Z)
    (D : Plane →L[ℝ] Plane) (C : PlaneBilinear)
    (vbound : ‖V X‖ ≤ W) (v0bound : ‖((1/2,t):Plane)‖ ≤ W)
    (Dbound : ‖D‖ ≤ W) (D0bound : ‖canonicalJacobian t‖ ≤ W)
    (Cbound : ‖C‖ ≤ W) (C0bound : ‖squareX‖ ≤ W)
    (vclose : ‖V X-((1/2,t):Plane)‖ ≤ W*r)
    (Dclose : ‖D-canonicalJacobian t‖ ≤ W*r)
    (Cclose : ‖C-squareX‖ ≤ W*r)
    (move : ∀ i, ‖dividedStageMove H X (Z i)‖ ≤ W)
    (moveq : ‖dividedStageMove H X Q‖ ≤ W)
    (rem : ∀ i, ‖dividedStageTaylor V H X (Z i) D C‖ ≤ W*r^2)
    (remq : ‖dividedStageTaylor V H X Q D C‖ ≤ W*r^2) :
    ‖(H^3)⁻¹ • (Q-X-(H/2) • (V X+V Q))-
      (trapCubic T D C (V X)+H • trapQuartic T t)‖ ≤ dividedTrapBudget W*r^2 ∧
    ‖dividedStageRate V H X Q-D (V X)‖ ≤ dividedSecondBudget W*r^2 := by
  let f := V X
  let f0 : Plane := (1/2,t)
  let D0 := canonicalJacobian t
  let g := fun i => dividedStageRate V H X (Z i)
  let d := fun i => dividedStageMove H X (Z i)
  let ds := dividedStageMove H X Q
  let R := fun i => dividedStageTaylor V H X (Z i) D C
  let Rs := dividedStageTaylor V H X Q D C
  let c := T.2.2
  let G := dividedRateBudget W
  let S := dividedFirstBudget W
  let E := dividedCanonicalBudget W
  let M := dividedMoveBudget W
  let B := dividedSecondBudget W
  let K := dividedQuadraticBudget W
  have rp := Hp.trans_le Hr
  have H1 := Hr.trans r1
  have W0 := zero_le_one.trans W1
  have G0 : 0 ≤ G := by dsimp [G,dividedRateBudget]; positivity
  have S0 : 0 ≤ S := by dsimp [S,dividedFirstBudget,dividedRateBudget]; positivity
  have E0 : 0 ≤ E := by dsimp [E,dividedCanonicalBudget,dividedFirstBudget,dividedRateBudget]; positivity
  have M0 : 0 ≤ M := by dsimp [M,dividedMoveBudget,dividedRateBudget]; positivity
  have B0 : 0 ≤ B := by unfold B dividedSecondBudget; positivity
  have K0 : 0 ≤ K := by unfold K dividedQuadraticBudget; positivity
  have r2 : r^2 ≤ r := by nlinarith only [mul_le_of_le_one_right rp.le r1]
  have cb (i : Fin n) : |c i| ≤ W := by
    change |T.2.2 i| ≤ W
    rw [← o.1 i]
    exact (abs_sum_le_sum_abs ..).trans (row i)
  have ⟨mv,mvs⟩ := divided_stage_moves o Hp eq out
  change (∀ i, d i=c i • f+H • planeRow T g i) at mv
  change ds=f+H • planeMean T g at mvs
  have ge (i : Fin n) : g i=D (d i)+H • (C (d i) (d i)+R i) :=
    divided_stage_rate_eq Hp X (Z i) D C
  have gbound (i : Fin n) : ‖g i‖ ≤ G := by
    have l : ‖D (d i)‖ ≤ W^2 := (D.le_of_opNorm_le Dbound _).trans (by
      have m := mul_le_mul_of_nonneg_left (move i) W0
      nlinarith only [m])
    have q : ‖C (d i) (d i)+R i‖ ≤ W^3+W := (norm_add_le ..).trans (by
      have b := (bilinear_norm C (d i) (d i)).trans (by
        calc
          _ ≤ W*W*W := by gcongr <;> exact move i
          _ = W^3 := by ring)
      have r := (rem i).trans (by
        exact (mul_le_mul_of_nonneg_left (r2.trans r1) W0).trans_eq (mul_one W))
      exact add_le_add b r)
    rw [ge i]
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos Hp]
    have b := mul_le_mul_of_nonneg_left q Hp.le
    have h := mul_le_of_le_one_left (show 0 ≤ W^3+W by positivity) H1
    unfold G dividedRateBudget
    linarith only [b,h,l]
  have rg (i : Fin n) : ‖planeRow T g i‖ ≤ W*G := planeRow_norm row G0 gbound i
  have mg : ‖planeMean T g‖ ≤ W*G := planeMean_norm wt G0 gbound
  let s := fun i => D (planeRow T g i)+C (d i) (d i)+R i
  have gfirst (i : Fin n) : g i=c i • D f+H • s i := by
    rw [ge i]
    nth_rw 1 [mv i]
    simp only [map_add,map_smul]
    unfold s
    module
  have sbound (i : Fin n) : ‖s i‖ ≤ S := by
    have a := (D.le_of_opNorm_le Dbound (planeRow T g i)).trans (mul_le_mul_of_nonneg_left (rg i) W0)
    have b := (bilinear_norm C (d i) (d i)).trans (by
      calc _ ≤ W*W*W := by gcongr <;> exact move i
           _ = W^3 := by ring)
    have e := (rem i).trans ((mul_le_mul_of_nonneg_left (r2.trans r1) W0).trans_eq (mul_one W))
    unfold s
    exact ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add a b)) e)).trans_eq
      (by unfold S dividedFirstBudget; ring)
  have Dfclose : ‖D f-D0 f0‖ ≤ 2*W^2*r := by
    exact (linear_apply_difference f f0).trans (by
      have a := mul_le_mul Dclose vbound (norm_nonneg _) (by positivity)
      have b := mul_le_mul D0bound vclose (norm_nonneg _) W0
      nlinarith only [a,b])
  have gclose (i : Fin n) : ‖g i-c i • D0 f0‖ ≤ E*r := by
    have id : g i-c i • D0 f0=H • s i+c i • (D f-D0 f0) := by
      rw [gfirst i]
      module
    rw [id]
    apply (norm_add_le ..).trans
    rw [norm_smul, norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Hp]
    have a := mul_le_mul Hr (sbound i) (norm_nonneg _) rp.le
    have b := mul_le_mul (cb i) Dfclose (norm_nonneg _) W0
    unfold E dividedCanonicalBudget
    nlinarith only [a,b]
  have gfast (i : Fin n) : |(g i).1| ≤ E*r := by
    have e := (norm_fst_le (g i-c i • D0 f0)).trans (gclose i)
    have zero : (D0 f0).1=0 := by dsimp [D0,f0]; rw [canonicalJacobian_flow]
    simpa only [Prod.fst_sub,Prod.smul_fst,smul_eq_mul,zero,mul_zero,sub_zero] using (show |(g i-c i • D0 f0).1| ≤ E*r from e)
  have dclose (i : Fin n) : ‖d i-c i • f0‖ ≤ M*r := by
    rw [show d i-c i • f0=H • planeRow T g i+c i • (f-f0) by rw [mv i]; module]
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Hp]
    have a := mul_le_mul Hr (rg i) (norm_nonneg _) rp.le
    have b := mul_le_mul (cb i) vclose (norm_nonneg _) W0
    unfold M dividedMoveBudget
    nlinarith only [a,b]
  let u := fun i => stageRow T c i • D0 (D0 f0)+(c i)^2 • squareX f0 f0
  have ueq (i : Fin n) : u i=((unshiftedMode T i),0) := by
    unfold u D0 f0 c unshiftedMode
    rw [canonicalJacobian_flow,canonicalJacobian_apply,squareX_apply]
    ext <;> simp ; ring
  have ubound (i : Fin n) : ‖u i‖ ≤ 2*W^5 := by
    have cr : |stageRow T c i| ≤ W^2 := by
      unfold stageRow
      apply (abs_sum_le_sum_abs ..).trans
      simp only [abs_mul]
      calc
        _ ≤ ∑ j, |T.1 i j| *W := sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (cb j) (abs_nonneg _))
        _ ≤ W*W := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (row i) W0
        _ = W^2 := by ring
    have a : ‖D0 (D0 f0)‖ ≤ W^3 := by
      calc
        _ ≤ W*‖D0 f0‖ := D0.le_of_opNorm_le D0bound _
        _ ≤ W*(W*W) := mul_le_mul_of_nonneg_left
          ((D0.le_of_opNorm_le D0bound _).trans (mul_le_mul_of_nonneg_left v0bound W0)) W0
        _ = W^3 := by ring
    have b : ‖squareX f0 f0‖ ≤ W^3 := (bilinear_norm squareX f0 f0).trans (by
      calc _ ≤ W*W*W := by gcongr
           _ = W^3 := by ring)
    have e := norm_add_le (stageRow T c i • D0 (D0 f0)) ((c i)^2 • squareX f0 f0)
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (c i))] at e
    have cc := pow_le_pow_left₀ (abs_nonneg (c i)) (cb i) 2
    rw [sq_abs] at cc
    unfold u
    nlinarith only [e,mul_le_mul cr a (norm_nonneg _) (by positivity),
      mul_le_mul cc b (norm_nonneg _) (by positivity)]
  have sclose (i : Fin n) : ‖s i-u i‖ ≤ B*r := by
    have rowdiff : ‖planeRow T g i-planeRow T (fun j => c j • D0 f0) i‖ ≤ W*(E*r) := by
      rw [← planeRow_sub]
      exact planeRow_norm row (mul_nonneg E0 rp.le) gclose i
    rw [planeRow_factor] at rowdiff
    have first : ‖D (planeRow T g i)-stageRow T c i • D0 (D0 f0)‖ ≤ W^2*(G+E)*r := by
      rw [← map_smul]
      apply (linear_apply_difference _ _).trans
      have a := mul_le_mul Dclose (rg i) (norm_nonneg _) (by positivity)
      have b := mul_le_mul D0bound rowdiff (norm_nonneg _) W0
      nlinarith only [a,b]
    have cf : ‖c i • f0‖ ≤ W^2 := by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul (cb i) v0bound (norm_nonneg _) W0).trans_eq (by ring)
    have second : ‖C (d i) (d i)-(c i)^2 • squareX f0 f0‖ ≤
        (W^3+W*(W+W^2)*M)*r := by
      have e : (c i)^2 • squareX f0 f0=squareX (c i • f0) (c i • f0) := by
        simp [map_smul,smul_smul,pow_two]
      rw [e]
      refine (bilinear_apply_difference _ _).trans ?_
      have a : ‖C-squareX‖*‖d i‖*‖d i‖ ≤ (W*r)*W*W := by gcongr <;> exact move i
      have b : ‖squareX‖*(‖d i‖+‖c i • f0‖)*‖d i-c i • f0‖ ≤ W*(W+W^2)*(M*r) := by
        gcongr <;> first | exact move i | exact dclose i
      nlinarith only [a,b]
    have id : s i-u i=(D (planeRow T g i)-stageRow T c i • D0 (D0 f0))+
        (C (d i) (d i)-(c i)^2 • squareX f0 f0)+R i := by unfold s u; abel
    rw [id]
    exact ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add first second))
      ((rem i).trans (mul_le_mul_of_nonneg_left r2 W0)))).trans_eq (by unfold B dividedSecondBudget; ring)
  have gsecond (i : Fin n) : ‖g i-(c i • D f+H • u i)‖ ≤ B*r^2 := by
    rw [show g i-(c i • D f+H • u i)=H • (s i-u i) by rw [gfirst i]; module,
      norm_smul,Real.norm_eq_abs,abs_of_pos Hp]
    exact (mul_le_mul Hr (sclose i) (norm_nonneg _) rp.le).trans_eq (by ring)
  have cx : ‖planeContrast T g-((Cubic.beta T-1/12) • D f+H • planeContrast T u)‖ ≤
      W*(W+1/2)*(B*r^2) := by
    have eq : ((Cubic.beta T-1/12) • D f+H • planeContrast T u) =
        planeContrast T (fun i => c i • D f+H • u i) := by
      rw [planeContrast_add (fun i => c i • D f) (fun i => H • u i),
        planeContrast_factor c (D f),planeContrast_smul H u]
      rw [show rowContrast T c=Cubic.beta T-1/12 from contrast_nodes o]
    rw [eq,← planeContrast_sub]
    exact planeContrast_norm W0 row wt (by positivity) gsecond
  have quartet : D0 (planeContrast T u)=trapQuartic T t := by
    have e : u=fun i => unshiftedMode T i • ((1,0):Plane) := by
      funext i
      rw [ueq i]
      ext <;> simp
    rw [e,planeContrast_factor,contrast_unshifted_mode o,map_smul]
    unfold D0 trapQuartic
    rw [canonicalJacobian_apply]
    congr 1
    simp
  have cterm : ‖D (planeContrast T g)-((Cubic.beta T-1/12) • D (D f)+H • trapQuartic T t)‖ ≤
      (W^2*(W+1/2)*B+W^2*(W+1/2)*(2*W^5))*r^2 := by
    let a := (Cubic.beta T-1/12) • D f+H • planeContrast T u
    have e : D (planeContrast T g)-((Cubic.beta T-1/12) • D (D f)+H • trapQuartic T t) =
        D (planeContrast T g-a)+H • (D-D0) (planeContrast T u) := by
      dsimp [a]
      rw [← quartet]
      simp only [map_sub,map_add,map_smul,sub_apply]
      module
    rw [e]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos Hp]
    have v := (D.le_of_opNorm_le Dbound _).trans (mul_le_mul_of_nonneg_left cx W0)
    have u := ((D-D0).le_of_opNorm_le Dclose _).trans
      (mul_le_mul_of_nonneg_left (planeContrast_norm W0 row wt (by positivity : 0 ≤ 2*W^5) ubound)
        (mul_nonneg W0 rp.le))
    have w := mul_le_mul Hr u (norm_nonneg _) rp.le
    nlinarith only [v,w]
  -- Difference of the quadratic Taylor terms. Use gfast for the
  -- canonical square and the full increment only in the r-perturbation.
  have qdiff (v u : Plane) (vb : ‖v‖ ≤ W) (ub : ‖u‖ ≤ W^2)
      (dx : |v.1-u.1| ≤ H*W*E*r) (dv : ‖v-u‖ ≤ H*W*G) :
      ‖C v v-C u u‖ ≤ K*r^2 := by
    have id : C v v-C u u=(squareX v v-squareX u u)+((C-squareX) v v-(C-squareX) u u) := by
      simp only [sub_apply]; abel
    rw [id]
    refine (norm_add_le ..).trans ?_
    have a := (squareX_difference v u).trans (mul_le_mul dx (add_le_add vb ub) (by positivity) (by positivity))
    have b := (bilinear_square_difference (C-squareX) v u).trans (by
      calc _ ≤ W*r*(W+W^2)*(H*W*G) := by gcongr
           _ = (W^2*(W+W^2)*G)*H*r := by ring)
    have s : H*r ≤ r^2 := by nlinarith only [mul_le_mul_of_nonneg_right Hr rp.le]
    have k := mul_le_mul_of_nonneg_left s K0
    apply le_trans _ k
    change _ ≤ (W*E+W^2*G)*(W+W^2)*(H*r)
    nlinarith only [a,b]
  have delta (i : Fin n) : ‖d i-c i • f‖ ≤ H*W*G := by
    rw [show d i-c i • f=H • planeRow T g i by rw [mv i]; abel,norm_smul,Real.norm_eq_abs,abs_of_pos Hp]
    exact (mul_le_mul_of_nonneg_left (rg i) Hp.le).trans_eq (by ring)
  have δx (i : Fin n) : |(d i).1-(c i • f).1| ≤ H*W*E*r := by
    have id : (d i).1-(c i • f).1=H*(planeRow T g i).1 := by
      rw [mv i]; simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]; ring
    rw [id,abs_mul,abs_of_pos Hp,planeRow_fst,stageRow]
    have b : |∑ j,T.1 i j*(g j).1| ≤ W*(E*r) := by
      apply (abs_sum_le_sum_abs ..).trans
      simp only [abs_mul]
      calc
        _ ≤ ∑ j, |T.1 i j| *(E*r) := sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (gfast j) (abs_nonneg _))
        _ ≤ W*(E*r) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (row i) (by positivity)
    exact (mul_le_mul_of_nonneg_left b Hp.le).trans_eq (by ring)
  have sqerr (i : Fin n) : ‖C (d i) (d i)-(c i)^2 • C f f‖ ≤ K*r^2 := by
    rw [show (c i)^2 • C f f=C (c i • f) (c i • f) by simp [map_smul,smul_smul,pow_two]]
    apply qdiff _ _ (move i) _ (δx i) (delta i)
    rw [norm_smul,Real.norm_eq_abs,pow_two]
    exact mul_le_mul (cb i) vbound (norm_nonneg _) W0
  have qerr : ‖C ds ds-C f f‖ ≤ K*r^2 := by
    apply qdiff ds f moveq
    · exact vbound.trans (by nlinarith only [mul_le_mul_of_nonneg_left W1 W0])
    · rw [mvs,Prod.fst_add,Prod.smul_fst,smul_eq_mul,add_sub_cancel_left,abs_mul,abs_of_pos Hp,planeMean_fst,stageMean]
      have b : |∑ j,T.2.1 j*(g j).1| ≤ W*(E*r) := by
        apply (abs_sum_le_sum_abs ..).trans
        simp only [abs_mul]
        calc
          _ ≤ ∑ j, |T.2.1 j| *(E*r) := sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (gfast j) (abs_nonneg _))
          _ ≤ W*(E*r) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right wt (by positivity)
      exact (mul_le_mul_of_nonneg_left b Hp.le).trans_eq (by ring)
    · rw [mvs,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos Hp]
      exact (mul_le_mul_of_nonneg_left mg Hp.le).trans_eq (by ring)
  have qterm : ‖planeTrap T (fun i => C (d i) (d i)+R i) (C ds ds+Rs)-
      (2*Cubic.alpha T-1/6) • C f f‖ ≤ (W+1/2)*(K+W)*r^2 := by
    have eq : (2*Cubic.alpha T-1/6) • C f f=
        planeMean T (fun i => (c i)^2 • C f f)-(1/2:ℝ) • C f f := by
      rw [planeMean_factor,← sub_smul,trap_square_nodes]
    rw [eq,planeTrap]
    have id : planeMean T (fun i => C (d i) (d i)+R i)-(1/2:ℝ) • (C ds ds+Rs)-
        (planeMean T (fun i => (c i)^2 • C f f)-(1/2:ℝ) • C f f) =
        planeMean T (fun i => (C (d i) (d i)-(c i)^2 • C f f)+R i)-
        (1/2:ℝ) • ((C ds ds-C f f)+Rs) := by
      simp only [planeMean_add,planeMean_sub]
      module
    -- This last expression is the exact nonlinear Taylor remainder.
    rw [id]
    have a (i : Fin n) : ‖(C (d i) (d i)-(c i)^2 • C f f)+R i‖ ≤ (K+W)*r^2 :=
      ((norm_add_le ..).trans (add_le_add (sqerr i) (rem i))).trans_eq (by ring)
    have b : ‖(C ds ds-C f f)+Rs‖ ≤ (K+W)*r^2 :=
      ((norm_add_le ..).trans (add_le_add qerr remq)).trans_eq (by ring)
    apply (norm_sub_le ..).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact (add_le_add (planeMean_norm wt (by positivity) a) (mul_le_mul_of_nonneg_left b (by norm_num))).trans_eq (by ring)
  have endpoint : ‖dividedStageRate V H X Q-D f‖ ≤ B*r^2 := by
    have md : ‖planeMean T g-(1/2:ℝ) • D0 f0‖ ≤ W*(E*r) := by
      rw [← show planeMean T (fun j => c j • D0 f0) = (1/2:ℝ) • D0 f0 by
        rw [planeMean_factor,show stageMean T c=1/2 from o.2.2],← planeMean_sub]
      exact planeMean_norm wt (by positivity) gclose
    have dc : ‖ds-f0‖ ≤ M*r := by
      rw [show ds-f0=H • planeMean T g+(f-f0) by rw [mvs]; abel]
      refine (norm_add_le ..).trans ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos Hp]
      have a := mul_le_mul Hr mg (norm_nonneg _) rp.le
      have b := mul_le_mul_of_nonneg_right W1 (mul_nonneg W0 rp.le)
      unfold M dividedMoveBudget
      nlinarith only [a,b,vclose]
    have a : ‖D (planeMean T g)-(1/2:ℝ) • D0 (D0 f0)‖ ≤ W^2*(G+E)*r := by
      rw [← map_smul]
      exact (linear_apply_difference _ _).trans (by
        have a := mul_le_mul Dclose mg (norm_nonneg _) (by positivity)
        have b := mul_le_mul D0bound md (norm_nonneg _) W0
        nlinarith only [a,b])
    have b : ‖C ds ds-squareX f0 f0‖ ≤ (W^3+W*(W+W^2)*M)*r := by
      refine (bilinear_apply_difference _ _).trans ?_
      have A : ‖C-squareX‖*‖ds‖*‖ds‖ ≤ W*r*W*W := by gcongr
      have u0 : ‖f0‖ ≤ W^2 := v0bound.trans (by nlinarith only [mul_le_mul_of_nonneg_left W1 W0])
      have B' : ‖squareX‖*(‖ds‖+‖f0‖)*‖ds-f0‖ ≤ W*(W+W^2)*(M*r) := by gcongr
      nlinarith only [A,B']
    have zero : (1/2:ℝ) • D0 (D0 f0)+squareX f0 f0=0 := by
      unfold D0 f0
      rw [canonicalJacobian_flow,canonicalJacobian_apply,squareX_apply]
      ext <;> norm_num
    have err : ‖D (planeMean T g)+C ds ds+Rs‖ ≤ B*r := by
      rw [show D (planeMean T g)+C ds ds+Rs=
        (D (planeMean T g)-(1/2:ℝ) • D0 (D0 f0))+(C ds ds-squareX f0 f0)+Rs by
          rw [← sub_zero (D (planeMean T g)+C ds ds+Rs),← zero]; abel]
      exact ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add a b))
        (remq.trans (mul_le_mul_of_nonneg_left r2 W0)))).trans_eq (by unfold B dividedSecondBudget; ring)
    have id : dividedStageRate V H X Q-D f=H • (D (planeMean T g)+C ds ds+Rs) := by
      have q := divided_stage_rate_eq (V := V) Hp X Q D C
      change dividedStageRate V H X Q=D ds+H • (C ds ds+Rs) at q
      rw [q]
      nth_rw 1 [mvs]
      simp only [map_add,map_smul]
      module
    rw [id,norm_smul,Real.norm_eq_abs,abs_of_pos Hp]
    exact (mul_le_mul Hr err (norm_nonneg _) rp.le).trans_eq (by ring)
  refine ⟨?_,endpoint⟩
  rw [divided_trap_identity o Hp eq out D C]
  change ‖D (planeContrast T g)+planeTrap T (fun i => C (d i) (d i)+R i) (C ds ds+Rs)-
    (trapCubic T D C f+H • trapQuartic T t)‖ ≤ _
  rw [show D (planeContrast T g)+planeTrap T (fun i => C (d i) (d i)+R i) (C ds ds+Rs)-
    (trapCubic T D C f+H • trapQuartic T t) =
    (D (planeContrast T g)-((Cubic.beta T-1/12) • D (D f)+H • trapQuartic T t))+
    (planeTrap T (fun i => C (d i) (d i)+R i) (C ds ds+Rs)-
      (2*Cubic.alpha T-1/6) • C f f) by unfold trapCubic; abel]
  exact ((norm_add_le ..).trans (add_le_add cterm qterm)).trans_eq (by unfold dividedTrapBudget B K; ring)

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
