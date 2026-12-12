module
public import RKPilot.GeneralTableau.SharpDisplacementBridge

/-! Uniform bounds for the signed polynomials on the literal compact
original fold class and finite union of order-two tableaux. No
positivity of individual weights or stage coefficients is needed. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Finset Physical FlowLimit
noncomputable section

theorem stageMean_abs_bound {n : ℕ} {T : Table n} {B A : ℝ}
    (A0 : 0 ≤ A) (wt : ∑ i, |T.2.1 i| ≤ B) {u : Fin n → ℝ} (b : ∀ i, |u i| ≤ A) :
    |stageMean T u| ≤ B*A := by
  unfold stageMean
  calc
    _ ≤ ∑ i, |T.2.1 i*u i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i, |T.2.1 i| * A := sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (b i) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right wt A0

theorem stageRow_abs_bound {n : ℕ} {T : Table n} {B A : ℝ}
    (A0 : 0 ≤ A) (rows : A06.RowBound T.1 B) {u : Fin n → ℝ} (b : ∀ i, |u i| ≤ A) (i : Fin n) :
    |stageRow T u i| ≤ B*A := by
  unfold stageRow
  calc
    _ ≤ ∑ j, |T.1 i j*u j| := abs_sum_le_sum_abs ..
    _ ≤ ∑ j, |T.1 i j| * A := sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (b j) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (rows i) A0

theorem signed_tableau_bounds {n : ℕ} {T : Table n} {B : ℝ} (B1 : 1 ≤ B)
    (ord : orderTwo T) (rows : A06.RowBound T.1 B) (wt : ∑ i, |T.2.1 i| ≤ B) :
    |Cubic.alpha T| ≤ B^3+1 ∧ |Cubic.beta T| ≤ B^3+1 ∧
    |heightShift T| ≤ B^3+1 ∧ |FoldResidual.gamma T| ≤ 4*B^2*(B^2+(B^3+1)) := by
  have B0 := zero_le_one.trans B1
  let c := T.2.2
  let v := stageRow T c
  let A := B^3+1
  have A0 : 0 ≤ A := by dsimp [A]; positivity
  have cb (i : Fin n) : |c i| ≤ B := by
    unfold c
    rw [← ord.1 i]
    exact (abs_sum_le_sum_abs ..).trans (rows i)
  have cv (i : Fin n) : |v i| ≤ B^2 :=
    (stageRow_abs_bound B0 rows cb i).trans_eq (by ring)
  have cc (i : Fin n) : |(c i)^2| ≤ B^2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (cb i) 2
  have bα := stageMean_abs_bound (sq_nonneg B) wt cc
  have bβ := stageMean_abs_bound (sq_nonneg B) wt cv
  have αb : |Cubic.alpha T| ≤ A := by
    unfold Cubic.alpha
    change |stageMean T (fun i => (c i)^2)/2-1/6| ≤ A
    have e := abs_sub (stageMean T (fun i => (c i)^2)/2) (1/6)
    rw [abs_div,show |(2:ℝ)|=2 by norm_num,show |(1/6:ℝ)|=1/6 by norm_num] at e
    dsimp [A]
    nlinarith only [e,bα,show 0 ≤ B^3 by positivity]
  have βb : |Cubic.beta T| ≤ A := by
    unfold Cubic.beta
    change |stageMean T v-1/6| ≤ A
    have e := abs_sub (stageMean T v) (1/6)
    norm_num at e
    dsimp [A]
    nlinarith only [e,bβ]
  have qb : |heightShift T| ≤ A := by
    unfold heightShift
    rw [abs_div,show |(2:ℝ)|=2 by norm_num]
    exact (div_le_iff₀ (by norm_num : 0 < (2:ℝ))).mpr ((abs_sub ..).trans (by linarith only [αb,βb]))
  have mode (i : Fin n) : |FoldResidual.mode T i| ≤ B^2+A := by
    have eq : FoldResidual.mode T i = (c i)^2/4-v i/2-heightShift T := by
      simp only [FoldResidual.mode,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,Pi.one_apply,smul_eq_mul,
        A06.row_apply,heightShift,FoldResidual.shift,c,v,stageRow]; ring
    rw [eq]
    have e := (abs_sub ..).trans (add_le_add (abs_sub ((c i)^2/4) (v i/2)) qb)
    rw [abs_div,abs_div,show |(4:ℝ)|=4 by norm_num,show |(2:ℝ)|=2 by norm_num] at e
    nlinarith only [e,cc i,cv i,sq_nonneg B]
  have rr (i : Fin n) : |stageRow T (FoldResidual.mode T) i| ≤ B*(B^2+A) :=
    stageRow_abs_bound (by positivity) rows mode i
  have g := stageMean_abs_bound (show 0 ≤ B*(B^2+A) by positivity) wt rr
  have eq : FoldResidual.gamma T = -4*stageMean T (stageRow T (FoldResidual.mode T)) := by
    unfold FoldResidual.gamma
    rw [FoldResidual.mean_apply]
    unfold stageMean stageRow
    simp_rw [A06.row_apply]
  refine ⟨αb,βb,qb,?_⟩
  rw [eq,abs_mul,show |(-4:ℝ)|=4 by norm_num]
  exact (mul_le_mul_of_nonneg_left g (by norm_num)).trans_eq (by dsimp [A]; ring)

theorem uniform_projection_coefficients {ρ : Radii} {G : Set (Data ρ)}
    (hn : normalized G) (F : Family) :
    ∃ D > (0:ℝ), ∀ J ∈ G, ∀ θ : F.Param,
      let T := F.atParam θ
      |q10Constant J T|+|q10Quadratic J T|+(5/4)*|FoldResidual.gamma T| ≤ D ∧
      |heightShift T| ≤ D ∧ |coefficient J T| ≤ D := by
  obtain ⟨B,B1,tab⟩ := A06.family_bounds F
  obtain ⟨M,M1,dat⟩ := uniform_data_norm hn
  obtain ⟨K,Kp,kbd⟩ := original_coefficient_uniform hn F
  let A := B^3+1
  let D := 1+16*M*A+5*B^2*(B^2+A)+A+K
  have B0 := zero_le_one.trans B1
  have M0 := zero_le_one.trans M1
  have A0 : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro J hj θ
  let T := F.atParam θ
  obtain ⟨row,_,wt⟩ := tab θ
  obtain ⟨αb,βb,qb,γb⟩ := signed_tableau_bounds (T := T) B1 (F.order θ.1 θ.2) row wt
  change |Cubic.alpha T| ≤ A at αb
  change |Cubic.beta T| ≤ A at βb
  change |heightShift T| ≤ A at qb
  change |FoldResidual.gamma T| ≤ 4*B^2*(B^2+A) at γb
  have co := (dat J hj).1
  have f3 : |J.1 0+J.1 1| ≤ 2*M := (abs_add_le ..).trans (by linarith only [co 0,co 1])
  have g2 : |J.1 4+J.1 5| ≤ 2*M := (abs_add_le ..).trans (by linarith only [co 4,co 5])
  have q0 : |q10Constant J T| ≤ (9/4)*A*M := by
    unfold q10Constant
    have p : |(-3*Cubic.beta T*(J.1 0+J.1 1))/8| ≤ (3/8)*A*(2*M) := by
      rw [abs_div,abs_mul,abs_mul,show |(-3:ℝ)|=3 by norm_num,show |(8:ℝ)|=8 by norm_num]
      have b := mul_le_mul (mul_le_mul_of_nonneg_left βb (by norm_num : (0:ℝ)≤3)) f3
        (abs_nonneg _) (by positivity)
      exact (div_le_div_of_nonneg_right b (by norm_num : (0:ℝ)≤8)).trans_eq (by dsimp [A]; ring)
    have q : |Cubic.alpha T/2+Cubic.beta T/4| ≤ (3/4)*A := by
      have e := abs_add_le (Cubic.alpha T/2) (Cubic.beta T/4)
      rw [abs_div,abs_div,show |(2:ℝ)|=2 by norm_num,show |(4:ℝ)|=4 by norm_num] at e
      linarith only [e,αb,βb]
    have e := abs_add_le (-3*Cubic.beta T*(J.1 0+J.1 1)/8)
      ((Cubic.alpha T/2+Cubic.beta T/4)*(J.1 4+J.1 5))
    rw [abs_mul] at e
    have c := mul_le_mul q g2 (abs_nonneg _) (by positivity)
    linarith only [e,p,c]
  have q2 : |q10Quadratic J T| ≤ 8*A*M := by
    unfold q10Quadratic
    rw [abs_mul,abs_mul,show |(2:ℝ)|=2 by norm_num]
    have e : |Cubic.beta T-Cubic.alpha T| ≤ 2*A :=
      (abs_sub ..).trans (by linarith only [αb,βb])
    exact (mul_le_mul (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ)≤2)) g2
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have γ := mul_le_mul_of_nonneg_left γb (by norm_num : (0:ℝ)≤5/4)
  have p0 : |q10Constant J T|+|q10Quadratic J T|+(5/4)*|FoldResidual.gamma T| ≤ D := by
    dsimp [D]
    nlinarith only [q0,q2,γ,show 0 ≤ A*M by positivity,A0,Kp]
  have g0 : 0 ≤ 5*B^2*(B^2+A) := by positivity
  have am : 0 ≤ 16*M*A := by positivity
  exact ⟨p0, qb.trans (by change A ≤ D; dsimp [D]; linarith only [am,g0,Kp]),
    (kbd J hj θ).trans (by dsimp [D]; linarith only [am,g0,A0])⟩

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
