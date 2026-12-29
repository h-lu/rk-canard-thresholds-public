module
public import RKPilot.GeneralTableau.SharpLocalStage

/-! The first fold-dependent coefficient of the endpoint-aligned
trapezoid defects. These formulae account for the different
endpoint-trapezoid reference (as opposed to the exact flow step).
The flow chord and the fast-rate/slope cross term must also be
included in the final normal coefficient. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Physical FlowLimit CoupledTransport.SelectedWing
noncomputable section

def linearMatrix (a b c d : ℝ) : Plane →L[ℝ] Plane :=
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (a • x+b • y).prod (c • x+d • y)

theorem linearMatrix_apply (a b c d : ℝ) (v : Plane) :
    linearMatrix a b c d v = (a*v.1+b*v.2,c*v.1+d*v.2) := rfl

theorem linearMatrix_norm (a b c d : ℝ) :
    ‖linearMatrix a b c d‖ ≤ |a|+|b|+|c|+|d| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have fst : |a*v.1+b*v.2| ≤ (|a|+|b|)*‖v‖ := by
    rw [add_mul]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le v) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_snd_le v) (abs_nonneg _))
  have snd : |c*v.1+d*v.2| ≤ (|c|+|d|)*‖v‖ := by
    rw [add_mul]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le v) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_snd_le v) (abs_nonneg _))
  rw [linearMatrix_apply,norm_prod_le_iff]
  exact ⟨fst.trans (mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg c,abs_nonneg d]) (norm_nonneg v)),
    snd.trans (mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg a,abs_nonneg b]) (norm_nonneg v))⟩

def foldJacobian {ρ : Radii} (J : Data ρ) (L t y : ℝ) : Plane →L[ℝ] Plane :=
  linearMatrix (3*J.1 0*t^2+J.1 1*y+J.1 2+J.1 3*L) (J.1 1*t) (2*J.1 4*t) (J.1 5)

def foldQuadratic {ρ : Radii} (J : Data ρ) (t : ℝ) : PlaneBilinear :=
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  x.smulRight (linearMatrix (3*J.1 0*t) (J.1 1) (J.1 4) 0)

theorem foldQuadratic_apply {ρ : Radii} (J : Data ρ) (t : ℝ) (v u : Plane) :
    foldQuadratic J t v u =
      (3*J.1 0*t*v.1*u.1+J.1 1*v.1*u.2,J.1 4*v.1*u.1) := by
  change v.1 • linearMatrix (3*J.1 0*t) (J.1 1) (J.1 4) 0 u = _
  rw [linearMatrix_apply]
  ext <;> simp <;> ring

theorem foldQuadratic_norm {ρ : Radii} (J : Data ρ) (t : ℝ) :
    ‖foldQuadratic J t‖ ≤ 3*|J.1 0| * |t|+|J.1 1|+|J.1 4| := by
  have K : 0 ≤ 3*|J.1 0| * |t|+|J.1 1|+|J.1 4| := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ K
  intro v
  change ‖v.1 • linearMatrix (3*J.1 0*t) (J.1 1) (J.1 4) 0‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs]
  have l := linearMatrix_norm (3*J.1 0*t) (J.1 1) (J.1 4) 0
  rw [abs_mul,abs_mul,show |(3:ℝ)|=3 by norm_num,abs_zero,add_zero] at l
  exact (mul_le_mul (norm_fst_le v) l (norm_nonneg _) (norm_nonneg v)).trans_eq (by ring)

theorem squareX_norm : ‖squareX‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [squareX_apply,norm_prod_le_iff]
  refine ⟨?_,by simp; positivity⟩
  change |v.1*u.1| ≤ _
  rw [abs_mul,one_mul]
  exact mul_le_mul (norm_fst_le v) (norm_fst_le u) (abs_nonneg _) (norm_nonneg _)

theorem canonicalJacobian_norm (t : ℝ) : ‖canonicalJacobian t‖ ≤ 2*|t|+2 := by
  have eq : canonicalJacobian t=linearMatrix (2*t) (-1) 1 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [canonicalJacobian_apply,linearMatrix_apply]
    ext <;> ring
  rw [eq]
  exact (linearMatrix_norm ..).trans_eq (by rw [abs_mul]; norm_num; ring)

def firstFastSlope {ρ : Radii} (J : Data ρ) : ℝ :=
  (2*(J.1 4+J.1 5)-3*(J.1 0+J.1 1))/4

def firstFlowRate {ρ : Radii} (J : Data ρ) (t : ℝ) : Plane :=
  (firstFastSlope J*t,(J.1 4+J.1 5)*t^2+Fold.theta J.1 (center J))

def firstFlowJacobian {ρ : Radii} (J : Data ρ) (t : ℝ) : Plane →L[ℝ] Plane :=
  foldJacobian J (center J) t (foldParabola t)

def fastTrapFirst {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) (t : ℝ) :=
  (Cubic.alpha T-Cubic.beta T)*(J.1 4+J.1 5-J.1 1/2)*t

def slowTrapFirst {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) :=
  (Cubic.beta T-1/12)*(firstFastSlope J+J.1 5)/2+
    (Cubic.alpha T-1/12)*J.1 4/2

theorem first_rate_derivative_coefficients {ρ : Radii} (J : Data ρ) (t : ℝ) :
    canonicalJacobian t (firstFlowRate J t)+firstFlowJacobian J t (1/2,t) =
      (firstFastSlope J/2,(firstFastSlope J+J.1 4+J.1 5)*t) := by
  rw [canonicalJacobian_apply,firstFlowJacobian,foldJacobian,linearMatrix_apply]
  ext <;> simp only [firstFlowRate,firstFastSlope,Fold.theta,foldParabola,Prod.fst_add,Prod.snd_add] <;> ring

theorem first_rate_second_tree {ρ : Radii} (J : Data ρ) (t : ℝ) :
    canonicalJacobian t (canonicalJacobian t (firstFlowRate J t)+firstFlowJacobian J t (1/2,t))+
      firstFlowJacobian J t (canonicalJacobian t (1/2,t)) =
        ((J.1 1/2-J.1 4-J.1 5)*t,(firstFastSlope J+J.1 5)/2) := by
  rw [first_rate_derivative_coefficients,canonicalJacobian_flow,canonicalJacobian_apply,
    firstFlowJacobian,foldJacobian,linearMatrix_apply]
  ext <;> simp only [firstFastSlope,Prod.fst_add,Prod.snd_add] <;> ring

theorem first_rate_quadratic_tree {ρ : Radii} (J : Data ρ) (t : ℝ) :
    squareX (firstFlowRate J t) (1/2,t)+squareX (1/2,t) (firstFlowRate J t)+
      foldQuadratic J t (1/2,t) (1/2,t) =
        (( (J.1 4+J.1 5)/2-J.1 1/4)*t,J.1 4/4) := by
  rw [squareX_apply,squareX_apply,foldQuadratic_apply]
  ext <;> simp only [firstFlowRate,firstFastSlope,Prod.fst_add,Prod.snd_add] <;> ring

/-- Coefficients of the actual normalized endpoint trapezoid error.
The first diagram includes the variation of the source field
along the compatible graph jet, not just variation of the field
with the ordinate held fixed. -/
theorem trap_cubic_first_coefficients {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) (t : ℝ) :
    trapCubic T (canonicalJacobian t) squareX (1/2,t) = (heightShift T,0) ∧
    (Cubic.beta T-1/12) •
        (canonicalJacobian t (canonicalJacobian t (firstFlowRate J t)+firstFlowJacobian J t (1/2,t))+
          firstFlowJacobian J t (canonicalJacobian t (1/2,t)))+
      (2*Cubic.alpha T-1/6) •
        (squareX (firstFlowRate J t) (1/2,t)+squareX (1/2,t) (firstFlowRate J t)+
          foldQuadratic J t (1/2,t) (1/2,t)) =
      (fastTrapFirst J T t,slowTrapFirst J T) := by
  constructor
  · rw [trapCubic,canonicalJacobian_flow,canonicalJacobian_apply,squareX_apply]
    ext <;> simp [heightShift]; ring
  · rw [first_rate_second_tree,first_rate_quadratic_tree]
    ext <;> simp [fastTrapFirst,slowTrapFirst,smul_eq_mul] <;> ring

/-- The complete normal contraction of the endpoint trapezoid
coefficients, *including* the flow chord, the cross term, and
the already verified normal-column correction. -/
theorem aligned_cubic_coefficient {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) (t : ℝ) :
    -(J.1 0+J.1 1)/16-slowTrapFirst J T+2*t*fastTrapFirst J T t-
      firstFastSlope J/8-heightShift T*normalFoldPolynomial J t =
      -Fold.q10 J.1 (Cubic.alpha T) (Cubic.beta T) t := by
  unfold slowTrapFirst fastTrapFirst firstFastSlope heightShift normalFoldPolynomial Fold.q10
  ring

theorem aligned_quartic_coefficient {n : ℕ} (T : Table n) (t : ℝ) :
    -(trapQuartic T t).2+2*t*(trapQuartic T t).1 =
      -FoldResidual.gamma T*FoldResidual.hermite t := by
  simp [trapQuartic,FoldResidual.hermite,smul_eq_mul]
  ring

/-- First order multiplication of a linear-map jet and a value jet.
All input discrepancies are at the same radius, so the estimate
does not use differentiability of the selected family in r. -/
theorem linear_first_radius {D D₀ D₁ : Plane →L[ℝ] Plane} {f f₀ f₁ : Plane}
    {r k W : ℝ} (_rp : 0 < r) (r1 : r ≤ 1) (l : |k|=r) (W0 : 0 ≤ W)
    (_db : ‖D‖≤W) (d0 : ‖D₀‖≤W) (d1 : ‖D₁‖≤W) (fb : ‖f‖≤W)
    (_f0 : ‖f₀‖≤W) (f1 : ‖f₁‖≤W)
    (ed : ‖D-(D₀+k • D₁)‖≤W*r^2) (ef : ‖f-(f₀+k • f₁)‖≤W*r^2) :
    ‖D f-(D₀ f₀+k • (D₀ f₁+D₁ f₀))‖≤4*W^2*r^2 := by
  let A := D₀+k • D₁
  let u := f₀+k • f₁
  have Ab : ‖A‖≤2*W := by
    dsimp [A]
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs,l]
    have e := mul_le_mul r1 d1 (norm_nonneg _) zero_le_one
    linarith only [d0,e]
  have e : D f-(D₀ f₀+k • (D₀ f₁+D₁ f₀)) =
      (D f-A u)+k^2 • D₁ f₁ := by
    simp only [A,u,add_apply,map_add,map_smul,smul_apply,smul_add]
    module
  rw [e]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg k)]
  have l2 : k^2=r^2 := by rw [← l,sq_abs]
  have a : ‖D f-A u‖≤3*W^2*r^2 := (linear_apply_difference f u).trans (by
    change ‖D-A‖≤W*r^2 at ed
    change ‖f-u‖≤W*r^2 at ef
    have a := mul_le_mul ed fb (norm_nonneg _) (by positivity)
    have b := mul_le_mul Ab ef (norm_nonneg _) (by positivity)
    nlinarith only [a,b])
  have b := mul_le_mul_of_nonneg_left ((D₁.le_of_opNorm_le d1 f₁).trans
    (mul_le_mul_of_nonneg_left f1 W0)) (sq_nonneg k)
  rw [l2] at b ⊢
  nlinarith only [a,b]

/-- The same first order calculation for the quadratic term of
the actual field. -/
theorem bilinear_first_radius {C C₀ C₁ : PlaneBilinear} {f f₀ f₁ : Plane}
    {r k W : ℝ} (_rp : 0 < r) (r1 : r ≤ 1) (l : |k|=r) (W0 : 0 ≤ W)
    (c0 : ‖C₀‖≤W) (c1 : ‖C₁‖≤W) (fb : ‖f‖≤W) (f0 : ‖f₀‖≤W) (f1 : ‖f₁‖≤W)
    (ec : ‖C-(C₀+k • C₁)‖≤W*r^2) (ef : ‖f-(f₀+k • f₁)‖≤W*r^2) :
    ‖C f f-(C₀ f₀ f₀+k • (C₀ f₁ f₀+C₀ f₀ f₁+C₁ f₀ f₀))‖≤11*W^3*r^2 := by
  let A := C₀+k • C₁
  let u := f₀+k • f₁
  have Ab : ‖A‖≤2*W := by
    dsimp [A]
    refine (norm_add_le C₀ (k • C₁)).trans ?_
    have q := ContinuousLinearMap.opNorm_smul_le k C₁
    rw [Real.norm_eq_abs,l] at q
    have n : 0 ≤ ‖C₁‖ := norm_nonneg C₁
    linarith only [q,c0,mul_le_mul r1 c1 n zero_le_one]
  have ub : ‖u‖≤2*W := by
    dsimp [u]
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs,l]
    linarith only [f0,mul_le_mul r1 f1 (norm_nonneg _) zero_le_one]
  let R := C₀ f₁ f₁+C₁ f₁ f₀+C₁ f₀ f₁+k • C₁ f₁ f₁
  have e : C f f-(C₀ f₀ f₀+k • (C₀ f₁ f₀+C₀ f₀ f₁+C₁ f₀ f₀)) =
      (C f f-A u u)+k^2 • R := by
    simp only [A,u,R,add_apply,map_add,map_smul,smul_apply,smul_add]
    module
  rw [e]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg k),show k^2=r^2 by rw [← l,sq_abs]]
  have first : ‖C f f-A u u‖≤7*W^3*r^2 := by
    refine (bilinear_apply_difference f u).trans ?_
    change ‖C-A‖≤W*r^2 at ec
    change ‖f-u‖≤W*r^2 at ef
    have a : ‖C-A‖*‖f‖*‖f‖≤(W*r^2)*W*W := by gcongr
    have b : ‖A‖*(‖f‖+‖u‖)*‖f-u‖≤2*W*(W+2*W)*(W*r^2) := by gcongr
    nlinarith only [a,b]
  have four : ‖R‖≤4*W^3 := by
    have helper {C : PlaneBilinear} {x y : Plane} (b : ‖C‖≤W) (u : ‖x‖≤W) (v : ‖y‖≤W) :
        ‖C x y‖≤W^3 := (bilinear_norm ..).trans (by calc _ ≤ W*W*W := by gcongr
                                                        _ = W^3 := by ring)
    have a := helper c0 f1 f1
    have b := helper c1 f1 f0
    have c := helper c1 f0 f1
    have d := helper c1 f1 f1
    unfold R
    have e := (norm_add_le (C₀ f₁ f₁+C₁ f₁ f₀+C₁ f₀ f₁) (k • C₁ f₁ f₁)).trans
      (add_le_add ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add a b)) c)) (le_refl _))
    rw [norm_smul,Real.norm_eq_abs,l] at e
    nlinarith only [e,mul_le_mul r1 d (norm_nonneg _) zero_le_one]
  nlinarith only [first,mul_le_mul_of_nonneg_left four (sq_nonneg r)]

theorem trap_cubic_first_radius_estimate {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n)
    {D : Plane →L[ℝ] Plane} {C : PlaneBilinear} {f : Plane}
    {t r k W : ℝ} (rp : 0 < r) (r1 : r ≤ 1) (kabs : |k|=r) (W1 : 1 ≤ W)
    (db : ‖D‖≤W) (d0 : ‖canonicalJacobian t‖≤W) (d1 : ‖firstFlowJacobian J t‖≤W)
    (fb : ‖f‖≤W) (f0 : ‖((1/2,t):Plane)‖≤W) (f1 : ‖firstFlowRate J t‖≤W)
    (c0 : ‖squareX‖≤W) (c1 : ‖foldQuadratic J t‖≤W)
    (ed : ‖D-(canonicalJacobian t+k • firstFlowJacobian J t)‖≤W*r^2)
    (ec : ‖C-(squareX+k • foldQuadratic J t)‖≤W*r^2)
    (ef : ‖f-(((1/2,t):Plane)+k • firstFlowRate J t)‖≤W*r^2)
    (beta : |Cubic.beta T-1/12|≤W) (alpha : |2*Cubic.alpha T-1/6|≤W) :
    ‖trapCubic T D C f-(((heightShift T,0):Plane)+k • (fastTrapFirst J T t,slowTrapFirst J T))‖ ≤
      (64*W^5+11*W^4)*r^2 ∧
    ‖D f-(((0,1/2):Plane)+k • (firstFastSlope J/2,(firstFastSlope J+J.1 4+J.1 5)*t))‖ ≤
      4*W^2*r^2 := by
  let D₀ := canonicalJacobian t
  let D₁ := firstFlowJacobian J t
  let f₀ : Plane := (1/2,t)
  let f₁ := firstFlowRate J t
  let C₀ := squareX
  let C₁ := foldQuadratic J t
  have W0 := zero_le_one.trans W1
  have e1 := linear_first_radius rp r1 kabs W0 db d0 d1 fb f0 f1 ed ef
  change ‖D f-(D₀ f₀+k • (D₀ f₁+D₁ f₀))‖≤4*W^2*r^2 at e1
  let U := 4*W^2
  have WU : W ≤ U := by
    unfold U
    nlinarith only [mul_le_mul_of_nonneg_left W1 W0,show 0 ≤ 3*W^2 by positivity]
  have U0 := W0.trans WU
  have v (A : Plane →L[ℝ] Plane) (x : Plane) (a : ‖A‖≤W) (b : ‖x‖≤W) :
      ‖A x‖≤W^2 := (A.le_of_opNorm_le a x).trans (by
        nlinarith only [mul_le_mul_of_nonneg_left b W0])
  have W2U : W^2 ≤ U := by unfold U; nlinarith only [sq_nonneg W]
  have ffirst : ‖D₀ f₁+D₁ f₀‖≤U := (norm_add_le ..).trans (by
    have a := v D₀ f₁ d0 f1
    have b := v D₁ f₀ d1 f0
    unfold U
    nlinarith only [a,b,sq_nonneg W])
  have e2 := linear_first_radius (D := D) (D₀ := D₀) (D₁ := D₁)
    (f := D f) (f₀ := D₀ f₀) (f₁ := D₀ f₁+D₁ f₀) rp r1 kabs U0
    (db.trans WU) (d0.trans WU) (d1.trans WU) ((v D f db fb).trans W2U)
    ((v D₀ f₀ d0 f0).trans W2U) ffirst (ed.trans (mul_le_mul_of_nonneg_right WU (sq_nonneg r))) e1
  have e3 := bilinear_first_radius rp r1 kabs W0 c0 c1 fb f0 f1 ec ef
  change ‖C f f-(C₀ f₀ f₀+k • (C₀ f₁ f₀+C₀ f₀ f₁+C₁ f₀ f₀))‖≤11*W^3*r^2 at e3
  have co := trap_cubic_first_coefficients J T t
  refine ⟨?_,?_⟩
  · rw [← co.1,← co.2]
    change ‖trapCubic T D C f-(trapCubic T D₀ C₀ f₀+
      k • ((Cubic.beta T-1/12) • (D₀ (D₀ f₁ + D₁ f₀)+D₁ (D₀ f₀))+
        (2*Cubic.alpha T-1/6) • (C₀ f₁ f₀+C₀ f₀ f₁+C₁ f₀ f₀)))‖ ≤ _
    rw [show trapCubic T D C f-(trapCubic T D₀ C₀ f₀+
      k • ((Cubic.beta T-1/12) • (D₀ (D₀ f₁ + D₁ f₀)+D₁ (D₀ f₀))+
        (2*Cubic.alpha T-1/6) • (C₀ f₁ f₀+C₀ f₀ f₁+C₁ f₀ f₀))) =
      (Cubic.beta T-1/12) • (D (D f)-(D₀ (D₀ f₀)+k • (D₀ (D₀ f₁+D₁ f₀)+D₁ (D₀ f₀))))+
        (2*Cubic.alpha T-1/6) • (C f f-(C₀ f₀ f₀+k • (C₀ f₁ f₀+C₀ f₀ f₁+C₁ f₀ f₀))) by
          unfold trapCubic; module]
    refine (norm_add_le ..).trans ?_
    simp only [norm_smul,Real.norm_eq_abs]
    have a := mul_le_mul beta e2 (norm_nonneg _) W0
    have b := mul_le_mul alpha e3 (norm_nonneg _) W0
    unfold U at a
    nlinarith only [a,b]
  · rw [← canonicalJacobian_flow t,← first_rate_derivative_coefficients J t]
    exact e1

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
