module
public import RKPilot.GeneralTableau.SharpLocalCubic

/-! Application of the divided trapezoid calculation to the original
scaled field. In particular the nonlinear Taylor remainder consists
of the genuine holomorphic remainder and the explicit cubic state
term. The field and stage equations are never replaced by the
canonical or first-radius model equations. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Metric Physical FlowLimit CoupledTransport.SelectedWing
noncomputable section

def actualStageJacobian {ρ : Radii} (J : Data ρ) (w : Wing) (r L : ℝ) (X : Plane) :
    Plane →L[ℝ] Plane :=
  canonicalJacobian X.1+(outward w*r) • foldJacobian J L X.1 X.2+
    fderiv ℝ (scaledFoldRemainder J w r L) X

def actualStageQuadratic {ρ : Radii} (J : Data ρ) (w : Wing) (r : ℝ) (t : ℝ) :
    PlaneBilinear :=
  squareX+(outward w*r) • foldQuadratic J t

theorem actual_fold_taylor_identity {ρ : Radii} (J : Data ρ) (w : Wing) (r L : ℝ)
    (X Q : Plane) :
    let E := scaledFoldRemainder J w r L
    scaledRates J w r L Q-scaledRates J w r L X-
      actualStageJacobian J w r L X (Q-X)-
      actualStageQuadratic J w r X.1 (Q-X) (Q-X) =
        (outward w*r) • ((J.1 0*(Q.1-X.1)^3,0):Plane)+(E Q-E X-fderiv ℝ E X (Q-X)) := by
  dsimp only
  let E := scaledFoldRemainder J w r L
  have field (p : Plane) : scaledRates J w r L p=
      canonicalField p+(outward w*r) • firstRadiusField J L p+E p := by
    unfold E scaledFoldRemainder
    abel
  unfold actualStageJacobian actualStageQuadratic
  rw [field Q,field X]
  simp only [add_apply,smul_apply,canonicalJacobian_apply,foldJacobian,linearMatrix_apply,
    squareX_apply,foldQuadratic_apply]
  ext <;> simp only [canonicalField,firstRadiusField,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

/-- The actual divided Taylor remainder at a stage or at the actual
endpoint. Both state increments cost H, not h. The original cubic
state polynomial contributes r H, and the analytic remainder
contributes r². Thus neither loses a power of r if H is much smaller
than r. -/
theorem actual_divided_fold_taylor {ρ : Radii} {J : Data ρ} {w : Wing}
    {r L H P M S : ℝ} (Hp : 0 < H) (Hr : H ≤ r) (M0 : 0 ≤ M) (S0 : 0 ≤ S)
    (jet : LocalRemainderJet (scaledFoldRemainder J w r L) P (M*r^2))
    {X Q : Plane} (hx : ‖X‖ ≤ P) (hq : ‖Q‖ ≤ P)
    (move : ‖dividedStageMove H X Q‖ ≤ S) :
    ‖dividedStageTaylor (scaledRates J w r L) H X Q (actualStageJacobian J w r L X)
      (actualStageQuadratic J w r X.1)‖ ≤ (M*S^2+|J.1 0| *S^3)*r^2 := by
  have rp := Hp.trans_le Hr
  have u : ‖Q-X‖ ≤ H*S := by
    have e := move
    rw [dividedStageMove,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos Hp] at e
    have e' := mul_le_mul_of_nonneg_left e Hp.le
    rwa [← mul_assoc,mul_inv_cancel₀ Hp.ne',one_mul] at e'
  have b : |Q.1-X.1| ≤ H*S := (norm_fst_le (Q-X)).trans u
  have b2 := pow_le_pow_left₀ (norm_nonneg _) u 2
  have b3 := pow_le_pow_left₀ (abs_nonneg _) b 3
  unfold dividedStageTaylor
  rw [actual_fold_taylor_identity J w r L X Q,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_pos (sq_pos_of_pos Hp)]
  have f := norm_add_le ((outward w*r) • ((J.1 0*(Q.1-X.1)^3,0):Plane))
    (scaledFoldRemainder J w r L Q-scaledFoldRemainder J w r L X-
      fderiv ℝ (scaledFoldRemainder J w r L) X (Q-X))
  have er : ‖(outward w*r) • ((J.1 0*(Q.1-X.1)^3,0):Plane)‖ ≤
      H^2*r^2*|J.1 0| *S^3 := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,outward_abs,one_mul,abs_of_pos rp]
    change r*max |J.1 0*(Q.1-X.1)^3| |(0:ℝ)| ≤ _
    rw [abs_zero,max_eq_left (abs_nonneg _),abs_mul,abs_pow]
    have e := mul_le_mul_of_nonneg_left b3 (show 0 ≤ r*|J.1 0| by positivity)
    have d := mul_le_mul_of_nonneg_right Hr (show 0 ≤ H^2*r*|J.1 0| *S^3 by positivity)
    nlinarith only [e,d]
  have rem := (jet.taylor X Q hx hq).trans (mul_le_mul_of_nonneg_left b2 (show 0 ≤ M*r^2 by positivity))
  have sum := (f.trans (add_le_add er rem))
  refine (mul_le_mul_of_nonneg_left sum (by positivity)).trans_eq ?_
  field_simp [Hp.ne']; ring

def sourceGapBudget (S : ℝ) : ℝ := S+2*S^4+2*S^2
def firstRateBudget (S : ℝ) : ℝ := 3*S^2+2*S^3+S
def firstJacBudget (S : ℝ) : ℝ := 4*S^3+5*S^2+4*S
def sourceRateErrorBudget (S : ℝ) : ℝ :=
  2*S+S^2*sourceGapBudget S+S^3+S*sourceGapBudget S+S
def sourceJacErrorBudget (S : ℝ) : ℝ :=
  S+S*sourceGapBudget S+S^2
def actualSampleBudget (S : ℝ) : ℝ :=
  1+S+(2*S+2)+firstRateBudget S+firstJacBudget S+
    sourceRateErrorBudget S+sourceJacErrorBudget S+(1+3*S^2+2*S)+(S^3+S^4)

theorem local_remainder_jet_mono {E : Plane → Plane} {P C D : ℝ}
    (jet : LocalRemainderJet E P C) (le : C ≤ D) :
    LocalRemainderJet E P D := by
  obtain ⟨A,B,h⟩ := jet.data
  refine ⟨⟨A,B,fun q hq => ?_⟩,fun q u hq hu => (jet.taylor q u hq hu).trans
    (mul_le_mul_of_nonneg_right le (sq_nonneg _))⟩
  obtain ⟨a,b,c,d,e⟩ := h q hq
  exact ⟨a.trans le,b,c.trans le,d,e.trans le⟩

theorem actual_first_rate_identity {ρ : Radii} (J : Data ρ) (w : Wing)
    (r L t y : ℝ) (compat : J.1 3+2 ≠ 0) :
    let e := y-(foldParabola t+r*radiusGraphJet J w t)
    let u := y-foldParabola t
    scaledRates J w r L (t,y)-(((1/2,t):Plane)+(outward w*r) • firstFlowRate J t) =
      ((-e,0):Plane)+(outward w*r) •
        ((J.1 1*t*u+J.1 3*t*(L-center J), J.1 5*u-(L-center J)):Plane)+
          scaledFoldRemainder J w r L (t,y) := by
  dsimp only
  unfold scaledFoldRemainder
  have c := Fold.center_compatibility J compat
  ext <;> simp only [canonicalField,firstRadiusField,firstFlowRate,firstFastSlope,foldParabola,
    radiusGraphJet,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · unfold Fold.theta
    ring
  · rw [c]
    ring

theorem actual_first_jac_identity {ρ : Radii} (J : Data ρ) (w : Wing) (r L t y : ℝ) :
    actualStageJacobian J w r L (t,y)-
      (canonicalJacobian t+(outward w*r) • firstFlowJacobian J t) =
      (outward w*r) • linearMatrix (J.1 1*(y-foldParabola t)+J.1 3*(L-center J)) 0 0 0+
        fderiv ℝ (scaledFoldRemainder J w r L) (t,y) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [actualStageJacobian,firstFlowJacobian,foldJacobian,sub_apply,add_apply,smul_apply,linearMatrix_apply]
  ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

/-- Quantitative state-first-jet comparison at the *actual numerical
source*. The state error can include the parent's absolute terminal
shield, absorbed only in r² and not in H². -/
theorem actual_source_first_jets {ρ : Radii} {J : Data ρ} {w : Wing}
    {r L t y P S : ℝ} (rp : 0 < r) (r1 : r ≤ 1) (S1 : 1 ≤ S)
    (coeff : ∀ i, |J.1 i| ≤ S)
    (tb : |t| ≤ S) (lb : |L-center J| ≤ S*r)
    (th : |Fold.theta J.1 (center J)| ≤ S) (comp : J.1 3+2 ≠ 0)
    (state : |y-(foldParabola t+r*radiusGraphJet J w t)| ≤ S*r^2)
    (hx : ‖((t,y):Plane)‖ ≤ P)
    (jet : LocalRemainderJet (scaledFoldRemainder J w r L) P (S*r^2)) :
    let k := outward w*r
    ‖scaledRates J w r L (t,y)-(((1/2,t):Plane)+k • firstFlowRate J t)‖ ≤
      sourceRateErrorBudget S*r^2 ∧
    ‖actualStageJacobian J w r L (t,y)-(canonicalJacobian t+k • firstFlowJacobian J t)‖ ≤
      sourceJacErrorBudget S*r^2 := by
  dsimp only
  have S0 := zero_le_one.trans S1
  have g : |radiusGraphJet J w t| ≤ 2*S^4+2*S^2 := by
    unfold radiusGraphJet
    rw [abs_mul,outward_abs,one_mul]
    have A : |J.1 0+J.1 1| ≤ 2*S := (abs_add_le ..).trans (by linarith only [coeff 0,coeff 1])
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_pow,abs_mul,abs_mul,show |(2:ℝ)|=2 by norm_num]
    have b := mul_le_mul A (pow_le_pow_left₀ (abs_nonneg t) tb 3) (by positivity) (by positivity)
    have c := mul_le_mul th tb (abs_nonneg _) S0
    nlinarith only [b,c]
  have gap : |y-foldParabola t| ≤ sourceGapBudget S*r := by
    rw [show y-foldParabola t=(y-(foldParabola t+r*radiusGraphJet J w t))+r*radiusGraphJet J w t by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos rp]
    have b := mul_le_mul_of_nonneg_left g rp.le
    have c := mul_le_mul_of_nonneg_left (show r^2≤r by nlinarith only [mul_le_of_le_one_right rp.le r1]) S0
    unfold sourceGapBudget
    nlinarith only [state,b,c]
  obtain ⟨D,D₂,data⟩ := jet.data
  obtain ⟨ev,der,ed,_,_⟩ := data (t,y) hx
  have fa : fderiv ℝ (scaledFoldRemainder J w r L) (t,y) = D (t,y) := der.fderiv
  have hG : 0 ≤ sourceGapBudget S := by unfold sourceGapBudget; positivity
  let G := sourceGapBudget S
  have k : |outward w*r|=r := by rw [abs_mul,outward_abs,one_mul,abs_of_pos rp]
  refine ⟨?_,?_⟩
  · rw [actual_first_rate_identity J w r L t y comp]
    refine (norm_add_le ..).trans ?_
    have e :
        ‖((-(y-(foldParabola t+r*radiusGraphJet J w t)),0):Plane)‖ ≤ S*r^2 := by
      simpa [Prod.norm_def,Real.norm_eq_abs,abs_sub_comm] using state
    have u : |J.1 1*t*(y-foldParabola t)+J.1 3*t*(L-center J)| ≤ (S^2*G+S^3)*r := by
      apply (abs_add_le ..).trans
      simp only [abs_mul]
      have a := mul_le_mul (mul_le_mul (coeff 1) tb (abs_nonneg _) S0) gap (abs_nonneg _) (by positivity)
      have b := mul_le_mul (mul_le_mul (coeff 3) tb (abs_nonneg _) S0) lb (abs_nonneg _) (by positivity)
      nlinarith only [a,b]
    have v : |J.1 5*(y-foldParabola t)-(L-center J)| ≤ (S*G+S)*r := by
      apply (abs_sub ..).trans
      rw [abs_mul]
      have a := mul_le_mul (coeff 5) gap (abs_nonneg _) S0
      nlinarith only [a,lb]
    have e' : ‖((J.1 1*t*(y-foldParabola t)+J.1 3*t*(L-center J),
        J.1 5*(y-foldParabola t)-(L-center J)):Plane)‖ ≤ (S^2*G+S^3+S*G+S)*r := by
      rw [norm_prod_le_iff]
      exact ⟨u.trans (by nlinarith only [show 0 ≤ (S*G+S)*r by positivity]),
        v.trans (by nlinarith only [show 0 ≤ (S^2*G+S^3)*r by positivity])⟩
    have b : ‖(outward w*r) • ((J.1 1*t*(y-foldParabola t)+J.1 3*t*(L-center J),
        J.1 5*(y-foldParabola t)-(L-center J)):Plane)‖ ≤ r*((S^2*G+S^3+S*G+S)*r) := by
      rw [norm_smul,Real.norm_eq_abs,k]
      exact mul_le_mul_of_nonneg_left e' rp.le
    have a := (norm_add_le ((-(y-(foldParabola t+r*radiusGraphJet J w t)),0):Plane)
      ((outward w*r) • ((J.1 1*t*(y-foldParabola t)+J.1 3*t*(L-center J),
        J.1 5*(y-foldParabola t)-(L-center J)):Plane))).trans (add_le_add e b)
    unfold sourceRateErrorBudget
    change _ ≤ (2*S+S^2*G+S^3+S*G+S)*r^2
    nlinarith only [a,ev]
  · rw [actual_first_jac_identity J w r L t y,fa]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,Real.norm_eq_abs,k]
    have e := linearMatrix_norm (J.1 1*(y-foldParabola t)+J.1 3*(L-center J)) 0 0 0
    simp only [abs_zero,add_zero] at e
    have b := (abs_add_le (J.1 1*(y-foldParabola t)) (J.1 3*(L-center J)))
    simp only [abs_mul] at b
    have b1 := mul_le_mul (coeff 1) gap (abs_nonneg _) S0
    have b2 := mul_le_mul (coeff 3) lb (abs_nonneg _) S0
    have q := mul_le_mul_of_nonneg_left (e.trans (show |J.1 1*(y-foldParabola t)+J.1 3*(L-center J)|
      ≤ (S*G+S^2)*r by nlinarith only [b,b1,b2])) rp.le
    unfold sourceJacErrorBudget
    change _ ≤ (S+S*G+S^2)*r^2
    nlinarith only [q,ed]

theorem first_rate_size {ρ : Radii} {J : Data ρ} {t S : ℝ} (S0 : 0 ≤ S)
    (coeff : ∀ i, |J.1 i|≤S) (tb : |t|≤S) (th : |Fold.theta J.1 (center J)|≤S) :
    ‖firstFlowRate J t‖ ≤ firstRateBudget S := by
  have f : |J.1 0+J.1 1|≤2*S := (abs_add_le ..).trans (by linarith only [coeff 0,coeff 1])
  have g : |J.1 4+J.1 5|≤2*S := (abs_add_le ..).trans (by linarith only [coeff 4,coeff 5])
  have a : |firstFastSlope J|≤3*S := by
    unfold firstFastSlope
    rw [abs_div,show |(4:ℝ)|=4 by norm_num,div_le_iff₀ (by norm_num : 0<(4:ℝ))]
    have b := abs_sub (2*(J.1 4+J.1 5)) (3*(J.1 0+J.1 1))
    rw [abs_mul,abs_mul,show |(2:ℝ)|=2 by norm_num,show |(3:ℝ)|=3 by norm_num] at b
    linarith only [b,f,g,S0]
  rw [firstFlowRate,norm_prod_le_iff]
  have x : |firstFastSlope J*t|≤3*S^2 := by
    rw [abs_mul]
    exact (mul_le_mul a tb (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have y : |(J.1 4+J.1 5)*t^2+Fold.theta J.1 (center J)|≤2*S^3+S := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
    have b := pow_le_pow_left₀ (abs_nonneg t) tb 2
    rw [sq_abs] at b
    nlinarith only [th,mul_le_mul g b (sq_nonneg _) (by positivity)]
  unfold firstRateBudget
  exact ⟨x.trans (by nlinarith only [show 0≤2*S^3+S by positivity]),
    y.trans (by nlinarith only [sq_nonneg S])⟩

theorem first_jac_size {ρ : Radii} {J : Data ρ} {t S : ℝ} (S1 : 1 ≤ S)
    (coeff : ∀ i, |J.1 i|≤S) (tb : |t|≤S) (lc : |center J|≤S) :
    ‖firstFlowJacobian J t‖ ≤ firstJacBudget S := by
  have S0 := zero_le_one.trans S1
  have tt : t^2≤S^2 := by
    have b := pow_le_pow_left₀ (abs_nonneg t) tb 2
    rwa [sq_abs] at b
  have y : |foldParabola t|≤S^2+1/2 := by
    unfold foldParabola
    refine (abs_sub ..).trans ?_
    rw [abs_of_nonneg (sq_nonneg t),show |(1/2:ℝ)|=1/2 by norm_num]
    linarith only [tt]
  unfold firstFlowJacobian foldJacobian
  refine (linearMatrix_norm ..).trans ?_
  have f := abs_add_le (3*J.1 0*t^2+J.1 1*foldParabola t+J.1 2) (J.1 3*center J)
  have f' := abs_add_le (3*J.1 0*t^2+J.1 1*foldParabola t) (J.1 2)
  have f'' := abs_add_le (3*J.1 0*t^2) (J.1 1*foldParabola t)
  simp only [abs_mul,abs_of_nonneg (sq_nonneg t),show |(3:ℝ)|=3 by norm_num] at f f' f''
  rw [abs_mul,abs_mul,abs_mul,show |(2:ℝ)|=2 by norm_num]
  have a := mul_le_mul (coeff 0) tt (sq_nonneg _) S0
  have b := mul_le_mul (coeff 1) y (abs_nonneg _) S0
  have c := mul_le_mul (coeff 3) lc (abs_nonneg _) S0
  have d := mul_le_mul (coeff 1) tb (abs_nonneg _) S0
  have e := mul_le_mul (coeff 4) tb (abs_nonneg _) S0
  unfold firstJacBudget
  nlinarith only [f,f',f'',a,b,c,d,e,coeff 2,coeff 5,S0,sq_nonneg S]

theorem uniform_sample_budget_nonneg {S : ℝ} (S0 : 0 ≤ S) :
    0 ≤ sourceRateErrorBudget S ∧ 0 ≤ sourceJacErrorBudget S ∧ 0 ≤ firstRateBudget S ∧
    0 ≤ firstJacBudget S := by
  unfold sourceRateErrorBudget sourceJacErrorBudget sourceGapBudget firstRateBudget firstJacBudget
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

def actualStageErrorBudget (S : ℝ) : ℝ :=
  let W := actualSampleBudget S
  dividedTrapBudget W+64*W^5+11*W^4

def actualFastIncrementBudget (S : ℝ) : ℝ :=
  let W := actualSampleBudget S
  dividedSecondBudget W+4*W^2

set_option maxHeartbeats 2400000 in
/-- The signed cubic and canonical quartic coefficients of the
two endpoint-trapezoid defects on an actual *original-field* stage
sample in a weighted core. All local hypotheses in this theorem
are state, analytic-domain, tableau, or travel bounds. In particular
there is no hypothesis on a signed residual. -/
theorem actual_fold_sample_coefficients {ρ : Radii} {J : Data ρ} {w : Wing}
    {n : ℕ} {T : Table n} {r L H t y P S : ℝ}
    (Hp : 0 < H) (Hr : H ≤ r) (r1 : r ≤ 1) (S1 : 1 ≤ S)
    (coeff : ∀ i, |J.1 i|≤S) (tb : |t|≤S) (lc : |center J|≤S)
    (lb : |L-center J|≤S*r) (th : |Fold.theta J.1 (center J)|≤S)
    (comp : J.1 3+2 ≠ 0)
    (state : |y-(foldParabola t+r*radiusGraphJet J w t)|≤S*r^2)
    (jet : LocalRemainderJet (scaledFoldRemainder J w r L) P (S*r^2))
    (ord : orderTwo T) (row : A06.RowBound T.1 S) (wt : ∑ i, |T.2.1 i|≤S)
    (beta : |Cubic.beta T-1/12|≤S) (alpha : |2*Cubic.alpha T-1/6|≤S)
    {Q : Plane} {Z : Fin n → Plane}
    (eq : Stages T.1 (scaledRates J w r L) H (t,y) Z)
    (out : Q=stepOutput T.2.1 (scaledRates J w r L) H (t,y) Z)
    (hx : ‖((t,y):Plane)‖≤P) (hq : ‖Q‖≤P) (hz : ∀ i, ‖Z i‖≤P)
    (move : ∀ i, ‖dividedStageMove H (t,y) (Z i)‖≤S)
    (moveq : ‖dividedStageMove H (t,y) Q‖≤S) :
    let V := scaledRates J w r L
    let X := ((t,y):Plane)
    let Rx := fastStageRemainder T V H X Q Z
    let Ry := slowStageRemainder T V H X Q Z
    |Rx-H^3*(outward w*r*fastTrapFirst J T t-H*FoldResidual.gamma T*t/2)| ≤ actualStageErrorBudget S*H^3*r^2 ∧
    |Ry-H^3*(outward w*r*slowTrapFirst J T-H*FoldResidual.gamma T/4)| ≤ actualStageErrorBudget S*H^3*r^2 ∧
    |(V Q).1-(V X).1-H*(outward w*r*firstFastSlope J/2)| ≤ actualFastIncrementBudget S*H*r^2 := by
  dsimp only
  let W := actualSampleBudget S
  let V := scaledRates J w r L
  let X : Plane := (t,y)
  let f := V X
  let f0 : Plane := (1/2,t)
  let D := actualStageJacobian J w r L X
  let C := actualStageQuadratic J w r t
  let D0 := canonicalJacobian t
  let D1 := firstFlowJacobian J t
  let C1 := foldQuadratic J t
  let k := outward w*r
  have rp := Hp.trans_le Hr
  have S0 := zero_le_one.trans S1
  have kabs : |k|=r := by dsimp [k]; rw [abs_mul,outward_abs,one_mul,abs_of_pos rp]
  obtain ⟨re0,je0,rb0,jb0⟩ := uniform_sample_budget_nonneg S0
  have SW : S ≤ W := by
    unfold W actualSampleBudget
    nlinarith only [re0,je0,rb0,jb0,show 0≤2*S+2 by positivity,
      show 0≤1+3*S^2+2*S by positivity,show 0≤S^3+S^4 by positivity]
  have W1 := S1.trans SW
  have W0 := S0.trans SW
  have ⟨re,je⟩ := actual_source_first_jets rp r1 S1 coeff tb lb th comp state hx jet
  change ‖f-(f0+k • firstFlowRate J t)‖≤sourceRateErrorBudget S*r^2 at re
  change ‖D-(D0+k • D1)‖≤sourceJacErrorBudget S*r^2 at je
  have f0b : ‖f0‖≤S := by
    unfold f0
    rw [norm_prod_le_iff]
    exact ⟨by norm_num; linarith only [S1],tb⟩
  have f1b := first_rate_size S0 coeff tb th
  have d0b := (canonicalJacobian_norm t).trans (by linarith only [tb] : 2*|t|+2≤2*S+2)
  have d1b := first_jac_size S1 coeff tb lc
  have c1b : ‖C1‖≤3*S^2+2*S := by
    refine (foldQuadratic_norm J t).trans ?_
    nlinarith only [mul_le_mul (coeff 0) tb (abs_nonneg _) S0,coeff 1,coeff 4]
  have rclose : ‖f-f0‖≤(firstRateBudget S+sourceRateErrorBudget S)*r := by
    have e : f-f0=(f-(f0+k • firstFlowRate J t))+k • firstFlowRate J t := by abel
    rw [e]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,Real.norm_eq_abs,kabs]
    nlinarith only [re,mul_le_mul_of_nonneg_left f1b rp.le,
      mul_le_mul_of_nonneg_left (show r^2≤r by nlinarith only [mul_le_of_le_one_right rp.le r1]) re0]
  have dclose : ‖D-D0‖≤(firstJacBudget S+sourceJacErrorBudget S)*r := by
    rw [show D-D0=(D-(D0+k • D1))+k • D1 by abel]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,Real.norm_eq_abs,kabs]
    nlinarith only [je,mul_le_mul_of_nonneg_left d1b rp.le,
      mul_le_mul_of_nonneg_left (show r^2≤r by nlinarith only [mul_le_of_le_one_right rp.le r1]) je0]
  have cclose : ‖C-squareX‖≤(3*S^2+2*S)*r := by
    have e : C-squareX=k • C1 := by unfold C actualStageQuadratic C1 k; abel
    rw [e]
    have s := ContinuousLinearMap.opNorm_smul_le k C1
    rw [Real.norm_eq_abs,kabs] at s
    exact s.trans ((mul_le_mul_of_nonneg_left c1b rp.le).trans_eq (by ring))
  have Wf : S+firstRateBudget S+sourceRateErrorBudget S≤W := by
    unfold W actualSampleBudget
    nlinarith only [jb0,je0,show 0≤2*S+2 by positivity,
      show 0≤1+3*S^2+2*S by positivity,show 0≤S^3+S^4 by positivity]
  have Wd : (2*S+2)+firstJacBudget S+sourceJacErrorBudget S≤W := by
    unfold W actualSampleBudget
    nlinarith only [rb0,re0,S0,show 0≤1+3*S^2+2*S by positivity,show 0≤S^3+S^4 by positivity]
  have Wc : 1+3*S^2+2*S≤W := by
    unfold W actualSampleBudget
    nlinarith only [rb0,re0,jb0,je0,S0,show 0≤S^3+S^4 by positivity]
  have Wr : S^3+S^4≤W := by
    unfold W actualSampleBudget
    nlinarith only [rb0,re0,jb0,je0,S0,sq_nonneg S]
  have fb : ‖f‖≤W := (norm_le_norm_sub_add f f0).trans (by
    nlinarith only [rclose,f0b,Wf,mul_le_of_le_one_right (add_nonneg rb0 re0) r1])
  have db : ‖D‖≤W := (norm_le_norm_sub_add D D0).trans (by
    nlinarith only [dclose,d0b,Wd,mul_le_of_le_one_right (add_nonneg jb0 je0) r1])
  have cb : ‖C‖≤W := (norm_le_norm_sub_add C squareX).trans (by
    nlinarith only [cclose,squareX_norm,Wc,mul_le_of_le_one_right (show 0≤3*S^2+2*S by positivity) r1])
  have D0b : ‖D0‖≤W := d0b.trans (by linarith only [Wd,jb0,je0])
  have D1b : ‖D1‖≤W := d1b.trans (by linarith only [Wd,je0,S0])
  have f1b' : ‖firstFlowRate J t‖≤W := f1b.trans (by linarith only [Wf,re0,S0])
  have c1b' : ‖C1‖≤W := c1b.trans (by linarith only [Wc])
  have rem (q : Plane) (hq : ‖q‖≤P) (mv : ‖dividedStageMove H X q‖≤S) :
      ‖dividedStageTaylor V H X q D C‖≤W*r^2 := by
    exact (actual_divided_fold_taylor Hp Hr S0 S0 jet hx hq mv).trans
      (mul_le_mul_of_nonneg_right ((show S*S^2+|J.1 0| *S^3≤S^3+S^4 by
        nlinarith only [mul_le_mul_of_nonneg_right (coeff 0) (pow_nonneg S0 3)]).trans Wr) (sq_nonneg r))
  have est := divided_trap_expansion ord Hp Hr r1 W1 (fun i => (row i).trans SW) (wt.trans SW) eq out D C
    fb (f0b.trans SW) db D0b cb (squareX_norm.trans W1)
    (rclose.trans (mul_le_mul_of_nonneg_right (by linarith only [Wf,S0]) rp.le))
    (dclose.trans (mul_le_mul_of_nonneg_right (by linarith only [Wd,S0]) rp.le))
    (cclose.trans (mul_le_mul_of_nonneg_right (by linarith only [Wc]) rp.le))
    (fun i => (move i).trans SW) (moveq.trans SW) (fun i => rem (Z i) (hz i) (move i)) (rem Q hq moveq)
  have cjet := trap_cubic_first_radius_estimate J T rp r1 kabs W1 db D0b D1b fb (f0b.trans SW) f1b'
    (squareX_norm.trans W1) c1b'
    (je.trans (mul_le_mul_of_nonneg_right (by linarith only [Wd,jb0,S0]) (sq_nonneg r)))
    (show ‖C-(squareX+k • C1)‖≤W*r^2 by
      change ‖(squareX+k • C1)-(squareX+k • C1)‖≤_
      have eq : squareX+k • C1-(squareX+k • C1)=(0:PlaneBilinear) := by
        apply ContinuousLinearMap.ext
        intro u
        apply ContinuousLinearMap.ext
        intro v
        simp [sub_apply]
      rw [eq]
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro u
      simp only [zero_apply,norm_zero]
      positivity)
    (re.trans (mul_le_mul_of_nonneg_right (by linarith only [Wf,rb0,S0]) (sq_nonneg r)))
    (beta.trans SW) (alpha.trans SW)
  let lead : Plane := ((heightShift T,0):Plane)+k • (fastTrapFirst J T t,slowTrapFirst J T)
  let err := Q-X-(H/2) • (V X+V Q)
  have stepErr : ‖(H^3)⁻¹ • err-(lead+H • trapQuartic T t)‖≤actualStageErrorBudget S*r^2 := by
    have b := (norm_sub_le_norm_sub_add_norm_sub ((H^3)⁻¹ • err)
      (trapCubic T D C f+H • trapQuartic T t) (lead+H • trapQuartic T t))
    rw [add_sub_add_right_eq_sub] at b
    unfold actualStageErrorBudget
    change _ ≤ (dividedTrapBudget W+64*W^5+11*W^4)*r^2
    exact b.trans ((add_le_add est.1 cjet.1).trans_eq (by ring))
  have incErr : ‖dividedStageRate V H X Q-(((0,1/2):Plane)+k •
      (firstFastSlope J/2,(firstFastSlope J+J.1 4+J.1 5)*t))‖≤actualFastIncrementBudget S*r^2 := by
    exact (norm_sub_le_norm_sub_add_norm_sub ..).trans
      ((add_le_add est.2 cjet.2).trans_eq (by unfold actualFastIncrementBudget; change _ = (dividedSecondBudget W+4*W^2)*r^2; ring))
  have unscale : ‖err-H^3 • (lead+H • trapQuartic T t)‖≤actualStageErrorBudget S*H^3*r^2 := by
    have b := mul_le_mul_of_nonneg_left stepErr (pow_nonneg Hp.le 3)
    rw [← norm_smul_of_nonneg (pow_nonneg Hp.le 3),smul_sub,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ Hp.ne'),one_smul] at b
    exact b.trans_eq (by ring)
  obtain ⟨rx,ry⟩ := signed_stage_defect ord eq out
  have z := (norm_snd_le _).trans unscale
  have x' : |fastStageRemainder T V H X Q Z-H^3*(outward w*r*fastTrapFirst J T t-H*FoldResidual.gamma T*t/2)|
      ≤actualStageErrorBudget S*H^3*r^2 := by
    have e := rx
    change err.1=heightShift T*H^3+fastStageRemainder T V H X Q Z at e
    have id : err.1-(H^3 • (lead+H • trapQuartic T t)).1 =
        fastStageRemainder T V H X Q Z-H^3*(outward w*r*fastTrapFirst J T t-H*FoldResidual.gamma T*t/2) := by
      rw [e]; unfold lead k trapQuartic
      simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]; ring
    -- In the bound above use the component identity before taking abs.
    have x0 := (norm_fst_le _).trans unscale
    change |err.1-(H^3 • (lead+H • trapQuartic T t)).1|≤_ at x0
    rwa [id] at x0
  have y' : |slowStageRemainder T V H X Q Z-H^3*(outward w*r*slowTrapFirst J T-H*FoldResidual.gamma T/4)|
      ≤actualStageErrorBudget S*H^3*r^2 := by
    change err.2=slowStageRemainder T V H X Q Z at ry
    change |err.2-(H^3 • (lead+H • trapQuartic T t)).2|≤_ at z
    rw [show err.2-(H^3 • (lead+H • trapQuartic T t)).2 =
      slowStageRemainder T V H X Q Z-H^3*(outward w*r*slowTrapFirst J T-H*FoldResidual.gamma T/4) by
        rw [ry]; unfold lead k trapQuartic
        simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]; ring] at z
    exact z
  refine ⟨x',y',?_⟩
  have b := (norm_fst_le _).trans incErr
  change |H⁻¹*((V Q).1-(V X).1)-(0+k*(firstFastSlope J/2))|≤_ at b
  have e : (V Q).1-(V X).1-H*(outward w*r*firstFastSlope J/2)=
      H*(H⁻¹*((V Q).1-(V X).1)-(0+k*(firstFastSlope J/2))) := by
    unfold k
    field_simp [Hp.ne']; ring
  rw [e,abs_mul,abs_of_pos Hp]
  exact (mul_le_mul_of_nonneg_left b Hp.le).trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
