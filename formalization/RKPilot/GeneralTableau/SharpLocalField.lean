module
public import RKPilot.GeneralTableau.SharpNormalJet
import all RKPilot.GeneralTableau.FlowWeightedField
import all RKPilot.GeneralTableau.Field
import all RKPilot.GeneralTableau.BaseField

/-! Local state derivatives of the original analytic remainder in the
inner coordinates. The Cauchy arguments below take place *after* the
anisotropic rescaling. In particular no negative power of the step,
or inverse power of the radius from a horizontal derivative, is lost.
The larger ball is a field domain, not a substituted stage branch. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Metric Physical FlowLimit CoupledTransport.SelectedWing
open scoped ContDiff
noncomputable section

abbrev ComplexPlane := ℂ × ℂ

def complexLift : Plane →L[ℝ] ComplexPlane :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

def realRead : ComplexPlane →L[ℝ] Plane :=
  (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

theorem complexLift_norm (q : Plane) : ‖complexLift q‖ = ‖q‖ := by
  simp [complexLift,Prod.norm_def,Real.norm_eq_abs]

theorem realRead_bound (q : ComplexPlane) : ‖realRead q‖ ≤ ‖q‖ := by
  simp only [realRead,ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply,Prod.norm_def]
  exact max_le_max (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)

/-- Taking a real state derivative of a complex state function costs
no factor in the operator norm. -/
def realifyLinear :
    (ComplexPlane →L[ℂ] ComplexPlane) →L[ℝ] (Plane →L[ℝ] Plane) :=
  let A := ContinuousLinearMap.restrictScalarsL ℂ ComplexPlane ComplexPlane ℝ ℝ
  let B := (ContinuousLinearMap.compL ℝ Plane ComplexPlane ComplexPlane).flip complexLift
  let C := ContinuousLinearMap.compL ℝ Plane ComplexPlane Plane realRead
  C.comp (B.comp A)

theorem realifyLinear_apply (D : ComplexPlane →L[ℂ] ComplexPlane) (v : Plane) :
    realifyLinear D v = realRead (D (complexLift v)) := rfl

theorem realifyLinear_bound (D : ComplexPlane →L[ℂ] ComplexPlane) :
    ‖realifyLinear D‖ ≤ ‖D‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [realifyLinear_apply]
  exact (realRead_bound _).trans (by
    rw [← complexLift_norm v]
    exact D.le_opNorm _)

/-- Two successive Schwarz estimates on unit balls. The result also
applies to the vector of both remainders, with its maximum norm. -/
theorem analytic_ball_two_derivatives {f : ComplexPlane → ComplexPlane} {P C : ℝ}
    (_C0 : 0 ≤ C)
    (reg : ∀ q, ‖q‖ ≤ P+2 → AnalyticAt ℂ f q)
    (size : ∀ q, ‖q‖ ≤ P+2 → ‖f q‖ ≤ C) :
    (∀ q, ‖q‖ ≤ P+1 → ‖fderiv ℂ f q‖ ≤ 2*C) ∧
    (∀ q, ‖q‖ ≤ P → ‖fderiv ℂ (fderiv ℂ f) q‖ ≤ 4*C) := by
  have one (q : ComplexPlane) (hq : ‖q‖ ≤ P+1) : ‖fderiv ℂ f q‖ ≤ 2*C := by
    have sub (u : ComplexPlane) (hu : u ∈ ball q 1) : ‖u‖ ≤ P+2 := by
      have e := norm_le_norm_sub_add u q
      rw [mem_ball,dist_eq_norm] at hu
      linarith only [e,hu,hq]
    have b := Complex.norm_fderiv_le_div_of_mapsTo_ball (f := f) (c := q) (R₁ := 1) (R₂ := 2*C)
      (fun u hu => (reg u (sub u hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => mem_closedBall.mpr (by
        rw [dist_eq_norm]
        exact (norm_sub_le ..).trans (by linarith only [size u (sub u hu),size q (by linarith only [hq])])))
      (by norm_num : (0:ℝ) < 1)
    simpa using b
  refine ⟨one,?_⟩
  intro q hq
  have sub (u : ComplexPlane) (hu : u ∈ ball q 1) : ‖u‖ ≤ P+1 := by
    have e := norm_le_norm_sub_add u q
    rw [mem_ball,dist_eq_norm] at hu
    linarith only [e,hu,hq]
  have b := Complex.norm_fderiv_le_div_of_mapsTo_ball
    (f := fderiv ℂ f) (c := q) (R₁ := 1) (R₂ := 4*C)
    (fun u hu => (reg u (by linarith only [sub u hu])).fderiv.differentiableAt.differentiableWithinAt)
    (fun u hu => mem_closedBall.mpr (by
      rw [dist_eq_norm]
      exact (norm_sub_le ..).trans (by linarith only [one u (sub u hu),one q (by linarith only [hq])])))
    (by norm_num : (0:ℝ) < 1)
  simpa using b

/-- A state jet with quantitative bounds on the value and both
derivatives, and the resulting first-order Taylor estimate. -/
structure LocalRemainderJet (E : Plane → Plane) (P C : ℝ) : Prop where
  data : ∃ D : Plane → Plane →L[ℝ] Plane, ∃ D₂ : Plane → Plane →L[ℝ] (Plane →L[ℝ] Plane),
    ∀ q, ‖q‖ ≤ P →
      ‖E q‖ ≤ C ∧ HasFDerivAt E (D q) q ∧ ‖D q‖ ≤ C ∧
        HasFDerivAt D (D₂ q) q ∧ ‖D₂ q‖ ≤ C
  taylor : ∀ q u, ‖q‖ ≤ P → ‖u‖ ≤ P →
    ‖E u-E q-fderiv ℝ E q (u-q)‖ ≤ C*‖u-q‖^2

theorem real_local_remainder_jet {f : ComplexPlane → ComplexPlane} {P C : ℝ}
    (C0 : 0 ≤ C)
    (reg : ∀ q, ‖q‖ ≤ P+2 → AnalyticAt ℂ f q)
    (size : ∀ q, ‖q‖ ≤ P+2 → ‖f q‖ ≤ C) :
    LocalRemainderJet (fun q => realRead (f (complexLift q))) P (4*C) := by
  let E := fun q => realRead (f (complexLift q))
  let D := fun q => realifyLinear (fderiv ℂ f (complexLift q))
  let D₂ := fun q => realifyLinear.comp
    (((fderiv ℂ (fderiv ℂ f) (complexLift q)).restrictScalars ℝ).comp complexLift)
  obtain ⟨d₁,d₂⟩ := analytic_ball_two_derivatives C0 reg size
  have read (q : Plane) (hq : ‖q‖ ≤ P) : ‖complexLift q‖ ≤ P+2 := by
    rw [complexLift_norm]; linarith only [hq]
  have der (q : Plane) (hq : ‖q‖ ≤ P) : HasFDerivAt E (D q) q := by
    exact realRead.hasFDerivAt.comp q
      (((reg _ (read q hq)).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp q complexLift.hasFDerivAt)
  have der₂ (q : Plane) (hq : ‖q‖ ≤ P) : HasFDerivAt D (D₂ q) q :=
    realifyLinear.hasFDerivAt.comp q
      (((reg _ (read q hq)).fderiv.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp q complexLift.hasFDerivAt)
  have b₂ (q : Plane) (hq : ‖q‖ ≤ P) : ‖D₂ q‖ ≤ 4*C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖realifyLinear (fderiv ℂ (fderiv ℂ f) (complexLift q) (complexLift v))‖ ≤ _
    exact (realifyLinear_bound _).trans
      (((fderiv ℂ (fderiv ℂ f) (complexLift q)).le_of_opNorm_le (d₂ _ (by rwa [complexLift_norm])) _).trans_eq
        (by rw [complexLift_norm]))
  refine ⟨⟨D,D₂,fun q hq => ⟨?_,der q hq,?_,der₂ q hq,b₂ q hq⟩⟩,?_⟩
  · exact (realRead_bound _).trans ((size _ (read q hq)).trans (by linarith))
  · exact (realifyLinear_bound _).trans ((d₁ _ (by rw [complexLift_norm]; linarith only [hq])).trans (by linarith))
  · intro q u hq hu
    rw [(der q hq).fderiv]
    have lip (x y : Plane) (hx : x ∈ closedBall 0 P) (hy : y ∈ closedBall 0 P) :
        ‖D y-D x‖ ≤ 4*C*‖y-x‖ :=
      (convex_closedBall (0:Plane) P).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz => (der₂ z (mem_closedBall_zero_iff.mp hz)).hasFDerivWithinAt)
        (fun z hz => b₂ z (mem_closedBall_zero_iff.mp hz)) hx hy
    exact vector_quadratic_remainder (convex_closedBall (0:Plane) P) (show 0 ≤ 4*C by positivity)
      (fun x hx => (der x (mem_closedBall_zero_iff.mp hx)).hasFDerivWithinAt)
      (fun x hx y hy => lip x y hx hy)
      (mem_closedBall_zero_iff.mpr hq) (mem_closedBall_zero_iff.mpr hu)

def firstRadiusField {ρ : Radii} (J : Data ρ) (L : ℝ) (q : Plane) : Plane :=
  (J.1 0*q.1^3+J.1 1*q.1*q.2+J.1 2*q.1+J.1 3*q.1*L,
    -L+J.1 4*q.1^2+J.1 5*q.2+J.1 6)

def canonicalField (q : Plane) : Plane := (q.1^2-q.2,q.1)

/-- This difference is defined using the actual inner field. -/
def scaledFoldRemainder {ρ : Radii} (J : Data ρ) (w : Wing) (r L : ℝ) (q : Plane) : Plane :=
  scaledRates J w r L q-canonicalField q-(outward w*r) • firstRadiusField J L q

def complexFoldCoords (w : Wing) (r L : ℝ) (q : ComplexPlane) : C4 :=
  ![(outward w*r:ℝ)*q.1,(r^2:ℝ)*q.2,(r^2:ℝ),(r^2*L:ℝ)]

def complexFoldRemainder {ρ : Radii} (J : Data ρ) (w : Wing) (r L : ℝ) (q : ComplexPlane) :
    ComplexPlane :=
  (extend J.2.1 (complexFoldCoords w r L q)/(r:ℂ)^2,
    (outward w:ℂ)*extend J.2.2 (complexFoldCoords w r L q)/(r:ℂ))

theorem scaled_fold_remainder_eq {ρ : Radii} (J : Data ρ) (w : Wing) {r : ℝ}
    (rp : 0 < r) (L : ℝ) :
    scaledFoldRemainder J w r L = fun q => realRead (complexFoldRemainder J w r L (complexLift q)) := by
  funext q
  have ec : complexFoldCoords w r L (complexLift q) =
      coords (physicalChart w r q) (r^2) (r^2*L) := by
    ext i
    fin_cases i <;> simp [complexFoldCoords,complexLift,coords,physicalChart_apply]; ring
  let X := physicalChart w r q
  let ζ := coords X (r^2) (r^2*L)
  have eh : X.1 = outward w*(r*q.1) := congrArg Prod.fst (physicalChart_apply ..)
  have ev : X.2 = r^2*q.2 := congrArg Prod.snd (physicalChart_apply ..)
  have read (x : ComplexPlane) : realRead x = (x.1.re,x.2.re) := rfl
  rw [scaledFoldRemainder,scaledRates,rateRead_apply,scaledState_apply,physicalRates,complexFoldRemainder,ec,read]
  change ((parts J (r^2) (r^2*L) X).1/r^2,outward w*(parts J (r^2) (r^2*L) X).2/r)-
    canonicalField q-(outward w*r) • firstRadiusField J L q =
      ((extend J.2.1 ζ/(r:ℂ)^2).re,((outward w:ℂ)*extend J.2.2 ζ/(r:ℂ)).re)
  apply Prod.ext
  · change (X.1^2-X.2+J.1 0*X.1^3+J.1 1*X.1*X.2+J.1 2*X.1*r^2+
        J.1 3*X.1*(r^2*L)+(extend J.2.1 ζ).re)/r^2-(q.1^2-q.2)-
        (outward w*r)*(firstRadiusField J L q).1 = (extend J.2.1 ζ/(r:ℂ)^2).re
    rw [eh,ev,← Complex.ofReal_pow,Complex.div_ofReal_re]
    cases w <;> simp [outward,firstRadiusField] <;> field_simp [rp.ne'] <;> ring
  · change outward w*(X.1-r^2*L+J.1 4*X.1^2+J.1 5*X.2+J.1 6*r^2+
        (extend J.2.2 ζ).re)/r-q.1-(outward w*r)*(firstRadiusField J L q).2 =
        ((outward w:ℂ)*extend J.2.2 ζ/(r:ℂ)).re
    rw [eh,ev,Complex.div_ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    cases w <;> simp [outward,firstRadiusField] <;> field_simp [rp.ne'] <;> ring

/-- On any local scaled field box contained in the weighted analytic
core, the original remainder has an O(r²) value, Jacobian, and
second derivative. The polynomial budget depends on the size of the
box, not on r or h. This is uniform over the original compact class. -/
theorem uniform_scaled_fold_remainder_jet {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) :
    ∃ a > (0:ℝ), ∃ M ≥ (1:ℝ), ∀ J ∈ G, ∀ w r L P,
      0 < r → 1 ≤ P → |L| ≤ P^2 → r*(P+2) < a →
      LocalRemainderJet (scaledFoldRemainder J w r L) P (M*r^2*(P+2)^4) := by
  obtain ⟨a,ap,a1,inc⟩ := complex_box hΩ
  obtain ⟨N,N1,bd⟩ := uniform_data_norm hn
  have inc' : closedBall (0:C4) a ⊆ disc ρ := fun x hx i =>
    (inc (closedBall_subset_closedBall (by linarith only [ap] : a ≤ 4*a) hx) i).trans (hΩ i).2
  let M := 4*(N/a^4+N/a^3)
  have N0 := zero_le_one.trans N1
  have Fa : 0 < a^4 := pow_pos ap _
  have Ga : 0 < a^3 := pow_pos ap _
  have a4 : a^4 ≤ 1 := pow_le_one₀ ap.le a1
  have a3 : a^3 ≤ 1 := pow_le_one₀ ap.le a1
  have M1 : 1 ≤ M := by
    unfold M
    have f : N ≤ N/a^4 := (le_div_iff₀ Fa).mpr (mul_le_of_le_one_right N0 a4)
    have g : 0 ≤ N/a^3 := by positivity
    linarith only [N1,f,g]
  refine ⟨a,ap,M,M1,?_⟩
  intro J hj w r L P rp P1 Lb small
  let s := r*(P+2)
  have Pp : 0 < P+2 := by linarith
  have sp : 0 < s := mul_pos rp Pp
  have wb (q : ComplexPlane) (hq : ‖q‖ ≤ P+2) :
      weightedBox s (complexFoldCoords w r L q) := by
    intro i
    have p1 : 1 ≤ P+2 := by linarith
    have e : P+2 ≤ (P+2)^2 := by nlinarith
    have f : P^2 ≤ (P+2)^2 := by nlinarith
    fin_cases i
    · change ‖((outward w*r:ℝ):ℂ)*q.1‖ ≤ s^1
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,outward_abs,one_mul,abs_of_pos rp,pow_one]
      exact mul_le_mul_of_nonneg_left ((norm_fst_le q).trans hq) rp.le
    · change ‖((r^2:ℝ):ℂ)*q.2‖ ≤ s^2
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_mul_of_nonneg_left ((norm_snd_le q).trans (hq.trans e)) (sq_nonneg r)).trans_eq (by unfold s; ring)
    · change ‖((r^2:ℝ):ℂ)‖ ≤ s^2
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)]
      calc
        r^2 = r^2*1 := by ring
        _ ≤ r^2*(P+2)^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ p1) (sq_nonneg r)
        _ = s^2 := by dsimp [s]; ring
    · change ‖((r^2*L:ℝ):ℂ)‖ ≤ s^2
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_mul_of_nonneg_left (Lb.trans f) (sq_nonneg r)).trans_eq (by unfold s; ring)
  have dom (q : ComplexPlane) (hq : ‖q‖ ≤ P+2) :
      complexFoldCoords w r L q ∈ disc ρ :=
    inc' (mem_closedBall_zero_iff.mpr
      (weightedBox_inside sp.le (small.le.trans a1) small.le (wb q hq)))
  obtain ⟨rf,rg⟩ := hn.2.2.2 J hj
  obtain ⟨_,bf,bg⟩ := bd J hj
  let C := (N/a^4+N/a^3)*r^2*(P+2)^4
  have C0 : 0 ≤ C := by unfold C; positivity
  have reg (q : ComplexPlane) (hq : ‖q‖ ≤ P+2) :
      AnalyticAt ℂ (complexFoldRemainder J w r L) q := by
    have coord : ContDiffAt ℂ ω (complexFoldCoords w r L) q := by
      apply contDiffAt_pi.mpr
      intro i
      fin_cases i <;> dsimp [complexFoldCoords] <;> fun_prop
    have F := (rf.1 _ (dom q hq)).contDiffAt (n := ω)
    have S := (rg.1 _ (dom q hq)).contDiffAt (n := ω)
    have F' := F.comp q coord
    have S' := S.comp q coord
    apply ContDiffAt.analyticAt
    unfold complexFoldRemainder
    exact (F'.div_const _).prodMk ((contDiffAt_const.mul S').div_const _)
  have size (q : ComplexPlane) (hq : ‖q‖ ≤ P+2) : ‖complexFoldRemainder J w r L q‖ ≤ C := by
    have f := weighted_remainder_bound (n := 3) rf ap a1 inc' bf sp small (wb q hq)
    have g := weighted_remainder_bound (n := 2) rg ap a1 inc' bg sp small (wb q hq)
    rw [complexFoldRemainder,norm_prod_le_iff]
    change ‖extend J.2.1 (complexFoldCoords w r L q)/(r:ℂ)^2‖ ≤ C ∧
      ‖(outward w:ℂ)*extend J.2.2 (complexFoldCoords w r L q)/(r:ℂ)‖ ≤ C
    refine ⟨?_,?_⟩
    · rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
      have ff : ‖extend J.2.1 (complexFoldCoords w r L q)‖ ≤ N/a^4*s^4 := f
      exact (div_le_div_of_nonneg_right ff (sq_nonneg r)).trans (by
        rw [show N/a^4*s^4/r^2 = N/a^4*r^2*(P+2)^4 by unfold s; field_simp [rp.ne']]
        unfold C
        nlinarith only [show 0 ≤ N/a^3*r^2*(P+2)^4 by positivity])
    · rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,outward_abs,one_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
      have gg : ‖extend J.2.2 (complexFoldCoords w r L q)‖ ≤ N/a^3*s^3 := g
      have e : (P+2)^3 ≤ (P+2)^4 := pow_le_pow_right₀ (by linarith only [P1]) (by decide)
      exact (div_le_div_of_nonneg_right gg rp.le).trans (by
        rw [show N/a^3*s^3/r = N/a^3*r^2*(P+2)^3 by unfold s; field_simp [rp.ne']]
        unfold C
        nlinarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ N/a^3*r^2 by positivity),
          show 0 ≤ N/a^4*r^2*(P+2)^4 by positivity])
  rw [scaled_fold_remainder_eq J w rp,show M*r^2*(P+2)^4 = 4*C by unfold M C; ring]
  exact real_local_remainder_jet C0 reg size

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
