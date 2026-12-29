module
public import RKPilot.GeneralTableau.FlowValueEquation
import all RKPilot.GeneralTableau.FlowWeightedField
import all RKPilot.GeneralTableau.Field
import all RKPilot.GeneralTableau.BaseField

/-! The order-four and order-three analytic value remainders, and a
polynomial budget for the actual value forcing on the weighted core.
The first weighted corrections are not absorbed into big-O. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section

structure ValueDataBounds {ρ : Radii} (J : Data ρ) (a M : ℝ) : Prop where
  coeff : ∀ i, |J.1 i| ≤ M
  fastNorm : ‖J.2.1‖ ≤ M
  slowNorm : ‖J.2.2‖ ≤ M
  weighted : ∀ s ∈ Ioo 0 a, ∀ p, weightedState s p →
    |fastValueRemainder J p| ≤ M*s^4 ∧ |slowValueRemainder J p| ≤ M*s^3

/-- The full original remainders obey their strict weighted orders,
uniformly over the original compact class. -/
theorem uniform_value_data_bounds {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) :
    ∃ a > (0:ℝ), ∃ M ≥ (1:ℝ), ∀ J ∈ G, ValueDataBounds J a M := by
  obtain ⟨a,ap,a1,inc⟩ := complex_box hΩ
  obtain ⟨N,N1,bound⟩ := uniform_data_norm hn
  have inc' : closedBall (0:C4) a ⊆ disc ρ := fun v hv i =>
    (inc (closedBall_subset_closedBall (by linarith only [ap] : a ≤ 4*a) hv) i).trans (hΩ i).2
  let M := N+N/a^4+N/a^3
  have N0 := zero_le_one.trans N1
  have Fn : 0 ≤ N/a^4 := by positivity
  have Gn : 0 ≤ N/a^3 := by positivity
  have NM : N ≤ M := by unfold M; linarith only [Fn,Gn]
  have FM : N/a^4 ≤ M := by unfold M; linarith only [N0,Gn]
  have GM : N/a^3 ≤ M := by unfold M; linarith only [N0,Fn]
  refine ⟨a,ap,M,N1.trans NM,fun J hj => ?_⟩
  obtain ⟨coeff,rf,rg⟩ := bound J hj
  refine ⟨fun i => (coeff i).trans NM,rf.trans NM,rg.trans NM,?_⟩
  intro s hs p hp
  have hv := weightedState_coords hp
  obtain ⟨rf',rg'⟩ := hn.2.2.2 J hj
  have f := weighted_remainder_bound (n := 3) rf' ap a1 inc' rf hs.1 hs.2 hv
  have g := weighted_remainder_bound (n := 2) rg' ap a1 inc' rg hs.1 hs.2 hv
  rw [insert_eq] at f g
  exact ⟨(Complex.abs_re_le_norm _).trans (f.trans
      (mul_le_mul_of_nonneg_right FM (pow_nonneg hs.1.le 4))),
    (Complex.abs_re_le_norm _).trans (g.trans
      (mul_le_mul_of_nonneg_right GM (pow_nonneg hs.1.le 3)))⟩

/-- Extension by zero does not increase the uniform remainder norm. -/
theorem extended_remainder_abs_le {ρ : Radii} (R : disc ρ →ᵇ ℂ) (v : C4) :
    |(extend R v).re| ≤ ‖R‖ := by
  apply (Complex.abs_re_le_norm _).trans
  unfold extend
  split
  · exact R.norm_coe_le_norm _
  · simp

def valueScale (U : Uniform) (K C t : ℝ) :=
  coreScale U K t+windowJetBudget U K C t+t^2+1

def valueModelBudget (U : Uniform) (M t : ℝ) :=
  detuningWidth U+M*(2*t^2+2)+2*t^2*M*(2*t^2+2+detuningWidth U)

def valueLocalBudget (U : Uniform) (K C M t : ℝ) :=
  let V := windowJetBudget U K C t
  let q := valueScale U K C t
  16*V*(2*t*V+valueModelBudget U M t)+
    8*((M+2*M*t^2)*V+M*q^3+2*t*M*q^4)

theorem valueModelBudget_nonneg (U : Uniform) {M t : ℝ} (mp : 0 ≤ M) (_tp : 0 ≤ t) :
    0 ≤ valueModelBudget U M t := by
  have := detuningWidth_nonneg U
  unfold valueModelBudget
  positivity

theorem parabola_abs_bound {z t : ℝ} (hz : z ∈ Icc 0 t) :
    |foldParabola z| ≤ t^2+1 := by
  unfold foldParabola
  apply (abs_sub ..).trans
  rw [abs_of_nonneg (sq_nonneg z),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have b := mul_le_mul hz.2 hz.2 hz.1 (hz.1.trans hz.2)
  nlinarith only [b]

theorem value_polynomial_bound {ρ : Radii} {J : Data ρ} {U : Uniform} {M L z t : ℝ}
    (mp : 0 ≤ M) (coeff : ∀ i, |J.1 i| ≤ M) (hl : L ∈ Icc U.Llo U.Lhi)
    (hz : z ∈ Icc 0 t) :
    |valuePolynomial J L z| ≤ valueModelBudget U M t := by
  have tp := hz.1.trans hz.2
  have zsq : |z^2| ≤ t^2 := by
    rw [abs_of_nonneg (sq_nonneg z)]
    nlinarith only [mul_le_mul hz.2 hz.2 hz.1 tp]
  have q := parabola_abs_bound hz
  have W := detuningWidth_nonneg U
  have b (i : Fin 7) (x a : ℝ) (h : |x| ≤ a) : |J.1 i*x| ≤ M*a := by
    rw [abs_mul]
    exact mul_le_mul (coeff i) h (abs_nonneg _) mp
  have slow : |-L+J.1 4*z^2+J.1 5*foldParabola z+J.1 6| ≤
      detuningWidth U+M*(2*t^2+2) := by
    have s0 := (abs_add_le ..).trans (add_le_add
      (show |-L| ≤ detuningWidth U by rw [abs_neg]; exact detuning_le_width hl)
      (b 4 _ _ zsq))
    have s1 := (abs_add_le ..).trans (add_le_add s0 (b 5 _ _ q))
    have s2 := (abs_add_le ..).trans (add_le_add s1 (coeff 6))
    exact s2.trans_eq (by ring)
  have fast : |J.1 0*z^2+J.1 1*foldParabola z+J.1 2+J.1 3*L| ≤
      M*(2*t^2+2+detuningWidth U) := by
    have f0 := (abs_add_le ..).trans (add_le_add (b 0 _ _ zsq) (b 1 _ _ q))
    have f1 := (abs_add_le ..).trans (add_le_add f0 (coeff 2))
    have f2 := (abs_add_le ..).trans (add_le_add f1 (b 3 _ _ (detuning_le_width hl)))
    exact f2.trans_eq (by ring)
  unfold valuePolynomial valueModelBudget
  apply (abs_sub ..).trans
  apply add_le_add slow
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  have b := mul_le_mul (mul_le_mul_of_nonneg_left zsq (by norm_num : (0:ℝ) ≤ 2))
    fast (abs_nonneg _) (by positivity : 0 ≤ 2*t^2)
  exact b.trans_eq (by ring)

theorem model_value_forcing_bound {ρ : Radii} {J : Data ρ} {U : Uniform} {M L z t : ℝ}
    (mp : 0 ≤ M) (coeff : ∀ i, |J.1 i| ≤ M) (w : Wing)
    (hl : L ∈ Icc U.Llo U.Lhi) (hz : z ∈ Icc 0 t) :
    |modelValueForcing J w L z| ≤ 2*valueModelBudget U M t := by
  unfold modelValueForcing
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),outward_abs,mul_one]
  exact mul_le_mul_of_nonneg_left (value_polynomial_bound mp coeff hl hz) (by norm_num)

theorem valueScale_ge_core (U : Uniform) {K C t : ℝ}
    (kp : 0 ≤ K) (cp : 0 ≤ C) (tp : 0 ≤ t) :
    coreScale U K t ≤ valueScale U K C t := by
  have v := kp.trans (windowJetBudget_ge U kp cp tp)
  unfold valueScale
  linarith only [v,sq_nonneg t]

theorem valueScale_pos (U : Uniform) {K C t : ℝ}
    (kp : 0 ≤ K) (cp : 0 ≤ C) (tp : 0 ≤ t) :
    0 < valueScale U K C t :=
  (coreScale_pos U kp tp).trans_le (valueScale_ge_core U kp cp tp)

theorem valueLocalBudget_nonneg (U : Uniform) {K C M t : ℝ}
    (kp : 0 ≤ K) (cp : 0 ≤ C) (mp : 0 ≤ M) (tp : 0 ≤ t) :
    0 ≤ valueLocalBudget U K C M t := by
  have v := kp.trans (windowJetBudget_ge U kp cp tp)
  have q := (valueScale_pos U kp cp tp).le
  have b := valueModelBudget_nonneg U mp tp
  unfold valueLocalBudget
  dsimp only
  positivity

/-- An actual core height estimate supplies an honest parabolic box for
the stronger value remainders of orders four and three. -/
theorem actual_value_weighted_state {ρ : Radii} {J : Data ρ} {U : Uniform}
    {w : Wing} {r K C t L z : ℝ} {Y : Plane → ℝ}
    (rp : 0 < r) (r1 : r ≤ 1) (kp : 0 ≤ K) (cp : 0 ≤ C)
    (hz : z ∈ Icc 0 t) (hl : L ∈ Icc U.Llo U.Lhi)
    (jet : CoreJets J w r Y (z,L) (windowJetBudget U K C t)) :
    weightedState (valueScale U K C t*r) (flowState w r Y (z,L)) := by
  let q := valueScale U K C t
  let V := windowJetBudget U K C t
  have tp := hz.1.trans hz.2
  have v0 : 0 ≤ V := kp.trans (windowJetBudget_ge U kp cp tp)
  have q1 : 1 ≤ q := (coreScale_at_least_one U kp tp).trans (valueScale_ge_core U kp cp tp)
  have q0 : 0 ≤ q := zero_le_one.trans q1
  have qs : q ≤ q^2 := by nlinarith only [mul_le_mul_of_nonneg_left q1 q0]
  have q2 : 1 ≤ q^2 := q1.trans qs
  have core := valueScale_ge_core U kp cp tp
  have wid := detuningWidth_nonneg U
  have tub : 0 ≤ tubeBudget U := by unfold tubeBudget; positivity
  have coret : t ≤ coreScale U K t := by
    unfold coreScale
    nlinarith only [mul_nonneg (show 0 ≤ 2*(1+K) by positivity) (sq_nonneg t),tub,wid]
  have corew : detuningWidth U ≤ coreScale U K t := by
    unfold coreScale
    nlinarith only [mul_nonneg (show 0 ≤ 2*(1+K) by positivity) (sq_nonneg t),tub,tp]
  have h := abs_sub_le (Y (z,L)/r^2) (foldParabola z) 0
  rw [sub_zero,sub_zero] at h
  have ht : |Y (z,L)/r^2| ≤ t^2+1+V := by
    have e : |Y (z,L)/r^2-foldParabola z| ≤ V*r := jet.height
    linarith only [h,e,parabola_abs_bound hz,mul_le_of_le_one_right v0 r1]
  have hq : t^2+1+V ≤ q := by
    unfold q valueScale V
    linarith only [(coreScale_pos U kp tp)]
  unfold weightedState
  change |outward w*(r*z)| ≤ q*r ∧ |Y (z,L)| ≤ (q*r)^2 ∧
    |r^2| ≤ (q*r)^2 ∧ |r^2*L| ≤ (q*r)^2
  refine ⟨?_,?_,?_,?_⟩
  · rw [abs_mul,outward_abs,one_mul,abs_of_nonneg (mul_nonneg rp.le hz.1)]
    simpa only [mul_comm r] using mul_le_mul_of_nonneg_right (hz.2.trans (coret.trans core)) rp.le
  · rw [abs_div,abs_of_nonneg (sq_nonneg r)] at ht
    have h := (div_le_iff₀ (sq_pos_of_pos rp)).mp (ht.trans (hq.trans qs))
    exact h.trans_eq (by ring)
  · rw [abs_of_nonneg (sq_nonneg r)]
    have h := mul_le_mul_of_nonneg_right q2 (sq_nonneg r)
    nlinarith only [h]
  · rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    have h := mul_le_mul_of_nonneg_left ((detuning_le_width hl).trans ((corew.trans core).trans qs)) (sq_nonneg r)
    nlinarith only [h]

set_option maxHeartbeats 1000000 in
/-- The pointwise core value error, from the exact nonlinear quotient
identity. It includes the contribution of the actual height deviation
in both original jets. -/
theorem actual_local_value_error {ρ : Radii} {J : Data ρ} {U : Uniform}
    {w : Wing} {r K C M a t L z : ℝ} {Y : Plane → ℝ}
    (rp : 0 < r) (r1 : r ≤ 1) (kp : 0 ≤ K) (cp : 0 ≤ C) (mp : 0 ≤ M)
    (data : ValueDataBounds J a M) (hz : z ∈ Icc 0 t) (hl : L ∈ Icc U.Llo U.Lhi)
    (small : valueScale U K C t*r < a)
    (jet : CoreJets J w r Y (z,L) (windowJetBudget U K C t)) :
    |valueForcing J w r Y (z,L)-modelValueForcing J w L z| ≤
      valueLocalBudget U K C M t*r := by
  let V := windowJetBudget U K C t
  let q := valueScale U K C t
  let A := dividedFast J w r Y (z,L)
  let v := valueColumn r Y (z,L)
  let u := Y (z,L)/r^2
  let m := outward w*valuePolynomial J L z
  let s := flowState w r Y (z,L)
  let e := outward w*(J.1 5-2*J.1 1*z^2)*(u-foldParabola z)
  let F := fastValueRemainder J s
  let G := slowValueRemainder J s
  have tp := hz.1.trans hz.2
  have V0 : 0 ≤ V := kp.trans (windowJetBudget_ge U kp cp tp)
  have q0 : 0 < q := valueScale_pos U kp cp tp
  have ap : 0 < A := (by norm_num : (0:ℝ) < 1/8).trans_le jet.speed.1
  obtain ⟨f,g⟩ := data.weighted (q*r) ⟨mul_pos q0 rp,small⟩ s
    (actual_value_weighted_state rp r1 kp cp hz hl jet)
  change |F| ≤ M*(q*r)^4 at f
  change |G| ≤ M*(q*r)^3 at g
  have den : 1/A ≤ 8 := (div_le_iff₀ ap).mpr (by linarith only [jet.speed.1])
  have diffden : |1/A-2| ≤ 16*V*r := by
    rw [show 1/A-2 = (-2*(A-1/2))/A by field_simp [ap.ne']; ring,
      abs_div,abs_of_pos ap,abs_mul,show |(-2:ℝ)| = 2 by norm_num,div_le_iff₀ ap]
    have b := mul_le_mul_of_nonneg_left jet.speed.1 (show 0 ≤ 16*V*r by positivity)
    have er : |A-1/2| ≤ V*r := jet.fast
    nlinarith only [b,er]
  have h : |u-foldParabola z| ≤ V*r := jet.height
  have vb : |v| ≤ V := by
    change |(u-foldParabola z)/r| ≤ V
    rw [abs_div,abs_of_pos rp,div_le_iff₀ rp]
    exact h
  have mb : |m| ≤ valueModelBudget U M t := by
    unfold m
    rw [abs_mul,outward_abs,one_mul]
    exact value_polynomial_bound mp data.coeff hl hz
  have zs : z^2 ≤ t^2 := by nlinarith only [mul_le_mul hz.2 hz.2 hz.1 tp]
  have eb : |e| ≤ (M+2*M*t^2)*(V*r) := by
    have b : |J.1 5-2*J.1 1*z^2| ≤ M+2*M*t^2 := by
      apply (abs_sub ..).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg (sq_nonneg z)]
      apply add_le_add (data.coeff 5)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (data.coeff 1) (by norm_num)) zs (sq_nonneg z) (by positivity)
    unfold e
    rw [abs_mul,abs_mul,outward_abs,one_mul]
    exact mul_le_mul b h (abs_nonneg _) (by positivity)
  have fb : |F/r^3| ≤ M*q^4*r := by
    rw [abs_div,abs_of_pos (pow_pos rp _),div_le_iff₀ (pow_pos rp _)]
    exact f.trans_eq (by ring)
  have gb : |G/r^2| ≤ M*q^3*r := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos rp),div_le_iff₀ (sq_pos_of_pos rp)]
    exact g.trans_eq (by ring)
  have vb' : |2*z*v| ≤ 2*t*V := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),abs_of_nonneg hz.1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hz.2 (by norm_num)) vb (abs_nonneg _) (by positivity)
  have first : |(1/A-2)*(2*z*v+m)| ≤ (16*V*r)*(2*t*V+valueModelBudget U M t) := by
    rw [abs_mul]
    exact mul_le_mul diffden ((abs_add_le ..).trans (add_le_add vb' mb)) (abs_nonneg _) (by positivity)
  have rest : |e+outward w*(G/r^2)-2*z*(F/r^3)| ≤
      (M+2*M*t^2)*(V*r)+M*q^3*r+2*t*(M*q^4*r) := by
    apply (abs_sub ..).trans
    apply add_le_add
    · have b : |outward w*(G/r^2)| ≤ M*q^3*r := by
        rw [abs_mul,outward_abs,one_mul]
        exact gb
      exact (abs_add_le ..).trans (add_le_add eb b)
    · rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg hz.1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hz.2 (by norm_num)) fb (abs_nonneg _) (by positivity)
  have second : |(e+outward w*(G/r^2)-2*z*(F/r^3))/A| ≤
      8*((M+2*M*t^2)*(V*r)+M*q^3*r+2*t*(M*q^4*r)) := by
    rw [div_eq_mul_one_div,abs_mul,abs_of_pos (one_div_pos.mpr ap)]
    exact (mul_le_mul rest den (one_div_pos.mpr ap).le (by positivity)).trans_eq (by ring)
  rw [actual_value_forcing_algebra rp (z,L) ap]
  change |(1/A-2)*(2*z*v+m)+(e+outward w*G/r^2-2*z*F/r^3)/A| ≤ _
  rw [show e+outward w*G/r^2-2*z*F/r^3 = e+outward w*(G/r^2)-2*z*(F/r^3) by ring]
  apply (abs_add_le ..).trans
  refine (add_le_add first second).trans_eq ?_
  unfold valueLocalBudget
  change _ = (16*V*(2*t*V+valueModelBudget U M t)+8*((M+2*M*t^2)*V+M*q^3+2*t*M*q^4))*r
  ring

end
end RKPilot.SmallStep.CompactFold.FlowLimit
