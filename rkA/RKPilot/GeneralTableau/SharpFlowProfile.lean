module
public import RKPilot.GeneralTableau.SharpDisplacementInterface

/-! The first radius jet of the *actual* selected flow graph on the
response window. Obtain it on the expanding spatial interval by inward
variation of constants, rather than expanding a polynomial surrogate
or extrapolating a fixed-window bound. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set MeasureTheory Physical FlowLimit CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
noncomputable section

theorem polynomial_power_majorant (p : Polynomial ℝ) :
    ∃ A ≥ (0:ℝ), ∃ n : ℕ, ∀ x ≥ (1:ℝ), |p.eval x| ≤ A*x^n := by
  induction p using Polynomial.induction_on' with
  | monomial n c =>
    exact ⟨|c|,abs_nonneg _,n,fun x hx => by
      rw [Polynomial.eval_monomial,abs_mul,abs_of_nonneg (pow_nonneg (zero_le_one.trans hx) _)]⟩
  | add p q hp hq =>
    obtain ⟨A,A0,n,hp⟩ := hp
    obtain ⟨B,B0,m,hq⟩ := hq
    refine ⟨A+B,add_nonneg A0 B0,max n m,fun x hx => ?_⟩
    rw [Polynomial.eval_add]
    have u := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_left n m)) A0
    have v := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_right n m)) B0
    exact ((abs_add_le ..).trans (add_le_add ((hp x hx).trans u) ((hq x hx).trans v))).trans_eq (by ring)

/-- Choice of power majorant is made using only the uniform budgets;
in particular it is independent of the selected graph, L, r and h. -/
theorem value_global_power_majorant (U : Uniform) (d K C M a : ℝ) :
    ∃ A ≥ (0:ℝ), ∃ n : ℕ, ∀ z ≥ (0:ℝ),
      valueGlobalBudget U d K C M a (1+z) ≤ A*(1+z)^n := by
  let t : Polynomial ℝ := Polynomial.X
  let Q := Polynomial.C (2*(1+K))*t^2+Polynomial.C (tubeBudget U)+
    Polynomial.C (detuningWidth U)+t+1
  let V := Polynomial.C 103*(Polynomial.C K*Q^3+Polynomial.C C*t+1)
  let q := Q+V+t^2+1
  let P := Polynomial.C (detuningWidth U)+Polynomial.C M*(2*t^2+2)+
    2*t^2*Polynomial.C M*(2*t^2+2+Polynomial.C (detuningWidth U))
  let A := 16*V*(2*t*V+P)+8*((Polynomial.C M+2*Polynomial.C M*t^2)*V+
    Polynomial.C M*q^3+2*t*Polynomial.C M*q^4)
  let B := Polynomial.C (8*valueSlowBudget U d M)+2*t+4*t*(Polynomial.C d+t^2+1)+2*P
  let p := A+B*(q*Polynomial.C (1/a))^4
  have eq (z : ℝ) : p.eval z = valueGlobalBudget U d K C M a z := by
    have hP : P.eval z = valueModelBudget U M z := by
      simp [P,t,valueModelBudget]
      left; ring
    simp [p,A,B,q,V,Q,t,hP,valueGlobalBudget,valueLocalBudget,valueCoarseBudget,
      valueScale,windowJetBudget,coreError,coreScale,div_eq_mul_inv]
  obtain ⟨A₀,A00,n,h⟩ := polynomial_power_majorant p
  refine ⟨A₀,A00,n,fun z hz => ?_⟩
  have b := h (1+z) (by linarith)
  rw [eq] at b
  exact (le_abs_self _).trans b

def radiusGraphJet {ρ : Radii} (J : Data ρ) (w : Wing) (z : ℝ) : ℝ :=
  outward w*((J.1 0+J.1 1)*z^3+2*Fold.theta J.1 (center J)*z)

def radiusGraphJetSlope {ρ : Radii} (J : Data ρ) (w : Wing) (z : ℝ) : ℝ :=
  outward w*(3*(J.1 0+J.1 1)*z^2+2*Fold.theta J.1 (center J))

theorem radius_graph_model_eq {ρ : Radii} (J : Data ρ) (w : Wing) (r z : ℝ) :
    Fold.graph J.1 (center J) r (outward w*z) =
      foldParabola z+r*radiusGraphJet J w z := by
  unfold Fold.graph foldParabola radiusGraphJet
  cases w <;> simp only [outward] <;> ring

theorem radius_graph_variation {ρ : Radii} (J : Data ρ) (w : Wing) (z : ℝ)
    (hD : J.1 3+2 ≠ 0) :
    HasDerivAt (radiusGraphJet J w)
      (4*z*radiusGraphJet J w z+modelValueForcing J w (center J) z) z := by
  have d : HasDerivAt (radiusGraphJet J w) (radiusGraphJetSlope J w z) z := by
    unfold radiusGraphJet radiusGraphJetSlope
    convert ((((hasDerivAt_id' z).pow 3).const_mul (J.1 0+J.1 1)).add
      ((hasDerivAt_id' z).const_mul (2*Fold.theta J.1 (center J)))).const_mul (outward w) using 1
    ring
  have e : radiusGraphJetSlope J w z =
      4*z*radiusGraphJet J w z+modelValueForcing J w (center J) z := by
    unfold radiusGraphJetSlope radiusGraphJet modelValueForcing valuePolynomial foldParabola
    rw [Fold.center_compatibility J hD]
    unfold Fold.theta
    ring
  exact e ▸ d

theorem model_forcing_detuning {ρ : Radii} {J : Data ρ} {w : Wing} {r CW M L z : ℝ}
    (_rp : 0 < r) (_CW0 : 0 ≤ CW) (M0 : 0 ≤ M) (D : |J.1 3| ≤ M)
    (window : |L-center J| ≤ CW*r) (z0 : 0 ≤ z) :
    |modelValueForcing J w L z-modelValueForcing J w (center J) z| ≤
      2*CW*(1+2*M)*r*(1+z)^2 := by
  have e : modelValueForcing J w L z-modelValueForcing J w (center J) z =
      -2*outward w*(1+2*J.1 3*z^2)*(L-center J) := by
    unfold modelValueForcing valuePolynomial; ring
  rw [e,abs_mul,abs_mul,abs_mul,show |(-2:ℝ)|=2 by norm_num,outward_abs,mul_one]
  have u : |1+2*J.1 3*z^2| ≤ (1+2*M)*(1+z)^2 := by
    have b := abs_add_le 1 (2*J.1 3*z^2)
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg z),show |(1:ℝ)|=1 by norm_num,
      show |(2:ℝ)|=2 by norm_num] at b
    have g := mul_le_mul_of_nonneg_right D (sq_nonneg z)
    nlinarith only [b,g,z0,sq_nonneg z,mul_nonneg M0 z0,M0]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ)≤2)) window
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem gaussian_suffix_integral {a t Z : ℝ} (ap : 0 < a) (t0 : 0 ≤ t) (ts : t ≤ Z) (p : ℕ) :
    (∫ z in t..Z,Real.exp (-a*(z^2-t^2))*(1+z)^p) ≤ gaussianBudget a p*(1+t)^p := by
  let C := gaussianBudget a p*(1+t)^p
  have C0 : 0 ≤ C := by have := (gaussianBudget_pos ap p).le; unfold C; positivity
  let q := fun z : ℝ => 1/(1+z-t)^2
  have cq : ContinuousOn q (Icc t Z) := by
    unfold q
    exact continuousOn_const.div (by fun_prop) (fun z hz => by
      have a : 0 < 1+z-t := by linarith only [hz.1]
      positivity)
  have ci : IntervalIntegrable q volume t Z := (show ContinuousOn q (uIcc t Z) by rwa [uIcc_of_le ts]).intervalIntegrable
  have f (z : ℝ) (hz : z ∈ Icc t Z) :
      Real.exp (-a*(z^2-t^2))*(1+z)^p ≤ C*q z := by
    let x := z-t
    have x0 : 0 ≤ x := sub_nonneg.mpr hz.1
    have z0 := t0.trans hz.1
    have pz : 1+z ≤ (1+t)*(1+x) := by
      dsimp [x]; nlinarith only [mul_nonneg t0 x0]
    have e : Real.exp (-a*(z^2-t^2)) ≤ Real.exp (-a*x^2) := by
      apply Real.exp_le_exp.mpr
      have b : x^2 ≤ z^2-t^2 := by dsimp [x]; nlinarith only [mul_nonneg t0 x0]
      exact mul_le_mul_of_nonpos_left b (by linarith)
    calc
      _ ≤ Real.exp (-a*x^2)*((1+t)*(1+x))^p :=
        mul_le_mul e (pow_le_pow_left₀ (by positivity) pz p) (by positivity) (by positivity)
      _ = (1+t)^p*(Real.exp (-a*x^2)*(1+x)^p) := by rw [mul_pow]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (gaussian_poly_bound ap x0 p)
        (by positivity : 0 ≤ (1+t)^p)).trans_eq (by dsimp [x,C,q]; ring)
  have F : Continuous (fun z : ℝ => Real.exp (-a*(z^2-t^2))*(1+z)^p) := by fun_prop
  have b := intervalIntegral.integral_mono_on ts (F.intervalIntegrable t Z) (ci.const_mul C) f
  rw [intervalIntegral.integral_const_mul] at b
  have deriv (z : ℝ) (hz : z ∈ uIcc t Z) : HasDerivAt (fun x : ℝ => -1/(1+x-t)) (q z) z := by
    rw [uIcc_of_le ts] at hz
    have p : 0 < 1+z-t := by linarith only [hz.1]
    have d := (hasDerivAt_const z (-1:ℝ)).div
      ((((hasDerivAt_id' z).const_add 1).sub_const t)) p.ne'
    convert d using 1
    unfold q; simp
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt deriv ci
  have qle : (∫ z in t..Z,q z) ≤ 1 := by
    rw [i,show 1+t-t=1 by ring,div_one,sub_neg_eq_add]
    have p : 0 < 1+Z-t := by linarith
    have n : -1/(1+Z-t) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) p.le
    linarith only [n]
  exact (b.trans (mul_le_mul_of_nonneg_left qle C0)).trans_eq (by simp [C])

/-- General inward estimate for the first-radius graph error, with a
polynomially growing finite terminal value. Only the radius is used
when absorbing the Gaussian; the step size does not enter. -/
theorem inward_polynomial_error {r b Z C T : ℝ} {p : ℕ} {d e : ℝ → ℝ}
    (rp : 0 < r) (bp : 0 < b) (Zp : b/r ≤ Z) (C0 : 0 ≤ C) (T0 : 0 ≤ T)
    (ec : ContinuousOn e (Icc 0 Z))
    (err : ∀ z ∈ Icc 0 Z, |e z| ≤ C*r*(1+z)^p)
    (term : |d Z| ≤ T/r^5)
    (law : ∀ t ∈ Icc 0 Z,
      d t = Real.exp (-2*(Z^2-t^2))*d Z-
        ∫ z in t..Z,Real.exp (-2*(z^2-t^2))*e z) :
    ∀ t ∈ Icc 0 Z,
      |d t| ≤ (C*gaussianBudget 2 p+T*(4/b^2+2/((2/3)*b^2))^3)*r*(1+t)^(max p 6) := by
  intro t ht
  have t1 : 1 ≤ 1+t := by linarith only [ht.1]
  have ep : 0 < (2/3:ℝ) := by norm_num
  have E := localized_terminal_poly ep rp bp ht.1 ht.2 Zp
  have pow := pow_le_pow_left₀ (Real.exp_pos _).le E 3
  have id : Real.exp (-2*(Z^2-t^2)) = (Real.exp (-(2/3:ℝ)*(Z^2-t^2)))^3 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have terminal : |Real.exp (-2*(Z^2-t^2))*d Z| ≤
      T*(4/b^2+2/((2/3)*b^2))^3*r*(1+t)^6 := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _),id]
    exact (mul_le_mul pow term (abs_nonneg _) (by positivity)).trans_eq (by field_simp [rp.ne'])
  let G := fun z : ℝ => Real.exp (-2*(z^2-t^2))
  have gc : Continuous G := by unfold G; fun_prop
  have sub : Icc t Z ⊆ Icc 0 Z := Icc_subset_Icc ht.1 le_rfl
  have ec' := ec.mono sub
  have i : IntervalIntegrable (fun z => |G z*e z|) volume t Z := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.2]
    exact (gc.continuousOn.mul ec').abs
  have gcont : Continuous (fun z : ℝ => C*r*(G z*(1+z)^p)) := by dsimp [G]; fun_prop
  have bound : |∫ z in t..Z,G z*e z| ≤ C*gaussianBudget 2 p*r*(1+t)^p := by
    have h := intervalIntegral.integral_mono_on (μ := volume) ht.2 i (gcont.intervalIntegrable t Z)
      (fun z hz => by rw [abs_mul,abs_of_pos (Real.exp_pos _)]; exact
        (mul_le_mul_of_nonneg_left (err z (sub hz)) (Real.exp_pos _).le).trans_eq (by unfold G; ring))
    rw [intervalIntegral.integral_const_mul] at h
    have g := gaussian_suffix_integral (by norm_num : 0 < (2:ℝ)) ht.1 ht.2 p
    exact ((intervalIntegral.abs_integral_le_integral_abs ht.2).trans (h.trans
      (mul_le_mul_of_nonneg_left g (mul_nonneg C0 rp.le)))).trans_eq (by ring)
  rw [law t ht]
  change |Real.exp (-2*(Z^2-t^2))*d Z-(∫ z in t..Z,G z*e z)| ≤ _
  have e0 : 0 ≤ C*gaussianBudget 2 p*r := by have := (gaussianBudget_pos (by norm_num : 0 < (2:ℝ)) p).le; positivity
  have e1 : 0 ≤ T*(4/b^2+2/((2/3)*b^2))^3*r := by positivity
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (le_max_left p 6)) e0
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (le_max_right p 6)) e1
  exact (abs_sub ..).trans (by nlinarith only [terminal,bound,a,b])

theorem radius_graph_size {ρ : Radii} {J : Data ρ} {U : Uniform} {w : Wing} {M z : ℝ}
    (M0 : 0 ≤ M) (coeff : ∀ i, |J.1 i| ≤ M)
    (hc : center J ∈ Icc U.Llo U.Lhi) (z0 : 0 ≤ z) :
    |radiusGraphJet J w z| ≤ M*(6+detuningWidth U)*(1+z)^3 := by
  let F3 := J.1 0+J.1 1
  let G2 := J.1 4+J.1 5
  let wL := detuningWidth U
  have f : |F3| ≤ 2*M := (abs_add_le ..).trans (by linarith only [coeff 0,coeff 1])
  have g : |G2| ≤ 2*M := (abs_add_le ..).trans (by linarith only [coeff 4,coeff 5])
  have hL := detuning_le_width hc
  have w0 : 0 ≤ wL := detuningWidth_nonneg U
  have t : |2*Fold.theta J.1 (center J)| ≤ M*(4+wL) := by
    have eq : 2*Fold.theta J.1 (center J) =
        J.1 2-J.1 1/2+J.1 3*center J+(3*F3-2*G2)/4 := by unfold Fold.theta F3 G2; ring
    rw [eq]
    have p := abs_sub (J.1 2) (J.1 1/2)
    rw [abs_div,show |(2:ℝ)|=2 by norm_num] at p
    have h := mul_le_mul (coeff 3) hL (abs_nonneg _) M0
    have e := abs_sub (3*F3) (2*G2)
    rw [abs_mul,abs_mul,show |(3:ℝ)|=3 by norm_num,show |(2:ℝ)|=2 by norm_num] at e
    have b := (abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add p (show |J.1 3*center J| ≤ M*wL by rw [abs_mul]; exact h)))
      (show |(3*F3-2*G2)/4| ≤ (5/2)*M by
        rw [abs_div,show |(4:ℝ)|=4 by norm_num]; linarith only [e,f,g]))
    exact b.trans (by nlinarith only [coeff 2,coeff 1])
  unfold radiusGraphJet
  rw [abs_mul,outward_abs,one_mul]
  have z1 : 1 ≤ 1+z := by linarith
  have p : z^3 ≤ (1+z)^3 := pow_le_pow_left₀ z0 (by linarith) 3
  have v : z ≤ (1+z)^3 := by
    have e := pow_le_pow_right₀ z1 (show 1 ≤ 3 by decide)
    rw [pow_one] at e
    linarith only [e]
  have a := mul_le_mul f p (by positivity) (by positivity)
  have b := mul_le_mul t v z0 (by positivity)
  have x := abs_add_le (F3*z^3) (2*Fold.theta J.1 (center J)*z)
  rw [abs_mul,abs_mul,abs_of_nonneg z0,abs_of_nonneg (pow_nonneg z0 3)] at x
  exact x.trans (by nlinarith only [a,b])

/-- A uniform source-error bound for the first radius jet, derived
from the original value-field comparison and the genuine response
window (where the detuning can be frozen to its center at this order). -/
theorem actual_first_forcing_error {ρ : Radii} {n : ℕ} {J : Data ρ} {T : Table n}
    {U : Uniform} {φ : ℝ → ℝ} {d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c : ℝ}
    {Y : Wing → Plane → ℝ} {a' M A CW L : ℝ} {p : ℕ}
    (pair : TransverseMatchingPair T J φ U d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c Y)
    (data : ValueDataBounds J a' M) (ap : 0 < a) (ap' : 0 < a')
    (rp : 0 < r) (r1 : r ≤ 1) (Z1 : 1 ≤ U.δ/(2*r))
    (dp : 0 ≤ d) (K0 : 0 ≤ K) (C0 : 0 ≤ C) (M0 : 0 ≤ M) (A0 : 0 ≤ A) (CW0 : 0 ≤ CW)
    (majorant : ∀ z ≥ 0, valueGlobalBudget U d K C M (min a a') (1+z) ≤ A*(1+z)^p)
    (hl : L ∈ Icc U.Llo U.Lhi) (window : |L-center J| ≤ CW*r)
    (w : Wing) (z : ℝ) (hz : z ∈ innerInterval U r) :
    |valueForcing J w r (Y w) (z,L)-modelValueForcing J w (center J) z| ≤
      (A+2*CW*(1+2*M))*r*(1+z)^(max p 2) := by
  have e := actual_global_value_error pair data ap ap' rp r1 Z1 dp K0 C0 M0 w hl hz
  unfold valueErrorDensity at e
  rw [← mul_sub,abs_mul,abs_of_pos (show 0 < modelKernel z from Real.exp_pos _)] at e
  have v : |valueForcing J w r (Y w) (z,L)-modelValueForcing J w L z| ≤ r*valueGlobalBudget U d K C M (min a a') (1+z) := by
    apply le_of_mul_le_mul_left _ (show 0 < modelKernel z from Real.exp_pos _)
    exact e.trans_eq (by ring)
  have b := v.trans (mul_le_mul_of_nonneg_left (majorant z hz.1) rp.le)
  have l := model_forcing_detuning (w := w) rp CW0 M0 (data.coeff 3) window hz.1
  have z1 : 1 ≤ 1+z := by linarith only [hz.1]
  have f := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ z1 (le_max_left p 2)) (show 0 ≤ A*r by positivity)
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ z1 (le_max_right p 2))
    (show 0 ≤ 2*CW*(1+2*M)*r by positivity)
  exact (abs_sub_le _ _ _).trans (by nlinarith only [b,l,f,g])

/-- First-jet comparison on the entire actual continuous wing. Both
the height and its spatial slope are compared with the first fold
polynomial at L0. The radius and step are independent: this theorem
has no step smallness hypothesis at all. -/
theorem actual_flow_first_radius_jet {ρ : Radii} {n : ℕ} {G : Set (Data ρ)} {J : Data ρ} {T : Table n}
    {U : Uniform} {φ : ℝ → ℝ} {d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c : ℝ}
    {Y : Wing → Plane → ℝ} {a' M A CW L : ℝ} {p : ℕ}
    (hn : normalized G) (hj : J ∈ G) (valid : U.valid)
    (pair : TransverseMatchingPair T J φ U d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c Y)
    (data : ValueDataBounds J a' M) (ap : 0 < a) (ap' : 0 < a')
    (rp : 0 < r) (r1 : r ≤ 1) (Z1 : 1 ≤ U.δ/(2*r))
    (dp : 0 ≤ d) (K0 : 0 ≤ K) (C0 : 0 ≤ C) (M0 : 0 ≤ M) (A0 : 0 ≤ A) (CW0 : 0 ≤ CW)
    (majorant : ∀ z ≥ 0, valueGlobalBudget U d K C M (min a a') (1+z) ≤ A*(1+z)^p)
    (domain : ∀ w, ∀ v ∈ innerDomain U r, coords (innerPoint w r (Y w) v) (r^2) (r^2*v.2) ∈ disc ρ)
    (hl : L ∈ Icc U.Llo U.Lhi) (hc : center J ∈ Icc U.Llo U.Lhi) (window : |L-center J| ≤ CW*r)
    (w : Wing) :
    let b := U.δ/2
    let G₁ := A+2*CW*(1+2*M)
    let G₂ := d+b^2+1+M*(6+detuningWidth U)*(1+b)^3
    let q := max p 2
    let P := max q 6
    let D := G₁*gaussianBudget 2 q+G₂*(4/b^2+2/((2/3)*b^2))^3
    ∀ z ∈ innerInterval U r,
      |scaledReading r (Y w) L z-(foldParabola z+r*radiusGraphJet J w z)| ≤ D*r^2*(1+z)^P ∧
      |spatialSlope J w r L (scaledReading r (Y w) L) z-(2*z+r*radiusGraphJetSlope J w z)| ≤
        (4*D+G₁)*r^2*(1+z)^(P+1) := by
  dsimp only
  let b := U.δ/2
  let Z := b/r
  let q := max p 2
  let P := max q 6
  let C₁ := A+2*CW*(1+2*M)
  let C₂ := d+b^2+1+M*(6+detuningWidth U)*(1+b)^3
  let D := C₁*gaussianBudget 2 q+C₂*(4/b^2+2/((2/3)*b^2))^3
  let g := pair.actual.selected.wings w
  let Uv := fun z => valueColumn r (Y w) (z,L)
  let v := radiusGraphJet J w
  let W := fun z => Uv z-v z
  let f := fun z => valueForcing J w r (Y w) (z,L)
  let f₀ := modelValueForcing J w (center J)
  let e := fun z => f z-f₀ z
  let G := modelKernel
  have bp : 0 < b := half_pos valid.1
  have Zp : 0 < Z := div_pos bp rp
  have eqZ : Z = U.δ/(2*r) := by unfold Z b; ring
  have C10 : 0 ≤ C₁ := by unfold C₁; positivity
  have C20 : 0 ≤ C₂ := by unfold C₂; have := detuningWidth_nonneg U; positivity
  obtain ⟨D₀,D₀p,Dmin⟩ := hn.2.2.1
  have hD : J.1 3+2 ≠ 0 := (D₀p.trans_le (Dmin J hj)).ne'
  have co := actual_value_continuity hn hj g rp (domain w) hl
  have fc : ContinuousOn f (Icc 0 Z) := by rw [eqZ]; exact co.2
  have f0c : Continuous f₀ := by unfold f₀ modelValueForcing valuePolynomial foldParabola; fun_prop
  have ec : ContinuousOn e (Icc 0 Z) := fc.sub f0c.continuousOn
  have gc : Continuous G := by unfold G modelKernel; fun_prop
  have zerr (z : ℝ) (hz : z ∈ Icc 0 Z) : |e z| ≤ C₁*r*(1+z)^q := by
    have h : z ∈ innerInterval U r := by unfold innerInterval; rwa [← eqZ]
    exact actual_first_forcing_error pair data ap ap' rp r1 Z1 dp K0 C0 M0 A0 CW0 majorant hl window w z h
  have endU : |Uv Z| ≤ (d+b^2+1)/r^5 := by
    have e := value_column_coarse_bound (Y := Y w) (d := d) rp r1 (z := Z) (t := Z)
      ⟨Zp.le,le_rfl⟩ (actual_physical_height_bound g (p := (Z,L)) ⟨by rw [← eqZ]; exact ⟨Zp.le,le_rfl⟩,hl⟩ dp)
    change |Uv Z| ≤ (d+Z^2+1)/r^3 at e
    have id : (d+Z^2+1)/r^3 = (d*r^2+b^2+r^2)/r^5 := by unfold Z; field_simp [rp.ne']
    rw [id] at e
    apply e.trans
    have b := mul_le_mul r1 r1 rp.le zero_le_one
    exact div_le_div_of_nonneg_right (by nlinarith only [b,mul_le_mul_of_nonneg_left b dp]) (pow_nonneg rp.le 5)
  have endV : |v Z| ≤ M*(6+detuningWidth U)*(1+b)^3/r^5 := by
    have a := radius_graph_size (w := w) M0 data.coeff hc Zp.le
    have e : (1+Z)^3 ≤ (1+b)^3/r^5 := by
      have id : (1+Z)^3 = (r+b)^3/r^3 := by unfold Z; field_simp [rp.ne']
      rw [id]
      have p := pow_le_pow_left₀ (show 0 ≤ r+b by positivity) (show r+b ≤ 1+b by linarith) 3
      have r5 : r^5 ≤ r^3 := pow_le_pow_of_le_one rp.le r1 (by decide)
      exact (div_le_div_of_nonneg_right p (pow_nonneg rp.le 3)).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos rp 5) r5)
    exact a.trans ((mul_le_mul_of_nonneg_left e (by have := detuningWidth_nonneg U; positivity : 0 ≤ M*(6+detuningWidth U))).trans_eq (by ring))
  have endW : |W Z| ≤ C₂/r^5 := by
    unfold W C₂
    exact ((abs_sub ..).trans (add_le_add endU endV)).trans_eq (by ring)
  have law (t : ℝ) (ht : t ∈ Icc 0 Z) :
      W t = Real.exp (-2*(Z^2-t^2))*W Z-∫ z in t..Z,Real.exp (-2*(z^2-t^2))*e z := by
    have ht' : t ∈ Icc 0 (U.δ/(2*r)) := by rwa [← eqZ]
    have hZ' : Z ∈ Icc 0 (U.δ/(2*r)) := ⟨Zp.le,le_of_eq eqZ⟩
    have g₀ := actual_value_green hn hj valid g rp (domain w) hl ht'
    have g₁ := actual_value_green hn hj valid g rp (domain w) hl hZ'
    change Uv 0 = G t*Uv t-(∫ z in 0..t,G z*f z) at g₀
    change Uv 0 = G Z*Uv Z-(∫ z in 0..Z,G z*f z) at g₁
    have incl : Icc t Z ⊆ Icc 0 Z := Icc_subset_Icc ht.1 le_rfl
    have fi₀ : IntervalIntegrable (fun z => G z*f z) volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact (gc.continuousOn.mul fc).mono (Icc_subset_Icc le_rfl ht.2)
    have fi₁ : IntervalIntegrable (fun z => G z*f z) volume t Z := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.2]
      exact (gc.continuousOn.mul fc).mono incl
    have add := intervalIntegral.integral_add_adjacent_intervals fi₀ fi₁
    have S : G t*Uv t = G Z*Uv Z-(∫ z in t..Z,G z*f z) := by linarith only [g₀,g₁,add]
    have modelD (x : ℝ) :
        HasDerivAt (fun z => G z*v z) (G x*f₀ x) x := by
      have d : HasDerivAt G (G x*(-4*x)) x := by
        unfold G modelKernel
        convert (((hasDerivAt_id' x).pow 2).const_mul (-2)).exp using 1
        simp only [Pi.pow_apply]
        ring
      have e := d.mul (radius_graph_variation J w x hD)
      change HasDerivAt (fun z => G z*v z) (G x*(-4*x)*v x+G x*(4*x*v x+f₀ x)) x at e
      convert e using 1
      ring
    have m := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => modelD x)
      ((gc.mul f0c).intervalIntegrable t Z)
    have id : G t*W t = G Z*W Z-(∫ z in t..Z,G z*e z) := by
      unfold W e
      simp_rw [mul_sub]
      have fi : IntervalIntegrable (fun z => G z*f₀ z) volume t Z := (gc.mul f0c).intervalIntegrable t Z
      rw [intervalIntegral.integral_sub fi₁ fi]
      linarith only [S,m]
    have Gp : 0 < G t := Real.exp_pos _
    have ker (z : ℝ) : G z/G t = Real.exp (-2*(z^2-t^2)) := by
      unfold G modelKernel
      rw [← Real.exp_sub]; congr 1; ring
    calc
      W t = (G Z*W Z-(∫ z in t..Z,G z*e z))/G t := (eq_div_iff Gp.ne').mpr (by linarith only [id])
      _ = _ := by
        rw [sub_div,show (G Z*W Z)/G t = (G Z/G t)*W Z by ring,ker Z,← intervalIntegral.integral_div]
        simp_rw [show ∀ z : ℝ,(G z*e z)/G t = (G z/G t)*e z by intro z; ring,ker]
  have estimate := inward_polynomial_error rp bp (show b/r ≤ Z by rfl) C10 C20 ec zerr endW law
  intro z hz
  have ht : z ∈ Icc 0 Z := by rw [eqZ]; exact hz
  have est : |W z| ≤ D*r*(1+z)^P := estimate z ht
  have heq : scaledReading r (Y w) L z-(foldParabola z+r*v z) = r*W z := by
    unfold W Uv valueColumn scaledReading
    field_simp [rp.ne']; ring
  have value : |scaledReading r (Y w) L z-(foldParabola z+r*v z)| ≤ D*r^2*(1+z)^P := by
    rw [heq,abs_mul,abs_of_pos rp]
    exact (mul_le_mul_of_nonneg_left est rp.le).trans_eq (by ring)
  have slopeEq : spatialSlope J w r L (scaledReading r (Y w) L) z-(2*z+r*radiusGraphJetSlope J w z) =
      r*(4*z*W z+e z) := by
    have vId : radiusGraphJetSlope J w z = 4*z*v z+f₀ z := by
      unfold radiusGraphJetSlope v f₀ radiusGraphJet modelValueForcing valuePolynomial foldParabola
      rw [Fold.center_compatibility J hD]
      unfold Fold.theta; ring
    rw [vId,spatialSlope,scaled_flow_rates J rp w (Y w) L z]
    unfold W e f Uv valueForcing
    field_simp [rp.ne']; ring
  have slope : |spatialSlope J w r L (scaledReading r (Y w) L) z-(2*z+r*radiusGraphJetSlope J w z)| ≤
      (4*D+C₁)*r^2*(1+z)^(P+1) := by
    have zp : 0 ≤ z := hz.1
    have z1 : 1 ≤ 1+z := by linarith
    have D0 : 0 ≤ D := by unfold D; have := (gaussianBudget_pos (by norm_num : 0 < (2:ℝ)) q).le; positivity
    have b := zerr z ht
    have h := abs_add_le (4*z*W z) (e z)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*z)] at h
    have e1 := mul_le_mul_of_nonneg_left est (show 0 ≤ 4*z by positivity)
    have grow := pow_le_pow_right₀ z1 (show q ≤ P+1 by dsimp [P]; omega)
    have a := mul_le_mul_of_nonneg_left grow (mul_nonneg C10 rp.le)
    rw [slopeEq,abs_mul,abs_of_pos rp]
    have bound : |4*z*W z+e z| ≤ (4*D+C₁)*r*(1+z)^(P+1) := by
      rw [pow_succ]
      rw [pow_succ] at a
      nlinarith only [h,e1,b,a,mul_nonneg (show 0 ≤ 4*D*r by positivity) (show 0 ≤ (1+z)^P by positivity)]
    exact (mul_le_mul_of_nonneg_left bound rp.le).trans_eq (by ring)
  exact ⟨value,slope⟩

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
