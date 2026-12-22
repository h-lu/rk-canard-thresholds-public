module
public import RKPilot.GeneralTableau.SharpWeights

/-! Quantitative value quadrature for the two even modes used in
Theorem A. The test is evaluated at a chosen point of each genuine
cell, so either common endpoint is allowed. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Finset MeasureTheory FlowLimit Filter
noncomputable section

def evenTest (u v z : ℝ) : ℝ := u+v*z^2

def testDensity (u v z : ℝ) : ℝ := Real.exp (-2*z^2)*evenTest u v z

theorem test_size {u v z s : ℝ} (z0 : 0 ≤ z) (zs : z ≤ s) :
    |evenTest u v z| ≤ (|u|+|v|)*(1+s)^2 := by
  have s0 := z0.trans zs
  have zp := pow_le_pow_left₀ z0 (show z ≤ 1+s by linarith) 2
  have p : 1 ≤ (1+s)^2 := by nlinarith only [s0,sq_nonneg s]
  unfold evenTest
  have h := abs_add_le u (v*z^2)
  rw [abs_mul,abs_of_nonneg (sq_nonneg z)] at h
  nlinarith only [h,mul_le_mul_of_nonneg_left zp (abs_nonneg v),mul_le_mul_of_nonneg_left p (abs_nonneg u)]

theorem test_change {u v t x s : ℝ} (t0 : 0 ≤ t) (tx : t ≤ x) (xs : x ≤ s) :
    |evenTest u v x-evenTest u v t| ≤ 2*(|u|+|v|)*(1+s)*(x-t) := by
  have e : evenTest u v x-evenTest u v t = v*((x+t)*(x-t)) := by unfold evenTest; ring
  rw [e,abs_mul,abs_mul,abs_of_nonneg (by linarith only [t0,tx] : 0 ≤ x+t),abs_of_nonneg (sub_nonneg.mpr tx)]
  rw [← mul_assoc]
  have m := mul_le_mul (show |v| ≤ |u|+|v| by linarith only [abs_nonneg u])
    (show x+t ≤ 2*(1+s) by linarith only [tx,xs]) (by linarith only [tx,t0]) (by positivity)
  exact (mul_le_mul_of_nonneg_right m (sub_nonneg.mpr tx)).trans_eq (by ring)

theorem testDensity_hasDerivAt (u v z : ℝ) :
    HasDerivAt (testDensity u v)
      (Real.exp (-2*z^2)*(2*v*z-4*z*evenTest u v z)) z := by
  unfold testDensity evenTest
  convert (((((hasDerivAt_id' z).pow 2).const_mul (-2)).exp).mul
    ((((hasDerivAt_id' z).pow 2).const_mul v).const_add u)) using 1
  simp only [Pi.pow_apply]
  ring

theorem density_derivative_bound {u v x t s : ℝ} (t0 : 0 ≤ t) (tx : t ≤ x) (xs : x ≤ s) :
    |Real.exp (-2*x^2)*(2*v*x-4*x*evenTest u v x)| ≤
      6*(|u|+|v|)*(1+s)^3*Real.exp (-2*t^2) := by
  have x0 := t0.trans tx
  have s0 := x0.trans xs
  have e : Real.exp (-2*x^2) ≤ Real.exp (-2*t^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [pow_le_pow_left₀ t0 tx 2]
  have one : s ≤ 1+s := by linarith
  have p : |2*v*x| ≤ 2*(|u|+|v|)*(1+s)^3 := by
    rw [abs_mul,abs_mul,abs_of_nonneg x0,show |(2:ℝ)| = 2 by norm_num]
    have q : x ≤ (1+s)^3 := xs.trans (one.trans (by
      have b := pow_le_pow_right₀ (show 1 ≤ 1+s by linarith) (show 1 ≤ 3 by decide)
      simpa only [pow_one] using b))
    have h := mul_le_mul (show |v| ≤ |u|+|v| by linarith only [abs_nonneg u]) q x0 (by positivity)
    linarith only [h]
  have q : |4*x*evenTest u v x| ≤ 4*(|u|+|v|)*(1+s)^3 := by
    rw [abs_mul,abs_mul,show |(4:ℝ)| = 4 by norm_num,abs_of_nonneg x0]
    have h := mul_le_mul (show 4*x ≤ 4*(1+s) by linarith only [xs])
      (test_size (u := u) (v := v) x0 xs) (abs_nonneg _) (by positivity)
    exact h.trans_eq (by ring)
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  have h : |2*v*x-4*x*evenTest u v x| ≤ 6*(|u|+|v|)*(1+s)^3 :=
    (abs_sub ..).trans (by linarith only [p,q])
  exact (mul_le_mul e h (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)

theorem testDensity_continuous (u v : ℝ) : Continuous (testDensity u v) := by
  unfold testDensity evenTest
  fun_prop

theorem testDensity_integrable (u v : ℝ) :
    IntegrableOn (testDensity u v) (Ioi 0) := by
  have p := polynomial_gaussian_integrable (b := 2) (by norm_num)
    (Polynomial.C u+Polynomial.C v*Polynomial.X^2)
  change IntegrableOn (fun z : ℝ => Real.exp (-2*z^2)*(u+v*z^2)) (Ioi 0)
  simpa only [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,neg_mul] using p

/-- Unequal-cell rectangle error, in terms of the Gaussian at the
left endpoint. This estimate remains valid on far-out cells. -/
theorem density_rectangle {u v t s : ℝ} (t0 : 0 ≤ t) (ts : t ≤ s) :
    |(s-t)*testDensity u v t-(∫ x in t..s,testDensity u v x)| ≤
      6*(|u|+|v|)*(s-t)^2*(1+s)^3*Real.exp (-2*t^2) := by
  let F := testDensity u v
  let K := 6*(|u|+|v|)*(1+s)^3*Real.exp (-2*t^2)
  have K0 : 0 ≤ K := by dsimp [K]; have := t0.trans ts; positivity
  have fc : Continuous (F) := testDensity_continuous u v
  have diff (x : ℝ) (hx : x ∈ Icc t s) :
      |F t-F x| ≤ K*(s-t) := by
    have d := (convex_Icc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F) (f' := fun x => Real.exp (-2*x^2)*(2*v*x-4*x*evenTest u v x))
      (fun x (hx : x ∈ Icc t s) => (testDensity_hasDerivAt u v x).hasDerivWithinAt)
      (C := K) (fun x (hx : x ∈ Icc t s) => density_derivative_bound t0 hx.1 hx.2) ⟨le_rfl,ts⟩ hx
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.1),abs_sub_comm] at d
    exact d.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 _) K0)
  have fi := fc.intervalIntegrable (μ := volume) t s
  have ci : IntervalIntegrable (fun _ : ℝ => F t) volume t s := intervalIntegrable_const
  have cf : Continuous (fun x : ℝ => |F t-F x|) := (continuous_const.sub fc).abs
  have est := intervalIntegral.integral_mono_on (μ := volume) (f := fun x => |F t-F x|)
    (g := fun _ => K*(s-t)) ts (cf.intervalIntegrable t s)
    intervalIntegrable_const diff
  have e := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun x => F t-F x) ts
  rw [intervalIntegral.integral_sub ci fi,intervalIntegral.integral_const,smul_eq_mul] at e
  rw [intervalIntegral.integral_const,smul_eq_mul] at est
  have q := e.trans est
  exact q.trans_eq (by dsimp [K]; ring)

def tailMoment : ℝ := ∫ z in Ioi (0:ℝ), z*Real.exp (-2*z^2)*(1+z)^2

theorem tailMoment_integrable :
    IntegrableOn (fun z : ℝ => z*Real.exp (-2*z^2)*(1+z)^2) (Ioi 0) := by
  have p := polynomial_gaussian_integrable (b := 2) (by norm_num)
    (Polynomial.X*(1+Polynomial.X)^2)
  convert p using 1
  ext z
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  ring

theorem tailMoment_nonneg : 0 ≤ tailMoment := by
  unfold tailMoment
  exact setIntegral_nonneg measurableSet_Ioi (fun z hz => by have := hz.le; positivity)

theorem density_tail {u v Z : ℝ} (Zp : 0 < Z) :
    |(∫ z in Ioi Z,testDensity u v z)| ≤ (|u|+|v|)*tailMoment/Z := by
  let Q := fun z : ℝ => z*Real.exp (-2*z^2)*(1+z)^2
  have inc : Ioi Z ⊆ Ioi 0 := Ioi_subset_Ioi Zp.le
  have k0 : 0 ≤ (|u|+|v|)/Z := by positivity
  have h (z : ℝ) (hz : z ∈ Ioi Z) : ‖testDensity u v z‖ ≤ ((|u|+|v|)/Z)*Q z := by
    have z0 := Zp.le.trans hz.le
    rw [Real.norm_eq_abs,testDensity,abs_mul,abs_of_pos (Real.exp_pos _)]
    have base := test_size (u := u) (v := v) z0 le_rfl
    have ord : 1 ≤ z/Z := (le_div_iff₀ Zp).mpr (by simpa using hz.le)
    have b : (|u|+|v|)*(1+z)^2 ≤ (|u|+|v|)*(1+z)^2*(z/Z) :=
      le_mul_of_one_le_right (by positivity) ord
    exact (mul_le_mul_of_nonneg_left (base.trans b) (Real.exp_pos _).le).trans_eq (by dsimp [Q]; ring)
  have I := (tailMoment_integrable.mono_set inc).const_mul ((|u|+|v|)/Z)
  have e := MeasureTheory.norm_integral_le_of_norm_le I
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall h))
  have q : (∫ z in Ioi Z,Q z) ≤ tailMoment :=
    setIntegral_mono_set tailMoment_integrable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun _ hz => by have := hz.le; positivity))
      (Eventually.of_forall fun _ hz => inc hz)
  rw [Real.norm_eq_abs,integral_const_mul] at e
  exact (e.trans (mul_le_mul_of_nonneg_left q k0)).trans_eq (by ring)

/-- Both the constant mode and the zero-mean Hermite mode. -/
theorem density_integral (u v : ℝ) :
    2*(∫ z in Ioi (0:ℝ),testDensity u v z) = (u+v/4)*Real.sqrt (Real.pi/2) := by
  have h0 := (integrable_exp_neg_mul_sq (by norm_num : 0 < (2:ℝ))).integrableOn (s := Ioi 0)
  have h2 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 2) (s := 2) (by norm_num) (by norm_num)
  simp only [Real.rpow_two] at h2
  unfold testDensity evenTest
  simp_rw [show ∀ z : ℝ, Real.exp (-2*z^2)*(u+v*z^2) =
    u*Real.exp (-2*z^2)+v*(z^2*Real.exp (-2*z^2)) by intro z; ring]
  rw [integral_add (h0.const_mul u) (h2.const_mul v),integral_const_mul,integral_const_mul,
    half_gaussian_second_moment,integral_gaussian_Ioi]
  ring

def quadratureBudget (a b C : ℝ) (p : ℕ) :=
  (3*C+114)*momentBudget a (p+3)+2*tailMoment/b

/-- A value quadrature with O(r) error on the independent rectangle
H ≤ r. The source may be either endpoint (or any point between them).
The estimate is signed, not a sum of absolute values of the test. -/
theorem even_quadrature {r H a b C : ℝ} {p N : ℕ} {z W ξ : ℕ → ℝ}
    (rp : 0 < r) (Hp : 0 < H) (Hr : H ≤ r) (H1 : H ≤ 1)
    (ap : 0 < a) (a2 : a ≤ 2) (bp : 0 < b) (C0 : 0 ≤ C)
    (zero : z 0 = 0) (nodes : ∀ j ≤ N, 0 ≤ z j) (endNode : b/r ≤ z N)
    (mesh : ∀ j < N, z (j+1)-z j ∈ Icc (H/8) (3*H))
    (meshError : ∀ j < N, |z (j+1)-z j-H/2| ≤ C*H*r*(1+z (j+1))^p)
    (weightError : ∀ j ≤ N, |W j-Real.exp (-2*z j^2)| ≤ C*r*(1+z j)^(p+1)*Real.exp (-a*z j^2))
    (source : ∀ j < N, ξ j ∈ Icc (z j) (z (j+1))) (u v : ℝ) :
    |H*(∑ j ∈ range N,W j*evenTest u v (ξ j))-(u+v/4)*Real.sqrt (Real.pi/2)| ≤
      (|u|+|v|)*quadratureBudget a b C p*r := by
  let K := |u|+|v|
  let F := testDensity u v
  let C₀ := (3*C+114)*K
  have K0 : 0 ≤ K := by dsimp [K]; positivity
  have C₀0 : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have cell (j : ℕ) (hj : j < N) :
      |H*W j*evenTest u v (ξ j)-2*(∫ x in z j..z (j+1), F x)| ≤
      C₀*H*r*(Real.exp (-a*z j^2)*(1+z (j+1))^(p+3)) := by
    let t := z j
    let s := z (j+1)
    let x := ξ j
    let G := Real.exp (-2*t^2)
    let E := Real.exp (-a*t^2)
    have Δ := mesh j hj
    have t0 : 0 ≤ t := nodes j hj.le
    have ts : t ≤ s := by dsimp [t,s]; linarith only [Δ.1,Hp]
    have s0 := t0.trans ts
    have s1 : 1 ≤ 1+s := by linarith
    have G0 : 0 ≤ G := (Real.exp_pos _).le
    have E0 : 0 ≤ E := (Real.exp_pos _).le
    have GE : G ≤ E := Real.exp_le_exp.mpr (by dsimp [t]; nlinarith only [mul_le_mul_of_nonneg_right a2 (sq_nonneg (z j))])
    have hx := (source j hj)
    change x ∈ Icc t s at hx
    have x0 := t0.trans hx.1
    have powg : ∀ k : ℕ, k ≤ p+3 → (1+s)^k ≤ (1+s)^(p+3) :=
      fun k hk => pow_le_pow_right₀ s1 hk
    have pc : |evenTest u v x| ≤ K*(1+s)^2 := test_size (u := u) (v := v) x0 hx.2
    have werr := weightError j hj.le
    change |W j-G| ≤ C*r*(1+t)^(p+1)*E at werr
    have aerr : |H*(W j-G)*evenTest u v x| ≤ C*K*H*r*((1+s)^(p+3)*E) := by
      rw [abs_mul,abs_mul,abs_of_pos Hp, mul_assoc]
      have b := mul_le_mul werr pc (abs_nonneg _) (by positivity)
      have q := pow_le_pow_left₀ (show 0 ≤ 1+t by positivity) (show 1+t ≤ 1+s by linarith) (p+1)
      have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q (show 0 ≤ C*r by positivity))
        (show 0 ≤ E*(K*(1+s)^2) by positivity)
      have d' : |W j-G| *|evenTest u v x| ≤ C*r*(1+s)^(p+1)*E*(K*(1+s)^2) :=
        b.trans (by nlinarith only [e])
      have d := mul_le_mul_of_nonneg_left d' Hp.le
      refine d.trans_eq ?_
      rw [show p+3 = p+1+2 by omega,pow_add]
      ring
    have srcerr : |H*G*(evenTest u v x-evenTest u v t)| ≤ 6*K*H*r*((1+s)^(p+3)*E) := by
      rw [abs_mul,abs_mul,abs_of_pos Hp,abs_of_nonneg G0]
      have e : |evenTest u v x-evenTest u v t| ≤ 2*K*(1+s)*(x-t) := test_change t0 hx.1 hx.2
      have len : x-t ≤ 3*r := by dsimp [s,t] at hx; dsimp [x,t]; linarith only [hx.2,Δ.2,Hr]
      have dlen := mul_le_mul_of_nonneg_left len (show 0 ≤ 2*K*(1+s) by positivity)
      have q := (pow_le_pow_right₀ s1 (show 1 ≤ p+3 by omega))
      rw [pow_one] at q
      have d : |evenTest u v x-evenTest u v t| ≤ 6*K*r*(1+s)^(p+3) := by
        nlinarith only [e,dlen,mul_le_mul_of_nonneg_left q (show 0 ≤ 6*K*r by positivity)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left GE Hp.le) d (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have mesherr : |(H-2*(s-t))*F t| ≤ 2*C*K*H*r*((1+s)^(p+3)*E) := by
      have q := meshError j hj
      change |s-t-H/2| ≤ _ at q
      have m : |H-2*(s-t)| ≤ 2*C*H*r*(1+s)^p := by
        rw [show H-2*(s-t) = -2*(s-t-H/2) by ring,abs_mul,show |(-2:ℝ)|=2 by norm_num]
        exact (mul_le_mul_of_nonneg_left q (by norm_num)).trans_eq (by ring)
      have n : |F t| ≤ E*(K*(1+s)^2) := by
        change |G*evenTest u v t| ≤ _
        rw [abs_mul,abs_of_nonneg G0]
        exact mul_le_mul GE (test_size t0 ts) (abs_nonneg _) E0
      rw [abs_mul]
      have d := mul_le_mul m n (abs_nonneg _) (by positivity)
      have g : (1+s)^(p+2) ≤ (1+s)^(p+3) := powg _ (by omega)
      refine d.trans ?_
      have e := mul_le_mul_of_nonneg_left g (show 0 ≤ 2*C*K*H*r*E by positivity)
      rw [pow_add] at e
      nlinarith only [e]
    have recterr : |2*((s-t)*F t-(∫ x in t..s,F x))| ≤
        108*K*H*r*((1+s)^(p+3)*E) := by
      rw [abs_mul,show |(2:ℝ)|=2 by norm_num]
      have b := density_rectangle (u := u) (v := v) t0 ts
      have d := pow_le_pow_left₀ (sub_nonneg.mpr ts) Δ.2 2
      have h2 : H^2 ≤ H*r := by nlinarith only [mul_le_mul_of_nonneg_left Hr Hp.le]
      calc
        _ ≤ 2*(6*K*(s-t)^2*(1+s)^3*G) := mul_le_mul_of_nonneg_left b (by norm_num)
        _ ≤ 108*K*H*r*((1+s)^(p+3)*E) := by
          have a : (s-t)^2 ≤ 9*H*r := by nlinarith only [d,h2]
          have e := mul_le_mul a (mul_le_mul (powg 3 (by omega)) GE G0 (by positivity)) (by positivity) (by positivity)
          nlinarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ 12*K by positivity)]
    have eq : H*W j*evenTest u v x-2*(∫ y in t..s,F y) =
        H*(W j-G)*evenTest u v x+H*G*(evenTest u v x-evenTest u v t)+
        (H-2*(s-t))*F t+2*((s-t)*F t-(∫ y in t..s,F y)) := by
      have ht : F t = G*evenTest u v t := rfl
      rw [ht]; ring
    change |H*W j*evenTest u v x-2*(∫ y in t..s,F y)| ≤ _
    rw [eq]
    have d := (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add aerr srcerr)) mesherr)) recterr)
    exact d.trans_eq (by dsimp [C₀,E,s,t]; ring)
  let q := fun j => H*W j*evenTest u v (ξ j)-2*(∫ x in z j..z (j+1),F x)
  have fc : Continuous F := testDensity_continuous u v
  have sumEq : ∑ j ∈ range N,q j =
      H*(∑ j ∈ range N,W j*evenTest u v (ξ j))-2*(∫ x in 0..z N,F x) := by
    unfold q
    simp_rw [mul_assoc H,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => fc.intervalIntegrable (z k) (z (k+1))),zero]
  have sumError : |H*(∑ j ∈ range N,W j*evenTest u v (ξ j))-2*(∫ x in 0..z N,F x)| ≤
      C₀*momentBudget a (p+3)*r := by
    rw [← sumEq]
    have e := (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => cell j (mem_range.mp hj))
    rw [← Finset.mul_sum] at e
    have s := mul_le_mul_of_nonneg_left (mesh_gaussian_sum ap Hp H1 zero nodes mesh (p+3))
      (mul_nonneg C₀0 rp.le)
    nlinarith only [e,s]
  have Zp := (div_pos bp rp).trans_le endNode
  have tail := density_tail (u := u) (v := v) Zp
  have tailBound : |(∫ x in Ioi (z N),F x)| ≤ K*tailMoment*r/b := by
    have den := (div_le_iff₀ rp).mp endNode
    have l : 1/z N ≤ r/b := (div_le_div_iff₀ Zp bp).mpr (by simpa [mul_comm] using den)
    have e := mul_le_mul_of_nonneg_left l (mul_nonneg K0 tailMoment_nonneg)
    change |(∫ x in Ioi (z N),F x)| ≤ _
    refine tail.trans ?_
    change K*tailMoment/z N ≤ K*tailMoment*r/b
    simpa only [div_eq_mul_inv,mul_assoc,one_mul] using e
  have I := testDensity_integrable u v
  have total := intervalIntegral.integral_interval_add_Ioi I (I.mono_set (Ioi_subset_Ioi Zp.le))
  rw [← density_integral u v,← total]
  have eq : H*(∑ j ∈ range N,W j*evenTest u v (ξ j))-2*((∫ x in 0..z N,F x)+(∫ x in Ioi (z N),F x)) =
      (H*(∑ j ∈ range N,W j*evenTest u v (ξ j))-2*(∫ x in 0..z N,F x))-
      2*(∫ x in Ioi (z N),F x) := by ring
  rw [eq]
  have b := (abs_sub ..).trans (add_le_add sumError (show |2*(∫ x in Ioi (z N),F x)| ≤ 2*(K*tailMoment*r/b) by
    rw [abs_mul,show |(2:ℝ)|=2 by norm_num]
    exact mul_le_mul_of_nonneg_left tailBound (by norm_num)))
  exact b.trans_eq (by dsimp [quadratureBudget,C₀,K]; ring)

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
