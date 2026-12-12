module
public import RKPilot.GeneralTableau.FlowKernelComparison

/-! Extend the weighted-core comparison to an integrable error on the
entire expanding inner interval. Where the small weighted Taylor box
ends, r times a polynomial is already large enough to use the true
Gaussian/forcing envelopes rather than a Taylor expansion. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric MeasureTheory Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open scoped Topology ContDiff
noncomputable section

def windowJetBudget (U : Uniform) (K C t : ℝ) := 103*coreError U K C t

def windowCoefficientBudget (U : Uniform) (K C t : ℝ) :=
  responseCoreBudget (windowJetBudget U K C t) t

def integrandBudget (U : Uniform) (K C Kf Df a t : ℝ) :=
  windowCoefficientBudget U K C t*(1+t*(2+4*K*t^2))+
    (forcingBudget U Kf Df+2+4*K)*t^2*(coreScale U K t/a)

theorem coreScale_pos (U : Uniform) {K t : ℝ} (kp : 0 ≤ K) (tp : 0 ≤ t) :
    0 < coreScale U K t := by
  have w := detuningWidth_nonneg U
  unfold coreScale tubeBudget
  positivity

theorem coreScale_at_least_one (U : Uniform) {K t : ℝ} (kp : 0 ≤ K) (tp : 0 ≤ t) :
    1 ≤ coreScale U K t := by
  have w := detuningWidth_nonneg U
  have tb : 0 ≤ tubeBudget U := by unfold tubeBudget; positivity
  unfold coreScale
  nlinarith only [mul_nonneg (show 0 ≤ 2*(1+K) by positivity) (sq_nonneg t),tb,w,tp]

theorem coreScale_mono (U : Uniform) {K t u : ℝ} (kp : 0 ≤ K) (tp : 0 ≤ t) (tu : t ≤ u) :
    coreScale U K t ≤ coreScale U K u := by
  unfold coreScale
  gcongr

theorem windowJetBudget_ge (U : Uniform) {K C t : ℝ} (kp : 0 ≤ K) (cp : 0 ≤ C) (tp : 0 ≤ t) :
    K ≤ windowJetBudget U K C t := by
  have q1 := coreScale_at_least_one U kp tp
  have q3 : 1 ≤ (coreScale U K t)^3 := one_le_pow₀ q1
  have h := mul_le_mul_of_nonneg_left q3 kp
  unfold windowJetBudget coreError
  nlinarith only [h,mul_nonneg cp tp,kp]

theorem windowCoefficientBudget_pos (U : Uniform) {K C t : ℝ} (kp : 0 ≤ K) (cp : 0 ≤ C)
    (tp : 0 ≤ t) : 0 < windowCoefficientBudget U K C t :=
  responseCoreBudget_pos (kp.trans (windowJetBudget_ge U kp cp tp)) tp

theorem windowJetBudget_mono (U : Uniform) {K C t u : ℝ} (kp : 0 ≤ K) (cp : 0 ≤ C)
    (tp : 0 ≤ t) (tu : t ≤ u) : windowJetBudget U K C t ≤ windowJetBudget U K C u := by
  unfold windowJetBudget coreError
  gcongr
  · exact (coreScale_pos U kp tp).le
  · exact coreScale_mono U kp tp tu

theorem windowCoefficientBudget_mono (U : Uniform) {K C t u : ℝ} (kp : 0 ≤ K) (cp : 0 ≤ C)
    (tp : 0 ≤ t) (tu : t ≤ u) :
    windowCoefficientBudget U K C t ≤ windowCoefficientBudget U K C u := by
  have M := kp.trans (windowJetBudget_ge U kp cp tp)
  have M' := kp.trans (windowJetBudget_ge U kp cp (tp.trans tu))
  have rel := windowJetBudget_mono U kp cp tp tu
  unfold windowCoefficientBudget responseCoreBudget
  gcongr

theorem integrandBudget_nonneg (U : Uniform) {K C Kf Df a t : ℝ}
    (kp : 0 ≤ K) (cp : 0 ≤ C) (lp : 0 ≤ Kf) (dp : 0 ≤ Df) (ap : 0 < a) (tp : 0 ≤ t) :
    0 ≤ integrandBudget U K C Kf Df a t := by
  have w := (windowCoefficientBudget_pos U kp cp tp).le
  have f := forcingBudget_nonneg U lp dp
  have s := (coreScale_pos U kp tp).le
  unfold integrandBudget
  positivity

variable {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
  {n : ℕ} {T : Table n} {d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df a b Kbox K : ℝ}
  {Y : Wing → Plane → ℝ}

set_option maxHeartbeats 1200000 in
/-- A quantitative error for every actual weighted forcing reading,
on both closed wings to the collar face. It is proportional to r
times one fixed polynomial-Gaussian function. -/
theorem actual_global_integrand_error
    (box : FieldBox Ω ρ G b Kbox (1/128)) (hj : J ∈ G)
    (valid : U.valid) (region : U.stageRegion = ball 0 d) (da : d ≤ b)
    (crit : critical J U φ) (ap : 0 < a) (a1 : a ≤ 1) (k1 : 1 ≤ K) (cp : 0 ≤ C)
    (lp : 0 ≤ Kf) (dp : 0 ≤ Df)
    (hD : |J.1 3| ≤ K)
    (field : ∀ s ∈ Ioo 0 a, ∀ p, weightedState s p → WeightedFieldBounds J p s K)
    (pair : ContinuousMatchingPair T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df Y)
    (rp : 0 < r) (r1 : r ≤ 1) (Z1 : 1 ≤ U.δ/(2*r)) :
    ∀ w, ∀ L ∈ Icc U.Llo U.Lhi, ∀ z ∈ Icc 0 (U.δ/(2*r)),
      |wingKernel J w r (Y w) L z*responseForcing J w r (Y w) (z,L)-
        modelKernel z*modelForcing J w z| ≤
        r*(gaussianEnvelope U Kf z*integrandBudget U K C Kf Df a (1+z)) := by
  intro w L hl z hz
  let t := max 1 z
  let u := 1+z
  let g := gaussianEnvelope U Kf z
  let budget := integrandBudget U K C Kf Df a
  have kp := zero_le_one.trans k1
  have t1 : 1 ≤ t := le_max_left ..
  have tp := zero_le_one.trans t1
  have cap : t ≤ U.δ/(2*r) := max_le Z1 hz.2
  have zt : z ∈ Icc 0 t := ⟨hz.1,le_max_right ..⟩
  have tu : t ≤ u := max_le (by dsimp [u]; linarith only [hz.1]) (by dsimp [u]; linarith)
  have up := tp.trans tu
  have gp : 0 ≤ g := (gaussianEnvelope_pos ..).le
  let A := windowCoefficientBudget U K C
  let F := forcingBudget U Kf Df
  have Ap (x) (hx : 0 ≤ x) : 0 ≤ A x := (windowCoefficientBudget_pos U kp cp hx).le
  have Fp : 0 ≤ F := forcingBudget_nonneg U lp dp
  have poly0 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (F+2+4*K)*x^2*(coreScale U K x/a) := by
    have q := (coreScale_pos U kp hx).le
    positivity
  by_cases small : coreScale U K t*r < a
  · have jet := actual_compact_core_jets box hj valid region da crit a1 k1 cp field pair rp t1 cap small
    have m : 0 ≤ windowJetBudget U K C t := kp.trans (windowJetBudget_ge U kp cp tp)
    have bd : |J.1 3| ≤ windowJetBudget U K C t := hD.trans (windowJetBudget_ge U kp cp tp)
    have err (s : ℝ) (hs : s ∈ Icc 0 t) :
        |responseRate J w r (Y w) (s,L)-4*s| ≤ A t*r ∧
        |responseForcing J w r (Y w) (s,L)-modelForcing J w s| ≤ A t*r :=
      actual_response_coefficient_errors rp r1 m hs bd (jet w L hl s hs)
    have errLocal := weighted_core_integrand_error (w := w) pair valid lp hD hl zt cap
      (mul_nonneg (Ap t tp) rp.le) err
    have f : 1+t*(2+4*K*t^2) ≤ 1+u*(2+4*K*u^2) := by gcongr
    have compare := mul_le_mul (windowCoefficientBudget_mono U kp cp tp tu) f
      (by positivity : 0 ≤ 1+t*(2+4*K*t^2)) (Ap u up)
    have p : A t*(1+t*(2+4*K*t^2)) ≤ budget u := by
      exact compare.trans (le_add_of_nonneg_right (poly0 u up))
    apply errLocal.trans
    change g*(A t*r)*(1+t*(2+4*K*t^2)) ≤ r*(g*budget u)
    calc
      _ = (r*g)*(A t*(1+t*(2+4*K*t^2))) := by ring
      _ ≤ (r*g)*budget u := mul_le_mul_of_nonneg_left p (mul_nonneg rp.le gp)
      _ = _ := by ring
  · have qbig : a ≤ coreScale U K u*r :=
      (not_lt.mp small).trans (mul_le_mul_of_nonneg_right (coreScale_mono U kp tp tu) rp.le)
    have scale : 1 ≤ (coreScale U K u/a)*r := by
      rw [div_mul_eq_mul_div,le_div_iff₀ ap,one_mul]
      exact qbig
    have act := pair.weighted_forcing w L hl z hz
    have mod : |modelKernel z*modelForcing J w z| ≤ g*((2+4*K)*u^2) := by
      rw [abs_mul,abs_of_pos (show 0 < modelKernel z from Real.exp_pos _)]
      apply mul_le_mul (model_kernel_envelope valid lp z) _ (abs_nonneg _) gp
      have b := model_forcing_bound (w := w) hD (show z ∈ Icc 0 z from ⟨hz.1,le_rfl⟩)
      apply b.trans
      have uu : z^2 ≤ u^2 := by
        have le : z ≤ u := by dsimp [u]; linarith
        nlinarith only [mul_le_mul le le hz.1 up]
      have u1 : 1 ≤ u := t1.trans tu
      have usq : 1 ≤ u^2 := by nlinarith only [mul_le_mul u1 u1 zero_le_one up]
      nlinarith only [mul_le_mul_of_nonneg_left uu kp,usq]
    have tri := (abs_sub ..).trans (add_le_add act mod)
    have nonneg : 0 ≤ (F+2+4*K)*u^2 := by positivity
    have increase := mul_le_mul_of_nonneg_left scale nonneg
    have poly : (F+2+4*K)*u^2 ≤ r*budget u := by
      have add := mul_nonneg (mul_nonneg (Ap u up) (show 0 ≤ 1+u*(2+4*K*u^2) by positivity)) rp.le
      change _ ≤ r*(A u*(1+u*(2+4*K*u^2))+(F+2+4*K)*u^2*(coreScale U K u/a))
      nlinarith only [increase,add]
    apply tri.trans
    change g*F*u^2+g*((2+4*K)*u^2) ≤ r*(g*budget u)
    calc
      _ = g*((F+2+4*K)*u^2) := by ring
      _ ≤ g*(r*budget u) := mul_le_mul_of_nonneg_left poly gp
      _ = _ := by ring

end
end RKPilot.SmallStep.CompactFold.FlowLimit
