module
public import RKPilot.GeneralTableau.FlowCoefficientLimit

/-! Compare the actual propagator and weighted forcing with their
limiting Gaussian on windows whose weighted radius is small. The
difference has a Gaussian factor, not merely a uniform sup bound. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric MeasureTheory Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open scoped Topology ContDiff
noncomputable section

def modelKernel (z : ℝ) := Real.exp (-2*z^2)

theorem model_kernel_envelope {U : Uniform} (valid : U.valid) {Kf : ℝ} (kp : 0 ≤ Kf) (z : ℝ) :
    modelKernel z ≤ gaussianEnvelope U Kf z := by
  have h : 1 ≤ Real.exp (responseLoss U Kf*U.δ/2) :=
    Real.one_le_exp (by have := responseLoss_nonneg U kp; have := valid.1; positivity)
  have e : Real.exp (-2*z^2) ≤ Real.exp (-z^2/144) :=
    Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg z])
  unfold modelKernel gaussianEnvelope
  exact e.trans (le_mul_of_one_le_left (Real.exp_pos _).le h)

theorem model_forcing_bound {ρ : Radii} {J : Data ρ} {w : Wing} {z t K : ℝ}
    (hD : |J.1 3| ≤ K) (zt : z ∈ Icc 0 t) :
    |modelForcing J w z| ≤ 2+4*K*t^2 := by
  have kp := (abs_nonneg _).trans hD
  unfold modelForcing
  rw [abs_mul,abs_neg,outward_abs,one_mul]
  apply (abs_add_le ..).trans
  rw [show |(2:ℝ)| = 2 by norm_num,abs_mul,abs_mul,show |(4:ℝ)| = 4 by norm_num,
    abs_of_nonneg (sq_nonneg z)]
  have b := mul_le_mul hD (show z^2 ≤ t^2 by nlinarith only [mul_le_mul zt.2 zt.2 zt.1 (zt.1.trans zt.2)])
    (sq_nonneg z) kp
  nlinarith only [b]

/-- The real exponential is Lipschitz on the interval between a,b
with a constant bounding both endpoint exponentials. -/
theorem exp_endpoint_difference {a b E : ℝ} (ha : Real.exp a ≤ E) (hb : Real.exp b ≤ E) :
    |Real.exp a-Real.exp b| ≤ E*|a-b| := by
  have h (x : ℝ) (hx : x ∈ Icc (min a b) (max a b)) : ‖Real.exp x‖ ≤ E := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply (Real.exp_le_exp.mpr hx.2).trans
    rcases le_total a b with hab | hba
    · simpa [max_eq_right hab] using hb
    · simpa [max_eq_left hba] using ha
  simpa only [Real.norm_eq_abs] using (convex_Icc (min a b) (max a b)).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℝ) (f := Real.exp)
    (fun x _ => (Real.hasDerivAt_exp x).differentiableAt)
    (fun x hx => by rw [(Real.hasDerivAt_exp x).deriv]; exact h x hx)
    (x := b) (y := a) ⟨min_le_right ..,le_max_right ..⟩ ⟨min_le_left ..,le_max_left ..⟩

/-- The kernel error follows by integrating the actual rate difference;
the same Gaussian envelope bounds the exponentials throughout the
comparison. -/
theorem gaussian_kernel_error {a : ℝ → ℝ} {z e E : ℝ} (z0 : 0 ≤ z)
    (reg : ContinuousOn a (Icc 0 z))
    (error : ∀ t ∈ Icc 0 z, |a t-4*t| ≤ e)
    (actual : responseKernel a z ≤ E) (model : modelKernel z ≤ E) :
    |responseKernel a z-modelKernel z| ≤ E*e*z := by
  let q := fun t : ℝ => 4*t
  have qc : Continuous q := by fun_prop
  have ai : IntervalIntegrable a volume 0 z :=
    (show ContinuousOn a (uIcc 0 z) by rwa [uIcc_of_le z0]).intervalIntegrable
  have qi : IntervalIntegrable q volume 0 z := qc.intervalIntegrable ..
  have exactModel : (∫ t in 0..z, q t) = 2*z^2 := by
    have d (t : ℝ) : HasDerivAt (fun s : ℝ => 2*s^2) (q t) t := by
      convert ((hasDerivAt_id' t).pow 2).const_mul (2:ℝ) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) qi]
    ring
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := z)
    (f := fun t => a t-q t) (C := e) (fun t ht => by
      rw [uIoc_of_le z0] at ht
      simpa only [Real.norm_eq_abs,q] using error t ⟨ht.1.le,ht.2⟩)
  rw [intervalIntegral.integral_sub ai qi,exactModel,Real.norm_eq_abs,sub_zero,abs_of_nonneg z0] at b
  have ex := exp_endpoint_difference actual model
  have hp : 0 ≤ E := (responseKernel_positive a z).le.trans actual
  change |Real.exp (-(∫ t in 0..z, a t))-Real.exp (-2*z^2)| ≤ E*e*z
  apply ex.trans
  rw [show -(∫ t in 0..z, a t)- -2*z^2 = -((∫ t in 0..z, a t)-2*z^2) by ring,abs_neg]
  exact (mul_le_mul_of_nonneg_left b hp).trans_eq (by ring)

variable {ρ : Radii} {n : ℕ} {J : Data ρ} {φ : ℝ → ℝ} {T : Table n} {U : Uniform}
  {w : Wing} {d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df K t e : ℝ} {Y : Wing → Plane → ℝ}

theorem wing_weighted_integrand_continuous {w : Wing} (response : FlowResponse J U w r (Y w))
    (valid : U.valid) (rp : 0 < r) {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) :
    ContinuousOn (fun z => wingKernel J w r (Y w) L z*responseForcing J w r (Y w) (z,L))
      (Icc 0 (U.δ/(2*r))) := by
  let Z := U.δ/(2*r)
  let I := Icc 0 Z
  let a := fun z => responseRate J w r (Y w) (z,L)
  have z0 : 0 ≤ Z := (div_pos valid.1 (by positivity)).le
  have line : ContinuousOn (fun z : ℝ => (z,L)) I := by fun_prop
  have map : MapsTo (fun z : ℝ => (z,L)) I (innerDomain U r) := fun z hz => ⟨hz,hl⟩
  have ac : ContinuousOn a I := response.rate_cont.comp line map
  have ai : IntegrableOn a (uIcc 0 Z) := by
    rw [uIcc_of_le z0]
    exact ac.integrableOn_compact isCompact_Icc
  have h := intervalIntegral.continuousOn_primitive_interval ai
  rw [uIcc_of_le z0] at h
  exact (Real.continuous_exp.comp_continuousOn h.neg).mul (response.force_cont.comp line map)

/-- In the weighted core the actual integrand error has precisely the
Gaussian factor needed for an integrable estimate over an expanding
inner interval. Nothing is required of the limit of a terminal column. -/
theorem weighted_core_integrand_error
    (pair : ContinuousMatchingPair T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df Y)
    (valid : U.valid) (kp : 0 ≤ Kf) (hD : |J.1 3| ≤ K)
    {L z : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) (zt : z ∈ Icc 0 t) (cap : t ≤ U.δ/(2*r))
    (ep : 0 ≤ e)
    (err : ∀ s ∈ Icc 0 t, |responseRate J w r (Y w) (s,L)-4*s| ≤ e ∧
      |responseForcing J w r (Y w) (s,L)-modelForcing J w s| ≤ e) :
    |wingKernel J w r (Y w) L z*responseForcing J w r (Y w) (z,L)-
      modelKernel z*modelForcing J w z| ≤
      gaussianEnvelope U Kf z*e*(1+t*(2+4*K*t^2)) := by
  let G := gaussianEnvelope U Kf z
  let k := wingKernel J w r (Y w) L z
  let b := responseForcing J w r (Y w) (z,L)
  let k₀ := modelKernel z
  let b₀ := modelForcing J w z
  have Gp : 0 < G := gaussianEnvelope_pos ..
  have zdom : z ∈ Icc 0 (U.δ/(2*r)) := ⟨zt.1,zt.2.trans cap⟩
  have kc := pair.kernel w L hl z zdom
  have cont : ContinuousOn (fun s : ℝ => responseRate J w r (Y w) (s,L)) (Icc 0 z) :=
    (pair.variation w).rate_cont.comp (show ContinuousOn (fun s : ℝ => (s,L)) (Icc 0 z) by fun_prop)
      (fun s hs => ⟨⟨hs.1,hs.2.trans zdom.2⟩,hl⟩)
  have kerr : |k-k₀| ≤ G*e*z :=
    gaussian_kernel_error zt.1 cont
      (fun s hs => (err s ⟨hs.1,hs.2.trans zt.2⟩).1) kc.2 (model_kernel_envelope valid kp z)
  have bb := model_forcing_bound (w := w) hD zt
  have kb : |k| ≤ G := by rw [abs_of_pos kc.1]; exact kc.2
  change |k*b-k₀*b₀| ≤ _
  have e0 := (abs_nonneg _).trans bb
  have a := product_difference_bound (a := b) (c := b₀) (b := k) (d := k₀) (err z zt).2 kerr bb kb
  have zm := mul_le_mul_of_nonneg_left zt.2 (mul_nonneg Gp.le ep)
  have m := mul_le_mul_of_nonneg_left zm e0
  rw [mul_comm k b,mul_comm k₀ b₀]
  exact a.trans (by
    change _ ≤ G*e*(1+t*(2+4*K*t^2))
    nlinarith only [m])

end
end RKPilot.SmallStep.CompactFold.FlowLimit
