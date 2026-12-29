module
public import RKPilot.GeneralTableau.FlowResponseBounds

/-! Uniform Gaussian localization of the exact two-wing response. No
assumption on the sign of the full matching derivative is made. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric MeasureTheory Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open scoped Topology ContDiff
noncomputable section

def gaussianEnvelope (U : Uniform) (Kf t : ℝ) :=
  Real.exp (responseLoss U Kf*U.δ/2) * Real.exp (-t^2/144)

theorem gaussianEnvelope_pos (U : Uniform) (Kf t : ℝ) : 0 < gaussianEnvelope U Kf t := by
  unfold gaussianEnvelope; positivity

theorem responseLoss_nonneg (U : Uniform) {Kf : ℝ} (Kp : 0 ≤ Kf) : 0 ≤ responseLoss U Kf := by
  have w := detuningWidth_nonneg U
  unfold responseLoss slowErrorBudget tubeBudget
  positivity

theorem forcingBudget_nonneg (U : Uniform) {Kf Df : ℝ} (Kp : 0 ≤ Kf) (Dp : 0 ≤ Df) :
    0 ≤ forcingBudget U Kf Df := by
  have w := detuningWidth_nonneg U
  unfold forcingBudget slowErrorBudget tubeBudget
  positivity

theorem gaussian_integrated_rate {r δ C t : ℝ} {a : ℝ → ℝ}
    (rp : 0 < r) (Cp : 0 ≤ C) (t0 : 0 ≤ t) (cap : t ≤ δ/(2*r))
    (cont : ContinuousOn a (Icc 0 t))
    (lower : ∀ z ∈ Icc 0 t, z/72-C*r ≤ a z) :
    responseKernel a t ≤ Real.exp (C*δ/2)*Real.exp (-t^2/144) := by
  let q := fun z : ℝ => z/72-C*r
  let P := fun z : ℝ => z^2/144-C*r*z
  have dq (z : ℝ) : HasDerivAt P (q z) z := by
    have d := (((hasDerivAt_id' z).pow 2).div_const (144:ℝ)).fun_sub
      ((hasDerivAt_id' z).const_mul (C*r))
    convert d using 1
    · ring
  have qc : Continuous q := by fun_prop
  have int : (∫ z in 0..t, q z) = t^2/144-C*r*t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => dq z) (qc.intervalIntegrable 0 t)]
    simp [P]
  have aint : IntervalIntegrable a volume 0 t := (show ContinuousOn a (uIcc 0 t) by rw [uIcc_of_le t0]; exact cont).intervalIntegrable
  have comp := intervalIntegral.integral_mono_on t0 (qc.intervalIntegrable 0 t) aint lower
  rw [int] at comp
  unfold responseKernel
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have c := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity : 0 < 2*r)).mp cap) Cp
  nlinarith only [comp,c]

variable {ρ : Radii} {n : ℕ} {J : Data ρ} {φ : ℝ → ℝ} {T : Table n} {U : Uniform} {w : Wing}
  {d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df : ℝ} {Y : Wing → Plane → ℝ}

theorem actual_kernel_envelope {g : Plane → ℝ}
    (response : FlowResponse J U w r g)
    (est : ActualResponseBounds J φ U w r Kf Df g)
    (rp : 0 < r) (Kp : 0 ≤ Kf) {L t : ℝ}
    (hl : L ∈ Icc U.Llo U.Lhi) (ht : t ∈ Icc 0 (U.δ/(2*r))) :
    wingKernel J w r g L t ≤ gaussianEnvelope U Kf t :=
  gaussian_integrated_rate rp (responseLoss_nonneg U Kp) ht.1 ht.2
    (response.rate_cont.comp (show ContinuousOn (fun z : ℝ => (z,L)) (Icc 0 t) by fun_prop)
      (fun z hz => ⟨⟨hz.1,hz.2.trans ht.2⟩,hl⟩))
    (fun z hz => est.rate_lower (z,L) ⟨⟨hz.1,hz.2.trans ht.2⟩,hl⟩)

def responseGrowth (U : Uniform) (Bₗₗ Bₘ Bᵥ KΓ : ℝ) :=
  Bᵥ+KΓ+Bₗₗ+2*Bₘ+2*KΓ/(U.Lhi-U.Llo)

theorem selected_column_bound (s : SelectedFlowLimit T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Y)
    (rp : 0 < r) (w : Wing) {p : Plane} (hp : p ∈ innerDomain U r) :
    |responseColumn U r (Y w) p| ≤ B+responseGrowth U Bₗₗ Bₘ Bᵥ KΓ*p.1 := by
  unfold responseColumn responseGrowth
  rw [abs_div,abs_of_pos (pow_pos rp 3)]
  exact (div_le_iff₀ (pow_pos rp 3)).mpr (s.detuning w p hp)

/-- The actual two-wing normalized split derivative differs from the
two integrals cut off at a common outward distance only by the Gaussian
weighted terminal columns. This does not compare the integrals to
a limiting Gaussian coefficient; that identification is separate. -/
theorem localized_section_slope
    (s : SelectedFlowLimit T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Y)
    (variation : ∀ w, FlowResponse J U w r (Y w))
    (est : ∀ w, ActualResponseBounds J φ U w r Kf Df (Y w))
    (valid : U.valid) (rp : 0 < r) (Kp : 0 ≤ Kf)
    {L t : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) (ht : t ∈ Icc 0 (U.δ/(2*r))) :
    let k := fun w => wingKernel J w r (Y w) L
    let b := fun w z => responseForcing J w r (Y w) (z,L)
    let pSlope := derivWithin (split (innerFlowReading r Y) r)
        (Icc (r^2*U.Llo) (r^2*U.Lhi)) (r^2*L)/r
    |pSlope+(∫ z in 0..t, k .repelling z*b .repelling z)-
      (∫ z in 0..t, k .attracting z*b .attracting z)| ≤
      2*gaussianEnvelope U Kf t*(B+responseGrowth U Bₗₗ Bₘ Bᵥ KΓ*t) := by
  let k := fun w => wingKernel J w r (Y w) L
  let b := fun w z => responseForcing J w r (Y w) (z,L)
  let p := fun w z => responseColumn U r (Y w) (z,L)
  let D₀ := B+responseGrowth U Bₗₗ Bₘ Bᵥ KΓ*t
  have eq := two_wing_response s.wings variation valid rp hl ht
  dsimp only at eq
  have pt (w : Wing) : |k w t*p w t| ≤ gaussianEnvelope U Kf t*D₀ := by
    have cb := selected_column_bound s rp w (p := (t,L)) ⟨ht,hl⟩
    have kb := actual_kernel_envelope (variation w) (est w) rp Kp hl ht
    have pos := responseKernel_positive (fun z => responseRate J w r (Y w) (z,L)) t
    rw [abs_mul,abs_of_pos (show 0 < k w t from pos)]
    exact mul_le_mul kb cb (abs_nonneg _) (gaussianEnvelope_pos ..).le
  change |derivWithin (split (innerFlowReading r Y) r) (Icc (r^2*U.Llo) (r^2*U.Lhi)) (r^2*L)/r+
    (∫ z in 0..t, k .repelling z*b .repelling z)-(∫ z in 0..t, k .attracting z*b .attracting z)| ≤ _
  rw [eq]
  change |k .repelling t*p .repelling t-k .attracting t*p .attracting t-
    (∫ z in 0..t, k .repelling z*b .repelling z)+(∫ z in 0..t, k .attracting z*b .attracting z)+
    (∫ z in 0..t, k .repelling z*b .repelling z)-(∫ z in 0..t, k .attracting z*b .attracting z)| ≤ _
  rw [show k .repelling t*p .repelling t-k .attracting t*p .attracting t-
    (∫ z in 0..t, k .repelling z*b .repelling z)+(∫ z in 0..t, k .attracting z*b .attracting z)+
    (∫ z in 0..t, k .repelling z*b .repelling z)-(∫ z in 0..t, k .attracting z*b .attracting z) =
    k .repelling t*p .repelling t-k .attracting t*p .attracting t by ring]
  exact (abs_sub ..).trans (by change _ ≤ 2*gaussianEnvelope U Kf t*D₀; linarith only [pt .repelling,pt .attracting])

/-- A cutoff-independent majorant of the integrands in the slope identity. -/
theorem actual_weighted_forcing_bound {g : Plane → ℝ}
    (response : FlowResponse J U w r g) (est : ActualResponseBounds J φ U w r Kf Df g)
    (rp : 0 < r) (Kp : 0 ≤ Kf) {L t : ℝ}
    (hl : L ∈ Icc U.Llo U.Lhi) (ht : t ∈ Icc 0 (U.δ/(2*r))) :
    |wingKernel J w r g L t*responseForcing J w r g (t,L)| ≤
      gaussianEnvelope U Kf t*forcingBudget U Kf Df*(1+t)^2 := by
  have kb := actual_kernel_envelope response est rp Kp hl ht
  have b := est.forcing (t,L) ⟨ht,hl⟩
  rw [abs_mul,abs_of_pos (show 0 < wingKernel J w r g L t from responseKernel_positive ..)]
  exact (mul_le_mul kb b (abs_nonneg _) (gaussianEnvelope_pos ..).le).trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.FlowLimit
