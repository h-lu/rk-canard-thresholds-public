module
public import RKPilot.GeneralTableau.FlowValueMoments

/-! Assemble the actual value asymptotic at the common section. Both
the finite collar term and the Gaussian tail are retained before their
class-uniform O(r) bounds are taken. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric MeasureTheory Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open scoped Topology ContDiff
noncomputable section

def terminalValueBudget (U : Uniform) (d : ℝ) :=
  8*(d+U.δ^2/4+1)/U.δ^4

def wingValueErrorBudget (U : Uniform) (d K C M a : ℝ) :=
  1+terminalValueBudget U d+
    (∫ z in Ioi (0:ℝ), valueErrorDensity U d K C M a z)+2*valueTailBudget U M/U.δ

def splitValueErrorBudget (U : Uniform) (d K C M a : ℝ) :=
  2*wingValueErrorBudget U d K C M a

theorem wingValueErrorBudget_pos {U : Uniform} {d K C M a : ℝ}
    (valid : U.valid) (dp : 0 ≤ d) (kp : 0 ≤ K) (cp : 0 ≤ C) (mp : 0 ≤ M) :
    0 < wingValueErrorBudget U d K C M a := by
  have i : 0 ≤ ∫ z in Ioi (0:ℝ), valueErrorDensity U d K C M a z :=
    setIntegral_nonneg measurableSet_Ioi (fun _ hz => value_error_density_nonneg dp kp cp mp hz.le)
  have tail := valueTailBudget_nonneg (U := U) mp
  have δp := valid.1
  unfold wingValueErrorBudget terminalValueBudget
  positivity

theorem splitValueErrorBudget_pos {U : Uniform} {d K C M a : ℝ}
    (valid : U.valid) (dp : 0 ≤ d) (kp : 0 ≤ K) (cp : 0 ≤ C) (mp : 0 ≤ M) :
    0 < splitValueErrorBudget U d K C M a :=
  mul_pos (by norm_num) (wingValueErrorBudget_pos valid dp kp cp mp)

variable {ρ : Radii} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
  {w : Wing} {d r K B Bₗₗ : ℝ} {Y : Plane → ℝ}

/-- The actual terminal height at the inner collar face may have
polynomial growth after division by r³. Its exact Gaussian weight
still makes it O(r), uniformly in every selected incident value. -/
theorem actual_value_terminal_bound
    (valid : U.valid) (g : InnerFlowWing J φ U w d r K B Bₗₗ Y)
    (rp : 0 < r) (r1 : r ≤ 1) (dp : 0 ≤ d) {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) :
    let Z := U.δ/(2*r)
    |modelKernel Z*valueColumn r Y (Z,L)| ≤ terminalValueBudget U d*r := by
  let Z := U.δ/(2*r)
  let C₀ := d+U.δ^2/4+1
  have Zp : 0 < Z := div_pos valid.1 (by positivity)
  have δp := valid.1
  have r2 : r^2 ≤ 1 := by nlinarith only [mul_le_mul r1 r1 rp.le zero_le_one]
  have hy := actual_physical_height_bound g (p := (Z,L)) ⟨⟨Zp.le,le_rfl⟩,hl⟩ dp
  have hpar : |r^2*foldParabola Z| ≤ U.δ^2/4+1 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    have h := mul_le_mul_of_nonneg_left (parabola_abs_bound (show Z ∈ Icc 0 Z from ⟨Zp.le,le_rfl⟩))
      (sq_nonneg r)
    have eq : r^2*Z^2 = U.δ^2/4 := by unfold Z; field_simp [rp.ne']; ring
    nlinarith only [h,r2,eq]
  have hv : |valueColumn r Y (Z,L)| ≤ C₀/r^3 := by
    rw [valueColumn_physical_eq rp,abs_div,abs_of_pos (pow_pos rp _)]
    exact div_le_div_of_nonneg_right
      ((abs_sub ..).trans ((add_le_add hy hpar).trans_eq (by unfold C₀; ring))) (pow_nonneg rp.le _)
  have expBound : modelKernel Z ≤ 1/(2*Z^4) := by
    have b := Real.pow_div_factorial_le_exp (2*Z^2) (by positivity) 2
    norm_num at b
    have h : 2*Z^4 ≤ Real.exp (2*Z^2) := by nlinarith only [b]
    unfold modelKernel
    rw [show -2*Z^2 = -(2*Z^2) by ring,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) h
  change |modelKernel Z*valueColumn r Y (Z,L)| ≤ _
  rw [abs_mul,abs_of_pos (show 0 < modelKernel Z from Real.exp_pos _)]
  calc
    _ ≤ (1/(2*Z^4))*(C₀/r^3) := mul_le_mul expBound hv (abs_nonneg _) (by positivity)
    _ = terminalValueBudget U d*r := by
      unfold terminalValueBudget Z C₀
      field_simp [δp.ne',rp.ne']
      ring

variable {G : Set (Data ρ)} {n : ℕ} {T : Table n}
  {H C ℓ Bₘ Bᵥ KΓ Kf Df a E c : ℝ} {Ypair : Wing → Plane → ℝ}

set_option maxHeartbeats 1000000 in
/-- Uniform first value asymptotic of the actual chosen wing at x=0.
The constant is determined by the original weighted jets and the
finite Green calculation, with no prescribed center height. -/
theorem actual_one_wing_value_error
    (hn : normalized G) (hj : J ∈ G) (valid : U.valid)
    (pair : TransverseMatchingPair T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df a K E c Ypair)
    {a' M : ℝ} (data : ValueDataBounds J a' M) (ap : 0 < a) (ap' : 0 < a')
    (rp : 0 < r) (r1 : r ≤ 1) (Z1 : 1 ≤ U.δ/(2*r))
    (dp : 0 ≤ d) (kp : 0 ≤ K) (cp : 0 ≤ C) (mp : 0 ≤ M)
    (domain : ∀ w, ∀ p ∈ innerDomain U r, coords (innerPoint w r (Ypair w) p) (r^2) (r^2*p.2) ∈ disc ρ)
    (w : Wing) {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) :
    |valueColumn r (Ypair w) (0,L)-outward w*(slopeCoefficient J*(L-center J)/2)| ≤
      wingValueErrorBudget U d K C M (min a a')*r := by
  let Z := U.δ/(2*r)
  let P := valueErrorDensity U d K C M (min a a')
  let f := fun z => modelKernel z*valueForcing J w r (Ypair w) (z,L)
  let g := fun z => modelKernel z*modelValueForcing J w L z
  let I := ∫ z in 0..Z, f z
  let I₀ := ∫ z in 0..Z, g z
  let v := valueColumn r (Ypair w) (0,L)
  let T₀ := modelKernel Z*valueColumn r (Ypair w) (Z,L)
  let target := outward w*(slopeCoefficient J*(L-center J)/2)
  have zp : 0 < Z := div_pos valid.1 (by positivity)
  have δp := valid.1
  obtain ⟨cD,cDp,lower⟩ := hn.2.2.1
  have hD : J.1 3+2 ≠ 0 := (cDp.trans_le (lower J hj)).ne'
  have wing := pair.actual.selected.wings w
  obtain ⟨_,bc⟩ := actual_value_continuity hn hj wing rp (domain w) hl
  have kc : Continuous modelKernel := by unfold modelKernel; fun_prop
  have mc : Continuous (modelValueForcing J w L) := by
    unfold modelValueForcing valuePolynomial foldParabola
    fun_prop
  have err : |I-I₀| ≤ r*(∫ z in Ioi (0:ℝ), P z) :=
    integrate_error_to_halfline rp.le zp.le (kc.continuousOn.mul bc) (kc.continuousOn.mul mc.continuousOn)
      (value_error_density_integrable ..) (fun _ hz => value_error_density_nonneg dp kp cp mp hz)
      (fun z hz => actual_global_value_error pair data ap ap' rp r1 Z1 dp kp cp mp w hl hz)
  have terminal : |T₀| ≤ terminalValueBudget U d*r :=
    actual_value_terminal_bound valid wing rp r1 dp hl
  have model : |-I₀-target| ≤ (2*valueTailBudget U M/U.δ)*r :=
    (model_value_tail_error (w := w) mp data.coeff hD hl zp).trans_eq
      (by unfold Z; field_simp [δp.ne',rp.ne'])
  have green : v = T₀-I :=
    actual_value_green hn hj valid wing rp (domain w) hl (show Z ∈ Icc 0 Z from ⟨zp.le,le_rfl⟩)
  change |v-target| ≤ _
  rw [green,show T₀-I-target = (T₀-(I-I₀))+(-I₀-target) by ring]
  apply (abs_add_le ..).trans
  have h := abs_sub T₀ (I-I₀)
  unfold wingValueErrorBudget P at *
  nlinarith only [h,terminal,err,model,rp]

/-- Value profile of the *literal* repelling-minus-attracting physical
split, on the whole fixed detuning interval of the actual selected
continuous pair. This is an order-r C⁰ estimate of the normalized split,
not merely its already-known slope. -/
theorem actual_split_value_error
    (hn : normalized G) (hj : J ∈ G) (valid : U.valid)
    (pair : TransverseMatchingPair T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df a K E c Ypair)
    {a' M : ℝ} (data : ValueDataBounds J a' M) (ap : 0 < a) (ap' : 0 < a')
    (rp : 0 < r) (r1 : r ≤ 1) (Z1 : 1 ≤ U.δ/(2*r))
    (dp : 0 ≤ d) (kp : 0 ≤ K) (cp : 0 ≤ C) (mp : 0 ≤ M)
    (domain : ∀ w, ∀ p ∈ innerDomain U r, coords (innerPoint w r (Ypair w) p) (r^2) (r^2*p.2) ∈ disc ρ) :
    ∀ L ∈ Icc U.Llo U.Lhi,
      |split (innerFlowReading r Ypair) r (r^2*L)/r^3-slopeCoefficient J*(L-center J)| ≤
        splitValueErrorBudget U d K C M (min a a')*r := by
  intro L hl
  let v := fun w => valueColumn r (Ypair w) (0,L)
  let m := slopeCoefficient J*(L-center J)
  have one (w : Wing) := actual_one_wing_value_error hn hj valid pair data ap ap' rp r1 Z1 dp kp cp mp domain w hl
  have a := one .attracting
  have b := one .repelling
  change |v .attracting-(-1)*(m/2)| ≤ _ at a
  change |v .repelling-(1:ℝ)*(m/2)| ≤ _ at b
  rw [actual_split_value_identity rp]
  change |v .repelling-v .attracting-m| ≤ _
  rw [show v .repelling-v .attracting-m = (v .repelling-1*(m/2))-(v .attracting-(-1)*(m/2)) by ring]
  exact (abs_sub ..).trans (by unfold splitValueErrorBudget; linarith only [a,b])

end
end RKPilot.SmallStep.CompactFold.FlowLimit
