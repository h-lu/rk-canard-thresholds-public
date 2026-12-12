module
public import RKPilot.GeneralTableau.FlowValueJets

/-! A polynomial-Gaussian error on the entire expanding selected wing.
Where the weighted Taylor box ends, the true drift and physical height
room give a coarse estimate. Failure of smallness absorbs its inverse
powers of r into a fixed polynomial in 1+z; no Taylor estimate is
extrapolated outside its domain. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric MeasureTheory Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open scoped Topology ContDiff
noncomputable section

def valueSlowBudget (U : Uniform) (d M : ℝ) :=
  d+detuningWidth U+M*(d^2+d+2)

def valueCoarseBudget (U : Uniform) (d M t : ℝ) :=
  8*valueSlowBudget U d M+2*t+4*t*(d+t^2+1)+2*valueModelBudget U M t

def valueGlobalBudget (U : Uniform) (d K C M a t : ℝ) :=
  valueLocalBudget U K C M t+valueCoarseBudget U d M t*(valueScale U K C t/a)^4

def valueErrorDensity (U : Uniform) (d K C M a z : ℝ) :=
  modelKernel z*valueGlobalBudget U d K C M a (1+z)

theorem valueSlowBudget_nonneg (U : Uniform) {d M : ℝ} (dp : 0 ≤ d) (mp : 0 ≤ M) :
    0 ≤ valueSlowBudget U d M := by
  have := detuningWidth_nonneg U
  unfold valueSlowBudget
  positivity

theorem valueCoarseBudget_nonneg (U : Uniform) {d M t : ℝ}
    (dp : 0 ≤ d) (mp : 0 ≤ M) (tp : 0 ≤ t) :
    0 ≤ valueCoarseBudget U d M t := by
  have := valueSlowBudget_nonneg U dp mp
  have := valueModelBudget_nonneg U mp tp
  unfold valueCoarseBudget
  positivity

theorem valueGlobalBudget_nonneg (U : Uniform) {d K C M a t : ℝ}
    (dp : 0 ≤ d) (kp : 0 ≤ K) (cp : 0 ≤ C) (mp : 0 ≤ M) (tp : 0 ≤ t) :
    0 ≤ valueGlobalBudget U d K C M a t :=
  add_nonneg (valueLocalBudget_nonneg U kp cp mp tp)
    (mul_nonneg (valueCoarseBudget_nonneg U dp mp tp) (by positivity))

theorem value_error_density_nonneg {U : Uniform} {d K C M a z : ℝ}
    (dp : 0 ≤ d) (kp : 0 ≤ K) (cp : 0 ≤ C) (mp : 0 ≤ M) (zp : 0 ≤ z) :
    0 ≤ valueErrorDensity U d K C M a z :=
  mul_nonneg (Real.exp_pos _).le (valueGlobalBudget_nonneg U dp kp cp mp (by linarith))

theorem valueScale_mono (U : Uniform) {K C t u : ℝ}
    (kp : 0 ≤ K) (cp : 0 ≤ C) (tp : 0 ≤ t) (tu : t ≤ u) :
    valueScale U K C t ≤ valueScale U K C u := by
  unfold valueScale
  have e := add_le_add (coreScale_mono U kp tp tu) (windowJetBudget_mono U kp cp tp tu)
  have b : t^2 ≤ u^2 := by nlinarith only [mul_le_mul tu tu tp (tp.trans tu)]
  linarith only [e,b]

theorem CoreJets.enlarge {ρ : Radii} {J : Data ρ} {w : Wing} {r M N : ℝ}
    {Y : Plane → ℝ} {p : Plane} (j : CoreJets J w r Y p M)
    (rp : 0 ≤ r) (mn : M ≤ N) : CoreJets J w r Y p N := by
  have h := mul_le_mul_of_nonneg_right mn rp
  exact ⟨j.speed,j.fast.trans h,j.height.trans h,j.slow.trans h,
    j.fastY.trans h,j.slowY.trans mn,j.fastL.trans h,j.slowL.trans h⟩

variable {ρ : Radii} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
  {w : Wing} {r d K B Bₗₗ : ℝ} {Y : Plane → ℝ}

theorem actual_physical_height_bound (g : InnerFlowWing J φ U w d r K B Bₗₗ Y)
    {p : Plane} (hp : p ∈ innerDomain U r) (dp : 0 ≤ d) :
    |Y p| ≤ d := by
  exact (norm_snd_le (innerPoint w r Y p)).trans ((g.room p hp).trans (by linarith))

/-- A coarse global slow-rate bound, using the actual field and the
true graph's physical room. The original bounded remainder is retained. -/
theorem actual_value_slow_bound {a M : ℝ} (g : InnerFlowWing J φ U w d r K B Bₗₗ Y)
    (data : ValueDataBounds J a M) (rp : 0 < r) (r1 : r ≤ 1)
    (dp : 0 ≤ d) (mp : 0 ≤ M) {p : Plane} (hp : p ∈ innerDomain U r) :
    |(flowRates J w r Y p).2| ≤ valueSlowBudget U d M := by
  let x := outward w*(r*p.1)
  let y := Y p
  let L := p.2
  let s := flowState w r Y p
  have xB : |x| ≤ d :=
    (norm_fst_le (innerPoint w r Y p)).trans ((g.room p hp).trans (by linarith))
  have yB : |y| ≤ d := actual_physical_height_bound g hp dp
  have r2 : r^2 ≤ 1 := by nlinarith only [mul_le_mul r1 r1 rp.le zero_le_one]
  have lambdaB : |r^2*L| ≤ detuningWidth U := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    simpa using mul_le_mul r2 (detuning_le_width hp.2) (abs_nonneg _) zero_le_one
  have x2 : |x^2| ≤ d^2 := by
    rw [abs_pow]
    nlinarith only [mul_le_mul xB xB (abs_nonneg _) dp]
  have coeff (i : Fin 7) (u v : ℝ) (b : |u| ≤ v) : |J.1 i*u| ≤ M*v := by
    rw [abs_mul]
    exact mul_le_mul (data.coeff i) b (abs_nonneg _) mp
  have rg : |slowValueRemainder J s| ≤ M :=
    (extended_remainder_abs_le ..).trans data.slowNorm
  change |x-r^2*L+J.1 4*x^2+J.1 5*y+J.1 6*r^2+slowValueRemainder J s| ≤ _
  have b0 := (abs_sub ..).trans (add_le_add xB lambdaB)
  have b1 := (abs_add_le ..).trans (add_le_add b0 (coeff 4 _ _ x2))
  have b2 := (abs_add_le ..).trans (add_le_add b1 (coeff 5 _ _ yB))
  have b3 := (abs_add_le ..).trans (add_le_add b2 (coeff 6 _ _ (by rwa [abs_of_nonneg (sq_nonneg r)] : |r^2| ≤ 1)))
  exact ((abs_add_le ..).trans (add_le_add b3 rg)).trans_eq (by unfold valueSlowBudget; ring)

theorem valueColumn_physical_eq (rp : 0 < r) (p : Plane) :
    valueColumn r Y p = (Y p-r^2*foldParabola p.1)/r^3 := by
  unfold valueColumn
  field_simp [rp.ne']

/-- Physical room permits a coarse inverse-cubic bound even before
the inner core approximation is available. -/
theorem value_column_coarse_bound {t z L : ℝ}
    (rp : 0 < r) (r1 : r ≤ 1) (hz : z ∈ Icc 0 t) (hy : |Y (z,L)| ≤ d) :
    |valueColumn r Y (z,L)| ≤ (d+t^2+1)/r^3 := by
  have r2 : r^2 ≤ 1 := by nlinarith only [mul_le_mul r1 r1 rp.le zero_le_one]
  rw [valueColumn_physical_eq rp,abs_div,abs_of_pos (pow_pos rp _)]
  apply div_le_div_of_nonneg_right _ (pow_nonneg rp.le 3)
  have b : |r^2*foldParabola z| ≤ t^2+1 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    simpa using mul_le_mul r2 (parabola_abs_bound hz) (abs_nonneg _) zero_le_one
  exact (abs_sub ..).trans ((add_le_add hy b).trans_eq (by ring))

set_option maxHeartbeats 800000 in
/-- Coarse actual forcing comparison; only the true drift, graph room,
bounded original data and the closed detuning interval are used here. -/
theorem actual_coarse_value_error {a M t z L : ℝ}
    (g : InnerFlowWing J φ U w d r K B Bₗₗ Y) (data : ValueDataBounds J a M)
    (rp : 0 < r) (r1 : r ≤ 1) (dp : 0 ≤ d) (mp : 0 ≤ M)
    (hz : z ∈ Icc 0 t) (hp : (z,L) ∈ innerDomain U r) :
    |valueForcing J w r Y (z,L)-modelValueForcing J w L z| ≤
      valueCoarseBudget U d M t/r^3 := by
  let A := dividedFast J w r Y (z,L)
  let v := valueColumn r Y (z,L)
  let b := outward w*((flowRates J w r Y (z,L)).2/r)
  let G := valueSlowBudget U d M
  let P := valueModelBudget U M t
  have tp := hz.1.trans hz.2
  have G0 : 0 ≤ G := valueSlowBudget_nonneg U dp mp
  have P0 : 0 ≤ P := valueModelBudget_nonneg U mp tp
  have ap : 0 < A := (by norm_num : (0:ℝ) < 1/8).trans_le (actual_value_divisor g rp hp).1
  have den : 1/A ≤ 8 := (div_le_iff₀ ap).mpr (by linarith only [(actual_value_divisor g rp hp).1])
  have bB : |b| ≤ G/r := by
    unfold b
    rw [abs_mul,outward_abs,one_mul,abs_div,abs_of_pos rp]
    exact div_le_div_of_nonneg_right (actual_value_slow_bound g data rp r1 dp mp hp) rp.le
  have bA : |b/A| ≤ 8*G/r := by
    rw [div_eq_mul_one_div,abs_mul,abs_of_pos (one_div_pos.mpr ap)]
    exact (mul_le_mul bB den (one_div_pos.mpr ap).le (by positivity)).trans_eq (by ring)
  have b2 : |2*z| ≤ 2*t := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg hz.1]
    exact mul_le_mul_of_nonneg_left hz.2 (by norm_num)
  have r2 : r^2 ≤ 1 := by nlinarith only [mul_le_mul r1 r1 rp.le zero_le_one]
  have r32 : r^3 ≤ r^2 := by nlinarith only [mul_le_of_le_one_right (sq_nonneg r) r1]
  have r31 : r^3 ≤ 1 := r32.trans r2
  have dB : |(b/A-2*z)/r| ≤ (8*G+2*t)/r^3 := by
    rw [abs_div,abs_of_pos rp]
    apply (div_le_div_of_nonneg_right ((abs_sub ..).trans (add_le_add bA b2)) rp.le).trans
    calc
      (8*G/r+2*t)/r = (8*G+2*t*r)/r^2 := by field_simp [rp.ne']
      _ ≤ (8*G+2*t)/r^2 := div_le_div_of_nonneg_right (by
          nlinarith only [mul_le_of_le_one_right tp r1]) (sq_nonneg r)
      _ ≤ (8*G+2*t)/r^3 := div_le_div_of_nonneg_left (by positivity) (pow_pos rp _) r32
  have vB : |4*z*v| ≤ (4*t*(d+t^2+1))/r^3 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),abs_of_nonneg hz.1]
    have b := value_column_coarse_bound rp r1 hz (actual_physical_height_bound g hp dp)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hz.2 (by norm_num)) b (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have mB : |modelValueForcing J w L z| ≤ 2*P/r^3 := by
    apply (model_value_forcing_bound mp data.coeff w hp.2 hz).trans
    exact (le_div_iff₀ (pow_pos rp _)).mpr
      (mul_le_of_le_one_right (by positivity : 0 ≤ 2*P) r31)
  unfold valueForcing
  change |(b/A-2*z)/r-4*z*v-modelValueForcing J w L z| ≤ _
  exact ((abs_sub ..).trans (add_le_add ((abs_sub ..).trans (add_le_add dB vB)) mB)).trans_eq
    (by unfold valueCoarseBudget G P; ring)

variable {n : ℕ} {T : Table n} {H C ℓ Bₘ Bᵥ KΓ Kf Df a E c : ℝ}
  {Ypair : Wing → Plane → ℝ}

set_option maxHeartbeats 1000000 in
/-- Pointwise value comparison over the entire genuine expanding inner
interval. The Gaussian later used in Green's formula is the exact
integrating factor for the compensated value equation. -/
theorem actual_global_value_error
    (pair : TransverseMatchingPair T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df a K E c Ypair)
    {a' M : ℝ} (data : ValueDataBounds J a' M) (ap : 0 < a) (ap' : 0 < a')
    (rp : 0 < r) (r1 : r ≤ 1) (Z1 : 1 ≤ U.δ/(2*r))
    (dp : 0 ≤ d) (kp : 0 ≤ K) (cp : 0 ≤ C) (mp : 0 ≤ M)
    (w : Wing) {L z : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) (hz : z ∈ Icc 0 (U.δ/(2*r))) :
    |modelKernel z*valueForcing J w r (Ypair w) (z,L)-modelKernel z*modelValueForcing J w L z| ≤
      r*valueErrorDensity U d K C M (min a a') z := by
  let t := max 1 z
  let u := 1+z
  let a₀ := min a a'
  let q := valueScale U K C u
  have a0p : 0 < a₀ := lt_min ap ap'
  have tp : 0 ≤ t := zero_le_one.trans (le_max_left ..)
  have tu : t ≤ u := max_le (by dsimp [u]; linarith only [hz.1]) (by dsimp [u]; linarith)
  have up := tp.trans tu
  have zt : z ∈ Icc 0 t := ⟨hz.1,le_max_right ..⟩
  have zu : z ∈ Icc 0 u := ⟨hz.1,zt.2.trans tu⟩
  have cap : t ≤ U.δ/(2*r) := max_le Z1 hz.2
  have cp0 := valueCoarseBudget_nonneg U dp mp up
  have loc0 := valueLocalBudget_nonneg U kp cp mp up
  have ep : 0 ≤ modelKernel z := (Real.exp_pos _).le
  have err : |valueForcing J w r (Ypair w) (z,L)-modelValueForcing J w L z| ≤
      r*valueGlobalBudget U d K C M a₀ u := by
    by_cases small : q*r < a₀
    · have cs : coreScale U K t*r < a := by
        have qle := (valueScale_ge_core U kp cp tp).trans (valueScale_mono U kp cp tp tu)
        exact ((mul_le_mul_of_nonneg_right qle rp.le).trans_lt small).trans_le (min_le_left ..)
      have j := (pair.core t (le_max_left ..) cap cs w L hl z zt).1
      have ju := j.enlarge rp.le (windowJetBudget_mono U kp cp tp tu)
      have err := actual_local_value_error rp r1 kp cp mp data zu hl
        (small.trans_le (min_le_right ..)) ju
      calc
        _ ≤ valueLocalBudget U K C M u*r := err
        _ ≤ r*valueGlobalBudget U d K C M a₀ u := by
          unfold valueGlobalBudget
          have e := mul_nonneg cp0 (show 0 ≤ (valueScale U K C u/a₀)^4 by positivity)
          nlinarith only [mul_nonneg e rp.le]
    · have energy : 1/r ≤ q/a₀ := by
        rw [div_le_div_iff₀ rp a0p,one_mul]
        exact (not_lt.mp small)
      have inv : 1/r^3 ≤ r*(q/a₀)^4 := by
        calc
          1/r^3 = r*(1/r)^4 := by field_simp [rp.ne']
          _ ≤ r*(q/a₀)^4 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (one_div_pos.mpr rp).le energy 4) rp.le
      have out := actual_coarse_value_error (pair.actual.selected.wings w) data rp r1 dp mp zu ⟨hz,hl⟩
      calc
        _ ≤ valueCoarseBudget U d M u/r^3 := out
        _ = valueCoarseBudget U d M u*(1/r^3) := by ring
        _ ≤ valueCoarseBudget U d M u*(r*(q/a₀)^4) := mul_le_mul_of_nonneg_left inv cp0
        _ ≤ r*valueGlobalBudget U d K C M a₀ u := by
          unfold valueGlobalBudget q
          nlinarith only [mul_nonneg rp.le loc0]
  rw [← mul_sub,abs_mul,abs_of_nonneg ep]
  exact (mul_le_mul_of_nonneg_left err ep).trans_eq (by unfold valueErrorDensity u a₀; ring)

end
end RKPilot.SmallStep.CompactFold.FlowLimit
