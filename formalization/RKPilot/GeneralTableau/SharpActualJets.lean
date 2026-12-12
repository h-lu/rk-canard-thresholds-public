module
public import RKPilot.GeneralTableau.SharpWeights

/-! All leading coefficient estimates below concern readings of the
original selected pair. A compact-window estimate is extended to a
polynomial bound on the expanding interval by using the true drift
and size outside the weighted Taylor box. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit
open ActualGluedWingReadback
open scoped ContDiff
noncomputable section

theorem scaled_flow_state {r : ℝ} (rp : 0 < r) (w : Wing) (Y : Plane → ℝ) (L z : ℝ) :
    scaledState w r L (z,scaledReading r Y L z) = flowState w r Y (z,L) := by
  rw [scaledState_apply,chart_reading rp]; rfl

theorem scaled_flow_rates {ρ : Radii} (J : Data ρ) {r : ℝ} (rp : 0 < r)
    (w : Wing) (Y : Plane → ℝ) (L z : ℝ) :
    scaledRates J w r L (z,scaledReading r Y L z) =
      (dividedFast J w r Y (z,L),outward w*((flowRates J w r Y (z,L)).2/r)) := by
  rw [scaledRates,scaled_flow_state rp,rateRead_apply]; congr 1
  unfold flowRates
  ring

theorem height_column_read {ρ : Radii} (J : Data ρ) {r : ℝ} (rp : 0 < r)
    (w : Wing) (p : Plane × Plane) :
    (scaledColumn J w r p (0,1)).1 =
      (fderiv ℝ (physicalRates J) p heightAxis).1 := by
  have eq : stateChart w r (0,1) = (r^2) • heightAxis := by
    rw [stateChart_apply,physicalChart_apply]
    simp [heightAxis]
  rw [scaledColumn,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,eq,map_smul,rateRead_apply]
  simp only [Prod.smul_fst,smul_eq_mul]
  field_simp [rp.ne']

/-- Use the vertical derivative of the original scaled field for the
normal secant at coincident heights. A value chosen arbitrarily there
would preserve the unshifted recurrence but need not preserve the
first radius coefficient after a height translation. -/
def flowNormalColumn {ρ : Radii} (J : Data ρ) (w : Wing) (r L : ℝ)
    (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  let D := scaledColumn J w r (scaledState w r L (z,f z)) (0,1)
  D.2-spatialSlope J w r L f z*D.1

theorem slow_column_read {ρ : Radii} (J : Data ρ) {r : ℝ} (rp : 0 < r)
    (w : Wing) (p : Plane × Plane) :
    (scaledColumn J w r p (0,1)).2 =
      outward w*r*(fderiv ℝ (physicalRates J) p heightAxis).2 := by
  have eq : stateChart w r (0,1) = (r^2) • heightAxis := by
    rw [stateChart_apply,physicalChart_apply]
    simp [heightAxis]
  rw [scaledColumn,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,eq,map_smul,rateRead_apply]
  simp only [Prod.smul_snd,smul_eq_mul]
  field_simp [rp.ne']

theorem actual_vertical_column_bounds {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {U : Uniform} {φ : ℝ → ℝ} {w : Wing} {b Kb d r L : ℝ} {f : ℝ → ℝ}
    (box : FieldBox Ω ρ G b Kb (1/128)) (hj : J ∈ G) (rp : 0 < r)
    (bf : ScaledReadingBounds J φ U w b d r L Kb f)
    (reg : ∀ q : Plane × Plane, ‖q‖ ≤ b → ContDiffAt ℝ ω (physicalRates J) q)
    (db : ∀ q : Plane × Plane, ‖q‖ < b → ‖fderiv ℝ (physicalRates J) q‖ ≤ Kb)
    {z : ℝ} (hz : z ∈ innerInterval U r) :
    let D := scaledColumn J w r (scaledState w r L (z,f z)) (0,1)
    (-D.1) ∈ Icc (1/2:ℝ) 2 ∧ |D.2| ≤ r*Kb := by
  dsimp only
  let q := physicalChart w r (z,f z)
  let s : Plane × Plane := (q,(r^2,r^2*L))
  let D := fderiv ℝ (physicalRates J) s heightAxis
  have ss : scaledState w r L (z,f z) = s := scaledState_apply ..
  have sr : ‖s‖ ≤ b/2 := ss ▸ bf.box z hz
  have bp := box.radius_pos
  have col : ‖D‖ ≤ Kb := by
    have e := (fderiv ℝ (physicalRates J) s).le_of_opNorm_le
      (db s (sr.trans_lt (half_lt_self bp))) heightAxis
    rw [show ‖heightAxis‖ = 1 by norm_num [heightAxis,Prod.norm_def],mul_one] at e
    exact e
  have vertical : -D.1 ∈ Icc (1/2:ℝ) 2 := by
    have line : HasDerivAt (fun y : ℝ => (((q.1,y),(r^2,r^2*L)):Plane × Plane)) heightAxis q.2 :=
      ((hasDerivAt_const _ q.1).prodMk (hasDerivAt_id' _)).prodMk (hasDerivAt_const _ _)
    have dd := ((reg s (sr.trans (by linarith only [bp]))).differentiableAt (by simp)).hasFDerivAt
    have c := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt q.2 (dd.comp_hasDerivAt q.2 line)
    change HasDerivAt (fun y => (parts J (r^2) (r^2*L) (q.1,y)).1) D.1 q.2 at c
    obtain ⟨qr,pr⟩ := norm_prod_le_iff.mp sr
    obtain ⟨b1,b2⟩ := norm_prod_le_iff.mp pr
    have margin := fast_vertical box (by norm_num) hj (qr.trans_lt (half_lt_self bp))
      (b1.trans (by linarith only [bp])) (b2.trans (by linarith only [bp])) c.differentiableAt
    rw [c.deriv] at margin
    exact ⟨by linarith only [(abs_le.mp margin).2],by linarith only [(abs_le.mp margin).1]⟩
  rw [height_column_read J rp,slow_column_read J rp,ss]
  refine ⟨vertical,?_⟩
  rw [abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos rp]
  exact mul_le_mul_of_nonneg_left ((norm_snd_le D).trans col) rp.le

theorem flow_normal_column_bounds {r z p A b K E : ℝ} (rp : 0 < r) (z0 : 0 ≤ z)
    (K0 : 0 ≤ K) (E0 : 0 ≤ E) (col : -A ∈ Icc (1/2:ℝ) 2) (slow : |b| ≤ r*K)
    (low : z/1152-2*(3*E+K)*r ≤ p) :
    z/2304-(12*E+5*K)*r ≤ b-p*A ∧ |b-p*A| ≤ r*K+2*|p| := by
  have az : 0 ≤ -A := by linarith only [col.1]
  have e := mul_le_mul_of_nonneg_right low az
  have b1 := mul_le_mul_of_nonneg_left col.1 (show 0 ≤ z/1152 by positivity)
  have b2 := mul_le_mul_of_nonneg_left col.2 (show 0 ≤ 2*(3*E+K)*r by positivity)
  refine ⟨?_,?_⟩
  · nlinarith only [e,b1,b2,(abs_le.mp slow).1]
  · have a : |A| ≤ 2 := by
      rw [← abs_neg A,abs_of_nonneg az]; exact col.2
    exact (abs_sub ..).trans (by
      rw [abs_mul]
      have b := mul_le_mul_of_nonneg_left a (abs_nonneg p)
      linarith only [slow,b])

def coreScaleFactor (U : Uniform) (K : ℝ) :=
  2*(1+K)+tubeBudget U+detuningWidth U+2

def coreJetFactor (U : Uniform) (K C : ℝ) :=
  103*(K*(coreScaleFactor U K)^3+C+1)

theorem core_scale_power {U : Uniform} {K t z : ℝ} (K0 : 0 ≤ K)
    (t0 : 0 ≤ t) (tup : t ≤ 1+z) (z0 : 0 ≤ z) :
    coreScale U K t ≤ coreScaleFactor U K*(1+z)^2 := by
  have s1 : 1 ≤ 1+z := by linarith
  have v := pow_le_pow_left₀ t0 tup 2
  have p : 1 ≤ (1+z)^2 := one_le_pow₀ s1
  have q := pow_le_pow_right₀ s1 (show 1 ≤ 2 by decide)
  have b0 : 0 ≤ tubeBudget U+detuningWidth U+1 := by unfold tubeBudget detuningWidth; positivity
  have l := mul_le_mul_of_nonneg_left v (show 0 ≤ 2*(1+K) by positivity)
  have g := mul_le_mul_of_nonneg_left p b0
  unfold coreScale coreScaleFactor
  nlinarith only [l,g,tup,q]

theorem core_jet_power {U : Uniform} {K C t z : ℝ} (K0 : 0 ≤ K) (C0 : 0 ≤ C)
    (t0 : 0 ≤ t) (tup : t ≤ 1+z) (z0 : 0 ≤ z) :
    windowJetBudget U K C t ≤ coreJetFactor U K C*(1+z)^6 := by
  have s1 : 1 ≤ 1+z := by linarith
  have q := pow_le_pow_left₀ (coreScale_pos U K0 t0).le (core_scale_power K0 t0 tup z0) 3
  rw [mul_pow,← pow_mul] at q
  norm_num at q
  have p : 1+z ≤ (1+z)^6 := by simpa only [pow_one] using
    (pow_le_pow_right₀ s1 (show 1 ≤ 6 by decide))
  have c := mul_le_mul_of_nonneg_left (tup.trans p) C0
  have a := mul_le_mul_of_nonneg_left q K0
  have sq : 1 ≤ (1+z)^6 := one_le_pow₀ s1
  unfold windowJetBudget coreError coreJetFactor
  nlinarith only [a,c,sq]

def flowModelBudget (U : Uniform) (K C Kb a : ℝ) : ℝ :=
  coreJetFactor U K C+(5+Kb*pointSizeBudget U Kb+1+Kb+1)*(coreScaleFactor U K/a)

theorem flowModelBudget_nonneg (U : Uniform) {K C Kb a : ℝ}
    (K0 : 0 ≤ K) (C0 : 0 ≤ C) (Kb0 : 0 ≤ Kb) (ap : 0 < a) :
    0 ≤ flowModelBudget U K C Kb a := by
  have q : 0 ≤ coreScaleFactor U K := by unfold coreScaleFactor tubeBudget detuningWidth; positivity
  have p : 0 ≤ pointSizeBudget U Kb := by unfold pointSizeBudget pointTubeBudget detuningWidth; positivity
  unfold flowModelBudget coreJetFactor
  positivity

/-- This is the actual continuous speed, slow rate and vertical fast
column on the entire closed expanding interval. The core statement
in the parent need only be used when its own small weighted-box
hypothesis is valid. -/
theorem actual_flow_model_jets {ρ : Radii} {n : ℕ} {J : Data ρ}
    {T : Table n} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
    {d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c Kb b L : ℝ} {Y : Wing → Plane → ℝ}
    (pair : TransverseMatchingPair T J φ U d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c Y)
    (rp : 0 < r) (ap : 0 < a) (bp : 0 < b) (K0 : 0 ≤ K) (C0 : 0 ≤ C) (Kb0 : 0 ≤ Kb)
    (Z1 : 1 ≤ U.δ/(2*r)) (hl : L ∈ Icc U.Llo U.Lhi)
    (bf : ScaledReadingBounds J φ U w b d r L Kb (scaledReading r (Y w) L))
    (db : ∀ q : Plane × Plane, ‖q‖ < b → ‖fderiv ℝ (physicalRates J) q‖ ≤ Kb)
    {z : ℝ} (hz : z ∈ innerInterval U r) :
    let f := scaledReading r (Y w) L
    let V := scaledRates J w r L
    let D := flowModelBudget U K C Kb a
    |(V (z,f z)).1-1/2| ≤ D*r*(1+z)^6 ∧
    |(V (z,f z)).2-z| ≤ D*r*(1+z)^6 ∧
    |(scaledColumn J w r (scaledState w r L (z,f z)) (0,1)).1+1| ≤ D*r*(1+z)^6 := by
  dsimp only
  let f := scaledReading r (Y w) L
  let V := scaledRates J w r L
  let D := flowModelBudget U K C Kb a
  let q := coreScaleFactor U K
  let P := pointSizeBudget U Kb
  let Kc := coreJetFactor U K C
  have z0 := hz.1
  have zp : 0 < 1+z := by positivity
  have z1 : 1 ≤ 1+z := by linarith
  have P0 : 0 ≤ P := by unfold P pointSizeBudget pointTubeBudget detuningWidth; positivity
  have q0 : 0 < q := by unfold q coreScaleFactor tubeBudget detuningWidth; positivity
  have Kc0 : 0 ≤ Kc := by unfold Kc coreJetFactor; positivity
  have D0 := flowModelBudget_nonneg U K0 C0 Kb0 ap
  have KcD : Kc ≤ D := by
    unfold D flowModelBudget
    change Kc ≤ Kc+_
    have b : 0 ≤ (5+Kb*P+1+Kb+1)*(q/a) := by positivity
    linarith only [b]
  let t := max 1 z
  have t1 : 1 ≤ t := le_max_left ..
  have t0 := zero_le_one.trans t1
  have ts : t ≤ 1+z := max_le z1 (by linarith)
  have cap : t ≤ U.δ/(2*r) := max_le Z1 hz.2
  have zt : z ∈ Icc 0 t := ⟨z0,le_max_right ..⟩
  have power := core_jet_power (U := U) K0 C0 t0 ts z0
  have sqpower := core_scale_power (U := U) K0 t0 ts z0
  have read := scaled_flow_rates J rp w (Y w) L z
  change V (z,f z) = _ at read
  have colEq : (scaledColumn J w r (scaledState w r L (z,f z)) (0,1)).1 =
      (heightRateColumn J w r (Y w) (z,L)).1 := by
    rw [height_column_read J rp,scaled_flow_state rp w (Y w) L z]
    rfl
  by_cases small : coreScale U K t*r < a
  · obtain ⟨jet,_,_⟩ := pair.core t t1 cap small w L hl z zt
    have estimate : windowJetBudget U K C t*r ≤ D*r*(1+z)^6 := by
      have m := mul_le_mul_of_nonneg_right (power.trans (mul_le_mul_of_nonneg_right KcD (by positivity : 0 ≤ (1+z)^6))) rp.le
      nlinarith only [m]
    refine ⟨?_,?_,?_⟩
    · change |(V (z,f z)).1-1/2| ≤ D*r*(1+z)^6
      rw [read]; exact jet.fast.trans estimate
    · change |(V (z,f z)).2-z| ≤ D*r*(1+z)^6
      rw [read]
      have eq : outward w*((flowRates J w r (Y w) (z,L)).2/r)-z =
        outward w*((flowRates J w r (Y w) (z,L)).2/r-outward w*z) := by
        have h := outward_sq w
        calc
          _ = outward w*((flowRates J w r (Y w) (z,L)).2/r)-(outward w)^2*z := by rw [h,one_mul]
          _ = _ := by ring
      rw [eq,abs_mul,outward_abs,one_mul]
      exact jet.slow.trans estimate
    · rw [colEq]; exact jet.fastY.trans estimate
  · have absorb : 1 ≤ (q/a)*r*(1+z)^2 := by
      have le := (not_lt.mp small).trans (mul_le_mul_of_nonneg_right sqpower rp.le)
      have eq : (q/a)*r*(1+z)^2 = (q*(1+z)^2*r)/a := by ring
      rw [eq,le_div_iff₀ ap,one_mul]
      exact le
    have fast : |(V (z,f z)).1-1/2| ≤ 5 := by
      obtain ⟨lo,hi⟩ := bf.fast z hz
      exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
    have slow' : |(V (z,f z)).2-z| ≤ (Kb*P+1)*(1+z) := by
      have s := bf.slow z hz
      exact (abs_sub ..).trans (by rw [abs_of_nonneg z0]; nlinarith only [s])
    have column : |(scaledColumn J w r (scaledState w r L (z,f z)) (0,1)).1+1| ≤ Kb+1 := by
      rw [colEq]
      have st := bf.box z hz
      change ‖scaledState w r L (z,f z)‖ ≤ b/2 at st
      have x := db _ (st.trans_lt (half_lt_self bp))
      have e := norm_fst_le (fderiv ℝ (physicalRates J) (scaledState w r L (z,f z)) heightAxis)
      have bnd := (fderiv ℝ (physicalRates J) (scaledState w r L (z,f z))).le_of_opNorm_le x heightAxis
      rw [show ‖heightAxis‖ = 1 from by norm_num [heightAxis,Prod.norm_def],mul_one] at bnd
      rw [scaled_flow_state rp w (Y w) L z] at e bnd
      have h : |(heightRateColumn J w r (Y w) (z,L)).1| ≤ Kb := e.trans bnd
      exact (abs_add_le ..).trans (add_le_add h (by norm_num))
    have budget (x : ℝ) (x0 : 0 ≤ x) (xb : x ≤ 5+Kb*P+1+Kb+1) :
        x*(1+z) ≤ D*r*(1+z)^6 := by
      have u := mul_le_mul_of_nonneg_right absorb (show 0 ≤ x*(1+z) by positivity)
      have v := mul_le_mul_of_nonneg_right xb (show 0 ≤ q/a by positivity)
      have w : x*(q/a) ≤ D := by unfold D flowModelBudget; change x*(q/a) ≤ Kc+_; linarith only [v,Kc0]
      have c := mul_le_mul_of_nonneg_right w (show 0 ≤ r*(1+z)^3 by positivity)
      have s := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ z1 (show 3 ≤ 6 by decide)) (mul_nonneg D0 rp.le)
      simp only [pow_succ] at u ⊢
      nlinarith only [u,c,s]
    refine ⟨fast.trans ?_,slow'.trans (budget _ (by positivity) (by nlinarith)),column.trans ?_⟩
    · have e := budget 5 (by norm_num) (by nlinarith only [mul_nonneg Kb0 P0,Kb0])
      nlinarith only [e,z0]
    · have e := budget (Kb+1) (by positivity) (by nlinarith only [mul_nonneg Kb0 P0])
      nlinarith only [e,mul_nonneg (show 0 ≤ Kb+1 by positivity) z0]

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
