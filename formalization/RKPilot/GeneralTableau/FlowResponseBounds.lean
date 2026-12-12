module
public import RKPilot.GeneralTableau.FlowResponseGreen
import all RKPilot.GeneralTableau.ActualCollar
import all RKPilot.GeneralTableau.Field

/-! A true Gaussian envelope for the normal detuning propagator, and
polynomial forcing on the whole retained continuous inner interval.
These are estimates on the coefficients *along* the selected graphs. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric MeasureTheory Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open scoped Topology ContDiff
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
  {w : Wing} {r d K B Bₗₗ : ℝ} {Y : Plane → ℝ}

def detuningWidth (U : Uniform) := |U.Llo|+|U.Lhi|

def tubeBudget (U : Uniform) := 6+2*(1+detuningWidth U)

def slowErrorBudget (U : Uniform) (Kf : ℝ) := Kf*(tubeBudget U+1+detuningWidth U)

def responseLoss (U : Uniform) (Kf : ℝ) := 8*Kf+128*slowErrorBudget U Kf

def forcingBudget (U : Uniform) (Kf Df : ℝ) :=
  8*Kf+64*(6+slowErrorBudget U Kf)*Df*(2*Kf+1+tubeBudget U+1+detuningWidth U)

theorem detuningWidth_nonneg (U : Uniform) : 0 ≤ detuningWidth U := by unfold detuningWidth; positivity

theorem detuning_le_width {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) : |L| ≤ detuningWidth U := by
  unfold detuningWidth
  exact abs_le.mpr ⟨by linarith only [hl.1,neg_abs_le U.Llo,abs_nonneg U.Lhi],
    by linarith only [hl.2,le_abs_self U.Lhi,abs_nonneg U.Llo]⟩

/-- Positive fast drift and the transverse field inequality place the
actual continuous graph in a divided slow tube. -/
theorem actual_flow_slow_tube {a Kf : ℝ}
    (box : FieldBox Ω ρ G a Kf (1/128)) (hj : J ∈ G) (valid : U.valid)
    (region : U.stageRegion = ball 0 d) (da : d ≤ a) (dp : 0 < d)
    (rp : 0 < r) (crit : critical J U φ)
    (g : InnerFlowWing J φ U w d r K B Bₗₗ Y)
    (params : ∀ L ∈ Icc U.Llo U.Lhi, r^2 ≤ a ∧ |r^2*L| ≤ a)
    {p : Plane} (hp : p ∈ innerDomain U r) :
    let x := outward w*(r*p.1)
    |Y p-φ x| ≤ tubeBudget U*r^2 ∧
    |(flowRates J w r Y p).2-(parts J 0 0 (x,φ x)).2| ≤ slowErrorBudget U Kf*r^2 := by
  let x := outward w*(r*p.1)
  let q := innerPoint w r Y p
  let c : Plane := (x,φ x)
  let v := r^2
  let Λ := detuningWidth U
  let f := (flowRates J w r Y p).1
  have vp : 0 < v := sq_pos_of_pos rp
  have lp := detuningWidth_nonneg U
  have kp := zero_le_one.trans box.bound_one
  have xn : |x| = r*p.1 := by
    unfold x
    rw [abs_mul,show |outward w| = 1 by cases w <;> norm_num [outward],one_mul,abs_of_nonneg (mul_nonneg rp.le hp.1.1)]
  have xr : |x| ≤ U.δ/2 := by
    rw [xn]; nlinarith only [(le_div_iff₀ (by positivity : 0 < 2*r)).mp hp.1.2]
  have xc : x ∈ Icc (-2*U.δ) (2*U.δ) := by
    obtain ⟨lo,hi⟩ := abs_le.mp xr
    exact ⟨by linarith only [lo,valid.1],by linarith only [hi,valid.1]⟩
  have qc : ‖c‖ ≤ a := by
    have h := valid.2.2.2.2.2.2.2 (crit.2.2 x xc).2
    rw [region,mem_ball_zero_iff] at h
    exact h.le.trans da
  have qd : ‖q‖ ≤ a := (g.room p hp).trans (by linarith only [da,dp])
  have param := params p.2 hp.2
  have qb : ‖coords q v (v*p.2)‖ ≤ a :=
    coords_le qd (by rw [abs_of_nonneg vp.le]; exact param.1) param.2
  have cb : ‖coords c 0 0‖ ≤ a :=
    coords_le qc (by simpa using box.radius_pos.le) (by simpa using box.radius_pos.le)
  have dist : ‖coords q v (v*p.2)-coords c 0 0‖ ≤ |Y p-φ x|+v*(1+Λ) := by
    rw [coords_sub,sub_zero,sub_zero]
    apply coords_le
    · change ‖((x,Y p):Plane)-(x,φ x)‖ ≤ _
      rw [Prod.norm_def]
      change max |x-x| |Y p-φ x| ≤ _
      rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
      exact le_add_of_nonneg_right (mul_nonneg vp.le (by dsimp [Λ]; linarith only [lp]))
    · rw [abs_of_pos vp]; nlinarith only [abs_nonneg (Y p-φ x),mul_nonneg vp.le lp]
    · rw [abs_mul,abs_of_pos vp]
      nlinarith only [abs_nonneg (Y p-φ x),mul_le_mul_of_nonneg_left (detuning_le_width hp.2) vp.le,vp]
  have drift := (g.tangent p hp).1
  have fb : 0 ≤ f ∧ f ≤ 3*v := ⟨(by positivity : 0 ≤ r^2/8).trans drift.1,drift.2⟩
  have h := (box.transverse J hj q c v 0 (v*p.2) 0 rfl qb cb).trans
    (mul_le_mul_of_nonneg_left dist (by norm_num : 0 ≤ (1/128:ℝ)))
  rw [(crit.2.2 x xc).1,add_zero] at h
  change |(Y p+f)-φ x| ≤ _ at h
  have tri := abs_sub_le (Y p) (Y p+f) (φ x)
  rw [show Y p-(Y p+f) = -f by ring,abs_neg,abs_of_nonneg fb.1] at tri
  have H : |Y p-φ x| ≤ tubeBudget U*v := by
    unfold tubeBudget
    change |Y p-φ x| ≤ (6+2*(1+Λ))*v
    nlinarith only [tri,h,fb.2,abs_nonneg (Y p-φ x),mul_nonneg vp.le (show 0 ≤ 1+Λ by linarith)]
  have slow := (norm_snd_le _).trans ((box.lipschitz J hj q c v 0 (v*p.2) 0 qb cb).trans
    (mul_le_mul_of_nonneg_left dist kp))
  change |(flowRates J w r Y p).2-(parts J 0 0 (x,φ x)).2| ≤ _ at slow
  refine ⟨H,slow.trans ?_⟩
  unfold slowErrorBudget
  nlinarith only [mul_le_mul_of_nonneg_left H kp]

/-- Coarse signed slow rate at the true incident height, with an error
of order r at the rescaled fold. The nonzero rate of the critical
reference is not extrapolated through the section. -/
theorem actual_slow_bands {a Kf M : ℝ}
    (box : FieldBox Ω ρ G a Kf (1/128)) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (hj : J ∈ G) (valid : U.valid) (region : U.stageRegion = ball 0 d) (da : d ≤ a) (dp : 0 < d)
    (rp : 0 < r) (crit : critical J U φ) (ref : InnerReference.Bounds J φ U.δ M)
    (g : InnerFlowWing J φ U w d r K B Bₗₗ Y)
    (params : ∀ L ∈ Icc U.Llo U.Lhi, r^2 ≤ a ∧ |r^2*L| ≤ a)
    {p : Plane} (hp : p ∈ innerDomain U r) :
    p.1/4-slowErrorBudget U Kf*r ≤ outward w*((flowRates J w r Y p).2/r) ∧
    |(flowRates J w r Y p).2/r| ≤ 6*p.1+slowErrorBudget U Kf*r := by
  let x := outward w*(r*p.1)
  let q := (parts J 0 0 (x,φ x)).2
  let v := (flowRates J w r Y p).2
  have sg : |outward w| = 1 := by cases w <;> norm_num [outward]
  have xs : outward w*x = r*p.1 := by cases w <;> simp [x,outward]
  have xn : |x| = r*p.1 := by
    unfold x; rw [abs_mul,sg,one_mul,abs_of_nonneg (mul_nonneg rp.le hp.1.1)]
  have xd : |x| ≤ U.δ := by
    rw [xn]; nlinarith only [(le_div_iff₀ (by positivity : 0 < 2*r)).mp hp.1.2,valid.1]
  have core : r*p.1/4 ≤ outward w*q ∧ |q| ≤ 6*(r*p.1) := by
    by_cases ox : x = 0
    · have zeroP : r*p.1 = 0 := by rw [← xn,ox,abs_zero]
      have zero : q = 0 := by
        have dom0 : (0:C4) ∈ disc ρ := fun i => by simpa using (hΩ i).1.trans (hΩ i).2
        have rr : DifferentiableAt ℝ (physicalRates J) 0 :=
          (physical_rates_regular hn hj (p := 0) (by
            have co : coords (0:Plane) 0 0 = (0:C4) := by ext i; fin_cases i <;> simp [coords]
            change coords (0:Plane) 0 0 ∈ disc ρ
            rw [co]; exact dom0)).differentiableAt (by simp)
        simpa [q,ox,crit.1] using (slow_axis_jet hn hj dom0 rr).1
      rw [zeroP,zero]; norm_num
    · have m := ref.slope x xd ox
      have s := ref.speed x xd ox
      have dφ : deriv φ x ≠ 0 := by
        intro eq; rw [eq,zero_div] at m; linarith only [m.1]
      have eq : q/x = collarReducedSpeed J φ x*(deriv φ x/x) := by
        unfold q collarReducedSpeed; field_simp
      have band : q/x ∈ Icc (1/4:ℝ) 6 :=
        ⟨by rw [eq]; nlinarith only [mul_le_mul s.1 m.1 (by norm_num : 0 ≤ (1:ℝ)) (by linarith only [s.1])],
          by rw [eq]; nlinarith only [mul_le_mul s.2 m.2 (by linarith only [m.1]) (by norm_num : 0 ≤ (2:ℝ))]⟩
      have form : q = (q/x)*x := (div_mul_cancel₀ _ ox).symm
      have csg : outward w*q = (q/x)*(r*p.1) := calc
        outward w*q = outward w*((q/x)*x) := congrArg (outward w*·) form
        _ = (q/x)*(outward w*x) := by ring
        _ = _ := by rw [xs]
      rw [csg]
      refine ⟨by nlinarith only [mul_le_mul_of_nonneg_right band.1 (mul_nonneg rp.le hp.1.1)],?_⟩
      conv_lhs => rw [form,abs_mul,abs_of_nonneg (by linarith only [band.1] : 0 ≤ q/x),xn]
      exact mul_le_mul_of_nonneg_right band.2 (mul_nonneg rp.le hp.1.1)
  have e := (actual_flow_slow_tube box hj valid region da dp rp crit g params hp).2
  change |v-q| ≤ slowErrorBudget U Kf*r^2 at e
  have es : |outward w*v-outward w*q| ≤ slowErrorBudget U Kf*r^2 := by
    rw [← mul_sub,abs_mul,sg,one_mul]; exact e
  have lo : r*(p.1/4-slowErrorBudget U Kf*r) ≤ outward w*v := by
    nlinarith only [core.1,(abs_le.mp es).1]
  have hi : |v| ≤ r*(6*p.1+slowErrorBudget U Kf*r) := by
    have b := abs_sub_le v q 0
    rw [sub_zero,sub_zero] at b
    nlinarith only [b,e,core.2]
  refine ⟨?_,?_⟩
  · change p.1/4-slowErrorBudget U Kf*r ≤ outward w*(v/r)
    rw [← mul_div_assoc]
    exact (le_div_iff₀ rp).mpr (by nlinarith only [lo])
  · change |v/r| ≤ _
    rw [abs_div,abs_of_pos rp]; exact (div_le_iff₀ rp).mpr (by nlinarith only [hi])

/-- Algebra of the actual normal column: the signed slow rate, positive
fast divisor and negative fast transverse derivative imply a Gaussian
lower rate. The correction has size O(r), uniformly to the collar. -/
theorem normal_response_lower {r z A g fy gy Kf E σ : ℝ}
    (rp : 0 < r) (z0 : 0 ≤ z) (Kp : 0 ≤ Kf) (Ep : 0 ≤ E) (sg : |σ| = 1)
    (speed : A ∈ Icc (1/8:ℝ) 3) (slow : z/4-E*r ≤ σ*(g/r))
    (fastY : -fy ∈ Icc (1/2:ℝ) 2) (slowY : |gy| ≤ Kf) :
    z/72-(8*Kf+128*E)*r ≤ σ*(r*gy/A-(g/r)*fy/A^2) := by
  have ap : 0 < A := (by norm_num : 0 < (1/8:ℝ)).trans_le speed.1
  have rY : |σ*(r*gy/A)| ≤ 8*Kf*r := by
    rw [abs_mul,sg,one_mul,abs_div,abs_mul,abs_of_pos rp,abs_of_pos ap]
    apply (div_le_iff₀ ap).mpr
    nlinarith only [mul_le_mul_of_nonneg_left slowY rp.le,
      mul_le_mul_of_nonneg_right speed.1 (show 0 ≤ 8*Kf*r by positivity)]
  let k := (-fy)/A^2
  have kb : k ∈ Icc (1/18:ℝ) 128 := by
    have a1 : 1/64 ≤ A^2 := by nlinarith only [mul_le_mul speed.1 speed.1 (by norm_num : 0 ≤ (1/8:ℝ)) ap.le]
    have a2 : A^2 ≤ 9 := by nlinarith only [mul_le_mul speed.2 speed.2 ap.le (by norm_num : 0 ≤ (3:ℝ))]
    exact ⟨(le_div_iff₀ (sq_pos_of_pos ap)).mpr (by nlinarith only [a2,fastY.1]),
      (div_le_iff₀ (sq_pos_of_pos ap)).mpr (by nlinarith only [a1,fastY.2])⟩
  have kp : 0 ≤ k := (by norm_num : 0 ≤ (1/18:ℝ)).trans kb.1
  have prod := mul_le_mul_of_nonneg_right slow kp
  have d := mul_le_mul_of_nonneg_left kb.1 (show 0 ≤ z/4 by positivity)
  have e := mul_le_mul_of_nonneg_left kb.2 (mul_nonneg Ep rp.le)
  have eq : σ*(r*gy/A-(g/r)*fy/A^2) = σ*(r*gy/A)+(σ*(g/r))*k := by dsimp [k]; ring
  rw [eq]
  nlinarith only [(abs_le.mp rY).1,prod,d,e]

/-- Upper bound for the actual inhomogeneous detuning term, in the
un-centered physical ordinate normalization. -/
theorem normal_forcing_bound {z r A g fl gl Kf E Df C F σ : ℝ}
    (_rp : 0 < r) (r1 : r ≤ 1) (z0 : 0 ≤ z)
    (Kp : 0 ≤ Kf) (Ep : 0 ≤ E) (Dp : 0 ≤ Df) (Cp : 0 ≤ C) (Fp : 0 ≤ F)
    (sg : |σ| = 1) (speed : A ∈ Icc (1/8:ℝ) 3)
    (slow : |g/r| ≤ 6*z+E*r) (gcol : |gl| ≤ Kf) (fcol : |fl/r| ≤ Df*(C*z+F*r)) :
    |σ*(gl/A-(g/r)*(fl/r)/A^2)| ≤ (8*Kf+64*(6+E)*Df*(C+F))*(1+z)^2 := by
  have ap : 0 < A := (by norm_num : 0 < (1/8:ℝ)).trans_le speed.1
  have a2 : 1/64 ≤ A^2 := by nlinarith only [mul_le_mul speed.1 speed.1 (by norm_num : 0 ≤ (1/8:ℝ)) ap.le]
  have aa : |gl/A| ≤ 8*Kf := by
    rw [abs_div,abs_of_pos ap]; apply (div_le_iff₀ ap).mpr
    nlinarith only [gcol,mul_le_mul_of_nonneg_right speed.1 (show 0 ≤ 8*Kf by positivity)]
  have gb : |g/r| ≤ (6+E)*(1+z) := by nlinarith only [slow,mul_le_mul_of_nonneg_left r1 Ep,mul_nonneg Ep z0]
  have fb : |fl/r| ≤ Df*(C+F)*(1+z) := by
    have b : C*z+F*r ≤ (C+F)*(1+z) := by
      nlinarith only [mul_le_mul_of_nonneg_left r1 Fp,mul_nonneg Fp z0,Cp,Fp]
    exact fcol.trans ((mul_le_mul_of_nonneg_left b Dp).trans_eq (by ring))
  have denom : |(g/r)*(fl/r)/A^2| ≤ 64*(6+E)*Df*(C+F)*(1+z)^2 := by
    rw [abs_div,abs_mul,abs_of_pos (sq_pos_of_pos ap)]
    apply (div_le_iff₀ (sq_pos_of_pos ap)).mpr
    have b := mul_le_mul gb fb (abs_nonneg _) (by positivity : 0 ≤ (6+E)*(1+z))
    nlinarith only [b,mul_le_mul_of_nonneg_right a2 (show 0 ≤ 64*(6+E)*Df*(C+F)*(1+z)^2 by positivity)]
  rw [abs_mul,sg,one_mul]
  apply (abs_sub ..).trans
  have c : 1 ≤ (1+z)^2 := by nlinarith only [z0,sq_nonneg z]
  nlinarith only [aa,denom,mul_le_mul_of_nonneg_left c (show 0 ≤ 8*Kf by positivity)]

structure ActualResponseBounds {ρ : Radii} (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform)
    (w : Wing) (r Kf Df : ℝ) (Y : Plane → ℝ) : Prop where
  slow_tube : ∀ p ∈ innerDomain U r,
    |Y p-φ (outward w*(r*p.1))| ≤ tubeBudget U*r^2
  rate_lower : ∀ p ∈ innerDomain U r,
    p.1/72-responseLoss U Kf*r ≤ responseRate J w r Y p
  forcing : ∀ p ∈ innerDomain U r,
    |responseForcing J w r Y p| ≤ forcingBudget U Kf Df*(1+p.1)^2

set_option maxHeartbeats 1200000 in
/-- The rate and forcing envelopes are consequences of the original
field, the actual graph drift, and the common critical curve. -/
theorem actual_response_bounds {a Kf Df M : ℝ}
    (box : FieldBox Ω ρ G a Kf (1/128)) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (hj : J ∈ G) (valid : U.valid) (region : U.stageRegion = ball 0 d)
    (da : d ≤ a/2) (dp : 0 < d) (rp : 0 < r) (r1 : r ≤ 1) (Df1 : 1 ≤ Df)
    (crit : critical J U φ) (ref : InnerReference.Bounds J φ U.δ M)
    (g : InnerFlowWing J φ U w d r K B Bₗₗ Y)
    (params : ∀ L ∈ Icc U.Llo U.Lhi, r^2 ≤ a/2 ∧ |r^2*L| ≤ a/2)
    (reg : ∀ q, ‖q‖ ≤ a → ContDiffAt ℝ ω (physicalRates J) q)
    (db : ∀ q, ‖q‖ < a → ‖fderiv ℝ (physicalRates J) q‖ ≤ Kf)
    (lip : ∀ p q, ‖p‖ ≤ 3*a/4 → ‖q‖ ≤ 3*a/4 →
      ‖fderiv ℝ (physicalRates J) p-fderiv ℝ (physicalRates J) q‖ ≤ Df*‖p-q‖) :
    ActualResponseBounds J φ U w r Kf Df Y := by
  let W := detuningWidth U
  let A := tubeBudget U
  let E := slowErrorBudget U Kf
  have ap := box.radius_pos
  have wp := detuningWidth_nonneg U
  have kp : 0 ≤ Kf := zero_le_one.trans box.bound_one
  have ep : 0 ≤ E := by dsimp [E,slowErrorBudget,tubeBudget]; positivity
  have Apos : 0 ≤ A := by dsimp [A,tubeBudget]; positivity
  have Dp := zero_le_one.trans Df1
  have small : d ≤ a := by linarith
  have par (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) : r^2 ≤ a ∧ |r^2*L| ≤ a :=
    ⟨(params L hl).1.trans (by linarith),(params L hl).2.trans (by linarith)⟩
  have origin (x : ℝ) (hx : |x| ≤ U.δ) :
      ‖((x,φ x):Plane)‖ ≤ a/2 ∧ (parts J 0 0 (x,φ x)).1 = 0 := by
    obtain ⟨lo,hi⟩ := abs_le.mp hx
    obtain ⟨zero,inside⟩ := crit.2.2 x ⟨by linarith only [lo,valid.1],by linarith only [hi,valid.1]⟩
    have bd := mem_ball_zero_iff.mp (region ▸ valid.2.2.2.2.2.2.2 inside)
    exact ⟨bd.le.trans da,zero⟩
  have phiSize (x : ℝ) (hx : |x| ≤ U.δ) : |φ x| ≤ 2*Kf* |x| := by
    obtain ⟨bd,zero⟩ := origin x hx
    have xa : |x| ≤ a := (norm_fst_le ((x,φ x):Plane)).trans (bd.trans (by linarith))
    have ca : ‖coords (x,φ x) 0 0‖ ≤ a := coords_le (bd.trans (by linarith))
      (by simpa using ap.le) (by simpa using ap.le)
    have px : ‖((x,0):Plane)‖ ≤ a := norm_prod_le_iff.mpr ⟨xa,by simpa using ap.le⟩
    have cx : ‖coords (x,0) 0 0‖ ≤ a := coords_le px (by simpa using ap.le) (by simpa using ap.le)
    have c0 : ‖coords (0,0) 0 0‖ ≤ a := coords_le (by simpa using ap.le)
      (by simpa using ap.le) (by simpa using ap.le)
    have fx := (norm_fst_le _).trans (box.lipschitz J hj (x,0) (0,0) 0 0 0 0 cx c0)
    change |(parts J 0 0 (x,0)).1-(parts J 0 0 (0,0)).1| ≤ _ at fx
    rw [box.origin J hj,sub_zero] at fx
    have normx : ‖coords (x,0) 0 0-coords (0,0) 0 0‖ ≤ |x| := by
      simp only [coords_sub,sub_self]
      apply coords_le
      · apply norm_prod_le_iff.mpr
        exact ⟨by change |x-0| ≤ |x|; simp,by change |(0:ℝ)-0| ≤ |x|; simp⟩
      · simp
      · simp
    have fsize := fx.trans (mul_le_mul_of_nonneg_left normx kp)
    have h := box.transverse J hj (x,φ x) (x,0) 0 0 0 0 rfl ca cx
    rw [zero,add_zero,zero_add] at h
    have normy : ‖coords (x,φ x) 0 0-coords (x,0) 0 0‖ ≤ |φ x| := by
      simp only [coords_sub,sub_self]
      apply coords_le
      · apply norm_prod_le_iff.mpr
        exact ⟨by change |x-x| ≤ |φ x|; simp,by change |φ x-0| ≤ |φ x|; simp⟩
      · simp
      · simp
    have b := h.trans (mul_le_mul_of_nonneg_left normy (by norm_num : 0 ≤ (1/128:ℝ)))
    have tri := abs_sub_le (φ x) (parts J 0 0 (x,0)).1 0
    rw [sub_zero,sub_zero] at tri
    nlinarith only [tri,b,fsize,abs_nonneg (φ x)]
  have origin_col : (fderiv ℝ (physicalRates J) 0 (0,(0,1))).1 = 0 := by
    have dom0 : (0:C4) ∈ disc ρ := fun i => by simpa using (hΩ i).1.trans (hΩ i).2
    have ze := referenceSlope_zero hn hj dom0 crit.1
    rw [referenceSlope_eq] at ze
    have ne : InnerReference.transverse J φ 0 ≠ 0 := by
      have b := (ref.vertical 0 (by simpa using valid.1.le)).2; linarith
    have dz : deriv (fun l => (parts J 0 l (0,φ 0)).1) 0 = 0 := by
      have t := (div_eq_zero_iff.mp ze).resolve_right ne
      exact neg_eq_zero.mp t
    rw [crit.1] at dz
    have line : HasDerivAt (fun l : ℝ => (((0,0),(0,l)):Plane × Plane)) (0,(0,1)) 0 :=
      (hasDerivAt_const _ (0:Plane)).prodMk ((hasDerivAt_const _ (0:ℝ)).prodMk (hasDerivAt_id' 0))
    have df := ((reg 0 (by simp [ap.le])).differentiableAt (by simp)).hasFDerivAt
    have col := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (df.comp_hasDerivAt 0 line)
    exact col.deriv.symm.trans dz
  constructor
  · intro p hp; exact (actual_flow_slow_tube box hj valid region small dp rp crit g par hp).1
  all_goals
    intro p hp
    let state := flowState w r Y p
    let q := innerPoint w r Y p
    let x := outward w*(r*p.1)
    let a₁ := dividedFast J w r Y p
    let c := heightRateColumn J w r Y p
    let b := lambdaRateColumn J w r Y p
    have stateRoom : ‖state‖ ≤ a/2 := by
      apply norm_prod_le_iff.mpr
      refine ⟨(g.room p hp).trans (by linarith),norm_prod_le_iff.mpr ⟨?_,(params p.2 hp.2).2⟩⟩
      change |r^2| ≤ a/2
      rw [abs_of_nonneg (sq_nonneg r)]; exact (params p.2 hp.2).1
    have jj := db state (stateRoom.trans_lt (by linarith))
    have cNorm : ‖c‖ ≤ Kf :=
      (ContinuousLinearMap.le_of_opNorm_le _ jj ((0,1),0)).trans_eq (by norm_num [Prod.norm_def])
    have bNorm : ‖b‖ ≤ Kf :=
      (ContinuousLinearMap.le_of_opNorm_le _ jj (0,(0,1))).trans_eq (by norm_num [Prod.norm_def])
    have sg : |outward w| = 1 := by cases w <;> norm_num [outward]
    have speed : a₁ ∈ Icc (1/8:ℝ) 3 := by
      have drift := (g.tangent p hp).1
      change (flowRates J w r Y p).1 ∈ Icc (r^2/8) (3*r^2) at drift
      exact ⟨(le_div_iff₀ (sq_pos_of_pos rp)).mpr (by nlinarith only [drift.1]),
        (div_le_iff₀ (sq_pos_of_pos rp)).mpr drift.2⟩
    have slow := actual_slow_bands box hΩ hn hj valid region small dp rp crit ref g par hp
  · have fy : -(c.1) ∈ Icc (1/2:ℝ) 2 := by
      have line : HasDerivAt (fun y : ℝ => (((q.1,y),(r^2,r^2*p.2)):Plane × Plane)) ((0,1),0) q.2 :=
        ((hasDerivAt_const _ q.1).prodMk (hasDerivAt_id' _)).prodMk (hasDerivAt_const _ _)
      have dd := ((reg state (stateRoom.trans (by linarith))).differentiableAt (by simp)).hasFDerivAt
      have col := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt q.2 (dd.comp_hasDerivAt q.2 line)
      change HasDerivAt (fun y => (parts J (r^2) (r^2*p.2) (q.1,y)).1) c.1 q.2 at col
      have he : |r^2| ≤ a := by rw [abs_of_nonneg (sq_nonneg r)]; exact (par p.2 hp.2).1
      have margin := fast_vertical (ε := r^2) (lam := r^2*p.2) (z := q) box (by norm_num) hj
        ((g.room p hp).trans_lt (by linarith)) he (par p.2 hp.2).2 col.differentiableAt
      rw [col.deriv] at margin
      change |1+c.1| ≤ 1/128 at margin
      exact ⟨by linarith only [(abs_le.mp margin).2],by linarith only [(abs_le.mp margin).1]⟩
    exact normal_response_lower rp hp.1.1 kp ep sg speed slow.1 fy ((norm_snd_le _).trans cNorm)
  · have xn : |x| = r*p.1 := by unfold x; rw [abs_mul,sg,one_mul,abs_of_nonneg (mul_nonneg rp.le hp.1.1)]
    have xd : |x| ≤ U.δ := by
      rw [xn]; nlinarith only [(le_div_iff₀ (by positivity : 0 < 2*r)).mp hp.1.2,valid.1]
    have tube := (actual_flow_slow_tube box hj valid region small dp rp crit g par hp).1
    change |Y p-φ x| ≤ A*r^2 at tube
    have yp : |Y p| ≤ 2*Kf*(r*p.1)+A*r^2 := by
      have tri := abs_sub_le (Y p) (φ x) 0
      rw [sub_zero,sub_zero] at tri
      have ps := phiSize x xd
      rw [xn] at ps
      linarith only [tri,tube,ps]
    have size : ‖state‖ ≤ r*((2*Kf+1)*p.1+(A+1+W)*r) := by
      apply norm_prod_le_iff.mpr
      refine ⟨norm_prod_le_iff.mpr ⟨?_,?_⟩,norm_prod_le_iff.mpr ⟨?_,?_⟩⟩
      · change |x| ≤ _
        rw [xn]; nlinarith only [mul_nonneg kp (mul_nonneg rp.le hp.1.1),
          mul_nonneg (by linarith only [Apos,wp] : 0 ≤ A+1+W) (sq_nonneg r)]
      · change |Y p| ≤ _
        nlinarith only [yp,mul_nonneg rp.le hp.1.1,mul_nonneg wp (sq_nonneg r),sq_nonneg r]
      · change |r^2| ≤ _
        rw [abs_of_nonneg (sq_nonneg r)]
        nlinarith only [mul_nonneg Apos (sq_nonneg r),mul_nonneg wp (sq_nonneg r),
          mul_nonneg (by positivity : 0 ≤ 2*Kf+1) (mul_nonneg rp.le hp.1.1)]
      · change |r^2*p.2| ≤ _
        rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
        nlinarith only [mul_le_mul_of_nonneg_left (detuning_le_width hp.2) (sq_nonneg r),
          mul_nonneg (by positivity : 0 ≤ 2*Kf+1) (mul_nonneg rp.le hp.1.1),
          mul_nonneg Apos (sq_nonneg r),sq_nonneg r]
    have delta := lip state 0 (stateRoom.trans (by linarith)) (by simp; linarith)
    rw [sub_zero] at delta
    have bnd := (ContinuousLinearMap.le_of_opNorm_le _ delta ((0,(0,1)):Plane × Plane))
    rw [show ‖((0,(0,1)):Plane × Plane)‖ = 1 by norm_num [Prod.norm_def],mul_one] at bnd
    have ff := (norm_fst_le _).trans bnd
    change |b.1-(fderiv ℝ (physicalRates J) 0 (0,(0,1))).1| ≤ Df*‖state‖ at ff
    rw [origin_col,sub_zero] at ff
    have col : |b.1/r| ≤ Df*((2*Kf+1)*p.1+(A+1+W)*r) := by
      rw [abs_div,abs_of_pos rp]
      exact (div_le_iff₀ rp).mpr ((ff.trans (mul_le_mul_of_nonneg_left size Dp)).trans_eq (by ring))
    have ans := normal_forcing_bound (C := 2*Kf+1) (F := A+1+W) rp r1 hp.1.1 kp ep Dp
      (by positivity) (by linarith only [Apos,wp]) sg speed slow.2 ((norm_snd_le _).trans bNorm) col
    exact ans.trans_eq (by dsimp [A,E,W,forcingBudget]; ring)


end
end RKPilot.SmallStep.CompactFold.FlowLimit
