module
public import RKPilot.GeneralTableau.MatchedCollarValue
import all RKPilot.GeneralTableau.BaseChart
import all RKPilot.GeneralTableau.NormalContraction
import all RKPilot.GeneralTableau.Collar

/-! The common *first* time derivative of the existing completed RK graphs.
This uses the literal chart completion employed by the admitted numerical
collar selector. In particular, the field at a fixed positive radius is
not replaced by its joint zero-radius/zero-step normal form. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar

open Set Filter Metric Physical AdmissionJets ReferenceJets BridgeDetuning
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The actual first time derivative of the divided physical step, with
the orientation of the same wing used for the numerical collar. -/
def dividedPhysicalRate {ρ : Radii} (J : Data ρ) (φ : ℝ → ℝ) (w : Wing)
    (ν : ℝ) (z : Plane) (v : ℝ) : Plane :=
  let F := vector J ν (ν*z.2) (chartInput φ ν v z)
  (w.sign * F.1, w.sign * (F.2 - deriv φ z.1 * F.1) / ν)

/-- On the height strip, the leading vector of the *existing* cutoff
completion is the physical divided vector times the base cutoff, plus
the exterior normal contraction. Only the first coordinate moves the
base; detuning remains fixed. -/
def blendedRate {ρ : Radii} (J : Data ρ) (φ : ℝ → ℝ) (w : Wing)
    (ν κ : ℝ) (χ : Plane → ℝ) (z : Plane) (v : ℝ) : Plane :=
  let V := dividedPhysicalRate J φ w ν z v
  (χ z * V.1, χ z * V.2 - (1-χ z)*κ*v)

private theorem scalar_quadratic_remainder {f : ℝ → ℝ} {s : Set ℝ} {K x y : ℝ}
    (conv : Convex ℝ s) (K0 : 0 ≤ K)
    (reg : ∀ t ∈ s, DifferentiableAt ℝ f t)
    (lip : ∀ x ∈ s, ∀ y ∈ s, |deriv f y-deriv f x| ≤ K*|y-x|)
    (hx : x ∈ s) (hy : y ∈ s) :
    |f y-f x-deriv f x*(y-x)| ≤ K*|y-x|^2 := by
  have hLip (x : ℝ) (hx : x ∈ s) (y : ℝ) (hy : y ∈ s) :
      ‖fderiv ℝ f y-fderiv ℝ f x‖ ≤ K*‖y-x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro t
    rw [sub_apply, fderiv_eq_smul_deriv, fderiv_eq_smul_deriv,
      smul_eq_mul, smul_eq_mul, ← mul_sub, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc |t| * |deriv f y-deriv f x| ≤ |t| * (K*|y-x|) :=
          mul_le_mul_of_nonneg_left (lip x hx y hy) (abs_nonneg _)
      _ = K*‖y-x‖*|t| := by rw [Real.norm_eq_abs]; ring
  have h := NumericRoot.vector_quadratic_remainder (V := f) (D := fderiv ℝ f)
    conv K0 (fun t ht => (reg t ht).hasFDerivAt.hasFDerivWithinAt) hLip hx hy
  simpa only [Real.norm_eq_abs, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm (y-x)] using h

set_option maxHeartbeats 1400000 in
/-- Uniform first-order consistency at a fixed radius, on the *whole*
completion plane, for the original RK stages and the literal cutoff
coordinates. The error is O(h² ν) in the base and O(h²) in divided height;
neither estimate has an h-independent radius error. -/
theorem uniform_blended_first_order {ρ Ω : Radii} {G : Set (Data ρ)}
    {F : Family} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
    {R H A d K η B W : ℝ} (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (geo : CollarChartBounds Ω G F U φ R H A d K η B W)
    (valid : U.valid) (δ8 : U.δ ≤ 1/8) (a1 : 1 ≤ A) :
    ∃ C₁ ≥ (1 : ℝ), ∀ J ∈ G, ∀ θ : F.Param, ∀ w, ∀ r ∈ Ioc 0 R,
      ∀ h ∈ Ioc 0 H, ∀ {κ C Kχ : ℝ} {χ : Plane → ℝ}
      {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ} {D : (Plane × ℝ) ≃ₜ (Plane × ℝ)},
      ChartCutoff U w χ Kχ →
      coupledChart (F.atParam θ) J (φ J) U w d (r^2) h A κ C a1 χ E P D →
      ∀ z v, |v| ≤ A →
        let rate := blendedRate J (φ J) w (r^2) κ χ z v
        ‖E v z-z‖ ≤ C₁*h*r^2 ∧
        ‖E v z-z-h • ((rate.1,0):Plane)‖ ≤ C₁*h^2*r^2 ∧
        |P z v-v-h*rate.2| ≤ C₁*h^2 := by
  obtain ⟨C₀, C₀p, cells⟩ := uniform_joint_base_cells hΩ hn geo valid δ8 a1
  obtain ⟨D₀, D₀1, jets⟩ := uniform_rate_derivative hΩ hn geo.field
  let Q := A+W+2
  have Q1 : 1 ≤ Q := by dsimp [Q]; linarith only [a1,geo.width]
  have Q0 := zero_le_one.trans Q1
  have K0 := zero_le_one.trans geo.field.bound_one
  have B0 := zero_le_one.trans geo.budget
  have D0 := zero_le_one.trans D₀1
  let C_e := 2*B^2*K*(K*Q)
  let C₁ := 1+C₀+2*C_e+2*D₀*C₀^2
  have Ce0 : 0 ≤ C_e := by dsimp [C_e]; positivity
  have C₁1 : 1 ≤ C₁ := by
    dsimp [C₁]; linarith only [C₀p, Ce0, mul_nonneg (by positivity : 0 ≤ 2*D₀) (sq_nonneg C₀)]
  have C₀le : C₀ ≤ C₁ := by dsimp [C₁]; linarith only [Ce0, mul_nonneg (by positivity : 0 ≤ 2*D₀) (sq_nonneg C₀)]
  have Cele : C_e ≤ C₁ := by dsimp [C₁]; linarith only [Ce0,C₀p,mul_nonneg (by positivity : 0 ≤ 2*D₀) (sq_nonneg C₀)]
  refine ⟨C₁,C₁1,?_⟩
  intro J hj θ w r hr h hh κ C Kχ χ E P D cut ch z v hv
  let ν := r^2
  let τ := w.sign*h
  let T := oriented (F.atParam θ) w
  let p := chartOutput T J (φ J) d ν τ v z
  let q := chartInput (φ J) ν v z
  let V := vector J ν (ν*z.2)
  let R_loc := dividedPhysicalRate J (φ J) w ν z v
  have νp : 0 < ν := sq_pos_of_pos hr.1
  have ν1 : ν ≤ 1 := (geo.radii r hr).1
  have sign1 : |w.sign| = 1 := by cases w <;> norm_num [Wing.sign]
  have τabs : |τ| = h := by simp [τ,abs_mul,sign1,abs_of_nonneg hh.1.le]
  have τsq : τ^2 = h^2 := by rw [← sq_abs,τabs]
  have taper : normalTaper A a1 v = 1 :=
    (normalTaper A a1).one_of_mem_closedBall (by
      rw [mem_closedBall,Real.dist_eq,sub_zero]; change |v| ≤ A+1/4; linarith only [hv])
  have Eeq : E v z = (z.1+χ z*(p.1-z.1),z.2) := by
    rw [ch.fixed.cutoff,taper,one_mul]
  have Peq : P z v = χ z*dividedHeight (φ J) ν p+(1-χ z)*(1-κ*h)*v := by
    have a := (ch.normal_formula z).1 v (by linarith only [hv] : |v| ≤ A+1/4)
    change P z v = (1-κ*h)*v+χ z*(dividedHeight (φ J) ν p-(1-κ*h)*v) at a
    rw [a]; ring
  have sourceBase :
      E v z-z = (χ z*(p.1-z.1),0) := by
    rw [Eeq]; ext <;> simp
  have normalResidual : P z v-v-h*(blendedRate J (φ J) w ν κ χ z v).2 =
      χ z*(dividedHeight (φ J) ν p-v-h*R_loc.2) := by
    rw [Peq]; dsimp [blendedRate,R_loc]; ring
  have baseResidual : E v z-z-h • (((blendedRate J (φ J) w ν κ χ z v).1,0):Plane) =
      (χ z*(p.1-z.1-τ*(V q).1),0) := by
    rw [sourceBase]
    ext <;> simp [blendedRate,dividedPhysicalRate,τ,V,q]; ring
  dsimp only
  by_cases zero : χ z = 0
  · rw [baseResidual,normalResidual,sourceBase]
    simp [zero,mul_nonneg (mul_nonneg (zero_le_one.trans C₁1) hh.1.le) (sq_nonneg r),
      mul_nonneg (mul_nonneg (zero_le_one.trans C₁1) (sq_nonneg h)) (sq_nonneg r),
      mul_nonneg (zero_le_one.trans C₁1) (sq_nonneg h)]
  obtain ⟨hx,hL⟩ := cut.support z zero
  have xb : |z.1| < 3*U.δ := hx.1.trans_lt (by linarith only [valid.1])
  have xbound := (geo.graph J hj z.1 xb.le).1
  have hc := cells J hj θ r hr h ⟨hh.1.le,hh.2⟩ w z hx.1 hL v (by linarith only [hv])
  have br : branch T V (ball 0 d) w.sign h q p := hc.1.physical p |>.mpr rfl
  obtain ⟨row,wt⟩ := geo.tables θ w
  have one : ∑ j, T.2.1 j = 1 := by
    cases w
    · exact (F.order θ.1 θ.2).2.1
    · exact (Cubic.inverse_coordinates (F.order θ.1 θ.2)).1.2.1
  have small : h*B*K ≤ U.δ/16 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.2 B0) K0).trans geo.steps
  have small' : |w.sign*h| * B*K ≤ 1/2 := by rw [show |w.sign*h|=h from τabs]; linarith only [small,δ8]
  have dp := geo.field.radius_pos
  have ⟨_, room, par⟩ := geo.radii r hr
  have νd : ν ≤ d/8 := by
    have := (le_mul_of_one_le_right νp.le geo.width).trans par
    exact this
  have ld : |ν*z.2| ≤ d/8 := by
    rw [abs_mul,abs_of_pos νp]; exact (mul_le_mul_of_nonneg_left (geo.detuning _ hL) νp.le).trans par
  have slice := field_slice hΩ hn geo.field geo.tolerance.1 hj ⟨νp.le,ν1⟩
    (νd.trans (by linarith only [dp])) (ld.trans (by linarith only [dp]))
  have qn : ‖q‖ ≤ d/2 := by
    refine norm_prod_le_iff.mpr ⟨xb.le.trans geo.room.le,?_⟩
    change |φ J z.1+ν*v| ≤ d/2
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos νp]
    linarith only [xbound,(mul_le_mul_of_nonneg_left (show |v| ≤ A+2 by linarith only [hv]) νp.le).trans room,dp]
  have speed : ‖V q‖ ≤ K*Q*ν := by
    let c := criticalPoint (φ J) z.1
    have nc : ‖c‖≤d/2 := norm_prod_le_iff.mpr
      ⟨norm_prod_le_iff.mpr ⟨xb.le.trans geo.room.le,xbound.trans (by linarith only [dp])⟩,
        by change ‖(0:Plane)‖≤d/2; rw [norm_zero]; exact (half_pos dp).le⟩
    have atq : ‖(q, (ν,ν*z.2))‖ ≤ d := norm_prod_le_iff.mpr
      ⟨qn.trans (by linarith only [dp]),norm_prod_le_iff.mpr
        ⟨(abs_of_pos νp).trans_le (νd.trans (by linarith only [dp])),ld.trans (by linarith only [dp])⟩⟩
    have diff : ‖(q,(ν,ν*z.2))-c‖ ≤ Q*ν := by
      apply norm_prod_le_iff.mpr
      constructor
      · apply norm_prod_le_iff.mpr
        constructor
        · change |z.1-z.1| ≤ _; rw [sub_self,abs_zero]; positivity
        · change |φ J z.1+ν*v-φ J z.1| ≤ _
          rw [add_sub_cancel_left,abs_mul,abs_of_pos νp,mul_comm ν]
          exact mul_le_mul_of_nonneg_right (hv.trans (by dsimp [Q]; linarith only [geo.width])) νp.le
      · apply norm_prod_le_iff.mpr
        constructor
        · change |ν-0| ≤ _; rw [sub_zero,abs_of_pos νp]; exact le_mul_of_one_le_left νp.le Q1
        · change |ν*z.2-0| ≤ _; rw [sub_zero,abs_mul,abs_of_pos νp,mul_comm ν]
          exact mul_le_mul_of_nonneg_right ((geo.detuning _ hL).trans (by dsimp [Q]; linarith only [a1])) νp.le
    have fst := (norm_fst_le _).trans ((rates_secant geo.field hj atq
      (nc.trans (by linarith only [dp]))).trans (mul_le_mul_of_nonneg_left diff K0))
    change |(parts J ν (ν*z.2) q).1-(parts J 0 0 (z.1,φ J z.1)).1| ≤ _ at fst
    rw [(geo.graph J hj z.1 xb.le).2.1,sub_zero] at fst
    refine norm_prod_le_iff.mpr ⟨fst.trans_eq (by ring),?_⟩
    change |ν*(parts J ν (ν*z.2) q).2| ≤ _
    rw [abs_mul,abs_of_pos νp,mul_comm ν]
    have b := geo.field.bounded J hj q ν (ν*z.2) (coords_le
      (qn.trans (by linarith only [dp])) (by rw [abs_of_pos νp]; linarith only [νd,dp])
      (ld.trans (by linarith only [dp])))
    exact mul_le_mul_of_nonneg_right ((norm_snd_le _).trans b |>.trans (le_mul_of_one_le_right K0 Q1)) νp.le
  have ep := continued_endpoint_error br hh.1.le row wt one K0 small' slice.lip
  have ep' : ‖p-q-τ • V q‖ ≤ C_e*h^2*ν := by
    calc ‖p-q-τ • V q‖ ≤ 2*B^2*K*τ^2*‖V q‖ := ep
      _ ≤ 2*B^2*K*τ^2*(K*Q*ν) :=
        mul_le_mul_of_nonneg_left speed (by positivity)
      _ = C_e*h^2*ν := by rw [τsq]; dsimp [C_e]; ring
  have ex : |p.1-z.1-τ*(V q).1| ≤ C_e*h^2*ν := (norm_fst_le _).trans ep'
  have ey : |p.2-q.2-τ*(V q).2| ≤ C_e*h^2*ν := (norm_snd_le _).trans ep'
  have rough : ‖p-q‖ ≤ U.δ/16 := by
    obtain ⟨s,_,_,hs,out⟩ := br
    rw [out]
    exact (row_travel wt K0 (fun i => slice.bounded _
      (mem_ball_zero_iff.mp ((hs h ⟨hh.1.le,le_rfl⟩).2.1 i)).le)).trans
      (by rw [show |w.sign*h|=h from τabs,←mul_assoc]; exact small)
  have xmove : |p.1-z.1| ≤ C₀*h*ν := hc.1.travel
  have xp : |p.1| < 3*U.δ := by
    have raw : |p.1-z.1| ≤ U.δ/16 := (norm_fst_le _).trans rough
    have tri : |p.1| ≤ |p.1-z.1|+|z.1| := by
      simpa only [Real.norm_eq_abs] using norm_le_norm_sub_add p.1 z.1
    linarith only [hx.1,raw,valid.1,tri]
  obtain ⟨tan,rateLip⟩ := critical_tangent_bounds geo.field geo.tolerance hj valid.1 δ8 geo.room
    (geo.graph J hj) (jets J hj).1 D0 (jets J hj).2.2
  have slope1 : |deriv (φ J) z.1| ≤ 1 := (norm_snd_le _).trans (tan _ xb).1
  have taylor := scalar_quadratic_remainder (f := φ J) (K := 2*D₀)
    (convex_Ioo (-(3*U.δ)) (3*U.δ)) (by positivity)
    (fun x hx => ((geo.graph J hj x (abs_lt.mpr hx).le).2.2.1).differentiableAt (by decide))
    (fun x hx y hy => rateLip x y (abs_lt.mpr hx) (abs_lt.mpr hy))
    (abs_lt.mp xb) (abs_lt.mp xp)
  have taylorBound : |φ J p.1-φ J z.1-deriv (φ J) z.1*(p.1-z.1)| ≤ 2*D₀*C₀^2*h^2*ν := by
    calc _ ≤ 2*D₀*|p.1-z.1|^2 := taylor
      _ ≤ 2*D₀*(C₀*h*ν)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) xmove 2) (by positivity)
      _ = 2*D₀*C₀^2*h^2*ν*ν := by ring
      _ ≤ 2*D₀*C₀^2*h^2*ν := mul_le_of_le_one_right (by positivity) ν1
  have normalId : ν*(dividedHeight (φ J) ν p-v-h*R_loc.2) =
      (p.2-q.2-τ*(V q).2) - deriv (φ J) z.1*(p.1-z.1-τ*(V q).1) -
        (φ J p.1-φ J z.1-deriv (φ J) z.1*(p.1-z.1)) := by
    dsimp [dividedHeight,R_loc,dividedPhysicalRate,τ,V,q,chartInput,liftHeight]
    field_simp [νp.ne']; ring
  have normalBd : |dividedHeight (φ J) ν p-v-h*R_loc.2| ≤ C₁*h^2 := by
    have ee : |deriv (φ J) z.1| * |p.1-z.1-τ*(V q).1| ≤ C_e*h^2*ν :=
      (mul_le_of_le_one_left (abs_nonneg _) slope1).trans ex
    have tt : ν*|dividedHeight (φ J) ν p-v-h*R_loc.2|≤ν*(C₁*h^2) := by
      calc ν*|dividedHeight (φ J) ν p-v-h*R_loc.2| =
          |ν*(dividedHeight (φ J) ν p-v-h*R_loc.2)| := by rw [abs_mul,abs_of_pos νp]
        _ ≤ |(p.2-q.2-τ*(V q).2) - deriv (φ J) z.1*(p.1-z.1-τ*(V q).1)| +
          |φ J p.1-φ J z.1-deriv (φ J) z.1*(p.1-z.1)| := by rw [normalId]; exact abs_sub ..
        _ ≤ |p.2-q.2-τ*(V q).2| + |deriv (φ J) z.1*(p.1-z.1-τ*(V q).1)| +
          |φ J p.1-φ J z.1-deriv (φ J) z.1*(p.1-z.1)| :=
            add_le_add (abs_sub ..) le_rfl
        _ ≤ C_e*h^2*ν + C_e*h^2*ν + 2*D₀*C₀^2*h^2*ν := by
          rw [abs_mul]
          exact add_le_add (add_le_add ey ee) taylorBound
        _ ≤ ν*(C₁*h^2) := by
          dsimp [C₁]
          nlinarith only [mul_nonneg (mul_nonneg C₀p.le (sq_nonneg h)) νp.le,
            mul_nonneg (sq_nonneg h) νp.le]
    exact (mul_le_mul_iff_right₀ νp).mp tt
  have χ0 := (cut.range z).1
  have χ1 := (cut.range z).2
  have scale (u : ℝ) : |χ z*u| ≤ |u| := by
    rw [abs_mul,abs_of_nonneg χ0]; exact mul_le_of_le_one_left (abs_nonneg _) χ1
  refine ⟨?_,?_,?_⟩
  · rw [sourceBase,Prod.norm_def,Real.norm_eq_abs,norm_zero,max_eq_left (abs_nonneg _)]
    exact (scale _).trans (xmove.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right C₀le hh.1.le) (sq_nonneg r)))
  · rw [baseResidual,Prod.norm_def,Real.norm_eq_abs,norm_zero,max_eq_left (abs_nonneg _)]
    exact (scale _).trans (ex.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right Cele (sq_nonneg h)) (sq_nonneg r)))
  · rw [normalResidual]; exact (scale _).trans normalBd

/-- First time derivative estimate for a completed map on the closed height
strip. The increment in the base preserves the physical detuning. -/
abbrev CompletedFirstOrder (E : ℝ → Plane ≃ₜ Plane) (P : Plane → ℝ → ℝ)
    (rate : Plane → ℝ → Plane) (ν h A C : ℝ) : Prop :=
  ∀ z v, |v| ≤ A →
    ‖E v z-z‖ ≤ C*h*ν ∧
    ‖E v z-z-h • (((rate z v).1,0):Plane)‖ ≤ C*h^2*ν ∧
    |P z v-v-h*(rate z v).2| ≤ C*h^2

def graphFirstOrderBudget (C B : ℝ) : ℝ := C+B*C^2+B*C

private theorem completed_graph_first_order_residual
    {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ}
    {rate : Plane → ℝ → Plane} {S : Plane → ℝ} {ν h A C B : ℝ}
    (_ν0 : 0 ≤ ν) (ν1 : ν ≤ 1) (hp : 0 ≤ h) (Cp : 0 ≤ C) (Bp : 0 ≤ B)
    (first : CompletedFirstOrder E P rate ν h A C)
    (reg : ContDiff ℝ 2 S) (df : ∀ z, ‖fderiv ℝ S z‖ ≤ B)
    (ddf : ∀ z, ‖iteratedFDeriv ℝ 2 S z‖ ≤ B)
    (strip : ∀ z, |S z| ≤ A) (z : Plane) :
    |P z (S z)-S (E (S z) z) -
        h*((rate z (S z)).2-fderiv ℝ S z ((rate z (S z)).1,0))| ≤
      graphFirstOrderBudget C B*h^2 := by
  let v := S z
  let out := E v z
  let b : Plane := ((rate z v).1,0)
  let L := fderiv ℝ S z
  obtain ⟨travel,base,normal⟩ := first z v (strip z)
  have travel' : ‖out-z‖ ≤ C*h := travel.trans (mul_le_of_le_one_right (mul_nonneg Cp hp) ν1)
  have base' : ‖out-z-h • b‖ ≤ C*h^2 :=
    base.trans (mul_le_of_le_one_right (mul_nonneg Cp (sq_nonneg h)) ν1)
  have q := NumericRoot.vector_quadratic_remainder (V := S) (D := fderiv ℝ S)
    (convex_univ : Convex ℝ (univ : Set Plane)) Bp
    (fun p _ => (reg.differentiable (by decide) p).hasFDerivAt.hasFDerivWithinAt)
    (fun p _ q _ => global_derivative_lip reg ddf p q) (mem_univ z) (mem_univ out)
  have q' : |S out-S z-L (out-z)| ≤ B*C^2*h^2 := by
    calc _ ≤ B*‖out-z‖^2 := by simpa only [Real.norm_eq_abs,L] using q
      _ ≤ B*(C*h)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) travel' 2) Bp
      _ = _ := by ring
  have rateErr : |L (out-z)-h*L b| ≤ B*C*h^2 := by
    rw [← smul_eq_mul (h) (L b), ← map_smul, ← map_sub, ← Real.norm_eq_abs]
    calc ‖L (out-z-h • b)‖ ≤ ‖L‖*‖out-z-h • b‖ := L.le_opNorm _
      _ ≤ B*(C*h^2) := mul_le_mul (df z) base' (norm_nonneg _) Bp
      _ = _ := by ring
  have gerr : |S out-S z-h*L b|≤(B*C^2+B*C)*h^2 := by
    have eq : S out-S z-h*L b = (S out-S z-L (out-z))+(L (out-z)-h*L b) := by ring
    rw [eq]
    exact (abs_add_le ..).trans ((add_le_add q' rateErr).trans_eq (by ring))
  have eq : P z v-S out-h*((rate z v).2-L b)=
      (P z v-v-h*(rate z v).2)-(S out-S z-h*L b) := by dsimp [v]; ring
  change |P z v-S out-h*((rate z v).2-L b)|≤_
  rw [eq]
  exact (abs_sub ..).trans ((add_le_add normal gerr).trans_eq (by unfold graphFirstOrderBudget; ring))

set_option maxHeartbeats 800000 in
/-- Quantitative pairing of the actual invariant graphs when the two
completed charts have the same first time derivative. The comparison
uses the genuine target-aligned graph transform of the h-step chart;
the t-step graph is tested against that very chart. -/
theorem paired_completed_graph_bound
    {E₁ E₂ : ℝ → Plane ≃ₜ Plane} {P₁ P₂ : Plane → ℝ → ℝ}
    {rate : Plane → ℝ → Plane} {S Q : Plane → ℝ} {e : Plane ≃ₜ Plane}
    {ν h t A κ C B Cg ℓ : ℝ}
    (ν0 : 0 ≤ ν) (ν1 : ν ≤ 1) (hp : 0 < h) (tp : 0 < t)
    (κp : 0 < κ) (C0 : 0 ≤ C) (B0 : 0 ≤ B) (kg : 0 ≤ Cg) (ℓ0 : 0 ≤ ℓ)
    (blocks : GraphBlocks E₁ P₁ (Cg*h*ν) (Cg*h) (1-κ*h))
    (step : GraphStep E₁ P₁ (Cg*h*ν) (1-κ*h) ℓ S e)
    (gap : κ*h/2 ≤ 1-((1-κ*h)+ℓ*(Cg*h*ν)))
    (s : invariantStripGraph E₁ P₁ A S) (q : invariantStripGraph E₂ P₂ A Q)
    (slopeQ : graphSlope ℓ Q) (regQ : ContDiff ℝ 2 Q)
    (dfQ : ∀ z, ‖fderiv ℝ Q z‖ ≤ B)
    (ddfQ : ∀ z, ‖iteratedFDeriv ℝ 2 Q z‖ ≤ B)
    (first₁ : CompletedFirstOrder E₁ P₁ rate ν h A C)
    (first₂ : CompletedFirstOrder E₂ P₂ rate ν t A C) :
    ∀ z, |S z-Q z| ≤ (2*graphFirstOrderBudget C B/κ)*(h+t) := by
  let C' := graphFirstOrderBudget C B
  have C'0 : 0 ≤ C' := by dsimp [C',graphFirstOrderBudget]; positivity
  have rateQ (z : Plane) :
      |(rate z (Q z)).2-fderiv ℝ Q z ((rate z (Q z)).1,0)| ≤ C'*t := by
    have b := completed_graph_first_order_residual ν0 ν1 tp.le C0 B0 first₂ regQ dfQ ddfQ q.1 z
    have qeq : Q (E₂ (Q z) z)=P₂ z (Q z) := q.2.1 z
    rw [qeq,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos tp] at b
    exact (mul_le_mul_iff_right₀ tp).mp (b.trans_eq (by dsimp [C']; ring))
  have residual (z : Plane) : |P₁ z (Q z)-Q (E₁ (Q z) z)| ≤ C'*h*(h+t) := by
    have b := completed_graph_first_order_residual ν0 ν1 hp.le C0 B0 first₁ regQ dfQ ddfQ q.1 z
    let d := (rate z (Q z)).2-fderiv ℝ Q z ((rate z (Q z)).1,0)
    have a : |h*d| ≤ h*(C'*t) := by
      rw [abs_mul,abs_of_pos hp]; exact mul_le_mul_of_nonneg_left (rateQ z) hp.le
    have tri := abs_sub_le (P₁ z (Q z)-Q (E₁ (Q z) z)) (h*d) 0
    rw [sub_zero,sub_zero] at tri
    exact tri.trans ((add_le_add b a).trans_eq (by dsimp [C']; ring))
  have fixed (z : Plane) : S (e z)=P₁ z (S z) := by
    rw [step.inverse.forward]; exact s.2.1 z
  have A0 : 0 ≤ A := (abs_nonneg _).trans (s.1 0)
  have bound : ∃ M, 0 ≤ M ∧ ∀ z, |S z-Q z| ≤ M :=
    ⟨A+A,add_nonneg A0 A0,fun z => (abs_sub ..).trans (add_le_add (s.1 z) (q.1 z))⟩
  have m0 : 0 ≤ 1-κ*h := by
    have b := blocks.normalHeight 0 0 1
    simp only [zero_sub,abs_neg,abs_one,mul_one] at b
    exact (abs_nonneg _).trans b
  have shrink : (1-κ*h)+ℓ*(Cg*h*ν) < 1 := by
    linarith only [gap,mul_pos κp hp]
  have result := GraphStep.uniform_location_from_residual blocks step fixed slopeQ residual
    (by positivity) m0 ℓ0 shrink bound
  intro z
  calc |S z-Q z| ≤ (C'*h*(h+t))/(1-((1-κ*h)+ℓ*(Cg*h*ν))) := result z
    _ ≤ (C'*h*(h+t))/(κ*h/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) gap
    _ = _ := by dsimp [C']; field_simp [κp.ne',hp.ne']

end
end RKPilot.SmallStep.CompactFold.MatchedCollar
