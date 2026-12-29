module
public import RKPilot.GeneralTableau.MatchedCommonNormalRate

/-! Exact back-to-input transport for the R08 reference trajectories.
This is continuous normal characteristic transport, not the numerical
graph-transform secant. The inverse-base reading is proved by ODE
uniqueness on the time interval actually furnished by R08. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow MeasureTheory
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The time-shift property on the retained two-sided interval.
In particular, the negative-time reference map is the actual inverse
of the positive-time reference base map. -/
theorem reference_time_shift {w : Wing} {ν κ H K M : ℝ} {χ Sf : Plane→ℝ}
    {g : Plane→ℝ→Plane} (Hp : 0<H) (M0 : 0≤M)
    (paths : ReferenceTimePaths w ν κ H K χ Sf g)
    (lip : ∀ z u, ‖completedGraphBase w ν χ Sf z-completedGraphBase w ν χ Sf u‖≤M*‖z-u‖)
    (z : Plane) {s t : ℝ} (hs : s∈Icc (-H) H) (ht : t∈Icc (-H) H) :
    g (g z s) t=g z (t+s) := by
  let V := completedGraphBase w ν χ Sf
  let k : NNReal := ⟨M,M0⟩
  have VL : LipschitzWith k V := LipschitzWith.of_dist_le_mul (fun a b => by
    rw [dist_eq_norm,dist_eq_norm]
    change ‖completedGraphBase w ν χ Sf a-completedGraphBase w ν χ Sf b‖≤M*‖a-b‖
    exact lip a b)
  have a (τ : ℝ) (hτ : τ∈Icc (-H) H) :
      HasDerivAt (g (g z s)) (V (g (g z s) τ)) τ :=
    paths.base _ _ ⟨by linarith only [Hp,hτ.1],by linarith only [Hp,hτ.2]⟩
  have b (τ : ℝ) (hτ : τ∈Icc (-H) H) :
      HasDerivAt (fun t => g z (t+s)) (V (g z (τ+s))) τ := by
    have d := (paths.base z (τ+s) ⟨by linarith only [hs.1,hτ.1],by linarith only [hs.2,hτ.2]⟩).scomp τ
      ((hasDerivAt_id τ).add_const s)
    rw [one_smul] at d
    change HasDerivAt (fun t=>g z (t+s)) (completedGraphBase w ν χ Sf (g z (τ+s))) τ at d
    exact d
  exact ODE_solution_unique_of_mem_Icc (v:=fun _ => V) (s:=fun _ => univ)
    (t₀:=0) (fun _ _=>VL.lipschitzOnWith)
    ⟨by linarith,Hp⟩
    (fun τ hτ => (a τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => a τ ⟨hτ.1.le,hτ.2.le⟩) (fun _ _=>mem_univ _)
    (fun τ hτ => (b τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => b τ ⟨hτ.1.le,hτ.2.le⟩) (fun _ _=>mem_univ _)
    (by simp only [paths.initial,zero_add]) ht

theorem reference_time_inverse {w : Wing} {ν κ H K M : ℝ} {χ Sf : Plane→ℝ}
    {g : Plane→ℝ→Plane} (Hp : 0<H) (M0 : 0≤M)
    (paths : ReferenceTimePaths w ν κ H K χ Sf g)
    (lip : ∀ z u, ‖completedGraphBase w ν χ Sf z-completedGraphBase w ν χ Sf u‖≤M*‖z-u‖)
    {h : ℝ} (hh : h∈Icc 0 H) :
    Function.LeftInverse (fun z=>g z (-h)) (fun z=>g z h) ∧
      Function.RightInverse (fun z=>g z (-h)) (fun z=>g z h) := by
  have ht : h∈Icc (-H) H := ⟨by linarith only [Hp,hh.1],hh.2⟩
  have ht' : -h∈Icc (-H) H := ⟨by linarith only [hh.2],by linarith only [hh.1,Hp]⟩
  refine ⟨fun z=>?_,fun z=>?_⟩
  · change g (g z h) (-h)=z
    rw [reference_time_shift Hp M0 paths lip z ht ht',neg_add_cancel,paths.initial]
  · change g (g z (-h)) h=z
    rw [reference_time_shift Hp M0 paths lip z ht' ht,add_neg_cancel,paths.initial]

def characteristicWeight (c : Plane→ℝ) (g : Plane→ℝ→Plane) (t : ℝ) (z : Plane) : ℝ :=
  Real.exp (-(∫ s in 0..t, c (g z (-s))))

def normalTransport (c : Plane→ℝ) (g : Plane→ℝ→Plane) (t : ℝ) (V : Plane→ℝ)
    (z : Plane) : ℝ :=
  characteristicWeight c g t z * V (g z (-t))

def continuousNormalOperator (w : Wing) (ν κ : ℝ) (χ Sf V : Plane→ℝ) (z : Plane) : ℝ :=
  completedBaseSpeed w ν χ Sf z*axisPartial (1,0) V z+
    completedNormalDamping w ν κ χ Sf z*V z

theorem normal_transport_zero {w : Wing} {ν κ H K : ℝ} {χ Sf : Plane→ℝ}
    {g : Plane→ℝ→Plane} (paths : ReferenceTimePaths w ν κ H K χ Sf g)
    (c V : Plane→ℝ) (z : Plane) :
    normalTransport c g 0 V z=V z := by
  simp [normalTransport,characteristicWeight,paths.initial]

private theorem reference_back_deriv {w : Wing} {ν κ H K : ℝ} {χ Sf : Plane→ℝ}
    {g : Plane→ℝ→Plane} (paths : ReferenceTimePaths w ν κ H K χ Sf g)
    (z : Plane) {t : ℝ} (ht : t∈Icc (-2*H) (2*H)) :
    HasDerivAt (fun s=>g z (-s)) (-completedGraphBase w ν χ Sf (g z (-t))) t := by
  have d := (paths.base z (-t) ⟨by linarith only [ht.2],by linarith only [ht.1]⟩).scomp t
    (hasDerivAt_neg t)
  rw [neg_one_smul] at d
  change HasDerivAt (fun s=>g z (-s)) (-completedGraphBase w ν χ Sf (g z (-t))) t at d
  exact d

private theorem back_continuous_at {w : Wing} {ν κ H K : ℝ} {χ Sf : Plane→ℝ}
    {g : Plane→ℝ→Plane} (paths : ReferenceTimePaths w ν κ H K χ Sf g)
    (c : Plane→ℝ) (cc : Continuous c) (z : Plane) {t : ℝ}
    (ht : t∈Icc (-2*H) (2*H)) :
    ContinuousAt (fun s=>c (g z (-s))) t :=
  cc.continuousAt.comp (reference_back_deriv paths z ht).continuousAt

private theorem back_integrable {w : Wing} {ν κ H K : ℝ} {χ Sf : Plane→ℝ}
    {g : Plane→ℝ→Plane} (Hp : 0<H) (paths : ReferenceTimePaths w ν κ H K χ Sf g)
    (c : Plane→ℝ) (cc : Continuous c) (z : Plane) {t : ℝ} (ht : t∈Icc 0 H) :
    IntervalIntegrable (fun s=>c (g z (-s))) volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht.1]
  exact fun s hs => (back_continuous_at paths c cc z ⟨by linarith only [Hp,hs.1],
    by linarith only [hs.2,ht.2,Hp]⟩).continuousWithinAt

theorem characteristic_weight_deriv {w : Wing} {ν κ H K : ℝ} {χ Sf : Plane→ℝ}
    {g : Plane→ℝ→Plane} (Hp : 0<H) (paths : ReferenceTimePaths w ν κ H K χ Sf g)
    (c : Plane→ℝ) (cc : Continuous c) (z : Plane) {t : ℝ} (ht : t∈Icc 0 H) :
    HasDerivAt (fun s=>characteristicWeight c g s z)
      (-(c (g z (-t)))*characteristicWeight c g t z) t := by
  have op : t∈Ioo (-2*H) (2*H) := ⟨by linarith only [Hp,ht.1],by linarith only [Hp,ht.2]⟩
  have both (s : ℝ) (hs : s∈Ioo (-2*H) (2*H)) :=
    back_continuous_at paths c cc z (show s∈Icc (-2*H) (2*H) from ⟨hs.1.le,hs.2.le⟩)
  have ip := intervalIntegral.integral_hasDerivAt_right (back_integrable Hp paths c cc z ht)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo both t op) (both t op)
  have d := (Real.hasDerivAt_exp (-(∫ s in 0..t, c (g z (-s))))).comp t ip.neg
  convert d using 1
  · rfl
  · simp only [characteristicWeight,mul_comm]

/-- The derivative of *exact* weighted backward transport; the right
side evaluates the continuous normal operator at the backtracked point.
The formula has no division, including at ν=0. -/
theorem normal_transport_deriv {w : Wing} {ν κ H K : ℝ} {χ Sf V : Plane→ℝ}
    {g : Plane→ℝ→Plane} (Hp : 0<H) (paths : ReferenceTimePaths w ν κ H K χ Sf g)
    (cc : Continuous (completedNormalDamping w ν κ χ Sf)) (vr : Differentiable ℝ V)
    (z : Plane) {t : ℝ} (ht : t∈Icc 0 H) :
    HasDerivAt (fun s=>normalTransport (completedNormalDamping w ν κ χ Sf) g s V z)
      (-normalTransport (completedNormalDamping w ν κ χ Sf) g t
        (continuousNormalOperator w ν κ χ Sf V) z) t := by
  let c := completedNormalDamping w ν κ χ Sf
  let q := g z (-t)
  have back := reference_back_deriv paths z (show t∈Icc (-2*H) (2*H) from
    ⟨by linarith only [ht.1,Hp],by linarith only [ht.2,Hp]⟩)
  have inner : HasDerivAt (fun s=>V (g z (-s)))
      (-(completedBaseSpeed w ν χ Sf q*axisPartial (1,0) V q)) t := by
    have e := (vr q).hasFDerivAt.comp_hasDerivAt t back
    change HasDerivAt (fun s=>V (g z (-s))) (fderiv ℝ V q (-completedGraphBase w ν χ Sf q)) t at e
    apply e.congr_deriv
    simp only [map_neg,neg_inj,axisPartial]
    rw [show completedGraphBase w ν χ Sf q =
      completedBaseSpeed w ν χ Sf q • ((1,0):Plane) by simp [completedGraphBase,completedBaseSpeed],
      map_smul,smul_eq_mul]
  have d := (characteristic_weight_deriv Hp paths c cc z ht).mul inner
  change HasDerivAt (fun s=>normalTransport c g s V z)
    (-c q*characteristicWeight c g t z*V q+
      characteristicWeight c g t z*(-(completedBaseSpeed w ν χ Sf q*axisPartial (1,0) V q))) t at d
  apply d.congr_deriv
  change -c q*characteristicWeight c g t z*V q+
      characteristicWeight c g t z*(-(completedBaseSpeed w ν χ Sf q*axisPartial (1,0) V q))=
    -(characteristicWeight c g t z*(completedBaseSpeed w ν χ Sf q*axisPartial (1,0) V q+c q*V q))
  ring

/-- Integrated characteristic identity. For the inhomogeneous
continuous equation LU=R this is (I-W_h)U=∫ W_t R dt. -/
theorem normal_transport_resolvent_identity {w : Wing} {ν κ H K : ℝ} {χ Sf V R : Plane→ℝ}
    {g : Plane→ℝ→Plane} (Hp : 0<H) (paths : ReferenceTimePaths w ν κ H K χ Sf g)
    (cc : Continuous (completedNormalDamping w ν κ χ Sf))
    (vr : Differentiable ℝ V) (rc : Continuous R)
    (law : ∀ z, continuousNormalOperator w ν κ χ Sf V z=R z)
    {h : ℝ} (hh : h∈Icc 0 H) (z : Plane) :
    V z-normalTransport (completedNormalDamping w ν κ χ Sf) g h V z=
      ∫ t in 0..h, normalTransport (completedNormalDamping w ν κ χ Sf) g t R z := by
  let c := completedNormalDamping w ν κ χ Sf
  have d (t : ℝ) (ht : t∈Icc 0 h) :
      HasDerivAt (fun s=>normalTransport c g s V z) (-normalTransport c g t R z) t := by
    have e := normal_transport_deriv Hp paths cc vr z ⟨ht.1,ht.2.trans hh.2⟩
    rw [show continuousNormalOperator w ν κ χ Sf V=R from funext law] at e
    exact e
  have cR : ContinuousOn (fun t=>normalTransport c g t R z) (Icc 0 h) := by
    intro t ht
    have hH : t∈Icc 0 H := ⟨ht.1,ht.2.trans hh.2⟩
    exact ((characteristic_weight_deriv Hp paths c cc z hH).continuousAt.mul
      (back_continuous_at paths R rc z ⟨by linarith only [Hp,ht.1],by linarith only [Hp,hH.2]⟩)).continuousWithinAt
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=h)
    (fun t ht=>d t (by rwa [uIcc_of_le hh.1] at ht))
    (by exact (show ContinuousOn (fun t=>-normalTransport c g t R z) (uIcc 0 h) by rw [uIcc_of_le hh.1]; exact cR.neg).intervalIntegrable)
  rw [intervalIntegral.integral_neg,normal_transport_zero paths] at eq
  linarith only [eq]

/-- The normal multiplier has an exponential gap on the actual
reference trajectories. This is a value-norm bound, not a jet secant. -/
theorem characteristic_weight_bounds {w : Wing} {ν κ H K c₀ Mc : ℝ} {χ Sf c : Plane→ℝ}
    {g : Plane→ℝ→Plane} (Hp : 0<H) (paths : ReferenceTimePaths w ν κ H K χ Sf g)
    (cc : Continuous c) (_cpos : 0≤c₀) (clo : ∀ z, c₀≤c z) (chi : ∀ z, c z≤Mc)
    {t : ℝ} (ht : t∈Icc 0 H) (z : Plane) :
    0<characteristicWeight c g t z ∧
      characteristicWeight c g t z≤Real.exp (-c₀*t) ∧
      1-characteristicWeight c g t z≤Mc*t := by
  let I := ∫ s in 0..t, c (g z (-s))
  have int := back_integrable Hp paths c cc z ht
  have low : c₀*t≤I := by
    have i := intervalIntegral.integral_mono_on ht.1 (f:=fun _=>c₀) (g:=fun s=>c (g z (-s)))
      intervalIntegrable_const int (fun _ _=>clo _)
    simpa only [I,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using i
  have high : I≤Mc*t := by
    have i := intervalIntegral.integral_mono_on ht.1 int (g:=fun _=>Mc)
      intervalIntegrable_const (fun _ _=>chi _)
    simpa only [I,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using i
  refine ⟨Real.exp_pos _,Real.exp_le_exp.mpr (by linarith only [low]),?_⟩
  change 1-Real.exp (-I)≤_
  linarith only [high,Real.add_one_le_exp (-I)]

theorem normal_transport_value_bound {w : Wing} {ν κ H K c₀ Mc A : ℝ} {χ Sf c V : Plane→ℝ}
    {g : Plane→ℝ→Plane} (Hp : 0<H) (paths : ReferenceTimePaths w ν κ H K χ Sf g)
    (cc : Continuous c) (cpos : 0≤c₀) (clo : ∀ z, c₀≤c z) (chi : ∀ z, c z≤Mc)
    (bound : ∀ z, |V z|≤A) {t : ℝ} (ht : t∈Icc 0 H) (z : Plane) :
    |normalTransport c g t V z|≤Real.exp (-c₀*t)*A := by
  obtain ⟨pos,gap,_⟩ := characteristic_weight_bounds Hp paths cc cpos clo chi ht z
  rw [normalTransport,abs_mul,abs_of_pos pos]
  exact mul_le_mul gap (bound _) (abs_nonneg _) (Real.exp_nonneg _)

/-- Uniform finite-time error of the continuous characteristic
resolvent. Both the speed and the damping may depend on the radius;
only the displayed uniform budgets enter the right hand side. -/
theorem normal_transport_resolvent_bound {w : Wing} {ν κ H K c₀ Mc MR : ℝ} {χ Sf V R : Plane→ℝ}
    {g : Plane→ℝ→Plane} (Hp : 0<H) (K0 : 0≤K) (Mc0 : 0≤Mc) (MR0 : 0≤MR)
    (paths : ReferenceTimePaths w ν κ H K χ Sf g)
    (cc : Continuous (completedNormalDamping w ν κ χ Sf))
    (cpos : 0≤c₀) (clo : ∀ z, c₀≤completedNormalDamping w ν κ χ Sf z)
    (chi : ∀ z, completedNormalDamping w ν κ χ Sf z≤Mc)
    (vr : Differentiable ℝ V) (rc : Continuous R)
    (rv : ∀ z, |R z|≤MR) (rl : ∀ z u, |R z-R u|≤MR*‖z-u‖)
    (law : ∀ z, continuousNormalOperator w ν κ χ Sf V z=R z)
    {h : ℝ} (hh : h∈Icc 0 H) (z : Plane) :
    |V z-normalTransport (completedNormalDamping w ν κ χ Sf) g h V z-h*R z|≤
      MR*(K+Mc)*h^2 := by
  let c := completedNormalDamping w ν κ χ Sf
  have eq := normal_transport_resolvent_identity Hp paths cc vr rc law hh z
  rw [eq]
  have hc : ContinuousOn (fun t=>normalTransport c g t R z) (uIcc 0 h) := by
    rw [uIcc_of_le hh.1]
    intro t ht
    have hH : t∈Icc 0 H := ⟨ht.1,ht.2.trans hh.2⟩
    exact ((characteristic_weight_deriv Hp paths c cc z hH).continuousAt.mul
      (back_continuous_at paths R rc z ⟨by linarith only [Hp,ht.1],by linarith only [Hp,hH.2]⟩)).continuousWithinAt
  rw [← show (∫ t in 0..h, R z)=h*R z by simp [intervalIntegral.integral_const,smul_eq_mul],
    ←intervalIntegral.integral_sub hc.intervalIntegrable intervalIntegrable_const,←Real.norm_eq_abs]
  have pt (t : ℝ) (ht : t∈uIoc 0 h) :
      ‖normalTransport c g t R z-R z‖≤MR*(K+Mc)*h := by
    have ti := uIoc_subset_uIcc ht
    rw [uIcc_of_le hh.1] at ti
    have hH : t∈Icc 0 H := ⟨ti.1,ti.2.trans hh.2⟩
    obtain ⟨pos,gap,short⟩ := characteristic_weight_bounds Hp paths cc cpos clo chi hH z
    have gap1 : characteristicWeight c g t z≤1 := gap.trans
      (Real.exp_le_one_iff.mpr (by nlinarith only [cpos,ti.1,mul_nonneg cpos ti.1]))
    have tr := paths.travel z (-t) ⟨by linarith only [ti.2,hh.2,Hp],by linarith only [Hp,ti.1]⟩
    rw [abs_neg,abs_of_nonneg ti.1] at tr
    have d := (rl (g z (-t)) z).trans (mul_le_mul_of_nonneg_left tr MR0)
    rw [Real.norm_eq_abs,normalTransport,show characteristicWeight c g t z*R (g z (-t))-R z=
      characteristicWeight c g t z*(R (g z (-t))-R z)+(characteristicWeight c g t z-1)*R z by ring]
    calc _≤|characteristicWeight c g t z*(R (g z (-t))-R z)|+
        |(characteristicWeight c g t z-1)*R z| := abs_add_le ..
      _≤1*(MR*(K*t))+(Mc*t)*MR := by
        rw [abs_mul,abs_mul,abs_of_pos pos,abs_of_nonpos (sub_nonpos.mpr gap1),neg_sub]
        exact add_le_add (mul_le_mul gap1 d (abs_nonneg _) zero_le_one)
          (mul_le_mul short (rv z) (abs_nonneg _) (mul_nonneg Mc0 ti.1))
      _=MR*(K+Mc)*t := by ring
      _≤MR*(K+Mc)*h := mul_le_mul_of_nonneg_left ti.2 (by positivity)
  have b := intervalIntegral.norm_integral_le_of_norm_le_const pt
  rw [sub_zero,abs_of_nonneg hh.1] at b
  exact b.trans_eq (by ring)

/-- At the degenerate radius the base path is stationary. This is an
identity of the limiting continuous operator, not an assertion of
smooth radius extension of the positive-radius reference selection. -/
theorem reference_zero_radius_stationary {w : Wing} {κ H K : ℝ} {χ Sf : Plane→ℝ}
    {g : Plane→ℝ→Plane} (Hp : 0<H) (paths : ReferenceTimePaths w 0 κ H K χ Sf g)
    (z : Plane) {t : ℝ} (ht : t∈Icc (-2*H) (2*H)) :
    g z t=z := by
  have der (s : ℝ) (hs : s∈Icc (-2*H) (2*H)) : HasDerivAt (g z) 0 s := by
    have e := paths.base z s hs
    rw [show completedGraphBase w 0 χ Sf (g z s) = 0 by ext <;> simp [completedGraphBase]] at e
    exact e
  have e := (convex_Icc (-2*H) (2*H)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs=>(der s hs).hasDerivWithinAt) (fun _ _=>by simp : ∀ _∈Icc (-2*H) (2*H), ‖(0:Plane)‖≤0)
    (show (0:ℝ)∈Icc (-2*H) (2*H) from ⟨by linarith,by linarith⟩) ht
  rw [paths.initial,zero_mul,norm_le_zero_iff,sub_eq_zero] at e
  exact e

theorem normal_transport_zero_radius {w : Wing} {κ H K : ℝ} {χ Sf c V : Plane→ℝ}
    {g : Plane→ℝ→Plane} (Hp : 0<H) (paths : ReferenceTimePaths w 0 κ H K χ Sf g)
    {h : ℝ} (hh : h∈Icc 0 H) (z : Plane) :
    normalTransport c g h V z=Real.exp (-(h*c z))*V z := by
  have stat (s : ℝ) (hs : s∈uIcc 0 h) : g z (-s)=z := by
    rw [uIcc_of_le hh.1] at hs
    exact reference_zero_radius_stationary Hp paths z ⟨by linarith only [hs.2,hh.2,Hp],
      by linarith only [hs.1,Hp]⟩
  have int : ∫ s in 0..h, c (g z (-s))=h*c z := by
    calc _=(∫ s in 0..h, c z) := intervalIntegral.integral_congr (fun s hs=>by rw [stat s hs])
      _=_ := by simp [intervalIntegral.integral_const,smul_eq_mul]
  rw [normalTransport,characteristicWeight,int,stat h (by rw [uIcc_of_le hh.1]; exact ⟨hh.1,le_rfl⟩)]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
