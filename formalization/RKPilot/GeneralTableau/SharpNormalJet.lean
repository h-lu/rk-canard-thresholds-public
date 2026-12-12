module
public import RKPilot.GeneralTableau.SharpFlowProfile
import all RKPilot.GeneralTableau.FlowWeightedField
import all RKPilot.GeneralTableau.Field
import all RKPilot.GeneralTableau.BaseField

/-! The first (fold-dependent) vertical column and normal secant.
This identifies the first-radius contribution of the height
translation inside the exact signed stage numerator. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Metric Finset Physical FlowLimit CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open ActualGluedWingReadback
open scoped ContDiff
noncomputable section

structure VerticalFirstData {ρ : Radii} (J : Data ρ) (a M : ℝ) : Prop where
  coeff : ∀ i, |J.1 i| ≤ M
  column : ∀ s ∈ Ioo 0 a, ∀ p, weightedState s p →
    |(fderiv ℝ (physicalRates J) p heightAxis).1+1-J.1 1*p.1.1| ≤ M*s^2 ∧
    |(fderiv ℝ (physicalRates J) p heightAxis).2-J.1 5| ≤ M*s

/-- The weighted holomorphic remainders give the first vertical
radius jet, not just closeness to the canonical vertical derivative.
Both weighted coefficients are retained. -/
theorem uniform_vertical_first_data {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) :
    ∃ a > (0:ℝ), ∃ M ≥ (1:ℝ), ∀ J ∈ G, VerticalFirstData J a M := by
  obtain ⟨a,ap,a1,inc⟩ := complex_box hΩ
  obtain ⟨B,B1,bound⟩ := uniform_data_norm hn
  have inc' : closedBall (0:C4) a ⊆ disc ρ := fun v hv i =>
    (inc (closedBall_subset_closedBall (by linarith only [ap] : a ≤ 4*a) hv) i).trans (hΩ i).2
  let F := 2*B/a^4*2^4
  let S := 2*B/a^3*2^3
  let M := B+F+S
  have B0 := zero_le_one.trans B1
  have F0 : 0 ≤ F := by unfold F; positivity
  have S0 : 0 ≤ S := by unfold S; positivity
  have BM : B ≤ M := by unfold M; linarith
  have FM : F ≤ M := by unfold M; linarith
  have SM : S ≤ M := by unfold M; linarith
  refine ⟨a/2,half_pos ap,M,B1.trans BM,?_⟩
  intro J hj
  obtain ⟨jc,rfb,rgb⟩ := bound J hj
  refine ⟨fun i => (jc i).trans BM,?_⟩
  intro s hs p hp
  have sp := hs.1
  have sa : 2*s < a := by linarith only [hs.2]
  have s1 : s ≤ 1 := by linarith only [sa,a1,sp]
  have s2a : s < a := by linarith only [sa,sp]
  have wb := weightedState_coords hp
  obtain ⟨rf,rg⟩ := hn.2.2.2 J hj
  have fj : ‖fderiv ℂ (extend J.2.1) (insertCoords p)‖ ≤ F*s^2 :=
    weighted_remainder_column (n := 2) rf ap a1 inc' rfb sp sa wb
  have gj : ‖fderiv ℂ (extend J.2.2) (insertCoords p)‖ ≤ S*s :=
    by simpa [S] using weighted_remainder_column (n := 1) rg ap a1 inc' rgb sp sa wb
  have vdom : insertCoords p ∈ disc ρ :=
    inc' (mem_closedBall_zero_iff.mpr (weightedBox_inside sp.le s1 s2a.le wb))
  have reg : DifferentiableAt ℝ (physicalRates J) p := by
    rw [physical_repr]
    have an : AnalyticAt ℂ (complexParts J) (insertCoords p) := by
      have d := (rates_analytic hn hj vdom).contDiffAt (n := ω)
      exact ((d.fst.sub (contDiffAt_apply ℂ (fun _ : Fin 4 => ℂ) 1 _)).prodMk d.snd).analyticAt
    exact extractRe.differentiableAt.comp p
      (an.restrictScalars.differentiableAt.comp p insertCoords.differentiableAt)
  obtain ⟨hy,_⟩ := actual_columns hn hj vdom reg
  have hN : ‖heightAxis‖ ≤ 1 := by norm_num [heightAxis,Prod.norm_def]
  have f : |remainderColumn J.2.1 p heightAxis| ≤ F*s^2 :=
    (Complex.abs_re_le_norm _).trans
      (((fderiv ℂ (extend J.2.1) (insertCoords p)).le_of_opNorm_le fj _).trans
        (mul_le_of_le_one_right (mul_nonneg F0 (sq_nonneg s)) ((insert_bound heightAxis).trans hN)))
  have g : |remainderColumn J.2.2 p heightAxis| ≤ S*s :=
    (Complex.abs_re_le_norm _).trans
      (((fderiv ℂ (extend J.2.2) (insertCoords p)).le_of_opNorm_le gj _).trans
        (mul_le_of_le_one_right (mul_nonneg S0 sp.le) ((insert_bound heightAxis).trans hN)))
  rw [hy]
  refine ⟨?_,?_⟩
  · change |-1+J.1 1*p.1.1+remainderColumn J.2.1 p heightAxis+1-J.1 1*p.1.1| ≤ _
    rw [show -1+J.1 1*p.1.1+remainderColumn J.2.1 p heightAxis+1-J.1 1*p.1.1 =
      remainderColumn J.2.1 p heightAxis by ring]
    exact f.trans (mul_le_mul_of_nonneg_right FM (sq_nonneg s))
  · change |J.1 5+remainderColumn J.2.2 p heightAxis-J.1 5| ≤ _
    rw [add_sub_cancel_left]
    exact g.trans (mul_le_mul_of_nonneg_right SM sp.le)

def verticalScaleFactor (U : Uniform) (K C : ℝ) :=
  coreScaleFactor U K+coreJetFactor U K C+2

def verticalJetBudget (U : Uniform) (K C M Kb a : ℝ) :=
  M*(verticalScaleFactor U K C)^2+
    (3+M+Kb+M)*(verticalScaleFactor U K C/a)^2

theorem value_scale_power {U : Uniform} {K C t z : ℝ} (K0 : 0 ≤ K) (C0 : 0 ≤ C)
    (t0 : 0 ≤ t) (tu : t ≤ 1+z) (z0 : 0 ≤ z) :
    valueScale U K C t ≤ verticalScaleFactor U K C*(1+z)^6 := by
  have k := core_scale_power (U := U) K0 t0 tu z0
  have v := core_jet_power (U := U) K0 C0 t0 tu z0
  have s1 : 1 ≤ 1+z := by linarith
  have sq : (1+z)^2 ≤ (1+z)^6 := pow_le_pow_right₀ s1 (by decide)
  have q1 : 1 ≤ (1+z)^6 := one_le_pow₀ s1
  have d := pow_le_pow_left₀ t0 tu 2
  have c0 : 0 ≤ coreScaleFactor U K := by unfold coreScaleFactor tubeBudget detuningWidth; positivity
  unfold verticalScaleFactor valueScale
  nlinarith only [k,v,d,sq,q1,mul_le_mul_of_nonneg_left sq c0]

/-- First fold jet of the vertical derivative on the entire genuine
continuous graph. The coarse outer estimates are absorbed only
outside the valid weighted Taylor box. -/
theorem actual_flow_vertical_first_jet {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {n : ℕ} {T : Table n} {U : Uniform} {φ : ℝ → ℝ} {w : Wing}
    {d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c a' M Kb b L : ℝ} {Y : Wing → Plane → ℝ}
    (box : FieldBox Ω ρ G b Kb (1/128)) (hj : J ∈ G)
    (pair : TransverseMatchingPair T J φ U d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c Y)
    (data : VerticalFirstData J a' M)
    (rp : 0 < r) (r1 : r ≤ 1) (ap : 0 < a) (ap' : 0 < a')
    (K0 : 0 ≤ K) (C0 : 0 ≤ C) (M0 : 0 ≤ M) (Z1 : 1 ≤ U.δ/(2*r))
    (hl : L ∈ Icc U.Llo U.Lhi)
    (bf : ScaledReadingBounds J φ U w b d r L Kb (scaledReading r (Y w) L))
    (reg : ∀ q : Plane × Plane, ‖q‖ ≤ b → ContDiffAt ℝ ω (physicalRates J) q)
    (db : ∀ q : Plane × Plane, ‖q‖ < b → ‖fderiv ℝ (physicalRates J) q‖ ≤ Kb)
    {z : ℝ} (hz : z ∈ innerInterval U r) :
    let f := scaledReading r (Y w) L
    let D := scaledColumn J w r (scaledState w r L (z,f z)) (0,1)
    let V := verticalJetBudget U K C M Kb (min a a')
    |D.1+1-outward w*r*J.1 1*z| ≤ V*r^2*(1+z)^13 ∧
    |D.2-outward w*r*J.1 5| ≤ V*r^2*(1+z)^13 := by
  dsimp only
  let q := verticalScaleFactor U K C
  let a₀ := min a a'
  let t := max 1 z
  let s := valueScale U K C t*r
  let Bv := verticalJetBudget U K C M Kb a₀
  let f := scaledReading r (Y w) L
  let F := scaledColumn J w r (scaledState w r L (z,f z)) (0,1)
  have Kb0 := zero_le_one.trans box.bound_one
  have a0p : 0 < a₀ := lt_min ap ap'
  have z0 := hz.1
  have z1 : 1 ≤ 1+z := by linarith
  have t1 : 1 ≤ t := le_max_left ..
  have t0 := zero_le_one.trans t1
  have tu : t ≤ 1+z := max_le z1 (by linarith)
  have cap : t ≤ U.δ/(2*r) := max_le Z1 hz.2
  have zt : z ∈ Icc 0 t := ⟨z0,le_max_right ..⟩
  have cs0 : 0 ≤ coreScaleFactor U K := by unfold coreScaleFactor tubeBudget detuningWidth; positivity
  have cj0 : 0 ≤ coreJetFactor U K C := by unfold coreJetFactor; positivity
  have q0 : 0 ≤ q := by unfold q verticalScaleFactor; positivity
  have sp : 0 < s := mul_pos (valueScale_pos U K0 C0 t0) rp
  have grow : s ≤ q*r*(1+z)^6 := by
    exact (mul_le_mul_of_nonneg_right (value_scale_power K0 C0 t0 tu z0) rp.le).trans_eq (by ring)
  have B0 : 0 ≤ Bv := by unfold Bv verticalJetBudget; positivity
  have Fread : scaledState w r L (z,f z) = flowState w r (Y w) (z,L) := scaled_flow_state rp w (Y w) L z
  by_cases small : s < a₀
  · have cs : coreScale U K t*r < a :=
      ((mul_le_mul_of_nonneg_right (valueScale_ge_core U K0 C0 t0) rp.le).trans_lt small).trans_le (min_le_left ..)
    have j := (pair.core t t1 cap cs w L hl z zt).1
    have wstate := actual_value_weighted_state rp r1 K0 C0 zt hl j
    have e := data.column s ⟨sp,small.trans_le (min_le_right ..)⟩ _ wstate
    rw [← Fread] at e
    have x : (scaledState w r L (z,f z)).1.1 = outward w*(r*z) := by rw [scaledState_apply,physicalChart_apply]
    rw [x] at e
    have a1 : |F.1+1-outward w*r*J.1 1*z| ≤ M*s^2 := by
      unfold F
      rw [height_column_read J rp,show outward w*r*J.1 1*z = J.1 1*(outward w*(r*z)) by ring]
      exact e.1
    have a2 : |F.2-outward w*r*J.1 5| ≤ r*M*s := by
      unfold F
      rw [slow_column_read J rp,← mul_sub,abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos rp]
      exact (mul_le_mul_of_nonneg_left e.2 rp.le).trans_eq (by ring)
    have g12 : (1+z)^12 ≤ (1+z)^13 := pow_le_pow_right₀ z1 (by decide)
    have g6 : (1+z)^6 ≤ (1+z)^13 := pow_le_pow_right₀ z1 (by decide)
    have Bm : M*q^2 ≤ Bv := by
      unfold Bv verticalJetBudget
      change M*q^2 ≤ M*q^2+_
      have b : 0 ≤ (3+M+Kb+M)*(q/a₀)^2 := by positivity
      linarith
    have sq := pow_le_pow_left₀ sp.le grow 2
    have b1 := mul_le_mul_of_nonneg_left sq M0
    have b2 := mul_le_mul (mul_le_mul_of_nonneg_right Bm (sq_nonneg r)) g12 (by positivity) (by positivity)
    refine ⟨a1.trans ?_,a2.trans ?_⟩
    · have eq : (q*r*(1+z)^6)^2 = q^2*r^2*(1+z)^12 := by rw [mul_pow,mul_pow,← pow_mul]
      rw [eq] at b1
      exact b1.trans (by nlinarith only [b2])
    · have q1 : 1 ≤ q := by
        unfold q verticalScaleFactor
        linarith only [cs0,cj0]
      have bq : q ≤ q^2 := by nlinarith only [mul_le_mul_of_nonneg_right q1 q0]
      have b3 := mul_le_mul_of_nonneg_left grow (mul_nonneg rp.le M0)
      have b4 := (mul_le_mul_of_nonneg_left bq M0).trans Bm
      have b5 := mul_le_mul (mul_le_mul_of_nonneg_right b4 (sq_nonneg r)) g6 (by positivity) (by positivity)
      nlinarith only [b3,b5]
  · have e := (not_lt.mp small).trans grow
    have pp : 1 ≤ (q/a₀)*r*(1+z)^6 := by
      have eq : (q/a₀)*r*(1+z)^6 = (q*r*(1+z)^6)/a₀ := by ring
      rw [eq,le_div_iff₀ a0p,one_mul]; exact e
    have pp2 := pow_le_pow_left₀ zero_le_one pp 2
    rw [one_pow,show ((q/a₀)*r*(1+z)^6)^2=(q/a₀)^2*r^2*(1+z)^12 by rw [mul_pow,mul_pow,← pow_mul]] at pp2
    have cb := actual_vertical_column_bounds box hj rp bf reg db hz
    change (-F.1) ∈ Icc (1/2:ℝ) 2 ∧ |F.2| ≤ r*Kb at cb
    have f0 : |F.1+1| ≤ 3 := by exact abs_le.mpr ⟨by linarith only [cb.1.2],by linarith only [cb.1.1]⟩
    have b1 : |outward w*r*J.1 1*z| ≤ M*z := by
      rw [abs_mul,abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos rp,abs_of_nonneg z0]
      have h := mul_le_mul (r1) (data.coeff 1) (abs_nonneg _) zero_le_one
      rw [one_mul] at h
      exact mul_le_mul_of_nonneg_right h z0
    have b2 : |outward w*r*J.1 5| ≤ r*M := by
      rw [abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos rp]
      exact mul_le_mul_of_nonneg_left (data.coeff 5) rp.le
    have a₁ : |F.1+1-outward w*r*J.1 1*z| ≤ (3+M+Kb+M)*(1+z) := by
      exact (abs_sub ..).trans (by nlinarith only [f0,b1,mul_nonneg M0 z0,mul_nonneg Kb0 z0,M0,Kb0,z0])
    have a₂ : |F.2-outward w*r*J.1 5| ≤ (3+M+Kb+M)*(1+z) := by
      have h := (abs_sub ..).trans (add_le_add cb.2 b2)
      have i := mul_le_mul_of_nonneg_right r1 (add_nonneg Kb0 M0)
      nlinarith only [h,i,mul_nonneg M0 z0,mul_nonneg Kb0 z0,z0,M0,Kb0]
    have b := mul_le_mul_of_nonneg_right pp2 (show 0 ≤ (3+M+Kb+M)*(1+z) by positivity)
    have c : (3+M+Kb+M)*(q/a₀)^2 ≤ Bv := by
      unfold Bv verticalJetBudget
      change _ ≤ M*q^2+_
      linarith only [mul_nonneg M0 (sq_nonneg q)]
    have g := mul_le_mul_of_nonneg_right c (show 0 ≤ r^2*(1+z)^13 by positivity)
    have d : (3+M+Kb+M)*(1+z) ≤ Bv*r^2*(1+z)^13 := by
      rw [show (1+z)^13 = (1+z)^12*(1+z) by rw [pow_succ]] at g ⊢
      nlinarith only [b,g]
    exact ⟨a₁.trans d,a₂.trans d⟩

/-- The actual secant differs from the true vertical normal column
at the flow ordinate by the height gap times a derivative bound.
This estimate also holds at zero gap with the derivative convention. -/
theorem normal_secant_linear_error {e p v Af Am bf bm Ay By D : ℝ}
    (_D0 : 0 ≤ D)
    (fast : |Am-Af-Ay*e| ≤ D*|e| ^2)
    (slow : |bm-bf-By*e| ≤ D*|e| ^2)
    (tan : bf=p*Af) (norm : bm-p*Am=v*e)
    (equal : e=0 → v=By-p*Ay) :
    |v-(By-p*Ay)| ≤ D*(1+|p|)*|e| := by
  by_cases ez : e=0
  · rw [equal ez,sub_self,abs_zero,ez,abs_zero,mul_zero]
  have id : (v-(By-p*Ay))*e = (bm-bf-By*e)-p*(Am-Af-Ay*e) := by
    rw [tan]; linear_combination -norm
  have b := abs_sub (bm-bf-By*e) (p*(Am-Af-Ay*e))
  rw [← id,abs_mul,abs_mul] at b
  apply le_of_mul_le_mul_right _ (abs_pos.mpr ez)
  nlinarith only [b,slow,mul_le_mul_of_nonneg_left fast (abs_nonneg p)]

/-- Explicit first fold coefficient of v-p. This is the remaining
normal-column term in corrected_defect_numerator, not a fitted
coefficient. All other local residual terms are left unchanged. -/
theorem normal_first_correction {r z p v e Ay By σ B F C U D P S M : ℝ}
    (rp : 0 < r) (z0 : 0 ≤ z) (sig : |σ|=1)
    (C0 : 0 ≤ C) (U0 : 0 ≤ U) (D0 : 0 ≤ D) (P0 : 0 ≤ P) (S0 : 0 ≤ S) (M0 : 0 ≤ M)
    (coeff : |B| ≤ M)
    (state : |e| ≤ S*r^2*(1+z)^5) (pbound : |p| ≤ P*(1+z))
    (pjet : |p-2*z| ≤ C*r*(1+z)^7)
    (ay : |Ay+1-σ*r*B*z| ≤ U*r^2*(1+z)^13)
    (bycol : |By-σ*r*F| ≤ U*r^2*(1+z)^13)
    (secant : |v-(By-p*Ay)| ≤ D*(1+|p|)*|e|) :
    |v-p-σ*r*(F-2*B*z^2)| ≤
      ((1+P)*(D*S+U)+M*C)*r^2*(1+z)^14 := by
  have z1 : 1 ≤ 1+z := by linarith
  have eq : v-p-σ*r*(F-2*B*z^2) =
      (v-(By-p*Ay))+(By-σ*r*F)-p*(Ay+1-σ*r*B*z)-σ*r*B*z*(p-2*z) := by ring
  have a : |v-(By-p*Ay)| ≤ D*S*(1+P)*r^2*(1+z)^14 := by
    have l : 1+|p| ≤ (1+P)*(1+z) := by nlinarith only [pbound,z0]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left l D0) state (abs_nonneg _) (by positivity)
    have grow := pow_le_pow_right₀ z1 (show 6 ≤ 14 by decide)
    have b := mul_le_mul_of_nonneg_left grow (show 0 ≤ D*S*(1+P)*r^2 by positivity)
    rw [show (1+z)^6 = (1+z)^5*(1+z) by rw [pow_succ]] at b
    exact secant.trans (by nlinarith only [h,b])
  have b : |By-σ*r*F| ≤ U*r^2*(1+z)^14 :=
    bycol.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ z1 (by decide)) (mul_nonneg U0 (sq_nonneg r)))
  have c : |p*(Ay+1-σ*r*B*z)| ≤ P*U*r^2*(1+z)^14 := by
    rw [abs_mul]
    refine (mul_le_mul pbound ay (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_succ]; ring
  have d : |σ*r*B*z*(p-2*z)| ≤ M*C*r^2*(1+z)^14 := by
    rw [abs_mul,abs_mul,abs_mul,abs_mul,sig,one_mul,abs_of_pos rp,abs_of_nonneg z0]
    have v := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left coeff rp.le)
      (show z ≤ 1+z by linarith) z0 (by positivity)) pjet (abs_nonneg _) (by positivity)
    have grow := pow_le_pow_right₀ z1 (show 8 ≤ 14 by decide)
    have b := mul_le_mul_of_nonneg_left grow (show 0 ≤ M*C*r^2 by positivity)
    rw [show (1+z)^8 = (1+z)^7*(1+z) by rw [pow_succ]] at b
    nlinarith only [v,b]
  rw [eq]
  have h := (abs_sub ..).trans (add_le_add ((abs_sub ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add a b)) c)) d)
  exact h.trans_eq (by ring)

/-- Removing the denominator of the aligned normal term costs one
more factor H. In this estimate the full first-radius contribution
is retained, including its sign; H ≤ r is the independent upper
step face h ≤ 1, not a lower step bound. -/
theorem divided_normal_source {q H r D N M z p₀ p₁ v₀ v₁ g₀ g₁ σ : ℝ}
    (Hp : 0 < H) (Hr : H ≤ r) (z0 : 0 ≤ z) (sig : |σ| = 1)
    (D0 : 0 ≤ D) (N0 : 0 ≤ N) (M0 : 0 ≤ M)
    (den : |H*v₀/2| ≤ 1/2)
    (vbound : |v₀| ≤ N*(1+z))
    (gsize₀ : |g₀| ≤ 3*M*(1+z)^2) (gsize₁ : |g₁| ≤ 3*M*(1+z)^2)
    (err : |q*H^3*((p₀+p₁)/2-(v₀+v₁)/2)+q*H^3*σ*r*(g₀+g₁)/2| ≤
      |q| *H^3*D*r^2*(1+z)^14) :
    |q*H^3*((p₀+p₁)/2-(v₀+v₁)/2)/(1+H*v₀/2)+q*H^3*σ*r*(g₀+g₁)/2| ≤
      |q| *(2*D+3*M*N)*H^3*r^2*(1+z)^14 := by
  let d := 1+H*v₀/2
  let a := q*H^3*((p₀+p₁)/2-(v₀+v₁)/2)
  let b := q*H^3*σ*r*(g₀+g₁)/2
  have rp := Hp.trans_le Hr
  have dl : (1/2:ℝ) ≤ d := by unfold d; linarith only [(abs_le.mp den).1]
  have dp : 0 < d := by linarith only [dl]
  have r₁ : |(g₀+g₁)/2| ≤ 3*M*(1+z)^2 := by
    rw [abs_div,show |(2:ℝ)|=2 by norm_num,div_le_iff₀ (by norm_num : 0 < (2:ℝ))]
    exact (abs_add_le ..).trans (by linarith only [gsize₀,gsize₁])
  have bb : |b| ≤ |q| *H^3*r*(3*M*(1+z)^2) := by
    unfold b
    rw [show q*H^3*σ*r*(g₀+g₁)/2=q*H^3*σ*r*((g₀+g₁)/2) by ring,
      abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (pow_pos Hp 3),sig,mul_one,abs_of_pos rp]
    exact mul_le_mul_of_nonneg_left r₁ (by positivity)
  have dd : |d-1| ≤ H*N*(1+z)/2 := by
    unfold d
    rw [add_sub_cancel_left,abs_div,abs_mul,abs_of_pos Hp,show |(2:ℝ)|=2 by norm_num]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left vbound Hp.le).trans_eq (by ring)) (by norm_num)
  have bnd : |b*(d-1)| ≤ |q| *H^3*r^2*(3*M*N/2)*(1+z)^14 := by
    rw [abs_mul]
    have e := mul_le_mul bb dd (abs_nonneg _) (by positivity)
    have m := mul_le_mul_of_nonneg_left Hr (show 0 ≤ |q| *H^3*r*(3*M*N/2)*(1+z)^3 by positivity)
    have grow := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show 1 ≤ 1+z by linarith)
      (show 3 ≤ 14 by decide)) (show 0 ≤ |q| *H^3*r^2*(3*M*N/2) by positivity)
    nlinarith only [e,m,grow]
  change |a+b| ≤ _ at err
  change |a/d+b| ≤ _
  have eq : a/d+b = ((a+b)+b*(d-1))/d := by field_simp [dp.ne']; ring
  rw [eq,abs_div,abs_of_pos dp]
  apply (div_le_iff₀ dp).mpr
  have h := (abs_add_le ..).trans (add_le_add err bnd)
  have lo := mul_le_mul_of_nonneg_right dl (show 0 ≤ |q| *(2*D+3*M*N)*H^3*r^2*(1+z)^14 by positivity)
  nlinarith only [h,lo]

def normalFoldPolynomial {ρ : Radii} (J : Data ρ) (z : ℝ) : ℝ :=
  J.1 5-2*J.1 1*z^2

def normalColumnSource (q H p₀ p₁ v₀ v₁ : ℝ) : ℝ :=
  q*H^3*((p₀+p₁)/2-(v₀+v₁)/2)/(1+H*v₀/2)

/-- Projection of the normal-column contribution alone, on a mesh
with the actual aligned product and its two endpoint moments. The
translated source contributes the first fold term Fs−B/2. -/
theorem normal_source_moment {n : ℕ} {ρ : Radii} {J : Data ρ} {T : Table n}
    {U : Uniform} {r h B Kb Db Kf K C a M D : ℝ} {w : Wing}
    {z : ℕ → ℝ} {N : ℕ} {v p : ℝ → ℝ}
    (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 < h) (h1 : h ≤ 1)
    (M0 : 0 ≤ M) (D0 : 0 ≤ D)
    (coeffB : |J.1 1| ≤ M) (coeffF : |J.1 5| ≤ M)
    (zero : z 0 = 0) (nodes : ∀ j ≤ N, 0 ≤ z j)
    (mesh : ∀ j < N, z (j+1)-z j ∈ Icc (h*r/8) (3*(h*r)))
    (half : ∀ j < N, |(h*r)*v (z j)/2| ≤ 1/2)
    (vsize : ∀ j ≤ N, |v (z j)| ≤ normalUpper U Kb*(1+z j))
    (Nu0 : 0 ≤ normalUpper U Kb)
    (firstJet : ∀ j ≤ N, |v (z j)-p (z j)-outward w*r*normalFoldPolynomial J (z j)| ≤
      D*r^2*(1+z j)^14)
    (weights : let P := fun j => ∏ k ∈ range j,alignedFactor (h*r) (v (z k)) (v (z (k+1)))
      ; ∀ j ≤ N, 0 < P j ∧ P j ≤ comparisonAmplitude U Kf Kb*Real.exp (-comparisonExponent*(z j)^2))
    (moments : let P := fun j => ∏ k ∈ range j,alignedFactor (h*r) (v (z k)) (v (z (k+1)))
      ; ∀ ξ : ℕ → ℝ, (∀ j < N, ξ j ∈ Icc (z j) (z (j+1))) → ∀ u v₀ : ℝ,
        |(h*r)*(∑ j ∈ range N,P j*evenTest u v₀ (ξ j))-(u+v₀/4)*Real.sqrt (Real.pi/2)| ≤
        (|u|+|v₀|)*actualMomentBudget U B Kb Db Kf K C a*r) :
    let P := fun j => ∏ k ∈ range j,alignedFactor (h*r) (v (z k)) (v (z (k+1)))
    let q := heightShift T
    let D₁ := 2*D+3*M*normalUpper U Kb
    let H := h*r
    let normal := fun j => normalColumnSource q H (p (z j)) (p (z (j+1))) (v (z j)) (v (z (j+1)))
    |(∑ j ∈ range N,P j*normal j)+outward w*q*(J.1 5-J.1 1/2)*Real.sqrt (Real.pi/2)*r*H^2| ≤
      |q| *(D₁*comparisonAmplitude U Kf Kb*momentBudget comparisonExponent 14+
        3*M*actualMomentBudget U B Kb Db Kf K C a)*r^2*H^2 := by
  classical
  dsimp only at weights moments ⊢
  let H := h*r
  let P := fun j => ∏ k ∈ range j,alignedFactor H (v (z k)) (v (z (k+1)))
  let q := heightShift T
  let D₁ := 2*D+3*M*normalUpper U Kb
  let g := normalFoldPolynomial J
  let a₀ := fun j => normalColumnSource q H (p (z j)) (p (z (j+1))) (v (z j)) (v (z (j+1)))
  let b₀ := fun j => q*H^3*outward w*r*(g (z j)+g (z (j+1)))/2
  let amp := comparisonAmplitude U Kf Kb
  let α := comparisonExponent
  let Dm := actualMomentBudget U B Kb Db Kf K C a
  let mass := (J.1 5-J.1 1/2)*Real.sqrt (Real.pi/2)
  have Hp : 0 < H := mul_pos hp rp
  have Hr : H ≤ r := by unfold H; simpa using mul_le_mul_of_nonneg_right h1 rp.le
  have H1 := Hr.trans r1
  have αp : 0 < α := by norm_num [α,comparisonExponent]
  have D10 : 0 ≤ D₁ := by unfold D₁; positivity
  have amp0 : 0 ≤ amp := (Real.exp_pos _).le
  have mono (j : ℕ) (hj : j < N) : z j ≤ z (j+1) := by linarith only [(mesh j hj).1,Hp]
  have size (t : ℝ) (t0 : 0 ≤ t) : |g t| ≤ 3*M*(1+t)^2 := by
    unfold g normalFoldPolynomial
    have e := abs_sub (J.1 5) (2*J.1 1*t^2)
    rw [abs_mul,abs_mul,show |(2:ℝ)|=2 by norm_num,abs_of_nonneg (sq_nonneg t)] at e
    have h := mul_le_mul_of_nonneg_right coeffB (sq_nonneg t)
    nlinarith only [e,h,coeffF,mul_nonneg M0 (sq_nonneg t),mul_nonneg M0 t0,M0]
  have grow (j : ℕ) (hj : j < N) (k : ℕ) :
      (1+z j)^k ≤ (1+z (j+1))^k :=
    pow_le_pow_left₀ (by have := nodes j hj.le; positivity) (by linarith only [mono j hj]) _
  have localError (j : ℕ) (hj : j < N) : |a₀ j+b₀ j| ≤ |q| *D₁*H^3*r^2*(1+z (j+1))^14 := by
    let x := z j
    let y := z (j+1)
    let e := fun t => v t-p t-outward w*r*g t
    have hy := nodes (j+1) (by omega : j+1 ≤ N)
    have ex : |e x| ≤ D*r^2*(1+y)^14 :=
      (firstJet j hj.le).trans (mul_le_mul_of_nonneg_left (grow j hj 14) (by positivity))
    have ey : |e y| ≤ D*r^2*(1+y)^14 := firstJet (j+1) (by omega)
    have avg : |(e x+e y)/2| ≤ D*r^2*(1+y)^14 := by
      rw [abs_div,show |(2:ℝ)|=2 by norm_num,div_le_iff₀ (by norm_num : 0 < (2:ℝ))]
      exact (abs_add_le ..).trans (by linarith only [ex,ey])
    have eq : q*H^3*((p x+p y)/2-(v x+v y)/2)+b₀ j =
        -(q*H^3)*((e x+e y)/2) := by unfold b₀ x y e; ring
    have er : |q*H^3*((p x+p y)/2-(v x+v y)/2)+b₀ j| ≤ |q| *H^3*D*r^2*(1+y)^14 := by
      rw [eq,abs_mul,abs_neg,abs_mul,abs_of_pos (pow_pos Hp 3)]
      exact (mul_le_mul_of_nonneg_left avg (by positivity)).trans_eq (by ring)
    exact (divided_normal_source Hp Hr hy (outward_abs w) D0 Nu0 M0 (half j hj)
      ((vsize j hj.le).trans (mul_le_mul_of_nonneg_left (by linarith only [mono j hj]) Nu0))
      ((size x (nodes j hj.le)).trans (mul_le_mul_of_nonneg_left (grow j hj 2) (by positivity)))
      (size y hy) er).trans_eq (by unfold D₁; ring)
  have err : |∑ j ∈ range N,P j*(a₀ j+b₀ j)| ≤ |q| *D₁*amp*momentBudget α 14*r^2*H^2 := by
    have each (j : ℕ) (hj : j ∈ range N) :
        |P j*(a₀ j+b₀ j)| ≤ |q| *D₁*amp*H^3*r^2*(Real.exp (-α*(z j)^2)*(1+z (j+1))^14) := by
      have hn := mem_range.mp hj
      rw [abs_mul,abs_of_pos (weights j hn.le).1]
      exact (mul_le_mul (weights j hn.le).2 (localError j hn) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have b := (abs_sum_le_sum_abs ..).trans (sum_le_sum each)
    rw [← mul_sum] at b
    have tot := mesh_gaussian_sum αp Hp H1 zero nodes mesh 14
    have c := mul_le_mul_of_nonneg_left tot (show 0 ≤ |q| *D₁*amp*H^2*r^2 by positivity)
    change |∑ j ∈ range N,P j*(a₀ j+b₀ j)| ≤ _
    nlinarith only [b,c]
  have Dm0 : 0 ≤ Dm := by
    have b := moments z (fun j hj => ⟨le_rfl,mono j hj⟩) 1 0
    norm_num at b
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans b) rp
  let I₀ := H*(∑ j ∈ range N,P j*g (z j))
  let I₁ := H*(∑ j ∈ range N,P j*g (z (j+1)))
  have test (x : ℝ) : evenTest (J.1 5) (-2*J.1 1) x = g x := by unfold evenTest g normalFoldPolynomial; ring
  have scalar : |J.1 5|+|(-2)*J.1 1| ≤ 3*M := by
    rw [abs_mul,show |(-2:ℝ)|=2 by norm_num]
    linarith only [coeffB,coeffF]
  have mom (ξ : ℕ → ℝ) (inside : ∀ j < N, ξ j ∈ Icc (z j) (z (j+1))) :
      |H*(∑ j ∈ range N,P j*g (ξ j))-mass| ≤ 3*M*Dm*r := by
    have m := moments ξ inside (J.1 5) (-2*J.1 1)
    simp_rw [test] at m
    rw [show J.1 5+(-2*J.1 1)/4=J.1 5-J.1 1/2 by ring] at m
    exact m.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right scalar Dm0) rp.le)
  have m₀ : |I₀-mass| ≤ 3*M*Dm*r := mom z (fun j hj => ⟨le_rfl,mono j hj⟩)
  have m₁ : |I₁-mass| ≤ 3*M*Dm*r := mom (fun j => z (j+1)) (fun j hj => ⟨mono j hj,le_rfl⟩)
  have avg : |(I₀+I₁)/2-mass| ≤ 3*M*Dm*r := by
    rw [show (I₀+I₁)/2-mass=((I₀-mass)+(I₁-mass))/2 by ring,
      abs_div,show |(2:ℝ)|=2 by norm_num,div_le_iff₀ (by norm_num : 0 < (2:ℝ))]
    exact (abs_add_le ..).trans (by linarith only [m₀,m₁])
  have sumId : ∑ j ∈ range N,P j*b₀ j = q*outward w*r*H^2*((I₀+I₁)/2) := by
    have term (j : ℕ) : P j*b₀ j = (q*H^3*outward w*r/2)*(P j*g (z j)+P j*g (z (j+1))) := by unfold b₀; ring
    simp_rw [term,← mul_sum,sum_add_distrib]
    unfold I₀ I₁
    ring
  have eq : (∑ j ∈ range N,P j*a₀ j)+outward w*q*mass*r*H^2 =
      (∑ j ∈ range N,P j*(a₀ j+b₀ j))-q*outward w*r*H^2*((I₀+I₁)/2-mass) := by
    simp_rw [mul_add,sum_add_distrib,sumId]
    ring
  change |(∑ j ∈ range N,P j*a₀ j)+outward w*q*(J.1 5-J.1 1/2)*Real.sqrt (Real.pi/2)*r*H^2| ≤ _
  rw [show outward w*q*(J.1 5-J.1 1/2)*Real.sqrt (Real.pi/2)*r*H^2 =
      outward w*q*mass*r*H^2 by unfold mass; ring,eq]
  have b := abs_sub (∑ j ∈ range N,P j*(a₀ j+b₀ j)) (q*outward w*r*H^2*((I₀+I₁)/2-mass))
  rw [abs_mul,abs_mul,abs_mul,abs_mul,outward_abs,abs_of_pos rp,abs_of_nonneg (sq_nonneg H),mul_one] at b
  exact (b.trans (add_le_add err (mul_le_mul_of_nonneg_left avg (by positivity)))).trans_eq (by ring)

/-- A readback of the actual normal coefficient, local signed
contribution and Gaussian projection on the retained prefix. -/
def ActualNormalProjection {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) (U : Uniform)
    (w : Wing) (d r h L Bt Kb Db Kf K C a a' M₀ : ℝ) (M : Selection) (Y : Plane → ℝ) : Prop :=
    ∃ (k : ℕ) (z : ℕ → ℝ) (N : ℕ) (v : ℝ → ℝ),
      PaperStoppedChain T J U w d r h L 0 M k z ∧ N ≤ k ∧ 0 < N ∧ U.δ/(4*r) ≤ z N ∧
      (∀ j < N, z j < U.δ/(4*r)) ∧ (∀ j ≤ N, z j ∈ innerInterval U r) ∧
      let f := scaledReading r Y L
      let m := scaledReading r (innerHeight M U w r) L
      let p := spatialSlope J w r L f
      let F := scaledRates J w r L
      let P := 8*Kb*pointSizeBudget U Kb
      let C₀ := 16*flowModelBudget U K C Kb a
      let U₀ := verticalJetBudget U K C M₀ Kb (min a a')
      let S := localizedStateBudget U Bt Kb Db Kf
      let D := (1+P)*(Db*S+U₀)+M₀*C₀
      (∀ t ∈ innerInterval U r,
        (F (t,m t)).2-p t*(F (t,m t)).1 = v t*(m t-f t) ∧
          (m t=f t → v t=flowNormalColumn J w r L f t)) ∧
      (∀ j ≤ N, |v (z j)-p (z j)-outward w*r*(J.1 5-2*J.1 1*(z j)^2)| ≤ D*r^2*(1+z j)^14) ∧
      (∀ j < N,
        |heightShift T*(h*r)^3*((p (z j)+p (z (j+1)))/2-(v (z j)+v (z (j+1)))/2)+
          heightShift T*(h*r)^3*outward w*r*
            ((J.1 5-2*J.1 1*(z j)^2)+(J.1 5-2*J.1 1*(z (j+1))^2))/2| ≤
        |heightShift T| * (h*r)^3*D*r^2*(1+z (j+1))^14) ∧
      let Pj := fun j => ∏ k ∈ range j,alignedFactor (h*r) (v (z k)) (v (z (k+1)))
      let D₁ := 2*D+3*M₀*normalUpper U Kb
      let normal := fun j => normalColumnSource (heightShift T) (h*r)
        (p (z j)) (p (z (j+1))) (v (z j)) (v (z (j+1)))
      |(∑ j ∈ range N,Pj j*normal j)+
        outward w*heightShift T*(J.1 5-J.1 1/2)*Real.sqrt (Real.pi/2)*r*(h*r)^2| ≤
        |heightShift T| *(D₁*comparisonAmplitude U Kf Kb*momentBudget comparisonExponent 14+
          3*M₀*actualMomentBudget U Bt Kb Db Kf K C a)*r^2*(h*r)^2

/-- First-radius secant on the original retained prefix, including its
coincident-height convention. The analytic hypotheses are the same
actual reading and scaled-field bounds derived in actual_moment_prefix,
and the new uniform vertical first data. -/
theorem actual_prefix_normal_first_jet {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {n n₀ : ℕ} {T : Table n} {T₀ : Table n₀} {U : Uniform} {φ : ℝ → ℝ} {w : Wing}
    {d r h H C ℓ B Bll Bm Bv KΓ Kf Df a K E c a' M₀ Kb b Db Bt L : ℝ}
    {Y : Wing → Plane → ℝ} {M : Selection}
    (box : FieldBox Ω ρ G b Kb (1/128)) (hj : J ∈ G)
    (hn : normalized G)
    (pair : TransverseMatchingPair T₀ J φ U d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c Y)
    (data : VerticalFirstData J a' M₀)
    (rp : 0 < r) (hp : 0 < h) (r1 : r ≤ 1) (h1 : h ≤ 1) (ap : 0 < a) (ap' : 0 < a')
    (B0 : 0 ≤ Bt) (K0 : 0 ≤ K) (C0 : 0 ≤ C) (M00 : 0 ≤ M₀) (Db0 : 0 ≤ Db) (Kf0 : 0 ≤ Kf)
    (Z1 : 1 ≤ U.δ/(2*r)) (hl : L ∈ Icc U.Llo U.Lhi)
    (bm : ScaledReadingBounds J φ U w b d r L Kb (scaledReading r (innerHeight M U w r) L))
    (bf : ScaledReadingBounds J φ U w b d r L Kb (scaledReading r (Y w) L))
    (reg : ∀ q : Plane × Plane, ‖q‖ ≤ b → ContDiffAt ℝ ω (physicalRates J) q)
    (db : ∀ q : Plane × Plane, ‖q‖ < b → ‖fderiv ℝ (physicalRates J) q‖ ≤ Kb)
    (jets : ScaledFieldJets J w r L b Kb Db)
    (normalSmall : h*normalUpper U Kb*(1+U.δ/2) ≤ 1)
    (pref : ActualMomentPrefix T J U w d r h L Bt Kb Db Kf K C a M (Y w)) :
    ActualNormalProjection J T U w d r h L Bt Kb Db Kf K C a a' M₀ M (Y w) := by
  -- The physical step is positive for an actual prefix. Use the
  -- genuine row comparison and the given scalar bounds on those nodes.
  unfold ActualNormalProjection
  dsimp only
  let f := scaledReading r (Y w) L
  let m := scaledReading r (innerHeight M U w r) L
  let p := spatialSlope J w r L f
  let F := scaledRates J w r L
  let P := 8*Kb*pointSizeBudget U Kb
  let C₀ := 16*flowModelBudget U K C Kb a
  let U₀ := verticalJetBudget U K C M₀ Kb (min a a')
  let S := localizedStateBudget U Bt Kb Db Kf
  let D := (1+P)*(Db*S+U₀)+M₀*C₀
  obtain ⟨k,z,N,v,chain,Nk,Np,stop,first,nodes,columns,state,normal,meshJet,cells,_,weights,_,_,_,moments⟩ :=
    pref.transport
  have Kb0 := zero_le_one.trans box.bound_one
  have P0 : 0 ≤ P := by unfold P pointSizeBudget pointTubeBudget detuningWidth; positivity
  have C00 : 0 ≤ C₀ := by unfold C₀; have := flowModelBudget_nonneg U K0 C0 Kb0 ap; positivity
  have U00 : 0 ≤ U₀ := by unfold U₀ verticalJetBudget; positivity
  have S0 := localizedStateBudget_nonneg U B0 Kb0 Db0 Kf0
  have D0 : 0 ≤ D := by unfold D; positivity
  have flow := actual_flow_spatial box hn hj rp Kf0 hl (pair.actual.selected.wings w)
    (pair.actual.estimates w) bf reg db
  have firstJet (j : ℕ) (hjN : j ≤ N) :
      |v (z j)-p (z j)-outward w*r*(J.1 5-2*J.1 1*(z j)^2)| ≤ D*r^2*(1+z j)^14 := by
    let t := z j
    have ht := nodes j hjN
    let A := scaledColumn J w r (scaledState w r L (t,f t)) (0,1)
    have mo := actual_flow_model_jets pair rp ap box.radius_pos K0 C0 Kb0 Z1 hl bf db ht
    have fl := flow t ht
    have pjet := spatial_slope_model ht.1 rp (flowModelBudget_nonneg U K0 C0 Kb0 ap)
      fl.2.2.1 fl.2.1 mo.1 mo.2.1
    have av := actual_flow_vertical_first_jet box hj pair data rp r1 ap ap' K0 C0 M00 Z1 hl bf reg db ht
    have tj := jets.taylor (t,f t) (bf.box t ht) (t,m t) (bm.box t ht)
    have diff : ((t,m t):Plane)-(t,f t)=(m t-f t) • ((0,1):Plane) := by ext <;> simp
    rw [diff,map_smul,show ‖(m t-f t) • ((0,1):Plane)‖ = |m t-f t| by
      rw [norm_smul,Real.norm_eq_abs,show ‖((0,1):Plane)‖ = 1 by norm_num [Prod.norm_def],mul_one]] at tj
    have x := (norm_fst_le _).trans tj
    have y := (norm_snd_le _).trans tj
    change |(F (t,m t)).1-(F (t,f t)).1-(m t-f t)*A.1| ≤ _ at x
    change |(F (t,m t)).2-(F (t,f t)).2-(m t-f t)*A.2| ≤ _ at y
    rw [mul_comm (m t-f t)] at x y
    have col := normal_secant_linear_error Db0 x y fl.2.1 (columns t ht).1
      (fun h => (columns t ht).2.2.2 (sub_eq_zero.mp h))
    exact normal_first_correction rp ht.1 (outward_abs w) C00 U00 Db0 P0 S0 M00 (data.coeff 1)
      (state j hjN) fl.2.2.2.1 pjet av.1 av.2 col
  have Nu0 : 0 ≤ normalUpper U Kb := by unfold normalUpper pointSizeBudget pointTubeBudget detuningWidth; positivity
  have half (j : ℕ) (hj : j < N) : |(h*r)*v (z j)/2| ≤ 1/2 := by
    have ht := nodes j hj.le
    have b : r*(1+z j) ≤ 1+U.δ/2 := by
      have le := (le_div_iff₀ (by positivity : 0 < 2*r)).mp ht.2
      nlinarith only [le,r1]
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_of_pos (mul_pos hp rp)]
    apply (div_le_iff₀ (by norm_num : 0 < (2:ℝ))).mpr
    have vbound := mul_le_mul_of_nonneg_left (columns (z j) ht).2.2.1 (mul_nonneg hp.le rp.le)
    have hb := mul_le_mul_of_nonneg_left b (mul_nonneg hp.le Nu0)
    nlinarith only [normalSmall,vbound,hb]
  have momentNormal := normal_source_moment (T := T) (J := J) (U := U) (w := w)
    (B := Bt) (Db := Db) (K := K) (C := C) (a := a) rp r1 hp h1 M00 D0
    (data.coeff 1) (data.coeff 5) (chain.node0.trans (zero_div _))
    (fun j hj => (nodes j hj).1) (fun j hj => chain.mesh j (hj.trans_le Nk)) half
    (fun j hj => (columns (z j) (nodes j hj)).2.2.1) Nu0
    (by simpa only [normalFoldPolynomial] using firstJet) weights moments
  refine ⟨k,z,N,v,chain,Nk,Np,stop,first,nodes,
    fun t ht => ⟨(columns t ht).1,(columns t ht).2.2.2⟩,firstJet,?_,momentNormal⟩
  intro j hjN
  let x := z j
  let y := z (j+1)
  let K := fun t => v t-p t-outward w*r*(J.1 5-2*J.1 1*t^2)
  have H0 : 0 ≤ h*r := mul_nonneg hp.le rp.le
  have x0 := (nodes j hjN.le).1
  have y0 := (nodes (j+1) (by omega : j+1 ≤ N)).1
  have xy : x ≤ y := by dsimp [x,y]; linarith only [(chain.mesh j (hjN.trans_le Nk)).1,H0]
  have b := firstJet j hjN.le
  have c := firstJet (j+1) (by omega)
  have pwr := pow_le_pow_left₀ (show 0 ≤ 1+x by positivity) (show 1+x ≤ 1+y by linarith) 14
  have bx : |K x| ≤ D*r^2*(1+y)^14 :=
    b.trans (mul_le_mul_of_nonneg_left pwr (mul_nonneg D0 (sq_nonneg r)))
  have by' : |K y| ≤ D*r^2*(1+y)^14 := c
  have eq : heightShift T*(h*r)^3*((p x+p y)/2-(v x+v y)/2)+
      heightShift T*(h*r)^3*outward w*r*((J.1 5-2*J.1 1*x^2)+(J.1 5-2*J.1 1*y^2))/2 =
      -(heightShift T*(h*r)^3)*((K x+K y)/2) := by unfold K; ring
  change |heightShift T*(h*r)^3*((p x+p y)/2-(v x+v y)/2)+
    heightShift T*(h*r)^3*outward w*r*((J.1 5-2*J.1 1*x^2)+(J.1 5-2*J.1 1*y^2))/2| ≤ _
  rw [eq,abs_mul,abs_neg,abs_mul,abs_of_nonneg (pow_nonneg H0 3)]
  have avg : |(K x+K y)/2| ≤ D*r^2*(1+y)^14 := by
    rw [abs_div,show |(2:ℝ)|=2 by norm_num,div_le_iff₀ (by norm_num : 0 < (2:ℝ))]
    exact (abs_add_le ..).trans (by linarith only [bx,by'])
  exact (mul_le_mul_of_nonneg_left avg (by positivity : 0 ≤ |heightShift T| *(h*r)^3)).trans_eq (by ring)

/-- The analytic readback is furnished with ActualMomentPrefix by the
uniform original-class theorem. Thus this specialization makes no
new assumption on the selected numerical or continuous wings. -/
theorem actual_normal_projection_of_readback {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {n n₀ : ℕ} {T : Table n} {T₀ : Table n₀} {U : Uniform} {φ : ℝ → ℝ} {w : Wing}
    {d r h H C ℓ B Bll Bm Bv KΓ Kf Df a K E c a' M₀ Kb b Db Bt L : ℝ}
    {Y : Wing → Plane → ℝ} {M : Selection}
    (box : FieldBox Ω ρ G b Kb (1/128)) (hj : J ∈ G) (hn : normalized G)
    (pair : TransverseMatchingPair T₀ J φ U d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c Y)
    (data : VerticalFirstData J a' M₀) (rp : 0 < r) (hp : 0 < h) (ap : 0 < a) (ap' : 0 < a')
    (B0 : 0 ≤ Bt) (K0 : 0 ≤ K) (C0 : 0 ≤ C) (M00 : 0 ≤ M₀) (Db0 : 0 ≤ Db) (Kf0 : 0 ≤ Kf)
    (hl : L ∈ Icc U.Llo U.Lhi)
    (pref : ActualMomentPrefix T J U w d r h L Bt Kb Db Kf K C a M (Y w))
    (read : ActualMomentAnalyticReadback J φ U w b d r h L Kb Db M (Y w)) :
    ActualNormalProjection J T U w d r h L Bt Kb Db Kf K C a a' M₀ M (Y w) :=
  actual_prefix_normal_first_jet box hj hn pair data rp hp read.radius_one read.step_one ap ap'
    B0 K0 C0 M00 Db0 Kf0 read.expanding hl read.numerical read.flow read.regular read.derivative_bound
    read.field read.normal_small pref

/-- The secant is uniquely determined even when the actual heights
coincide, by the true normal column convention. -/
theorem normal_column_unique {m f p v v' : ℝ → ℝ} {F : Plane → Plane} {n z : ℝ}
    (a : (F (z,m z)).2-p z*(F (z,m z)).1=v z*(m z-f z))
    (b : (F (z,m z)).2-p z*(F (z,m z)).1=v' z*(m z-f z))
    (c : m z=f z → v z=n) (d : m z=f z → v' z=n) : v z=v' z := by
  by_cases eq : m z=f z
  · rw [c eq,d eq]
  · exact mul_right_cancel₀ (sub_ne_zero.mpr eq) (a.symm.trans b)

/-- The cut at δ/(4r) is intrinsic to the unique full stopped chain.
This observation allows estimates of normal contributions on any
prefix readback with that prescribed first cutoff. -/
theorem first_prefix_length_unique {z z' : ℕ → ℝ} {k N N' : ℕ} {s : ℝ}
    (a : N ≤ k) (b : N' ≤ k) (same : ∀ j ≤ k, z j=z' j)
    (ends : s ≤ z N ∧ s ≤ z' N')
    (first : ∀ j < N, z j < s) (first' : ∀ j < N', z' j < s) :
    N=N' := by
  rcases lt_trichotomy N N' with h|h|h
  · have hn := first' N h
    rw [← same N a] at hn
    exact False.elim ((not_lt_of_ge ends.1) hn)
  · exact h
  · have hn := first N' h
    rw [same N' b] at hn
    exact False.elim ((not_lt_of_ge ends.2) hn)


end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
