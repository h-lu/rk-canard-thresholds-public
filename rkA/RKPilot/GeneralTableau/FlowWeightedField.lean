module
public import RKPilot.GeneralTableau.BaseField
import all RKPilot.GeneralTableau.BaseField
import all RKPilot.GeneralTableau.Field
import Mathlib.Analysis.Analytic.Order

/-! Weighted Taylor estimates of the original holomorphic rates, including
the first parameter columns. The complex Cauchy disc has radius of order
s² in the weight-two directions. Its use retains the full remainders. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric Asymptotics Physical
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section

def weight (i : Fin 4) : ℕ := if i = 0 then 1 else 2

def weightedBox (s : ℝ) (v : C4) : Prop := ∀ i, ‖v i‖ ≤ s ^ weight i

private theorem weightedBox_inside {s a : ℝ} {v : C4}
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (sa : s ≤ a) (hv : weightedBox s v) :
    ‖v‖ ≤ a := by
  apply (pi_norm_le_iff_of_nonneg (s0.trans sa)).2
  intro i
  refine (hv i).trans ?_
  by_cases h : i = 0
  · simpa [weight,h] using sa
  · simp only [weight,h,ite_false]
    exact (by nlinarith only [mul_le_of_le_one_right s0 s1] : s^2 ≤ s).trans sa

/-- The weighted ray vanishing in Definition 3.1 gives an honest
uniform bound of the prescribed order on a complex parabolic box. -/
theorem weighted_remainder_bound {ρ : Radii} {R : disc ρ →ᵇ ℂ} {a s M : ℝ}
    {n : ℕ} (rem : remainder R (n+1)) (ap : 0 < a) (a1 : a ≤ 1)
    (inc : closedBall (0:C4) a ⊆ disc ρ) (bound : ‖R‖ ≤ M)
    (sp : 0 < s) (sa : s < a) {v : C4} (hv : weightedBox s v) :
    ‖extend R v‖ ≤ M/a^(n+1)*s^(n+1) := by
  let u : C4 := fun i => v i/(s:ℂ)^weight i
  have un (i : Fin 4) : ‖u i‖ ≤ 1 := by
    rw [show u i = v i/(s:ℂ)^weight i by rfl,norm_div,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos sp]
    exact (div_le_iff₀ (pow_pos sp _)).2 (by simpa using hv i)
  let ray := fun t : ℂ => fun i : Fin 4 => t^weight i*u i
  let f := fun t : ℂ => extend R (ray t)
  have ray0 : ray 0 = 0 := by
    ext i
    by_cases h : i = 0 <;> simp [ray,weight,h]
  have rays : ray (s:ℂ) = v := by
    funext i
    dsimp [ray,u]
    have ne : (s:ℂ) ≠ 0 := by exact_mod_cast sp.ne'
    field_simp
  have reg (t : ℂ) : ContDiffAt ℂ ω ray t := by
    apply contDiffAt_pi.mpr
    intro i
    dsimp only [ray]
    fun_prop
  have room (t : ℂ) (ht : t ∈ ball 0 a) : ray t ∈ disc ρ := by
    have tn := mem_ball_zero_iff.mp ht
    apply inc
    rw [mem_closedBall_zero_iff]
    apply weightedBox_inside (s := ‖t‖) (norm_nonneg _) (tn.le.trans a1) tn.le
    intro i
    change ‖t^weight i*u i‖ ≤ _
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (by positivity) (un i)
  have rr (t : ℂ) (ht : t ∈ ball 0 a) : AnalyticAt ℂ f t :=
    (rem.1 _ (room t ht)).comp (reg t).analyticAt
  have f0 : f 0 = 0 := by
    rw [show f 0 = extend R 0 by rw [show f 0 = extend R (ray 0) by rfl,ray0]]
    exact zero_remainder (by omega) rem
  have ar := rr 0 (mem_ball_self ap)
  have jets (k : ℕ) (hk : k < n+1) : iteratedDeriv k f 0 = 0 :=
    rem.2.2 u k hk
  obtain ⟨g,hg,fg⟩ := (natCast_le_analyticOrderAt ar).mp
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ar).mpr jets)
  have big : f =O[𝓝 0] fun t : ℂ => t^(n+1) := by
    have b := (isBigO_refl (fun t : ℂ => t^(n+1)) (𝓝 0)).mul
      (hg.continuousAt.tendsto.isBigO_one ℂ)
    exact b.congr' (by filter_upwards [fg] with t ht; simpa using ht.symm) (by simp)
  have little : (fun t => f t-f 0) =o[𝓝 0] (fun t : ℂ => ‖t-0‖^n) := by
    have h := isLittleO_pow_pow (𝕜 := ℂ) (show n < n+1 by omega)
    simpa [f0,norm_pow] using (big.trans_isLittleO h).norm_right
  have maps : MapsTo f (ball 0 a) (closedBall (f 0) M) := by
    intro t ht
    rw [f0,mem_closedBall_zero_iff]
    change ‖extend R (ray t)‖ ≤ M
    rw [extend, dite_eq_left (room t ht)]
    exact (R.norm_coe_le_norm _).trans bound
  have sb : (s:ℂ) ∈ ball 0 a := by simpa [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos sp] using sa
  have h := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
    (fun t ht => (rr t ht).differentiableAt.differentiableWithinAt) maps little sb
  rw [f0,dist_zero_right,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp] at h
  change ‖extend R (ray (s:ℂ))‖ ≤ _ at h
  rw [rays] at h
  exact h.trans_eq (by rw [div_pow]; ring)

/-- A full first derivative of the remainder costs at most two weighted
degrees. In particular this controls the actual lambda partial without
discarding mixed analytic monomials. -/
theorem weighted_remainder_column {ρ : Radii} {R : disc ρ →ᵇ ℂ} {a s M : ℝ}
    {n : ℕ} (rem : remainder R (n+2)) (ap : 0 < a) (a1 : a ≤ 1)
    (inc : closedBall (0:C4) a ⊆ disc ρ) (bound : ‖R‖ ≤ M)
    (sp : 0 < s) (sa : 2*s < a) {v : C4} (hv : weightedBox s v) :
    ‖fderiv ℂ (extend R) v‖ ≤ (2*M/a^(n+2)*2^(n+2))*s^n := by
  have s1 : s ≤ 1 := by linarith
  have wider (u : C4) (hu : u ∈ ball v (s^2)) : weightedBox (2*s) u := by
    rw [mem_ball,dist_eq_norm] at hu
    intro i
    have h := (norm_le_norm_sub_add (u i) (v i)).trans
      (add_le_add ((norm_le_pi_norm (u-v) i).trans hu.le) (hv i))
    by_cases hi : i = 0
    · simp only [weight,hi,ite_true,pow_one] at h ⊢
      nlinarith only [h,mul_le_of_le_one_right sp.le s1]
    · simp only [weight,hi,ite_false] at h ⊢
      nlinarith only [h,sq_nonneg s]
  have vball : v ∈ ball v (s^2) := mem_ball_self (sq_pos_of_pos sp)
  have dom (u : C4) (hu : u ∈ ball v (s^2)) : u ∈ disc ρ :=
    inc (mem_closedBall_zero_iff.mpr (weightedBox_inside (by linarith : 0 ≤ 2*s)
      (by linarith) sa.le (wider u hu)))
  let C := M/a^(n+2)*(2*s)^(n+2)
  have b (u : C4) (hu : u ∈ ball v (s^2)) : ‖extend R u‖ ≤ C := by
    simpa only [C,show n+1+1 = n+2 by omega] using
      (weighted_remainder_bound (n := n+1) rem ap a1 inc bound
        (by linarith : 0 < 2*s) sa (wider u hu))
  have d := Complex.norm_fderiv_le_div_of_mapsTo_ball
    (f := extend R) (c := v) (R₁ := s^2) (R₂ := 2*C)
    (fun u hu => (rem.1 u (dom u hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le ..).trans (by linarith only [b u hu,b v vball]))
    (sq_pos_of_pos sp)
  refine d.trans_eq ?_
  dsimp [C]
  rw [mul_pow (2:ℝ) s,pow_add s n 2]
  field_simp [sp.ne']

/-- A single bound on the coefficient vector and on both bounded
holomorphic remainders, obtained from compactness of the original class. -/
theorem uniform_data_norm {ρ : Radii} {G : Set (Data ρ)} (hn : normalized G) :
    ∃ M ≥ (1:ℝ), ∀ J ∈ G, (∀ i, |J.1 i| ≤ M) ∧ ‖J.2.1‖ ≤ M ∧ ‖J.2.2‖ ≤ M := by
  obtain ⟨m,hm⟩ := hn.2.1.bddAbove_image (continuous_norm : Continuous (norm : Data ρ → ℝ)).continuousOn
  have le (J : Data ρ) (hj : J ∈ G) : ‖J‖ ≤ max 1 m :=
    (hm (mem_image_of_mem norm hj)).trans (le_max_right ..)
  refine ⟨max 1 m,le_max_left ..,fun J hj => ⟨?_,?_,?_⟩⟩
  · intro i
    exact (norm_le_pi_norm J.1 i).trans ((norm_fst_le J).trans (le J hj))
  · exact (norm_fst_le J.2).trans ((norm_snd_le J).trans (le J hj))
  · exact (norm_snd_le J.2).trans ((norm_snd_le J).trans (le J hj))

/-- Real four-coordinate weights, in the argument grouping of
physicalRates. -/
def weightedState (s : ℝ) (p : Plane × Plane) : Prop :=
  |p.1.1| ≤ s ∧ |p.1.2| ≤ s^2 ∧ |p.2.1| ≤ s^2 ∧ |p.2.2| ≤ s^2

private theorem weightedState_coords {s : ℝ} {p : Plane × Plane} (hp : weightedState s p) :
    weightedBox s (insertCoords p) := by
  rw [insert_eq]
  intro i
  fin_cases i
  · simpa [coords,weight,Real.norm_eq_abs] using hp.1
  · simpa [coords,weight,Real.norm_eq_abs] using hp.2.1
  · simpa [coords,weight,Real.norm_eq_abs] using hp.2.2.1
  · simpa [coords,weight,Real.norm_eq_abs] using hp.2.2.2

def heightAxis : Plane × Plane := ((0,1),0)
def lambdaAxis : Plane × Plane := (0,(0,1))

private def remainderColumn {ρ : Radii} (R : disc ρ →ᵇ ℂ) (p v : Plane × Plane) : ℝ :=
  (fderiv ℂ (extend R) (insertCoords p) (insertCoords v)).re

private theorem real_remainder_derivative {ρ : Radii} {R : disc ρ →ᵇ ℂ}
    {k : ℕ} (rem : remainder R k) {p v : Plane × Plane}
    (hp : insertCoords p ∈ disc ρ) :
    HasDerivAt (fun t : ℝ => (extend R (insertCoords (p+t • v))).re)
      (remainderColumn R p v) 0 := by
  have line : HasDerivAt (fun t : ℝ => p+t • v) v 0 :=
    by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have ins : HasDerivAt (fun t : ℝ => insertCoords (p+t • v)) (insertCoords v) 0 :=
    insertCoords.hasFDerivAt.comp_hasDerivAt 0 line
  have d := (((rem.1 _ hp).differentiableAt.hasFDerivAt).restrictScalars ℝ).comp_hasDerivAt_of_eq 0 ins
    (by simp)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 d

/-- Exact state and parameter columns of the original field. -/
private theorem actual_columns {ρ : Radii} {G : Set (Data ρ)} {J : Data ρ} (hn : normalized G)
    (hj : J ∈ G) {p : Plane × Plane} (hp : insertCoords p ∈ disc ρ)
    (reg : DifferentiableAt ℝ (physicalRates J) p) :
    fderiv ℝ (physicalRates J) p heightAxis =
      (-1+J.1 1*p.1.1+remainderColumn J.2.1 p heightAxis,
        J.1 5+remainderColumn J.2.2 p heightAxis) ∧
    fderiv ℝ (physicalRates J) p lambdaAxis =
      (J.1 3*p.1.1+remainderColumn J.2.1 p lambdaAxis,
        -1+remainderColumn J.2.2 p lambdaAxis) := by
  obtain ⟨rf,rg⟩ := hn.2.2.2 J hj
  have col (v : Plane × Plane) : HasDerivAt (fun t : ℝ => physicalRates J (p+t • v))
      (fderiv ℝ (physicalRates J) p v) 0 :=
    reg.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p) (by simp)
  have hR := real_remainder_derivative rf (v := heightAxis) hp
  have hG := real_remainder_derivative rg (v := heightAxis) hp
  have lR := real_remainder_derivative rf (v := lambdaAxis) hp
  have lG := real_remainder_derivative rg (v := lambdaAxis) hp
  let x := p.1.1
  let y := p.1.2
  let e := p.2.1
  let l := p.2.2
  have h₁ : HasDerivAt (fun t : ℝ => (physicalRates J (p+t • heightAxis)).1)
      (-1+J.1 1*x+remainderColumn J.2.1 p heightAxis) 0 := by
    have d := (hasDerivAt_id' (0:ℝ)).const_add y
    have f := ((hasDerivAt_const (0:ℝ) (x^2)).fun_sub d).fun_add
      (hasDerivAt_const (0:ℝ) (J.1 0*x^3))
    have g := (((f.fun_add (d.const_mul (J.1 1*x))).fun_add
      (hasDerivAt_const _ (J.1 2*x*e))).fun_add (hasDerivAt_const _ (J.1 3*x*l))).fun_add hR
    convert g using 1
    · funext t
      simp only [physicalRates,parts,insert_eq,coords,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
        Prod.smul_snd,smul_eq_mul,heightAxis,x,y,e,l,Prod.fst_zero,Prod.snd_zero,mul_zero,
        mul_one,add_zero]
    · ring
  have h₂ : HasDerivAt (fun t : ℝ => (physicalRates J (p+t • heightAxis)).2)
      (J.1 5+remainderColumn J.2.2 p heightAxis) 0 := by
    have d := (hasDerivAt_id' (0:ℝ)).const_add y
    have g := (((hasDerivAt_const (0:ℝ) (x-l+J.1 4*x^2)).fun_add (d.const_mul (J.1 5))).fun_add
      (hasDerivAt_const _ (J.1 6*e))).fun_add hG
    convert g using 1
    · funext t
      simp only [physicalRates,parts,insert_eq,coords,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
        Prod.smul_snd,smul_eq_mul,heightAxis,x,y,e,l,Prod.fst_zero,Prod.snd_zero,mul_zero,
        mul_one,add_zero]
    · ring
  have l₁ : HasDerivAt (fun t : ℝ => (physicalRates J (p+t • lambdaAxis)).1)
      (J.1 3*x+remainderColumn J.2.1 p lambdaAxis) 0 := by
    have d := (hasDerivAt_id' (0:ℝ)).const_add l
    have g := ((hasDerivAt_const (0:ℝ) (x^2-y+J.1 0*x^3+J.1 1*x*y+J.1 2*x*e)).fun_add
      (d.const_mul (J.1 3*x))).fun_add lR
    convert g using 1
    · funext t
      simp only [physicalRates,parts,insert_eq,coords,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
        Prod.smul_snd,smul_eq_mul,lambdaAxis,x,y,e,l,Prod.fst_zero,Prod.snd_zero,mul_zero,
        mul_one,add_zero]
    · ring
  have l₂ : HasDerivAt (fun t : ℝ => (physicalRates J (p+t • lambdaAxis)).2)
      (-1+remainderColumn J.2.2 p lambdaAxis) 0 := by
    have d := (hasDerivAt_id' (0:ℝ)).const_add l
    have g := ((((hasDerivAt_const (0:ℝ) x).fun_sub d).fun_add
      (hasDerivAt_const _ (J.1 4*x^2))).fun_add (hasDerivAt_const _ (J.1 5*y))).fun_add
      (hasDerivAt_const _ (J.1 6*e))
    convert g.fun_add lG using 1
    · funext t
      simp only [physicalRates,parts,insert_eq,coords,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
        Prod.smul_snd,smul_eq_mul,lambdaAxis,x,y,e,l,Prod.fst_zero,Prod.snd_zero,mul_zero,
        mul_one,add_zero]
    · ring
  have fst (v : Plane × Plane) := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (col v)
  have snd (v : Plane × Plane) := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (col v)
  exact ⟨Prod.ext ((fst heightAxis).unique h₁) ((snd heightAxis).unique h₂),
    Prod.ext ((fst lambdaAxis).unique l₁) ((snd lambdaAxis).unique l₂)⟩

/-- Weighted Taylor errors in the six quantities used by the continuous
response, measured at the original physical state. -/
structure WeightedFieldBounds {ρ : Radii} (J : Data ρ) (p : Plane × Plane) (s K : ℝ) : Prop where
  fast : |(physicalRates J p).1-(p.1.1^2-p.1.2)| ≤ K*s^3
  slow : |(physicalRates J p).2-p.1.1| ≤ K*s^2
  fastY : |(fderiv ℝ (physicalRates J) p heightAxis).1+1| ≤ K*s
  slowY : |(fderiv ℝ (physicalRates J) p heightAxis).2| ≤ K
  fastL : |(fderiv ℝ (physicalRates J) p lambdaAxis).1-J.1 3*p.1.1| ≤ K*s^2
  slowL : |(fderiv ℝ (physicalRates J) p lambdaAxis).2+1| ≤ K*s

set_option maxHeartbeats 1200000 in
theorem uniform_weighted_field {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) :
    ∃ a > (0:ℝ), a ≤ 1 ∧ ∃ K ≥ (1:ℝ), ∀ J ∈ G,
      |J.1 3| ≤ K ∧ ∀ s ∈ Ioo 0 a, ∀ p, weightedState s p → WeightedFieldBounds J p s K := by
  obtain ⟨a,ap,a1,inc⟩ := complex_box hΩ
  obtain ⟨M,m1,bound⟩ := uniform_data_norm hn
  have inc' : closedBall (0:C4) a ⊆ disc ρ := fun v hv i =>
    (inc (closedBall_subset_closedBall (by linarith only [ap] : a ≤ 4*a) hv) i).trans (hΩ i).2
  let F₀ := M/a^4
  let G₀ := M/a^3
  let F₁ := 2*M/a^4*2^4
  let G₁ := 2*M/a^3*2^3
  let K := 4*M+F₀+G₀+F₁+G₁+1
  have fp : 0 ≤ F₀ := by dsimp [F₀]; positivity
  have gp : 0 ≤ G₀ := by dsimp [G₀]; positivity
  have f1p : 0 ≤ F₁ := by dsimp [F₁]; positivity
  have g1p : 0 ≤ G₁ := by dsimp [G₁]; positivity
  have mp : 0 ≤ M := by linarith
  have kp : 1 ≤ K := by dsimp [K]; linarith
  have mk : M ≤ K := by dsimp [K]; linarith
  refine ⟨a/2,half_pos ap,by linarith,K,kp,?_⟩
  intro J hj
  obtain ⟨coeff,rfb,rgb⟩ := bound J hj
  refine ⟨(coeff 3).trans mk,?_⟩
  intro s hs p hp
  have sp := hs.1
  have sa : 2*s < a := by linarith only [hs.2]
  have s1 : s ≤ 1 := by linarith only [sa,a1,sp]
  have sn : s^2 ≤ s := by nlinarith only [mul_le_of_le_one_right sp.le s1]
  have s23 : s^3 ≤ s^2 := by nlinarith only [mul_le_of_le_one_right (sq_nonneg s) s1]
  have s2a : s < a := by linarith
  have vbox := weightedState_coords hp
  obtain ⟨rf,rg⟩ := hn.2.2.2 J hj
  have fv : ‖extend J.2.1 (insertCoords p)‖ ≤ F₀*s^4 :=
    weighted_remainder_bound (n := 3) rf ap a1 inc' rfb sp s2a vbox
  have gv : ‖extend J.2.2 (insertCoords p)‖ ≤ G₀*s^3 :=
    weighted_remainder_bound (n := 2) rg ap a1 inc' rgb sp s2a vbox
  have fj : ‖fderiv ℂ (extend J.2.1) (insertCoords p)‖ ≤ F₁*s^2 :=
    weighted_remainder_column (n := 2) rf ap a1 inc' rfb sp sa vbox
  have gj : ‖fderiv ℂ (extend J.2.2) (insertCoords p)‖ ≤ G₁*s :=
    by simpa [G₁] using weighted_remainder_column (n := 1) rg ap a1 inc' rgb sp sa vbox
  have vdom : insertCoords p ∈ disc ρ :=
    inc' (mem_closedBall_zero_iff.mpr (weightedBox_inside sp.le s1 s2a.le vbox))
  have reg : DifferentiableAt ℝ (physicalRates J) p := by
    rw [physical_repr]
    have an : AnalyticAt ℂ (complexParts J) (insertCoords p) := by
      have d := (rates_analytic hn hj vdom).contDiffAt (n := ω)
      exact ((d.fst.sub (contDiffAt_apply ℂ (fun _ : Fin 4 => ℂ) 1 _)).prodMk d.snd).analyticAt
    exact extractRe.differentiableAt.comp p
      (an.restrictScalars.differentiableAt.comp p insertCoords.differentiableAt)
  obtain ⟨hy,hl⟩ := actual_columns hn hj vdom reg
  have colF (v : Plane × Plane) (hv : ‖v‖ ≤ 1) :
      |remainderColumn J.2.1 p v| ≤ F₁*s^2 :=
    (Complex.abs_re_le_norm _).trans
      (((fderiv ℂ (extend J.2.1) (insertCoords p)).le_of_opNorm_le fj _).trans
        (mul_le_of_le_one_right (mul_nonneg f1p (sq_nonneg s)) ((insert_bound v).trans hv)))
  have colG (v : Plane × Plane) (hv : ‖v‖ ≤ 1) :
      |remainderColumn J.2.2 p v| ≤ G₁*s :=
    (Complex.abs_re_le_norm _).trans
      (((fderiv ℂ (extend J.2.2) (insertCoords p)).le_of_opNorm_le gj _).trans
        (mul_le_of_le_one_right (mul_nonneg g1p sp.le) ((insert_bound v).trans hv)))
  have hN : ‖heightAxis‖ ≤ 1 := by norm_num [heightAxis,Prod.norm_def]
  have lN : ‖lambdaAxis‖ ≤ 1 := by norm_num [lambdaAxis,Prod.norm_def]
  let x := p.1.1
  let y := p.1.2
  let e := p.2.1
  let l := p.2.2
  have x3 : |x^3| ≤ s^3 := by rw [abs_pow]; gcongr; exact hp.1
  have x2 : |x^2| ≤ s^2 := by rw [abs_pow]; gcongr; exact hp.1
  have cf (i : Fin 7) (v : ℝ) (hv : |v| ≤ s^3) : |J.1 i*v| ≤ M*s^3 := by
    rw [abs_mul]
    exact mul_le_mul (coeff i) hv (abs_nonneg _) mp
  have cg (i : Fin 7) (v : ℝ) (hv : |v| ≤ s^2) : |J.1 i*v| ≤ M*s^2 := by
    rw [abs_mul]
    exact mul_le_mul (coeff i) hv (abs_nonneg _) mp
  have xy (v : ℝ) (hv : |v| ≤ s^2) : |x*v| ≤ s^3 := by
    rw [abs_mul]
    exact (mul_le_mul hp.1 hv (abs_nonneg _) sp.le).trans_eq (by ring)
  have fR : |(extend J.2.1 (insertCoords p)).re| ≤ F₀*s^3 :=
    (Complex.abs_re_le_norm _).trans (fv.trans (mul_le_mul_of_nonneg_left
      (by nlinarith only [mul_le_of_le_one_right (show 0 ≤ s^3 by positivity) s1]) fp))
  have gR : |(extend J.2.2 (insertCoords p)).re| ≤ G₀*s^2 :=
    (Complex.abs_re_le_norm _).trans (gv.trans (mul_le_mul_of_nonneg_left s23 gp))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have eq : (physicalRates J p).1-(x^2-y) =
        J.1 0*x^3+J.1 1*(x*y)+J.1 2*(x*e)+J.1 3*(x*l)+
          (extend J.2.1 (insertCoords p)).re := by
      simp only [physicalRates,parts,insert_eq,coords,x,y,e,l]; ring
    rw [eq]
    have b1 := (abs_add_le ..).trans (add_le_add (cf 0 _ x3) (cf 1 _ (xy y hp.2.1)))
    have b2 := (abs_add_le ..).trans (add_le_add b1 (cf 2 _ (xy e hp.2.2.1)))
    have b3 := (abs_add_le ..).trans (add_le_add b2 (cf 3 _ (xy l hp.2.2.2)))
    have b4 := (abs_add_le ..).trans (add_le_add b3 fR)
    exact b4.trans (by
      have cap : 4*M+F₀ ≤ K := by dsimp [K]; linarith
      nlinarith only [mul_le_mul_of_nonneg_right cap (show 0 ≤ s^3 by positivity)])
  · have eq : (physicalRates J p).2-x =
        -l+J.1 4*x^2+J.1 5*y+J.1 6*e+(extend J.2.2 (insertCoords p)).re := by
      simp only [physicalRates,parts,insert_eq,coords,x,y,e,l]; ring
    rw [eq]
    have ll : |-l| ≤ M*s^2 := by rw [abs_neg]; exact hp.2.2.2.trans (by nlinarith only [mul_le_mul_of_nonneg_right m1 (sq_nonneg s)] )
    have b1 := (abs_add_le ..).trans (add_le_add ll (cg 4 _ x2))
    have b2 := (abs_add_le ..).trans (add_le_add b1 (cg 5 _ hp.2.1))
    have b3 := (abs_add_le ..).trans (add_le_add b2 (cg 6 _ hp.2.2.1))
    have b4 := (abs_add_le ..).trans (add_le_add b3 gR)
    exact b4.trans (by
      dsimp [K]
      nlinarith only [mul_nonneg fp (sq_nonneg s),mul_nonneg f1p (sq_nonneg s),
        mul_nonneg g1p (sq_nonneg s),sq_nonneg s])
  · rw [hy]
    change |-1+J.1 1*x+remainderColumn J.2.1 p heightAxis+1| ≤ K*s
    rw [show -1+J.1 1*x+remainderColumn J.2.1 p heightAxis+1 =
      J.1 1*x+remainderColumn J.2.1 p heightAxis by ring]
    have b := (abs_add_le ..).trans (add_le_add (show |J.1 1*x| ≤ M*s by
      rw [abs_mul]; exact mul_le_mul (coeff _) hp.1 (abs_nonneg _) mp)
      ((colF heightAxis hN).trans (mul_le_mul_of_nonneg_left sn f1p)))
    exact b.trans (by
      have cap : M+F₁ ≤ K := by dsimp [K]; linarith
      nlinarith only [mul_le_mul_of_nonneg_right cap sp.le])
  · rw [hy]
    exact (abs_add_le ..).trans ((add_le_add (coeff 5)
      ((colG heightAxis hN).trans (mul_le_of_le_one_right g1p s1))).trans (by dsimp [K]; linarith))
  · rw [hl]
    change |J.1 3*x+remainderColumn J.2.1 p lambdaAxis-J.1 3*x| ≤ K*s^2
    rw [add_sub_cancel_left]
    exact (colF lambdaAxis lN).trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (sq_nonneg s))
  · rw [hl]
    change |-1+remainderColumn J.2.2 p lambdaAxis+1| ≤ K*s
    rw [show -1+remainderColumn J.2.2 p lambdaAxis+1 = remainderColumn J.2.2 p lambdaAxis by ring]
    exact (colG lambdaAxis lN).trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) sp.le)

end
end RKPilot.SmallStep.CompactFold.FlowLimit
