module
public import RKPilot.GeneralTableau.ActualLocation
import all RKPilot.GeneralTableau.Field
import all RKPilot.GeneralTableau.Collar
import InvariantGraphHessian

/-! The numerical collar part of Definition 3.3, on the witness of (S2.17). -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Physical
open scoped ContDiff
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {n : ℕ}

/-- The reduced positive horizontal rate in (S2.4), used off the fold. -/
def collarReducedSpeed (J : Data ρ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (parts J 0 0 (x,φ x)).2 / deriv φ x

private theorem slow_axis_jet {J : Data ρ} (hn : normalized G) (hJ : J ∈ G)
    (h0 : (0 : C4) ∈ disc ρ) (reg : DifferentiableAt ℝ (physicalRates J) 0) :
    (parts J 0 0 (0,0)).2 = 0 ∧
      (fderiv ℝ (physicalRates J) 0 ((1,0),0)).2 = 1 := by
  have rem := (hn.2.2.2 J hJ).2
  let c := fun t : ℂ => (![t,0,0,0] : C4)
  let f := fun t => extend J.2.2 (c t)
  have c0 : c 0 = 0 := by ext i; fin_cases i <;> simp [c]
  have ca : ContDiffAt ℂ ω c 0 := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i <;> simp [c] <;> fun_prop
  have fa : AnalyticAt ℂ f 0 := (rem.1 _ (c0 ▸ h0)).comp ca.analyticAt
  have ray : (fun t : ℂ => fun i : Fin 4 => t^(if i=0 then 1 else 2 : ℕ) *
      (![1,0,0,0] : C4) i) = c := by
    funext t i
    fin_cases i <;> simp [c]
  have fd : deriv f 0 = 0 := by
    have eq := congrArg (fun g : ℂ → C4 => fun t => extend J.2.2 (g t)) ray
    simpa only [eq,iteratedDeriv_one] using rem.2.2 (![1,0,0,0] : C4) 1 (by decide)
  have fr := fa.differentiableAt.hasDerivAt.real_of_complex
  rw [fd] at fr
  have axis : HasDerivAt (fun x : ℝ => (parts J 0 0 (x,0)).2) 1 0 := by
    have dx := hasDerivAt_id (0:ℝ)
    simpa [parts,f,c] using (dx.fun_add ((dx.pow 2).const_mul (J.1 4))).fun_add fr
  have line : HasDerivAt (fun x : ℝ => (((x,0),0) : Plane × Plane)) ((1,0),0) 0 :=
    ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 (0:ℝ))).prodMk
      (hasDerivAt_const 0 (0:Plane))
  have dg := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
    (reg.hasFDerivAt.comp_hasDerivAt 0 line)
  refine ⟨?_,dg.unique axis⟩
  have vanishes := zero_remainder (by decide : 0 < 3) rem
  have atZero : (![0,0,0,0] : C4) = 0 := by ext i; fin_cases i <;> simp
  simp [parts,atZero,vanishes]

/-- Quantitative use of the normalized slow jet on the actual critical graph.
The outer field derivatives are tested at this graph, not at a separately
chosen critical or invariant graph. -/
private theorem critical_slow_margin {J : Data ρ} {φ : ℝ → ℝ} {a d δ D K : ℝ}
    (hn : normalized G) (hJ : J ∈ G) (h0 : (0 : C4) ∈ disc ρ)
    (ap : 0 < a) (dp : 0 < d) (δp : 0 < δ) (δ8 : δ ≤ 1/8) (room : 3*δ < d/2)
    (da : d ≤ a/2) (Dp : 0 ≤ D) (Kp : 0 ≤ K) (small : (D+7*K)*d ≤ 1/8)
    (zero : φ 0 = 0)
    (graph : ∀ x, |x| ≤ 3*δ → |φ x| ≤ d/4 ∧ ContDiffAt ℝ ω φ x ∧ |deriv φ x-2*x| ≤ δ/8)
    (reg : ∀ p, ‖p‖ ≤ a → ContDiffAt ℝ ω (physicalRates J) p)
    (bound : ‖fderiv ℝ (physicalRates J) 0‖ ≤ K)
    (lip : ∀ p q, ‖p‖ ≤ 3*a/4 → ‖q‖ ≤ 3*a/4 →
      ‖fderiv ℝ (physicalRates J) p-fderiv ℝ (physicalRates J) q‖ ≤ D*‖p-q‖) :
    ∀ x, |x| ≤ 3*δ → |(parts J 0 0 (x,φ x)).2-x| ≤ |x|/8 := by
  let F := physicalRates J
  let Df := fderiv ℝ F
  let u := fun x : ℝ => (F (criticalPoint φ x)).2-x
  obtain ⟨g0,dg0⟩ := slow_axis_jet hn hJ h0 ((reg 0 (by simpa using ap.le)).differentiableAt (by decide))
  have u0 : u 0 = 0 := by simpa [u,F,criticalPoint,physicalRates,zero] using g0
  have jets (t : ℝ) (ht : |t| ≤ 3*δ) :
      DifferentiableAt ℝ u t ∧ |deriv u t| ≤ 1/8 := by
    obtain ⟨height,regular,slope⟩ := graph t ht
    let p := criticalPoint φ t
    let v : Plane × Plane := ((1,deriv φ t),0)
    let axis : Plane × Plane := ((1,0),0)
    have pn : ‖p‖ ≤ d/2 := norm_prod_le_iff.mpr
      ⟨norm_prod_le_iff.mpr ⟨ht.trans room.le,height.trans (by linarith)⟩,by simp [p,criticalPoint]; positivity⟩
    have slopeBound : |deriv φ t| ≤ 7*δ := by
      have s := norm_le_norm_sub_add (deriv φ t) (2*t)
      rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at s
      linarith only [s,slope,ht,δp]
    have vn : ‖v‖ ≤ 1 := norm_prod_le_iff.mpr
      ⟨norm_prod_le_iff.mpr ⟨by norm_num [v],slopeBound.trans (by linarith)⟩,by norm_num [v]⟩
    have vv : ‖v-axis‖ = |deriv φ t| := by simp [v,axis,Prod.norm_def,Real.norm_eq_abs]
    have dc : HasDerivAt (criticalPoint φ) v t :=
      ((hasDerivAt_id t).prodMk (regular.differentiableAt (by decide)).hasDerivAt).prodMk
        (hasDerivAt_const t (0:Plane))
    have du : HasDerivAt u ((Df p v).2-1) t := by
      have df := (reg p (pn.trans (by linarith))).differentiableAt (by decide)
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (df.hasFDerivAt.comp_hasDerivAt t dc)).fun_sub (hasDerivAt_id t)
    refine ⟨du.differentiableAt,?_⟩
    rw [du.deriv]
    have de := lip p 0 (pn.trans (by linarith)) (by simpa using (show (0:ℝ) ≤ 3*a/4 by positivity))
    simp only [sub_zero] at de
    have first : |((Df p-Df 0) v).2| ≤ D*(d/2) :=
      (norm_snd_le _).trans (((Df p-Df 0).le_of_opNorm_le de _).trans
        ((mul_le_of_le_one_right (mul_nonneg Dp (norm_nonneg _)) vn).trans
          (mul_le_mul_of_nonneg_left pn Dp)))
    have second : |(Df 0 (v-axis)).2| ≤ K*(7*δ) :=
      (norm_snd_le _).trans (((Df 0).le_of_opNorm_le bound _).trans
        (mul_le_mul_of_nonneg_left (vv ▸ slopeBound : ‖v-axis‖ ≤ 7*δ) Kp))
    rw [show (Df p v).2-1 = ((Df p-Df 0) v).2+(Df 0 (v-axis)).2 by
      change (Df 0 axis).2 = 1 at dg0
      simp only [sub_apply,map_sub,Prod.snd_sub,dg0]; ring]
    exact (abs_add_le ..).trans ((add_le_add first second).trans (by
      nlinarith only [small,mul_le_mul_of_nonneg_left room.le Kp,mul_nonneg Dp dp.le,mul_nonneg Kp dp.le]))
  intro x hx
  have est := (convex_Icc (-(3*δ)) (3*δ)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun t ht => (jets t (abs_le.mpr ht)).1) (fun t ht => (jets t (abs_le.mpr ht)).2)
    (show (0:ℝ) ∈ Icc (-(3*δ)) (3*δ) by constructor <;> linarith) (abs_le.mp hx)
  rw [u0] at est
  simpa [u,F,criticalPoint,physicalRates,Real.norm_eq_abs,div_eq_mul_inv,mul_comm] using est

private theorem reduced_speed_margin {J : Data ρ} {φ : ℝ → ℝ} {w : Wing} {δ x : ℝ}
    (δp : 0 < δ) (side : nearCollar δ w x)
    (fast : |deriv φ x-2*x| ≤ δ/8)
    (slow : |(parts J 0 0 (x,φ x)).2-x| ≤ |x|/8) :
    1/4 ≤ collarReducedSpeed J φ x ∧ collarReducedSpeed J φ x ≤ 3/4 := by
  obtain ⟨_,hx⟩ := side
  obtain ⟨fl,fu⟩ := abs_le.mp fast
  unfold collarReducedSpeed
  cases w with
  | attracting =>
    rw [Wing.sign,one_mul] at hx
    have xn : x < 0 := by linarith
    have ds : deriv φ x < 0 := by linarith
    rw [abs_of_neg xn] at slow
    obtain ⟨sl,su⟩ := abs_le.mp slow
    exact ⟨(le_div_iff_of_neg ds).mpr (by linarith),
      (div_le_iff_of_neg ds).mpr (by linarith)⟩
  | repelling =>
    change -1*x ≤ -7*δ/16 at hx
    have xp : 0 < x := by linarith
    have ds : 0 < deriv φ x := by linarith
    rw [abs_of_pos xp] at slow
    obtain ⟨sl,su⟩ := abs_le.mp slow
    exact ⟨(le_div_iff₀ ds).mpr (by linarith),
      (div_le_iff₀ ds).mpr (by linarith)⟩

/-- Physical forward means the opposite of the oriented graph step on the
repelling wing. This inverse is the actual complementary RK branch. -/
def forwardCollarBase (w : Wing) (e : Plane ≃ₜ Plane) : Plane ≃ₜ Plane :=
  match w with
  | .attracting => e
  | .repelling => e.symm

variable {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
variable {d ν h A κ C ℓ M K F₀ : ℝ} {a1 : 1 ≤ A} {χ Q : Plane → ℝ}
variable {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ}
variable {D : (Plane × ℝ) ≃ₜ (Plane × ℝ)} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}

/-- The two rows of Definition 3.3 at a closed-collar input. Each continued
endpoint exists uniquely, even when it lands just outside the closed collar. -/
theorem locatedCollarGraph.physical_branches
    (g : locatedCollarGraph T J φ U w d ν h A κ C ℓ M a1 χ Q E P D S e)
    {z : Plane} (hz : z ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi) :
    let f := forwardCollarBase w e
    let p := collarGraphPoint φ ν S
    let V := vector J ν (ν*z.2)
    f z ∈ normalBase U w ∧ f.symm z ∈ normalBase U w ∧
    (f z).2 = z.2 ∧ (f.symm z).2 = z.2 ∧
    (∀ b, branch T V U.stageRegion 1 h (p z) b ↔ b = p (f z)) ∧
    (∀ b, branch (inverseTable T) V U.stageRegion (-1) h (p z) b ↔ b = p (f.symm z)) := by
  have here := g.chart.fixed.normal.2.1 hz
  obtain ⟨det,go,_⟩ := g.endpoint z here
  obtain ⟨fw,bw,rev,back⟩ := g.faces z hz
  cases w with
  | attracting => exact ⟨fw,bw,det,rev,go,back⟩
  | repelling => exact ⟨bw,fw,rev,det,by simpa [forwardCollarBase,oriented,twice_inverse,Wing.sign] using back,go⟩

private theorem oriented_base_estimate
    (g : locatedCollarGraph T J φ U w d ν h A κ C ℓ M a1 χ Q E P D S e)
    (cut : ChartCutoff U w χ K) (raw : consistentCollarStep T J φ U w d ν h A F₀)
    {Df : ℝ} (hp : 0 < h) (vp : 0 < ν) (Dp : 0 ≤ Df)
    {z : Plane} (hz : z ∈ normalBase U w)
    (reg : DifferentiableAt ℝ (physicalRates J) (criticalPoint φ z.1))
    (sign : reducedNormalSlope J φ w z.1 < 0)
    (bound : ‖fderiv ℝ (physicalRates J) (criticalPoint φ z.1)‖ ≤ Df) :
    |w.sign*((e z).1-z.1)-h*ν*collarReducedSpeed J φ z.1| ≤
      (F₀+Df*(2*M/κ))*h*ν*(h+ν) ∧ |(e z).1-z.1| ≤ F₀*h*ν := by
  obtain ⟨side,L⟩ := cut.support z ((cut.plateau z hz) ▸ one_ne_zero)
  obtain ⟨branchEq,_,travel,_,base⟩ := raw z ⟨abs_le.mp side.1,L⟩ (S z) (by linarith [g.invariant.1 z])
  let p := chartOutput (oriented T w) J φ d ν (w.sign*h) (S z) z
  have endpt : collarGraphPoint φ ν S (e z) = p :=
    (branchEq _).mp (((g.endpoint z hz).2.1 _).mpr rfl)
  have px : (e z).1 = p.1 := by
    have eq := congrArg (fun y : Plane => y.1) endpt
    exact eq
  let df := fderiv ℝ (physicalRates J) (criticalPoint φ z.1)
  have secant : |criticalFast J φ z (S z)-criticalFast J φ z (collarGamma J φ z)| ≤
      Df*((2*M/κ)*(h+ν)) := by
    have eq : (((0,S z),(1,z.2)) : Plane × Plane) - ((0,collarGamma J φ z),(1,z.2)) =
        ((0,S z-collarGamma J φ z),0) := by ext <;> simp
    have norm_eq : ‖(((0,S z-collarGamma J φ z),0) : Plane × Plane)‖ =
        |S z-collarGamma J φ z| := by simp [Prod.norm_def,Real.norm_eq_abs]
    have dx := (norm_fst_le (df ((0,S z-collarGamma J φ z),0))).trans (df.le_of_opNorm_le bound _)
    rw [norm_eq,← eq,map_sub,Prod.fst_sub] at dx
    exact dx.trans (mul_le_mul_of_nonneg_left (g.location z hz) Dp)
  have root := collarGamma_root reg sign
  have sd : deriv φ z.1 ≠ 0 := by
    unfold reducedNormalSlope at sign
    intro he
    simp [he] at sign
  have ref : criticalFast J φ z (collarGamma J φ z) = collarReducedSpeed J φ z.1 := by
    have eq : (parts J 0 0 (z.1,φ z.1)).2 =
        deriv φ z.1*criticalFast J φ z (collarGamma J φ z) := by
      unfold criticalNormal at root
      cases w <;> simp [Wing.sign] at root <;> linarith only [root]
    unfold collarReducedSpeed
    rw [eq,mul_comm,mul_div_cancel_right₀ _ sd]
  change |p.1-z.1-(w.sign*h)*ν*criticalFast J φ z (S z)| ≤ _ at base
  change |p.1-z.1| ≤ _ at travel
  rw [← px] at base travel
  have oriented : |w.sign*((e z).1-z.1)-h*ν*criticalFast J φ z (S z)| ≤
      F₀*h*ν*(h+ν) := by
    cases w <;> dsimp [Wing.sign] at base ⊢
    · simpa only [one_mul] using base
    · rw [show -1*((e z).1-z.1)-h*ν*criticalFast J φ z (S z) =
        -((e z).1-z.1-(-1*h)*ν*criticalFast J φ z (S z)) by ring,abs_neg]
      exact base
  refine ⟨(abs_sub_le _ (h*ν*criticalFast J φ z (S z)) _).trans ?_,travel⟩
  rw [← ref,← mul_sub,abs_mul,abs_of_pos (mul_pos hp vp)]
  calc
    _ ≤ F₀*h*ν*(h+ν)+(h*ν)*(Df*((2*M/κ)*(h+ν))) :=
      add_le_add oriented (mul_le_mul_of_nonneg_left secant (mul_nonneg hp.le vp.le))
    _ = _ := by ring

/-- Horizontal consistency on the physical *forward* branch, at the actual
closed-collar source on either wing. On the repelling wing, the same graph's
increment secant moves the consistency estimate from the inverse source. -/
theorem locatedCollarGraph.forward_factor
    (g : locatedCollarGraph T J φ U w d ν h A κ C ℓ M a1 χ Q E P D S e)
    (cut : ChartCutoff U w χ K) {Df : ℝ}
    (raw : consistentCollarStep T J φ U w d ν h A F₀)
    (hp : 0 < h) (vp : 0 < ν) (v1 : ν ≤ 1)
    (Cp : 0 ≤ C) (lp : 0 ≤ ℓ) (Fp : 0 ≤ F₀) (Dp : 0 ≤ Df)
    (data : ∀ z ∈ normalBase U w,
      DifferentiableAt ℝ (physicalRates J) (criticalPoint φ z.1) ∧
      reducedNormalSlope J φ w z.1 < 0 ∧ ‖fderiv ℝ (physicalRates J) (criticalPoint φ z.1)‖ ≤ Df)
    {z : Plane} (hz : z ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi) :
    |((forwardCollarBase w e z).1-z.1)/(h*ν)-collarReducedSpeed J φ z.1| ≤
      (F₀+Df*(2*M/κ)+C*(1+ℓ)*F₀)*(h+ν) := by
  let V := h*ν
  let B := F₀+Df*(2*M/κ)
  let J₁ := C*(1+ℓ)*F₀
  have Vp : 0 < V := mul_pos hp vp
  have Jp : 0 ≤ J₁ := by dsimp [J₁]; positivity
  have step (y : Plane) (hy : y ∈ normalBase U w) :=
    oriented_base_estimate g cut raw hp vp Dp hy (data y hy).1 (data y hy).2.1 (data y hy).2.2
  let Δ := (forwardCollarBase w e z).1-z.1
  have atZ : |w.sign*((e z).1-z.1)-V*collarReducedSpeed J φ z.1| ≤ B*V*(h+ν) := by
    simpa only [V,B,mul_assoc] using (step z (cut.collar_base hz)).1
  have inc : |Δ-w.sign*((e z).1-z.1)| ≤ J₁*V*(h+ν) := by
    cases w with
    | attracting =>
      change |(e z).1-z.1-1*((e z).1-z.1)| ≤ _
      rw [one_mul,sub_self,abs_zero]
      positivity
    | repelling =>
      obtain ⟨_,hin,hL,_⟩ := g.faces z hz
      let p := e.symm z
      have ep : e p = z := e.apply_symm_apply z
      have travel := (step p hin).2
      rw [ep,abs_sub_comm] at travel
      have norm_eq : ‖p-z‖ = |p.1-z.1| := by
        change p.2 = z.2 at hL
        simp [Prod.norm_def,Real.norm_eq_abs,hL]
      have column := (norm_fst_le ((e p-p)-(e z-z))).trans (g.step.inverse.increment p z)
      rw [norm_eq] at column
      have eq : Δ-(-1)*((e z).1-z.1) = -(((e p-p)-(e z-z)).1) := by
        dsimp [Δ,forwardCollarBase]
        change p.1-z.1-(-1)*((e z).1-z.1) = -(((e p-p)-(e z-z)).1)
        rw [ep]
        simp only [Prod.fst_sub]
        ring
      change |Δ-(-1)*((e z).1-z.1)| ≤ _
      rw [eq,abs_neg]
      calc
        _ ≤ (C*h*ν)*(1+ℓ)*(F₀*h*ν) :=
          column.trans (mul_le_mul_of_nonneg_left travel (by positivity))
        _ = J₁*V*V := by dsimp [J₁,V]; ring
        _ ≤ J₁*V*(h+ν) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg Jp Vp.le)
          exact (mul_le_of_le_one_right hp.le v1).trans (le_add_of_nonneg_right vp.le)
  have both := (abs_sub_le Δ (w.sign*((e z).1-z.1)) _).trans (add_le_add inc atZ)
  change |Δ/V-collarReducedSpeed J φ z.1| ≤ (B+J₁)*(h+ν)
  rw [show Δ/V-collarReducedSpeed J φ z.1 =
    (Δ-V*collarReducedSpeed J φ z.1)/V by field_simp,abs_div,abs_of_pos Vp,div_le_iff₀ Vp]
  exact both.trans_eq (by ring)

/-- A projection of the numerical collar clauses, not an admissible pasted
selection. The heights, first and second jets, and two steps all use S. -/
structure actualNumericalCollar (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform)
    (w : Wing) (d ν h A κ C ℓ M B B₂ : ℝ) (a1 : 1 ≤ A) (χ Q : Plane → ℝ)
    (E : ℝ → Plane ≃ₜ Plane) (P : Plane → ℝ → ℝ) (D : (Plane × ℝ) ≃ₜ (Plane × ℝ))
    (S : Plane → ℝ) (e : Plane ≃ₜ Plane) : Prop where
  location : locatedCollarGraph T J φ U w d ν h A κ C ℓ M a1 χ Q E P D S e
  region : ∀ z ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi, collarGraphPoint φ ν S z ∈ U.graphRegion
  factor : ∀ z ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi,
    |((forwardCollarBase w e z).1-z.1)/(h*ν)-collarReducedSpeed J φ z.1| ≤ B*(h+ν)
  drift : ∀ z ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi,
    U.driftLo*h*ν ≤ (forwardCollarBase w e z).1-z.1 ∧
      (forwardCollarBase w e z).1-z.1 ≤ U.driftHi*h*ν
  smooth : ContDiff ℝ 2 S
  first : ∀ z, ‖fderiv ℝ S z‖ ≤ ℓ
  second : ∀ z, ‖iteratedFDeriv ℝ 2 S z‖ ≤ B₂

/-- Both physical directions and the forward drift on the closed numerical
collars of Definition 3.3, on the same graphs as (S2.17), with joint jets
through total order two. Radius and step vary independently. -/
theorem uniform_actual_numerical_collar (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀, ∃ M > (0:ℝ),
      ∃ B > (0:ℝ), ∃ B₂ > (0:ℝ), ∃ A : ℝ, ∃ ap : max 1 A₀ < A, ∃ U : Uniform,
      ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ), ∃ χ : Wing → Plane → ℝ, ∃ K > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ U.driftLo = 1/16 ∧ U.driftHi = 1 ∧
      (∀ J ∈ G, critical J U (φ J)) ∧ (∀ w, ChartCutoff U w (χ w) K) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ w, ∃ Q : Plane → ℝ, (∀ z, cutoffCriticalRate J (φ J) w κ (χ w) z (Q z) = 0) ∧
        graphSlope ℓ Q ∧ (∀ z, |Q z| ≤ A) ∧ (∀ z ∈ normalBase U w, Q z = collarGamma J (φ J) z) ∧
        ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∃ E P D S e,
          actualNumericalCollar (F.atParam θ) J (φ J) U w d (r^2) h A κ C ℓ M B B₂
            ((le_max_left 1 A₀).trans ap.le) (χ w) Q E P D S e := by
  obtain ⟨a,Kₐ,outer⟩ := field_box hΩ hn (show (0:ℝ) < 1 by norm_num)
  obtain ⟨Df,D1,jets⟩ := uniform_rate_derivative hΩ hn outer
  have ap₀ := outer.radius_pos
  have Dp : 0 ≤ Df := zero_le_one.trans D1
  have Kp : 0 ≤ Kₐ := zero_le_one.trans outer.bound_one
  -- Choose a smaller physical polydisc before obtaining any graph.
  let ε := min (a/2) (1/(8*(Df+7*Kₐ)))
  let Ω' : Radii := fun i => min (Ω i) ε
  have εp : 0 < ε := lt_min (by positivity) (by positivity)
  have hΩ' (i) : 0 < Ω' i ∧ Ω' i < ρ i :=
    ⟨lt_min (hΩ i).1 εp, (min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨R,rp,H,hp,κ,kp,C,cp,ℓ,lp,M,mp,F₀,fp,A,ap,U,φ,d,dp,χ,K,Kχ,valid,region,crit,
    cut,win,dom,side,d8,⟨R₀,H₀,K₀,η,B₀,W,rR,hH,geo⟩,loc⟩ :=
    uniform_actual_collar_location_with_bounds hΩ' hn F CW A₀ ℓ₀
  have a1 := (le_max_left 1 A₀).trans ap.le
  have ℓp : 0 < ℓ := zero_lt_one.trans_le ((le_max_left ..).trans lp.le)
  have dε : d ≤ ε := by
    let z : C4 := fun _ => (d:ℂ)
    have zn : ‖z‖ ≤ d := (pi_norm_le_iff_of_nonneg dp.le).mpr
      (fun i => by simp [z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp])
    have sub : d < Ω' 0 := by
      simpa [z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] using geo.field.contained z zn 0
    exact sub.le.trans (min_le_right ..)
  have da := dε.trans (min_le_left .. : ε ≤ a/2)
  have small : (Df+7*Kₐ)*d ≤ 1/8 := by
    have b := (le_div_iff₀ (by positivity : 0 < 8*(Df+7*Kₐ))).mp (dε.trans (min_le_right ..))
    nlinarith only [b]
  have slow (J) (hJ : J ∈ G) (x) (hx : |x| ≤ 3*U.δ) :
      |(parts J 0 0 (x,φ J x)).2-x| ≤ |x|/8 :=
    critical_slow_margin hn hJ (fun i => by simpa using (hΩ i).1.trans (hΩ i).2)
      ap₀ dp valid.1 d8 geo.room da Dp Kp small (crit J hJ).1
      (fun t ht => ⟨(geo.graph J hJ t ht).1,(geo.graph J hJ t ht).2.2⟩)
      (jets J hJ).1 ((jets J hJ).2.1 0 (by simpa using ap₀)) (jets J hJ).2.2 x hx
  obtain ⟨Mh,mhp,increments⟩ := uniform_buffered_increments hΩ' hn geo valid d8 a1 kp.le
  obtain ⟨Z,z1,cutoffJets⟩ := cutoff_second_budget (A := A) cut
  let B₂ := 8*((1+9*Z)*Mh)*(1+ℓ)^3/κ
  have B₂p : 0 < B₂ := by dsimp [B₂]; positivity
  let B := F₀+Kₐ*(2*M/κ)+C*(1+ℓ)*F₀
  have Bp : 0 < B := by dsimp [B]; positivity
  let R' := min R (min 1 (1/(16*B)))
  let H' := min H (1/(16*B))
  have R'p : 0 < R' := lt_min rp (lt_min zero_lt_one (by positivity))
  have H'p : 0 < H' := lt_min hp (by positivity)
  have inR {r} (hr : r ∈ Ioc 0 R') : r ∈ Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  refine ⟨R',R'p,H',H'p,κ,kp,C,cp,ℓ,lp,M,mp,B,Bp,B₂,B₂p,A,ap,U,φ,d,dp,χ,K,Kχ,
    valid,region,geo.physical.2.1,geo.physical.2.2,crit,cut,fun J hJ r hr => win J hJ r (inR hr),?_,?_⟩
  · intro r hr L hL p hp
    exact fun i => ((dom r (inR hr) L hL p hp) i).trans_le (min_le_left ..)
  intro J hJ w
  obtain ⟨Q,root,slope,strip,plateau,selected⟩ := loc J hJ w
  refine ⟨Q,root,slope,strip,plateau,?_⟩
  intro θ r hr h hh
  have r₀ := inR hr
  have h₀ : h ∈ Ioc 0 H := ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  have rbox : r ∈ Ioc 0 R₀ := ⟨hr.1,r₀.2.trans rR⟩
  have hbox : h ∈ Icc 0 H₀ := ⟨hh.1.le,h₀.2.trans hH⟩
  obtain ⟨E,P,D,S,e,g,gap,raw⟩ := selected θ r r₀ h h₀
  let ν := r^2
  have vp : 0 < ν := sq_pos_of_pos hr.1
  have v1 : ν ≤ 1 := (geo.radii r rbox).1
  have near (z) (hz : z ∈ normalBase U w) :=
    ((cut w).support z (((cut w).plateau z hz) ▸ one_ne_zero)).1
  have inCritical (z) (hz : z ∈ normalBase U w) : |z.1| ≤ 3*U.δ := by
    linarith only [(near z hz).1,valid.1]
  have data (z) (hz : z ∈ normalBase U w) :
      DifferentiableAt ℝ (physicalRates J) (criticalPoint (φ J) z.1) ∧
      reducedNormalSlope J (φ J) w z.1 < 0 ∧
      ‖fderiv ℝ (physicalRates J) (criticalPoint (φ J) z.1)‖ ≤ Kₐ := by
    have yb := (geo.graph J hJ z.1 (inCritical z hz)).1
    have pn : ‖criticalPoint (φ J) z.1‖ ≤ d/2 :=
      norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr
        ⟨(inCritical z hz).trans geo.room.le,yb.trans (by linarith)⟩,by simp [criticalPoint]; positivity⟩
    obtain ⟨sg,reg⟩ := side J hJ w z.1 (near z hz)
    exact ⟨reg,sg.trans_lt (by linarith),(jets J hJ).2.1 _ (pn.trans_lt (by linarith))⟩
  have factor {z : Plane} (hz : z ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi) :=
    g.forward_factor (cut w) raw hh.1 vp v1 cp.le ℓp.le fp.le Kp data hz
  have cap : B*(h+ν) ≤ 1/8 := by
    have rcap := hr.2.trans (min_le_right .. : R' ≤ min 1 (1/(16*B)))
    have νr : ν ≤ r := by
      dsimp [ν]; nlinarith only [mul_le_mul_of_nonneg_right (rcap.trans (min_le_left ..)) hr.1.le]
    have hn₁ := hh.2.trans (min_le_right .. : H' ≤ 1/(16*B))
    have hn₂ := νr.trans (rcap.trans (min_le_right ..))
    have p : 0 < 16*B := by positivity
    nlinarith only [(le_div_iff₀ p).mp hn₁,(le_div_iff₀ p).mp hn₂]
  -- The lower-order jet theorems consume these chart and inverse witnesses,
  -- and the Hessian theorem consumes the increments of this exact cutoff.
  obtain ⟨c1,tangent,_,first⟩ := g.chart.invariant_graph_c1 gap g.step g.slope g.invariant
    hh.1 kp cp.le vp.le ℓp.le
  have firstBound (z) := (first z).trans (min_le_left ..)
  have c2 := GraphTangent.graph_c2 g.chart (cut w) gap g.step c1 tangent firstBound hh.1 kp cp.le vp.le ℓp
  have full := g.chart.strip_second (cut w) mhp.le hh.1.le vp.le (zero_le_one.trans z1)
    (cutoffJets w) (increments J hJ θ r rbox h hbox w)
  have eq : (D : _ → _) = fun s : Plane × ℝ => (E s.2 s.1,P s.1 s.2) :=
    funext fun s => g.chart.forward s.1 s.2
  have ambient := g.chart.smooth.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  rw [eq] at ambient
  have invariant (z) : S (e z) = P z (S z) := by rw [g.step.inverse.forward]; exact g.invariant.2.1 z
  have law := invariantSecondJet_of_invariance ambient.fst ambient.snd c2 g.step.inverse.forward invariant
  have second := g.chart.uniform_graph_curvature (cut w) full gap g.step g.invariant c2 firstBound law
    hh.1 kp cp.le (by positivity) ⟨vp.le,v1⟩
  refine ⟨E,P,D,S,e,g,?_,fun _ hz => factor hz,?_,c2,firstBound,second⟩
  · intro z hz
    have z₀ := (cut w).collar_base hz
    have yb := (geo.graph J hJ z.1 (inCritical z z₀)).1
    have budget := (geo.radii r rbox).2.1
    rw [geo.physical.1,mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    refine ⟨(inCritical z z₀).trans_lt geo.room,?_⟩
    change |φ J z.1+ν*S z| < d/2
    apply (abs_add_le ..).trans_lt
    rw [abs_mul,abs_of_pos vp]
    have strip : ν*|S z| ≤ d/8 := (mul_le_mul_of_nonneg_left
      ((g.invariant.1 z).trans (by linarith : A ≤ A+2)) vp.le).trans budget
    linarith only [yb,strip,dp]
  · intro z hz
    have z₀ := (cut w).collar_base hz
    have q := reduced_speed_margin valid.1 (near z z₀)
      (geo.graph J hJ z.1 (inCritical z z₀)).2.2.2 (slow J hJ z.1 (inCritical z z₀))
    obtain ⟨lo,hi⟩ := abs_le.mp ((factor hz).trans cap)
    let x := (forwardCollarBase w e z).1-z.1
    have hx : 1/16 ≤ x/(h*ν) ∧ x/(h*ν) ≤ 1 :=
      ⟨by linarith only [lo,q.1],by linarith only [hi,q.2]⟩
    rw [geo.physical.2.1,geo.physical.2.2]
    have hpν : 0 < h*ν := mul_pos hh.1 vp
    exact ⟨by linarith only [(le_div_iff₀ hpν).mp hx.1],
      by linarith only [(div_le_iff₀ hpν).mp hx.2]⟩

end
end RKPilot.SmallStep.CompactFold
