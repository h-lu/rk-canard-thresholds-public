module
public import RKPilot.GeneralTableau.MatchedCollarTransitionObstruction
import all RKPilot.GeneralTableau.MatchedCollarTransitionNoQuadratic

/-! First response of the old completion for the canonical physical field.
All formulas here use the same cutoff; no monotonicity of that cutoff is
required. The detuning slice is the admitted slice L = 0. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar
open Set Filter Metric Physical ReferenceJets AdmissionJets BridgeDetuning
open scoped Topology ContDiff BigOperators
noncomputable section

def responseBase (w : Wing) (ν : ℝ) (χ Sf : Plane → ℝ) (z : Plane) : ℝ :=
  -ν*w.sign*χ z*Sf z

def responseDamping (w : Wing) (ν κ : ℝ) (χ Sf : Plane → ℝ) (z : Plane) : ℝ :=
  κ*(1-χ z)-2*w.sign*χ z*z.1-ν*w.sign*χ z*axisPartial (1,0) Sf z

def responseRawQuadratic (ν : ℝ) (χ Sf : Plane → ℝ) (z : Plane) : ℝ :=
  (2*(χ z*z.1^2)*(1+2*Sf z)-ν*χ z*Sf z*(1+2*Sf z)+
    ν*(χ z*z.1)*(1+2*Sf z)*axisPartial (1,0) Sf z)/2

def responseForcing (w : Wing) (ν : ℝ) (χ Sf : Plane → ℝ) (z : Plane) : ℝ :=
  responseRawQuadratic ν χ Sf z-
    (responseBase w ν χ Sf z)^2*axisPartial (1,0) (axisPartial (1,0) Sf) z/2

theorem canonical_blended_slice {ρ : Radii} {φ : ℝ→ℝ} {w : Wing}
    {ν κ x v : ℝ} {χ : Plane→ℝ} (νp : 0<ν)
    (φ0 : φ x=x^2) (φ1 : deriv φ x=2*x) :
    blendedRate (canonicalDatum ρ) φ w ν κ χ (x,0) v =
      (-ν*w.sign*χ (x,0)*v,χ (x,0)*w.sign*x*(1+2*v)-(1-χ (x,0))*κ*v) := by
  unfold blendedRate dividedPhysicalRate
  simp only [canonical_vector,chartInput,liftHeight,φ0,φ1,mul_zero,sub_zero,Prod.mk.injEq]
  constructor <;> field_simp [νp.ne'] <;> ring

theorem canonical_quadratic_slice {ρ : Radii} {φ : ℝ→ℝ} {w : Wing}
    {ν x : ℝ} {χ Sf : Plane→ℝ} (νp : 0<ν) (reg : ContDiff ℝ 2 Sf)
    (φ0 : φ x=x^2) (φ1 : deriv φ x=2*x) (φ2 : iteratedDeriv 2 φ x=2) :
    transitionQuadratic (canonicalDatum ρ) φ w ν χ Sf (x,0) =
      responseForcing w ν χ Sf (x,0) := by
  have d1 (t : ℝ) : deriv (fun u => Sf (u,0)) t=axisPartial (1,0) Sf (t,0) :=
    slice_deriv_eq ((reg.differentiable (by decide)) (t,0))
  have pr : ContDiff ℝ 1 (axisPartial (1,0) Sf) :=
    (ContinuousLinearMap.apply ℝ ℝ (1,0)).contDiff.comp (reg.fderiv_right (by decide))
  have d2 : iteratedDeriv 2 (fun u => Sf (u,0)) x =
      axisPartial (1,0) (axisPartial (1,0) Sf) (x,0) := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,funext d1]
    exact slice_deriv_eq (z := (x,0)) (pr.differentiable (by decide) _)
  dsimp only [transitionQuadratic,dividedPhysicalRate,dividedPhysicalAcceleration]
  rw [canonical_vector_derivative]
  simp only [canonical_vector,chartInput,liftHeight,φ0,φ1,φ2,mul_zero,sub_zero,d1,d2,
    responseForcing,responseBase,responseRawQuadratic]
  cases w <;> simp only [Wing.sign,one_mul,neg_one_mul] <;> field_simp [νp.ne'] <;> ring

/-- The bounded exterior numerical selector is exactly zero wherever the
cutoff vanishes. This is a conclusion of actual invariance, not an
incoming boundary value imposed on the response. -/
theorem transition_exterior_zero {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing} {d r h ℓ : ℝ}
    {c : TransitionCompletion U} {S : Plane→ℝ} {e : Plane≃ₜ Plane}
    (hp : 0<h) (actual : TransitionCollar T J φ U w d r h ℓ c S e)
    {z : Plane} (hz : c.χ w z=0) : S z=0 := by
  obtain ⟨_,_,_,_,_,E,P,_,act,_⟩ := actual
  have base : E (S z) z=z := by
    rw [act.location.chart.fixed.cutoff,hz]
    rcases z with ⟨x,L⟩
    simp
  have normal := (act.location.chart.normal_formula z).1 (S z)
    ((act.location.invariant.1 z).trans (by linarith : c.strip≤c.strip+1/4))
  rw [hz] at normal
  have law := act.location.invariant.2.1 z
  change S (E (S z) z)=P z (S z) at law
  rw [base,normal] at law
  simp at law
  have prod : (c.κ*h)*S z=0 := by nlinarith only [law]
  exact (mul_eq_zero.mp prod).resolve_left (mul_ne_zero c.κ_pos.ne' hp.ne')

/-- The exterior reference is also zero, by the actual all-step pairing. -/
theorem transition_reference_exterior_zero {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing} {d r H ℓ B : ℝ}
    {c : TransitionCompletion U} {Sf : Plane→ℝ} (Hp : 0<H)
    (maps : ∀ h∈Ioc 0 H, ∃ S e, TransitionCollar T J φ U w d r h ℓ c S e ∧
      ∀ z, |S z-Sf z|≤B*h) {z : Plane} (hz : c.χ w z=0) : Sf z=0 := by
  by_contra ne
  let h := min H (|Sf z|/(2*(|B|+1)))
  have hp : 0<h := lt_min Hp (div_pos (abs_pos.mpr ne) (by positivity))
  obtain ⟨S,e,act,pair⟩ := maps h ⟨hp,min_le_left ..⟩
  have b := pair z
  rw [transition_exterior_zero hp act hz,zero_sub,abs_neg] at b
  have bd := (le_div_iff₀ (by positivity : 0<2*(|B|+1))).mp
    (min_le_right H (|Sf z|/(2*(|B|+1))))
  change h*(2*(|B|+1))≤|Sf z| at bd
  nlinarith only [b,bd,mul_le_mul_of_nonneg_right (le_abs_self B) hp.le,hp,
    mul_nonneg (abs_nonneg B) hp.le]

private theorem wing_abs_sign (w : Wing) : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
private theorem wing_sign_sq (w : Wing) : w.sign^2=1 := by cases w <;> norm_num [Wing.sign]

/-- Strict damping remains on the entire completed base. This uniform
bound uses the support of the original cutoff, including the exterior. -/
theorem response_damping_lower {U : Uniform} {w : Wing} {χ Sf : Plane→ℝ}
    {K B ν κ : ℝ} (valid : U.valid) (cut : ChartCutoff U w χ K)
    (κp : 0<κ) (ν0 : 0≤ν) (jet : boundedJointJet 6 B Sf)
    (small : ν*B≤min κ (7*U.δ/8)/2) :
    ∀ z, min κ (7*U.δ/8)/2≤responseDamping w ν κ χ Sf z := by
  intro z
  have b : |axisPartial (1,0) Sf z|≤B := by
    have n := (fderiv ℝ Sf z).le_opNorm ((1,0):Plane)
    rw [show ‖((1,0):Plane)‖=1 by norm_num [Prod.norm_def],mul_one,← norm_iteratedFDeriv_one] at n
    exact n.trans (jet.2 z 1 (by decide))
  have mpos : 0<min κ (7*U.δ/8) := lt_min κp (by linarith only [valid.1])
  by_cases hz : χ z=0
  · simp [responseDamping,hz]
    linarith only [min_le_left κ (7*U.δ/8),mpos]
  have c0 := (cut.range z).1
  have c1 := (cut.range z).2
  have side := (cut.support z hz).1.2
  have lo : min κ (7*U.δ/8)≤ -2*(w.sign*z.1) := by
    linarith only [side,min_le_right κ (7*U.δ/8)]
  have upper : w.sign*axisPartial (1,0) Sf z≤B := by
    calc _ ≤ |w.sign*axisPartial (1,0) Sf z| := le_abs_self _
         _ = |axisPartial (1,0) Sf z| := by rw [abs_mul,wing_abs_sign,one_mul]
         _ ≤ B := b
  unfold responseDamping
  nlinarith only [mul_le_mul_of_nonneg_right (min_le_left κ (7*U.δ/8)) (sub_nonneg.mpr c1),
    mul_le_mul_of_nonneg_right lo c0,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left upper ν0) c0,
    mul_le_mul_of_nonneg_left c1 (show 0≤ν*B from mul_nonneg ν0 ((abs_nonneg _).trans b)),
    small]

theorem response_tangent_law {ρ : Radii} {F : Family} {φ : ℝ→ℝ} {U : Uniform}
    {w : Wing} {d r B : ℝ} {c : TransitionCompletion U} {Sf : Plane→ℝ}
    (valid : U.valid) (rp : 0<r) (parabola : ∀ t, |t|≤3*U.δ → φ t=t^2)
    (ref : TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B c Sf)
    (exterior : ∀ z, c.χ w z=0 → Sf z=0) :
    ∀ x, responseDamping w (r^2) c.κ (c.χ w) Sf (x,0)*Sf (x,0) =
      c.χ w (x,0)*w.sign*x := by
  intro x
  by_cases hz : c.χ w (x,0)=0
  · simp [responseDamping,hz,exterior _ hz]
  have xb : |x|<3*U.δ := by linarith only [(c.cut w).support _ hz |>.1.1,valid.1]
  have ⟨φ0,φ1,_⟩ := canonical_critical_buffer_jet (ρ:=ρ) (φ:=φ) (fun t ht => by
    rw [canonical_parts,parabola t ht]; simp) xb
  have tang := ref.tangent _ hz
  unfold transitionTangentDefect at tang
  rw [canonical_blended_slice (sq_pos_of_pos rp) φ0 φ1,
    slice_deriv_eq (ref.joint.1.differentiable (by decide) (x,0))] at tang
  unfold responseDamping
  dsimp only at tang ⊢
  unfold axisPartial
  linear_combination -tang

end
end RKPilot.SmallStep.CompactFold.MatchedCollar
