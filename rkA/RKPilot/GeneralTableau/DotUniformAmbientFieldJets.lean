module
public import RKPilot.GeneralTableau.DotUniformExteriorJets
public import RKPilot.GeneralTableau.MatchedCommonTimeHessianVariation
import Mathlib.Tactic
public import RKPilot.GeneralTableau.MatchedCollarCanonicalTransition

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

/-- The retained canonical exterior reference already supplies five
orders of ordinary joint smoothness of the exact ambient vector field.
The loss of one order is from its axial reference derivative. -/
theorem actual_divided_ambient_rate_c5
    {w : Wing} {ν κ B : ℝ} {χ Sf : Plane→ℝ}
    (sr : boundedJointJet 6 B Sf) (cr : ContDiff ℝ ∞ χ) :
    ContDiff ℝ 5 (dividedAmbientRate w ν κ χ Sf) := by
  have rc : ContDiff ℝ 5 χ := cr.of_le (by simp)
  have rf : ContDiff ℝ 5 Sf := sr.1.of_le (by decide)
  have rx := (axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) sr).1
  unfold dividedAmbientRate canonicalCompletedField
  fun_prop

/-- Where the reference graph is genuinely tangent and does not vanish,
its axial derivative can be read off algebraically from the undivided
tangency identity. This avoids sacrificing an order of regularity there.
It does not claim radius-uniform derivative bounds for that quotient. -/
theorem axial_reference_regular_of_tangency
    {Sf : Plane→ℝ} {ν : ℝ} {z : Plane} {k : ℕ}
    (hr : ContDiffAt ℝ k Sf z) (den : ν*Sf z ≠ 0)
    (tang : ∀ᶠ u in 𝓝 z, u.1-ν*u.2+2*u.1*Sf u+ν*Sf u*axisPartial (1,0) Sf u=0) :
    ContDiffAt ℝ k (axisPartial (1,0) Sf) z := by
  let q := fun u : Plane => -(u.1-ν*u.2+2*u.1*Sf u)/(ν*Sf u)
  have qreg : ContDiffAt ℝ k q z := by
    have num : ContDiffAt ℝ k (fun u : Plane => -(u.1-ν*u.2+2*u.1*Sf u)) z := by fun_prop
    have denom : ContDiffAt ℝ k (fun u : Plane => ν*Sf u) z := by fun_prop
    exact num.div denom den
  apply qreg.congr_of_eventuallyEq
  filter_upwards [tang,(continuousAt_const.mul hr.continuousAt).eventually_ne den] with u hu hden
  apply (eq_div_iff hden).2
  change axisPartial (1,0) Sf u * (ν*Sf u) = -(u.1-ν*u.2+2*u.1*Sf u)
  linear_combination hu

/-- The weighted axial term keeps all available orders when the closure
of the cutoff support lies in the regular tangency zone. -/
theorem weighted_axial_reference_regular
    {Sf χ : Plane→ℝ} {ν : ℝ} {k : ℕ}
    (hr : ContDiff ℝ k Sf) (hc : ContDiff ℝ k χ)
    (den : ∀ z∈tsupport χ, ν*Sf z≠0)
    (tang : ∀ z∈tsupport χ,
      ∀ᶠ u in 𝓝 z, u.1-ν*u.2+2*u.1*Sf u+ν*Sf u*axisPartial (1,0) Sf u=0) :
    ContDiff ℝ k (fun u=>χ u*axisPartial (1,0) Sf u) := by
  refine contDiff_iff_contDiffAt.mpr fun z=>?_
  by_cases hz : z∈tsupport χ
  · exact hc.contDiffAt.mul (axial_reference_regular_of_tangency hr.contDiffAt (den z hz) (tang z hz))
  · have hzero : χ=ᶠ[𝓝 z] (0:Plane→ℝ) := notMem_tsupport_iff_eventuallyEq.mp hz
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hzero] with u hu
    simp [hu]

/-- The retained dynamics in the transverse coordinate has no
unweighted derivative of the reference graph. -/
def completedTransverseRate (w : Wing) (ν κ : ℝ) (χ Sf : Plane→ℝ) (p : State) : State :=
  ((completedBaseSpeed w ν χ Sf p.1-ν*w.sign*χ p.1*p.2,0),
    -completedNormalDamping w ν κ χ Sf p.1*p.2)

theorem completed_transverse_rate_of_weighted_axial
    {w : Wing} {ν κ : ℝ} {χ Sf : Plane→ℝ} {k : ℕ}
    (hr : ContDiff ℝ k Sf) (hc : ContDiff ℝ k χ)
    (hw : ContDiff ℝ k (fun u=>χ u*axisPartial (1,0) Sf u)) :
    ContDiff ℝ k (completedTransverseRate w ν κ χ Sf) := by
  have damp : ContDiff ℝ k (completedNormalDamping w ν κ χ Sf) := by
    have eq : completedNormalDamping w ν κ χ Sf =
        fun z=>κ*(1-χ z)-2*w.sign*χ z*z.1-(ν*w.sign)*(χ z*axisPartial (1,0) Sf z) := by
      funext z
      unfold completedNormalDamping
      ring
    rw [eq]
    exact ((contDiff_const.mul (contDiff_const.sub hc)).sub
      (((contDiff_const.mul hc).mul contDiff_fst))).sub (contDiff_const.mul hw)
  have speed : ContDiff ℝ k (completedBaseSpeed w ν χ Sf) := by
    unfold completedBaseSpeed completedGraphBase
    fun_prop
  unfold completedTransverseRate
  fun_prop

theorem completed_transverse_rate_regular
    {w : Wing} {ν κ : ℝ} {χ Sf : Plane→ℝ} {k : ℕ}
    (hr : ContDiff ℝ k Sf) (hc : ContDiff ℝ k χ)
    (den : ∀ z∈tsupport χ, ν*Sf z≠0)
    (tang : ∀ z∈tsupport χ,
      ∀ᶠ u in 𝓝 z, u.1-ν*u.2+2*u.1*Sf u+ν*Sf u*axisPartial (1,0) Sf u=0) :
    ContDiff ℝ k (completedTransverseRate w ν κ χ Sf) := by
  exact completed_transverse_rate_of_weighted_axial hr hc
    (weighted_axial_reference_regular hr hc den tang)

/-- A negative reference height and a larger plateau on the nonzero
cutoff region also hold at its closed support boundary. -/
theorem completed_transverse_rate_of_outer_plateau
    {w : Wing} {ν κ b : ℝ} {χ χold Sf : Plane→ℝ} {k : ℕ}
    (hv : 0<ν) (hb : 0<b) (hr : ContDiff ℝ k Sf) (hc : ContDiff ℝ k χ)
    (oldReg : Continuous χold)
    (plateau : ∀ z, χ z≠0 → χold z=1)
    (negative : ∀ z, χ z≠0 → Sf z≤ -b)
    (tang : ∀ u, χold u≠0 → u.1-ν*u.2+2*u.1*Sf u+ν*Sf u*axisPartial (1,0) Sf u=0) :
    ContDiff ℝ k (completedTransverseRate w ν κ χ Sf) := by
  have hcplateau : IsClosed {z | χold z=1} := isClosed_eq oldReg continuous_const
  have hcnegative : IsClosed {z | Sf z≤ -b} := isClosed_le hr.continuous continuous_const
  have hin : closure (Function.support χ) ⊆ {z | χold z=1} ∩ {z | Sf z≤ -b} :=
    closure_minimal (fun z hz=>⟨plateau z hz,negative z hz⟩) (hcplateau.inter hcnegative)
  refine completed_transverse_rate_regular hr hc (fun z hz=>?_) (fun z hz=>?_)
  · have h := (hin hz).2
    exact mul_ne_zero hv.ne' (ne_of_lt (lt_of_le_of_lt h (neg_neg_of_pos hb)))
  · have h := (hin hz).1
    change χold z=1 at h
    have hn : χold z ≠ 0 := h.trans_ne one_ne_zero
    exact (oldReg.continuousAt.eventually_ne hn).mono fun u hu=>tang u hu

/-- The change of coordinates is exact for the original ambient trajectory. -/
theorem completed_transverse_path
    {w : Wing} {ν κ t : ℝ} {χ Sf : Plane→ℝ} {g : ℝ→State}
    (tang : ∀ u, χ u≠0 → u.1-ν*u.2+2*u.1*Sf u+ν*Sf u*axisPartial (1,0) Sf u=0)
    (reg : DifferentiableAt ℝ Sf (g t).1)
    (path : HasDerivAt g (dividedAmbientRate w ν κ χ Sf (g t)) t) :
    HasDerivAt (fun s => ((g s).1,(g s).2-Sf (g s).1))
       (completedTransverseRate w ν κ χ Sf ((g t).1,(g t).2-Sf (g t).1)) t := by
  have base := path.fst
  have height := path.snd
  have norm := completed_normal_path (w:=w) (ν:=ν) (κ:=κ) (z:=fun s=>(g s).1)
    (v:=fun s=>(g s).2) tang reg base height
  have b := completed_base_normal_form w ν κ χ Sf (g t).1 (g t).2
  change HasDerivAt (fun s=>(g s).1) ((canonicalCompletedField w ν κ χ Sf (g t).1 (g t).2).1,0) t at base
  rw [b] at base
  exact base.prodMk norm

/-- Retain the taper term when reading tangency from the older reference.
Away from its zero cutoff, this is an algebraic formula for the axial
derivative even when the older cutoff is not identically one nearby. -/
theorem canonical_tapered_reference_axial_formula
    {ρ : Radii} {F : Family} {U : Uniform} {φ : ℝ→ℝ} {w : Wing}
    {r d B : ℝ} {c : TransitionCompletion U} {Sf : Plane→ℝ}
    (valid : U.valid) (rp : 0<r) (curve : ∀ x, |x|≤3*U.δ → φ x=x^2)
    (ref : TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B c Sf)
    {z : Plane} (nz : c.χ w z≠0) :
    (c.χ w z*w.sign*r^2*Sf z)*axisPartial (1,0) Sf z =
      (1-c.χ w z)*c.κ*Sf z-c.χ w z*w.sign*(z.1-r^2*z.2+2*z.1*Sf z) := by
  have xb : |z.1|<3*U.δ := by linarith only [(c.cut w).support z nz |>.1.1,valid.1]
  have ⟨φ0,φ1,_⟩ := canonical_critical_buffer_jet (ρ:=ρ) (φ:=φ) (fun t ht => by
    rw [canonical_parts,curve t ht]; simp) xb
  have h := ref.tangent z nz
  unfold transitionTangentDefect blendedRate dividedPhysicalRate at h
  simp only [canonical_vector,chartInput,liftHeight,φ0,φ1] at h
  rw [slice_deriv_eq (ref.joint.1.differentiable (by decide) z)] at h
  have rp2 : r^2≠0 := (sq_pos_of_pos rp).ne'
  field_simp [rp2] at h
  unfold axisPartial
  apply mul_left_cancel₀ rp2
  linear_combination h

/-- For the actual canonical reference and R25 buffer, the transverse
generator is C⁶, including at the boundary of the field cutoff. The
only quantitative input here is the negative height on its support
(as already used in the inward-drift construction). -/
theorem actual_retained_transverse_rate_c6
    {ρ : Radii} {F : Family} {U : Uniform} {φ : ℝ→ℝ} {w : Wing}
    {r d B m b : ℝ} {c : TransitionCompletion U} {Sf : Plane→ℝ}
    (valid : U.valid) (rp : 0<r) (curve : ∀ x, |x|≤3*U.δ → φ x=x^2)
    (ref : TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B c Sf)
    (buf : CompletionBuffer U w m) (bp : 0<b)
    (neg : ∀ z, buf.χ₁ z≠0 → Sf z≤ -b) :
    ContDiff ℝ 6 (completedTransverseRate w (r^2) c.κ buf.χ₁ Sf) := by
  have br : ContDiff ℝ 6 buf.χ₁ := buf.smooth₁.of_le (by simp)
  have cr : ContDiff ℝ 6 (c.χ w) := (c.cut w).smooth.of_le (by simp)
  have hr := ref.joint.1
  refine completed_transverse_rate_of_weighted_axial hr br ?_
  have hin : closure (Function.support buf.χ₁) ⊆ {z | c.χ w z=1} ∩ {z | Sf z≤ -b} :=
    closure_minimal (fun z hz=>⟨(c.cut w).plateau _ (buf.support₁ z hz).1,neg z hz⟩)
      ((isClosed_eq cr.continuous continuous_const).inter (isClosed_le hr.continuous continuous_const))
  refine contDiff_iff_contDiffAt.mpr fun z=>?_
  by_cases hz : z∈tsupport buf.χ₁
  · have hold : c.χ w z=1 := (hin hz).1
    have hSf : Sf z<0 := lt_of_le_of_lt (hin hz).2 (neg_neg_of_pos bp)
    let numerator := fun u : Plane =>
      (1-c.χ w u)*c.κ*Sf u-c.χ w u*w.sign*(u.1-r^2*u.2+2*u.1*Sf u)
    let denominator := fun u : Plane=>c.χ w u*w.sign*r^2*Sf u
    have nz : denominator z≠0 := by
      dsimp only [denominator]
      rw [hold,one_mul]
      exact mul_ne_zero (mul_ne_zero (by cases w <;> norm_num [Wing.sign]) (sq_pos_of_pos rp).ne') hSf.ne
    have nr : ContDiff ℝ 6 numerator := by unfold numerator; fun_prop
    have dr : ContDiff ℝ 6 denominator := by unfold denominator; fun_prop
    have qreg : ContDiffAt ℝ 6 (fun u=>numerator u/denominator u) z :=
      nr.contDiffAt.div dr.contDiffAt nz
    apply br.contDiffAt.mul
    apply qreg.congr_of_eventuallyEq
    have hne : c.χ w z≠0 := hold.trans_ne one_ne_zero
    filter_upwards [cr.continuous.continuousAt.eventually_ne hne, dr.continuous.continuousAt.eventually_ne nz]
      with u hu0 hu1
    exact (eq_div_iff hu1).2 (by
      rw [mul_comm]
      exact canonical_tapered_reference_axial_formula valid rp curve ref hu0)
  · have hzero : buf.χ₁=ᶠ[𝓝 z] (0:Plane→ℝ) := notMem_tsupport_iff_eventuallyEq.mp hz
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hzero] with u hu
    simp [hu]
