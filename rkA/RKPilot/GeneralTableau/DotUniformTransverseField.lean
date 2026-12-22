module
public import RKPilot.GeneralTableau.DotUniformTransverseBudget
import Mathlib.Tactic

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The field cutoff has closed support in the fixed compact chart rectangle. -/
theorem completion_buffer_tsupport_rectangle
    {U : Uniform} {w : Wing} {m : ℝ} (buf : CompletionBuffer U w m) :
    tsupport buf.χ₁ ⊆ chartRectangle U :=
  closure_minimal (fun z hz => (buf.support₁ z hz).2)
    (isCompact_Icc.prod isCompact_Icc).isClosed

/-- The fixed geometry and the reference-family jet bound supply the five
quotient inputs with one constant chosen before the varying reference. -/
theorem retained_transverse_input_budget
    {U : Uniform} {w : Wing} {m : ℝ} (c : TransitionCompletion U)
    (buf : CompletionBuffer U w m) (B : ℝ) :
    ∃ P≥(1:ℝ), |c.κ|≤P ∧ B≤P ∧
      ∀ (Sf : Plane → ℝ), boundedJointJet 6 B Sf →
        ∀ z∈tsupport buf.χ₁,
          FiniteJetBound 6 P Prod.fst z ∧ FiniteJetBound 6 P Prod.snd z ∧
          FiniteJetBound 6 P (c.χ w) z ∧ FiniteJetBound 6 P buf.χ₁ z ∧
          FiniteJetBound 6 P Sf z := by
  have hc : IsCompact (chartRectangle U) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Px, Px1, jx⟩ := compact_finite_jet_bound (f:=(Prod.fst : Plane→ℝ)) hc
    (fun z _ => contDiff_fst.contDiffAt) 6
  obtain ⟨Py, Py1, jy⟩ := compact_finite_jet_bound (f:=(Prod.snd : Plane→ℝ)) hc
    (fun z _ => contDiff_snd.contDiffAt) 6
  obtain ⟨Po, Po1, jo⟩ := compact_finite_jet_bound hc
    (fun z _ => (c.cut w).smooth.contDiffAt (x:=z)) 6
  obtain ⟨Pc, Pc1, jc⟩ := compact_finite_jet_bound hc
    (fun z _ => buf.smooth₁.contDiffAt (x:=z)) 6
  let P := Px+Py+Po+Pc+|c.κ|+|B|+1
  have hκ := abs_nonneg c.κ
  have hB := abs_nonneg B
  refine ⟨P,by dsimp [P]; linarith, by dsimp [P]; linarith,(le_abs_self B).trans (by dsimp [P]; linarith),?_⟩
  intro Sf hr z hz
  have hz' := completion_buffer_tsupport_rectangle buf hz
  exact ⟨(jx z hz').mono le_rfl (by dsimp [P]; linarith),
    (jy z hz').mono le_rfl (by dsimp [P]; linarith),
    (jo z hz').mono le_rfl (by dsimp [P]; linarith),
    (jc z hz').mono le_rfl (by dsimp [P]; linarith),
    ⟨hr.1.contDiffAt,fun k hk => (hr.2 z k hk).trans
      ((le_abs_self B).trans (by dsimp [P]; linarith))⟩⟩

/-- On the fixed completion geometry this is a uniform bound for the
literal retained axial factor, without a new input-jet hypothesis. -/
theorem actual_retained_scaled_axial_budget
    {U : Uniform} {w : Wing} {m : ℝ} (c : TransitionCompletion U)
    (buf : CompletionBuffer U w m) (B b : ℝ) (bp : 0<b) :
    ∃ P≥(1:ℝ), ∃ A≥(1:ℝ),
      (∀ z∈tsupport buf.χ₁, FiniteJetBound 6 P Prod.fst z ∧ FiniteJetBound 6 P buf.χ₁ z) ∧
      |c.κ|≤P ∧
      ∀ {ρ : Radii} {F : Family} {φ : ℝ→ℝ} {r d : ℝ} {Sf : Plane→ℝ},
      U.valid → r∈Ioc 0 1 → (∀ x, |x|≤3*U.δ → φ x=x^2) →
      TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B c Sf →
      (∀ z, buf.χ₁ z≠0 → Sf z≤ -b) →
      ∀ z, FiniteJetBound 6 P Sf z ∧
        FiniteJetBound 6 A (fun u=>r^2*buf.χ₁ u*axisPartial (1,0) Sf u) z := by
  obtain ⟨P,P1,hκ,hB,inputs⟩ := retained_transverse_input_budget c buf (max 1 B)
  obtain ⟨A,A1,ha⟩ := retained_scaled_axial_budget_from_input_jets c.strip P b P1 bp
  have hi : boundedJointJet 6 (max 1 B) (fun _ : Plane => (0:ℝ)) := by
    refine ⟨contDiff_const,fun _ k _ => ?_⟩
    simp [le_max_iff]
  refine ⟨P,P1,A,A1,fun z hz => ⟨(inputs _ hi z hz).1,(inputs _ hi z hz).2.2.2.1⟩,hκ,?_⟩
  intro ρ F φ r d Sf valid hr curve ref neg z
  have hf : boundedJointJet 6 (max 1 B) Sf :=
    ⟨ref.joint.1,fun u k hk => (ref.joint.2 u k hk).trans (le_max_right ..)⟩
  exact ⟨⟨hf.1.contDiffAt,fun k hk => (hf.2 z k hk).trans hB⟩,
    ha valid hr curve ref le_rfl hκ buf neg (inputs _ hf) z⟩



/-- Extend a cutoff jet budget off its closed support where it is
locally zero. Coordinates need bounds only after masking. -/
theorem retained_cutoff_and_masked_axial_jet
    {χ : Plane → ℝ} {P : ℝ} (P1 : 1≤P)
    (onSupport : ∀ z∈tsupport χ, FiniteJetBound 6 P Prod.fst z ∧ FiniteJetBound 6 P χ z) :
    ∀ z, FiniteJetBound 6 P χ z ∧
      FiniteJetBound 6 ((2:ℝ)^6*P*P) (fun u=>χ u*u.1) z := by
  intro z
  have P0 := zero_le_one.trans P1
  by_cases h : z∈tsupport χ
  · obtain ⟨jx,jc⟩ := onSupport z h
    exact ⟨jc,by simpa only [max_eq_right P0] using jc.mul jx⟩
  · have hz : χ=ᶠ[𝓝 z] (0:Plane→ℝ) := notMem_tsupport_iff_eventuallyEq.mp h
    refine ⟨(FiniteJetBound.const (0:ℝ) (by simpa only [norm_zero] using P0) 6 z).congr_eventuallyEq hz.symm,
      (FiniteJetBound.const (0:ℝ) (by rw [norm_zero]; positivity) 6 z).congr_eventuallyEq ?_⟩
    filter_upwards [hz] with u hu
    simp [hu]

/-- Divide only the axial component by the radius-squared factor, not
the normal component. This explicit expression never divides by radius. -/
def normalizedTransverseAxial (w : Wing) (χ Sf : Plane→ℝ) (p : State) : ℝ :=
  w.sign*(1-χ p.1-χ p.1*Sf p.1-χ p.1*p.2)

/-- Exact product-coordinate identity for the retained field. -/
theorem completed_transverse_rate_factorization
    (w : Wing) (ν κ : ℝ) (χ Sf : Plane→ℝ) :
    completedTransverseRate w ν κ χ Sf = fun p =>
      ((ν*normalizedTransverseAxial w χ Sf p,0),-completedNormalDamping w ν κ χ Sf p.1*p.2) := by
  funext p
  unfold completedTransverseRate completedBaseSpeed completedGraphBase normalizedTransverseAxial
  congr 2; ring

/-- Uniform six-jets of the exact retained transverse field on every
fixed bounded normal strip. The normalized axial speed has the same
uniform estimate, so the actual horizontal speed retains its r² factor. -/
theorem actual_retained_transverse_field_uniform_jet
    {U : Uniform} {w : Wing} {m : ℝ} (c : TransitionCompletion U)
    (buf : CompletionBuffer U w m) (B b N : ℝ) (bp : 0<b) (N1 : 1≤N) :
    ∃ Q≥(1:ℝ),
      ∀ {ρ : Radii} {F : Family} {φ : ℝ→ℝ} {r d : ℝ} {Sf : Plane→ℝ},
      U.valid → r∈Ioc 0 1 → (∀ x, |x|≤3*U.δ → φ x=x^2) →
      TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B c Sf →
      (∀ z, buf.χ₁ z≠0 → Sf z≤ -b) →
      ∀ p : State, |p.2|≤N →
        FiniteJetBound 6 Q (normalizedTransverseAxial w buf.χ₁ Sf) p ∧
        FiniteJetBound 6 (r^2*Q) (fun q => (completedTransverseRate w (r^2) c.κ buf.χ₁ Sf q).1.1) p ∧
        FiniteJetBound 6 Q (completedTransverseRate w (r^2) c.κ buf.χ₁ Sf) p := by
  obtain ⟨P,P1,A,A1,hcut,hκ,hSf⟩ := actual_retained_scaled_axial_budget c buf B b bp
  let D : ℝ := 2^6
  let T : ℝ := P + A + D*P*P + 1
  let K : ℝ := T
  let J : ℝ := 1 + K + D*K*K + D*K*N
  let W : ℝ := P*(1+K) + 2*K + K
  let Q : ℝ := 1+J+D*W*N
  have P0 := zero_le_one.trans P1
  have A0 := zero_le_one.trans A1
  have N0 := zero_le_one.trans N1
  have D0 : 0≤D := by dsimp [D]; positivity
  have K0 : 0≤K := by dsimp [K,T]; positivity
  have J0 : 0≤J := by dsimp [J]; positivity
  have W0 : 0≤W := by dsimp [W]; positivity
  have Q1 : 1≤Q := by dsimp [Q]; linarith only [J0, show 0≤D*W*N by positivity]
  have JQ : J≤Q := by dsimp [Q]; linarith only [show 0≤D*W*N by positivity]
  have WQ : D*W*N≤Q := by dsimp [Q]; linarith only [J0]
  have pT : P≤T := by dsimp [T]; linarith only [A0,show 0≤D*P*P by positivity]
  have aT : A≤T := by dsimp [T]; linarith only [P0,show 0≤D*P*P by positivity]
  have mT : D*P*P≤T := by dsimp [T]; linarith only [P0,A0]
  refine ⟨Q,Q1,?_⟩
  intro ρ F φ r d Sf valid hr curve ref neg p hp
  let pr := ContinuousLinearMap.fst ℝ Plane ℝ
  let nr := ContinuousLinearMap.snd ℝ Plane ℝ
  have prN : ‖pr‖≤1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simp [pr, Prod.norm_def]
  have nrN : ‖nr‖≤1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simp [nr, Prod.norm_def]
  -- The projection can have a large value off the support. Its positive
  -- derivatives do not; postcomposition therefore requires no bound on p.1.
  have lift (f : Plane→ℝ) (jf : ∀ z, FiniteJetBound 6 T f z) :
      FiniteJetBound 6 K (fun q : State=>f q.1) p := by
    have hf : ContDiff ℝ 6 f := contDiff_iff_contDiffAt.mpr fun z => (jf z).regular
    refine ⟨hf.contDiffAt.comp p pr.contDiff.contDiffAt,?_⟩
    intro k hk
    change ‖iteratedFDeriv ℝ k (f ∘ pr) p‖ ≤ K
    rw [pr.iteratedFDeriv_comp_right hf p (by exact_mod_cast hk)]
    have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ k f (pr p)) (fun _ => pr)
    have pt : (∏ _ : Fin k, ‖pr‖)≤1 := by
      simpa using (pow_le_one₀ (norm_nonneg pr) prN : ‖pr‖^k≤1)
    exact (h.trans (mul_le_of_le_one_right (norm_nonneg _) pt)).trans ((jf p.1).bound k hk)
  have jn : FiniteJetBound 6 N (fun q : State=>q.2) p :=
    FiniteJetBound.linear nr (nrN.trans N1) (by simpa [nr,Real.norm_eq_abs] using hp) 6
  have cut := retained_cutoff_and_masked_axial_jet P1 hcut
  have refj := hSf valid hr curve ref neg
  have jc := lift _ fun z => (cut z).1.mono le_rfl pT
  have js := lift _ fun z => (refj z).1.mono le_rfl pT
  have ja := lift _ fun z => (refj z).2.mono le_rfl aT
  have jx := lift _ fun z => (cut z).2.mono le_rfl mT
  have sg : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have j0 := FiniteJetBound.const (1:ℝ) (show ‖(1:ℝ)‖≤1 by simp) 6 p
  have jbase : FiniteJetBound 6 J (normalizedTransverseAxial w buf.χ₁ Sf) p := by
    change FiniteJetBound 6 J (fun q : State => w.sign*(1-buf.χ₁ q.1-buf.χ₁ q.1*Sf q.1-buf.χ₁ q.1*q.2)) p
    simpa only [J, D, smul_eq_mul, sg, one_mul,
      max_eq_right K0, max_eq_right N0] using (((j0.sub jc).sub (jc.mul js)).sub (jc.mul jn)).smul w.sign
  have jkap := ((j0.sub jc).smul c.κ).mono le_rfl
    (mul_le_mul_of_nonneg_right hκ (by positivity : 0≤1+K))
  have jxx := jx.smul (2*w.sign)
  have jax := ja.smul w.sign
  have sj2 : |2*w.sign|=2 := by rw [abs_mul,sg]; norm_num
  have jd : FiniteJetBound 6 W (fun q : State=>completedNormalDamping w (r^2) c.κ buf.χ₁ Sf q.1) p := by
    have h : (fun q : State => c.κ • (1 - buf.χ₁ q.1) -
        (2 * w.sign) • (buf.χ₁ q.1 * q.1.1) -
        w.sign • (r ^ 2 * buf.χ₁ q.1 * axisPartial (1,0) Sf q.1)) =
        (fun q : State=>completedNormalDamping w (r^2) c.κ buf.χ₁ Sf q.1) := by
      funext q
      simp only [completedNormalDamping,smul_eq_mul]
      ring
    rw [← h]
    simpa only [sj2,sg,one_mul] using (jkap.sub jxx).sub jax
  have jrate : FiniteJetBound 6 (r^2*J) (fun q : State=>r^2*normalizedTransverseAxial w buf.χ₁ Sf q) p := by
    have h := jbase.smul (r^2)
    rw [abs_of_nonneg (sq_nonneg r)] at h
    exact h
  have jnorm : FiniteJetBound 6 (D*W*N) (fun q : State=>-completedNormalDamping w (r^2) c.κ buf.χ₁ Sf q.1*q.2) p := by
    simpa only [max_eq_right W0,max_eq_right N0] using jd.neg.mul jn
  have rJ : r^2*J≤Q := (mul_le_of_le_one_left J0 (pow_le_one₀ hr.1.le hr.2)).trans JQ
  rw [completed_transverse_rate_factorization]
  refine ⟨jbase.mono le_rfl JQ,jrate.mono le_rfl (mul_le_mul_of_nonneg_left JQ (sq_nonneg r)),?_⟩
  exact ((jrate.mono le_rfl rJ).prodMk
    (FiniteJetBound.const (0:ℝ) (by rw [norm_zero]; linarith) 6 p)).prodMk (jnorm.mono le_rfl WQ)
