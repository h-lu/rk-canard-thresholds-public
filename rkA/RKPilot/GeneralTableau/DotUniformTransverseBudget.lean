module
public import RKPilot.GeneralTableau.DotUniformAmbientFieldJets
import Mathlib.Tactic

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

/-- Uniform inverse-jet budget on the negative reference band. The
constant is fixed before the numerical tableau, radius and graph. -/
theorem reference_inverse_jet_budget (K M b : ℝ) (M1 : 1≤M) (bp : 0<b) :
    ∃ C≥(1:ℝ), ∀ {f : Plane→ℝ} {z}, f z ∈ Icc (-K) (-b) →
      FiniteJetBound 6 M f z → FiniteJetBound 6 C (fun u=> (f u)⁻¹) z := by
  obtain ⟨D,D1,invj⟩ := compact_finite_jet_bound (f:=fun u : ℝ=>u⁻¹)
    (K:=Icc (-K) (-b)) isCompact_Icc (fun u hu => (contDiffAt_id (x:=u)).inv (ne_of_lt
      (lt_of_le_of_lt hu.2 (neg_neg_of_pos bp)))) 6
  refine ⟨max 1 (((6:ℕ).factorial:ℝ)*D*M^6),le_max_left ..,?_⟩
  intro f z hz h
  exact ((invj (f z) hz).comp h M1).mono le_rfl (le_max_right ..)

/-- At the actual closed cutoff support the scaled weighted derivative
has a reciprocal formula with no division by the small radius parameter. -/
theorem retained_weighted_axial_no_small_denominator
    {ρ : Radii} {F : Family} {U : Uniform} {φ : ℝ→ℝ} {w : Wing}
    {r d B m b : ℝ} {c : TransitionCompletion U} {Sf : Plane→ℝ}
    (valid : U.valid) (rp : 0<r) (curve : ∀ x, |x|≤3*U.δ → φ x=x^2)
    (ref : TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B c Sf)
    (buf : CompletionBuffer U w m) (bp : 0<b)
    (neg : ∀ z, buf.χ₁ z≠0 → Sf z≤ -b) (z : Plane) (hz : z∈tsupport buf.χ₁) :
    let denom := fun u : Plane=>c.χ w u*Sf u
    let num := fun u : Plane=>w.sign*(1-c.χ w u)*c.κ*Sf u-
      c.χ w u*(u.1-r^2*u.2+2*u.1*Sf u)
    denom z ∈ Icc (-c.strip) (-b) ∧
      (fun u=>r^2*buf.χ₁ u*axisPartial (1,0) Sf u)
        =ᶠ[𝓝 z] fun u=>buf.χ₁ u*(num u*(denom u)⁻¹) := by
  dsimp only
  have cr := (c.cut w).smooth.continuous
  have sr := ref.joint.1.continuous
  have hin : closure (Function.support buf.χ₁) ⊆ {u | c.χ w u=1} ∩ {u | Sf u≤ -b} :=
    closure_minimal (fun u hu=>⟨(c.cut w).plateau _ (buf.support₁ u hu).1,neg u hu⟩)
      ((isClosed_eq cr continuous_const).inter (isClosed_le sr continuous_const))
  have ho : c.χ w z=1 := (hin hz).1
  have hn : Sf z≤-b := (hin hz).2
  refine ⟨?_,?_⟩
  · rw [ho,one_mul]
    exact ⟨(abs_le.mp (ref.strip z)).1,hn⟩
  have hS : Sf z≠0 := ne_of_lt (lt_of_le_of_lt hn (neg_neg_of_pos bp))
  have hC : c.χ w z≠0 := ho.trans_ne one_ne_zero
  filter_upwards [sr.continuousAt.eventually_ne hS,cr.continuousAt.eventually_ne hC] with u huS huC
  rw [← div_eq_mul_inv,← mul_div_assoc]
  apply (eq_div_iff (mul_ne_zero huC huS)).2
  have ass := canonical_tapered_reference_axial_formula valid rp curve ref huC
  cases w <;> simp only [Wing.sign] at ass ⊢
  · linear_combination buf.χ₁ u * ass
  · linear_combination -buf.χ₁ u * ass

/-- Once the polynomial operands have the given fixed jet budget, the
scaled axial damping term has a common six-jet bound, including on
the transition boundary and off support. Radius is quantified after
the resulting constant. -/
theorem retained_scaled_axial_uniform_jet (K M b : ℝ) (M1 : 1≤M) (bp : 0<b) :
    ∃ C≥(1:ℝ), ∀ {ρ : Radii} {F : Family} {U : Uniform} {φ : ℝ→ℝ} {w : Wing}
      {r d B m : ℝ} {c : TransitionCompletion U} {Sf : Plane→ℝ},
      U.valid → 0<r → (∀ x, |x|≤3*U.δ → φ x=x^2) →
      TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B c Sf → c.strip≤K →
      ∀ (buf : CompletionBuffer U w m),
        (∀ z, buf.χ₁ z≠0 → Sf z≤ -b) →
        (∀ z∈tsupport buf.χ₁,
          FiniteJetBound 6 M (fun u=>c.χ w u*Sf u) z ∧
          FiniteJetBound 6 M (fun u=>buf.χ₁ u*(w.sign*(1-c.χ w u)*c.κ*Sf u-
            c.χ w u*(u.1-r^2*u.2+2*u.1*Sf u))) z) →
        ∀ z, FiniteJetBound 6 C (fun u=>r^2*buf.χ₁ u*axisPartial (1,0) Sf u) z := by
  obtain ⟨D,D1,budget⟩ := reference_inverse_jet_budget K M b M1 bp
  let E := (2:ℝ)^6*max 0 M*max 0 D
  refine ⟨max 1 E,le_max_left ..,?_⟩
  intro ρ F U φ w r d B m c Sf valid rp curve ref cK buf neg operands z
  by_cases hz : z∈tsupport buf.χ₁
  · obtain ⟨hd,eq⟩ := retained_weighted_axial_no_small_denominator valid rp curve ref buf bp neg z hz
    have hd' : c.χ w z*Sf z ∈ Icc (-K) (-b) := ⟨(neg_le_neg cK).trans hd.1,hd.2⟩
    obtain ⟨den,num⟩ := operands z hz
    have eq' : (fun u=>buf.χ₁ u*(w.sign*(1-c.χ w u)*c.κ*Sf u-
        c.χ w u*(u.1-r^2*u.2+2*u.1*Sf u))*(c.χ w u*Sf u)⁻¹)
        =ᶠ[𝓝 z] fun u=>r^2*buf.χ₁ u*axisPartial (1,0) Sf u := by
      filter_upwards [eq] with u hu
      rw [hu, mul_assoc]
    have h := (num.mul (budget hd' den)).congr_eventuallyEq eq'
    exact h.mono le_rfl (le_max_right ..)
  · have hzero : buf.χ₁=ᶠ[𝓝 z] (0:Plane→ℝ) := notMem_tsupport_iff_eventuallyEq.mp hz
    apply (FiniteJetBound.const (0:ℝ)
      (show ‖(0:ℝ)‖≤max 1 E by simp [le_max_iff]) 6 z).congr_eventuallyEq
    filter_upwards [hzero] with u hu
    simp [hu]

/-- A single fixed budget on the input coordinates and cutoff/reference
functions controls both polynomial operands of the transverse quotient. -/
theorem transverse_polynomial_operands_jet {P ν κ σ : ℝ}
    {old cut Sf : Plane→ℝ} {z : Plane}
    (P1 : 1≤P) (hν : |ν|≤P) (hκ : |κ|≤P) (hσ : |σ|≤P)
    (jx : FiniteJetBound 6 P Prod.fst z) (jy : FiniteJetBound 6 P Prod.snd z)
    (jo : FiniteJetBound 6 P old z) (jc : FiniteJetBound 6 P cut z)
    (js : FiniteJetBound 6 P Sf z) :
    let C := (2:ℝ)^6
    let A := C*P*P
    let T := P+P*P+2*A
    let V := C*(P*(1+P)*P)*P+C*P*T
    let M := 1+A+C*P*V
    FiniteJetBound 6 M (fun u=>old u*Sf u) z ∧
    FiniteJetBound 6 M (fun u=>cut u*(σ*(1-old u)*κ*Sf u-old u*(u.1-ν*u.2+2*u.1*Sf u))) z := by
  let C : ℝ := 2^6
  let A := C*P*P
  let T := P+P*P+2*A
  let V := C*(P*(1+P)*P)*P+C*P*T
  have P0 : 0≤P := zero_le_one.trans P1
  have A0 : 0≤A := by unfold A C; positivity
  have T0 : 0≤T := by unfold T; positivity
  have V0 : 0≤V := by unfold V C; positivity
  have jm : FiniteJetBound 6 A (fun u=>u.1*Sf u) z := by
    simpa only [max_eq_right P0] using jx.mul js
  have jp : FiniteJetBound 6 (P*P) (fun u=>ν*u.2) z := by
    simpa only [smul_eq_mul] using (jy.smul ν).mono le_rfl (mul_le_mul_of_nonneg_right hν P0)
  have ja : FiniteJetBound 6 T (fun u=>u.1-ν*u.2+2*u.1*Sf u) z := by
    simpa only [(show |(2:ℝ)|=2 by norm_num),smul_eq_mul,mul_assoc] using (jx.sub jp).add (jm.smul 2)
  have jb := (FiniteJetBound.const (1:ℝ) (show ‖(1:ℝ)‖ ≤ 1 by simp) 6 z).sub jo
  have jbs := ((jb.smul σ).mono le_rfl (mul_le_mul_of_nonneg_right hσ (by positivity))).smul κ
  have jbs' : FiniteJetBound 6 (P*(1+P)*P) (fun u=>σ*(1-old u)*κ) z := by
    have h := jbs.mono le_rfl (show |κ| * (P*(1+P))≤P*(1+P)*P by
      calc _≤P*(P*(1+P)) := mul_le_mul_of_nonneg_right hκ (by positivity)
           _=_ := by ring)
    simpa only [smul_eq_mul,mul_comm κ] using h
  have jleft := jbs'.mul js
  have jright := jo.mul ja
  have jnum : FiniteJetBound 6 V (fun u=>σ*(1-old u)*κ*Sf u-old u*(u.1-ν*u.2+2*u.1*Sf u)) z := by
    simpa only [max_eq_right (show 0≤P*(1+P)*P by positivity),max_eq_right P0,max_eq_right T0]
      using jleft.sub jright
  refine ⟨?_,?_⟩
  · exact ((jo.mul js).mono le_rfl (by rw [max_eq_right P0]; change A≤1+A+C*P*V; linarith only [show 0≤C*P*V by unfold C; positivity]))
  · exact ((jc.mul jnum).mono le_rfl (by
      rw [max_eq_right P0,max_eq_right V0]; change C*P*V≤1+A+C*P*V; linarith only [A0]))

/-- On the original normalized radius window, the retained weighted term
has a uniform six-jet budget from the input cutoff and reference jets.
No derivative assumption on the axial reference term itself is needed. -/
theorem retained_scaled_axial_budget_from_input_jets (K P b : ℝ) (P1 : 1≤P) (bp : 0<b) :
    ∃ C≥(1:ℝ), ∀ {ρ : Radii} {F : Family} {U : Uniform} {φ : ℝ→ℝ} {w : Wing}
      {r d B m : ℝ} {c : TransitionCompletion U} {Sf : Plane→ℝ},
      U.valid → r∈Ioc 0 1 → (∀ x, |x|≤3*U.δ → φ x=x^2) →
      TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B c Sf → c.strip≤K → |c.κ|≤P →
      ∀ (buf : CompletionBuffer U w m),
        (∀ z, buf.χ₁ z≠0 → Sf z≤ -b) →
        (∀ z∈tsupport buf.χ₁,
          FiniteJetBound 6 P Prod.fst z ∧ FiniteJetBound 6 P Prod.snd z ∧
          FiniteJetBound 6 P (c.χ w) z ∧ FiniteJetBound 6 P buf.χ₁ z ∧ FiniteJetBound 6 P Sf z) →
        ∀ z, FiniteJetBound 6 C (fun u=>r^2*buf.χ₁ u*axisPartial (1,0) Sf u) z := by
  let D : ℝ := 2^6
  let A := D*P*P
  let T := P+P*P+2*A
  let V := D*(P*(1+P)*P)*P+D*P*T
  let M := 1+A+D*P*V
  have P0 : 0≤P := zero_le_one.trans P1
  have M1 : 1≤M := by
    unfold M V T A D
    exact le_add_of_nonneg_right (by positivity) |>.trans
      (le_add_of_nonneg_right (by positivity))
  obtain ⟨Q,Q1,budget⟩ := retained_scaled_axial_uniform_jet K M b M1 bp
  refine ⟨Q,Q1,?_⟩
  intro ρ F U φ w r d B m c Sf valid hr curve ref cK κP buf neg jets
  have absorbr : |r^2|≤P := by
    rw [abs_of_nonneg (sq_nonneg r)]
    exact (pow_le_one₀ hr.1.le hr.2).trans P1
  have sign : |w.sign|≤P := by simpa [show |w.sign|=1 by cases w <;> norm_num [Wing.sign]] using P1
  apply budget valid hr.1 curve ref cK buf neg
  intro z hz
  obtain ⟨fx,fy,jo,jc,js⟩ := jets z hz
  exact transverse_polynomial_operands_jet P1 absorbr κP sign fx fy jo jc js
