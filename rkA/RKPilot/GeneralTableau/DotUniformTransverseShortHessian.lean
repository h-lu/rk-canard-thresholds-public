module
public import RKPilot.GeneralTableau.DotUniformTransverseField
import all RKPilot.GeneralTableau.MatchedCommonAmbientFlow
import Mathlib.Tactic

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1500000

private theorem fderiv_twice_lipschitz_on_jet
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E→F} {S : Set E} {Q : ℝ} (reg : ContDiff ℝ 3 f) (conv : Convex ℝ S)
    (jet : ∀ p∈S, FiniteJetBound 6 Q f p) {x y : E} (xs : x∈S) (ys : y∈S) :
    ‖fderiv ℝ (fderiv ℝ f) y-fderiv ℝ (fderiv ℝ f) x‖≤Q*‖y-x‖ := by
  have dr : ContDiff ℝ 2 (fderiv ℝ f) := reg.fderiv_right (by decide)
  have ddr : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) := dr.fderiv_right (by decide)
  refine conv.norm_image_sub_le_of_norm_fderiv_le
    (fun u _=>ddr.differentiable (by decide) u) (fun u us=>?_) xs ys
  rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
  exact (jet u us).bound 3 (by decide)

/-- On a convex state strip, the derivative budget of a field and of
its axial component gives a short-time Hessian comparison. The
horizontal displacement, as a function of initial state, preserves a
separate coefficient coming from the axial field scale. -/
theorem short_transverse_bound_and_hessian
    {G : State→State} {g : State→ℝ→State} {O S : Set State}
    {h Q M : ℝ} (hp : 0<h) (Q1 : 1≤Q) (M0 : 0≤M) (small : 12*h*Q≤1)
    (op : IsOpen O) (conv : Convex ℝ S) (reg : ContDiff ℝ 3 G)
    (jet : ∀ p∈S, FiniteJetBound 6 Q G p)
    (axial : ∀ p∈S, FiniteJetBound 6 M (fun q=> (G q).1.1) p)
    (initial : ∀ p∈O, g p 0=p)
    (rate : ∀ p∈O, ∀ t∈Icc (-h) h, HasDerivAt (g p) (G (g p t)) t)
    (stay : ∀ p∈O, ∀ t∈Icc (-h) h, g p t∈S) :
    (∀ p∈O, ContDiffAt ℝ 2 (fun u=>g u h) p) ∧
    ∀ p∈O, ∀ q∈O,
      ‖fderiv ℝ (fun u=>g u h) p-fderiv ℝ (fun u=>g u h) q‖≤8*h*Q*‖p-q‖ ∧
      ‖iteratedFDeriv ℝ 2 (fun u=>g u h) p-iteratedFDeriv ℝ 2 (fun u=>g u h) q‖≤240*h*Q*‖p-q‖ ∧
      ∀ t∈Icc (-h) h,
        |((g p t).1.1-p.1.1)-((g q t).1.1-q.1.1)|≤2*|t| *M*‖p-q‖ := by
  have Q0 := zero_le_one.trans Q1
  have Qs : h*Q≤1/2 := by linarith only [small]
  have fd (p : State) (ps : p∈S) : ‖fderiv ℝ G p‖≤Q := by
    rw [←norm_iteratedFDeriv_one]; exact (jet p ps).bound 1 (by decide)
  have dd (p : State) (ps : p∈S) : ‖fderiv ℝ (fderiv ℝ G) p‖≤Q := by
    rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]; exact (jet p ps).bound 2 (by decide)
  have dr : ContDiff ℝ 2 (fderiv ℝ G) := reg.fderiv_right (by decide)
  have lip (p : State) (ps : p∈O) (q : State) (qs : q∈O) (t : ℝ) (ht : t∈Icc (-h) h) :
      ‖g p t-g q t‖≤2*‖p-q‖ := by
    have b := short_path_absorb (f:=fun s=>g p s-g q s) (A:=0) hp le_rfl Q0 Qs
      (fun s hs=>((rate p ps s hs).sub (rate q qs s hs)).hasDerivWithinAt)
      (fun s hs=>by
        rw [zero_add]
        exact conv.norm_image_sub_le_of_norm_fderiv_le
          (fun u _=>reg.differentiable (by decide) u) fd (stay q qs s hs) (stay p ps s hs)) t ht
    simpa only [initial p ps,initial q qs,mul_zero,add_zero] using b
  obtain ⟨R,L⟩ := actual_short_time_hessian_variation hp Q1 small op reg initial rate
    (fun p ps t ht=>fd _ (stay p ps t ht)) (fun p ps t ht=>dd _ (stay p ps t ht))
    (fun p ps q qs t ht=>conv.norm_image_sub_le_of_norm_fderiv_le
      (fun u _=>dr.differentiable (by decide) u) dd (stay q qs t ht) (stay p ps t ht))
    (fun p ps q qs t ht=>fderiv_twice_lipschitz_on_jet reg conv jet (stay q qs t ht) (stay p ps t ht)) lip
  refine ⟨R,fun p ps q qs=>⟨(L p ps q qs).1,(L p ps q qs).2,?_⟩⟩
  intro t ht
  let a := fun s : ℝ=>((g p s).1.1-p.1.1)-((g q s).1.1-q.1.1)
  let v := fun s : ℝ=>(G (g p s)).1.1-(G (g q s)).1.1
  have a0 : a 0=0 := by simp [a,initial p ps,initial q qs]
  have ad : ∀ s∈Icc (-h) h, HasDerivWithinAt a (v s) (Icc (-h) h) s := by
    intro s hs
    have h₁ : HasDerivAt (fun u=>(g p u).1.1) (G (g p s)).1.1 s := by
      simpa using (rate p ps s hs).hasFDerivAt.fst.fst.hasDerivAt
    have h₂ : HasDerivAt (fun u=>(g q u).1.1) (G (g q s)).1.1 s := by
      simpa using (rate q qs s hs).hasFDerivAt.fst.fst.hasDerivAt
    exact ((h₁.sub_const _).sub (h₂.sub_const _)).hasDerivWithinAt
  have vb : ∀ s∈Icc (-h) h, ‖v s‖≤2*M*‖p-q‖ := by
    intro s hs
    have L' := conv.norm_image_sub_le_of_norm_fderiv_le
      (fun u us=>(axial u us).regular.differentiableAt (by decide))
      (fun u us=>by rw [←norm_iteratedFDeriv_one]; exact (axial u us).bound 1 (by decide))
      (stay q qs s hs) (stay p ps s hs)
    change ‖(G (g p s)).1.1-(G (g q s)).1.1‖≤_
    exact (L'.trans (mul_le_mul_of_nonneg_left (lip p ps q qs s hs) M0)).trans_eq (by ring)
  have zero : (0:ℝ)∈Icc (-h) h := ⟨by linarith,hp.le⟩
  have e := (convex_Icc (-h) h).norm_image_sub_le_of_norm_hasDerivWithin_le ad vb zero ht
  rw [a0,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at e
  exact e.trans_eq (by ring)

/-- Actual retained state paths have radius-uniform Hessian variation
and radius-scaled horizontal increment differences for a uniform
short time, as long as they stay in the bounded normal room. -/
theorem actual_retained_transverse_short_hessian
    {U : Uniform} {w : Wing} {m : ℝ} (c : TransitionCompletion U)
    (buf : CompletionBuffer U w m) (B b N : ℝ) (bp : 0<b) (N1 : 1≤N) :
    ∃ Q≥(1:ℝ),
      ∀ {ρ : Radii} {F : Family} {φ : ℝ→ℝ} {r d : ℝ} {Sf : Plane→ℝ},
      U.valid → r∈Ioc 0 1 → (∀ x, |x|≤3*U.δ → φ x=x^2) →
      TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B c Sf →
      (∀ z, buf.χ₁ z≠0 → Sf z≤ -b) →
      ∀ {O : Set State} {h : ℝ} {g : State→ℝ→State},
      0<h → 12*h*Q≤1 → IsOpen O →
      (∀ p∈O, g p 0=p) →
      (∀ p∈O, ∀ t∈Icc (-h) h, HasDerivAt (g p)
        (completedTransverseRate w (r^2) c.κ buf.χ₁ Sf (g p t)) t) →
      (∀ p∈O, ∀ t∈Icc (-h) h, |(g p t).2|≤N) →
      (∀ p∈O, ContDiffAt ℝ 2 (fun u=>g u h) p) ∧
      ∀ p∈O, ∀ q∈O,
        ‖fderiv ℝ (fun u=>g u h) p-fderiv ℝ (fun u=>g u h) q‖≤8*h*Q*‖p-q‖ ∧
        ‖iteratedFDeriv ℝ 2 (fun u=>g u h) p-iteratedFDeriv ℝ 2 (fun u=>g u h) q‖≤240*h*Q*‖p-q‖ ∧
        ∀ t∈Icc (-h) h,
          |((g p t).1.1-p.1.1)-((g q t).1.1-q.1.1)|≤2*|t| *(r^2*Q)*‖p-q‖ := by
  obtain ⟨Q,Q1,hQ⟩ := actual_retained_transverse_field_uniform_jet c buf B b N bp N1
  refine ⟨Q,Q1,?_⟩
  intro ρ F φ r d Sf valid hr curve ref neg O h g hp small op initial rate stay
  let S : Set State := univ ×ˢ Icc (-N) N
  have cv : Convex ℝ S := (convex_univ : Convex ℝ (univ : Set Plane)).prod (convex_Icc ..)
  have reg := actual_retained_transverse_rate_c6 valid hr.1 curve ref buf bp neg
  have j := hQ valid hr curve ref neg
  exact short_transverse_bound_and_hessian hp Q1 (by positivity) small op cv (reg.of_le (by decide))
    (fun p ps=>(j p (abs_le.mpr ps.2)).2.2) (fun p ps=>(j p (abs_le.mpr ps.2)).2.1)
    initial rate (fun p ps t ht=>⟨mem_univ _,abs_le.mp (stay p ps t ht)⟩)


/-- Transfer the bound to the original ambient time paths: initial
states are lifted by the same retained reference graph, and the
vertical output is read in the exact transverse coordinate. -/
theorem actual_ambient_path_transverse_short_hessian
    {U : Uniform} {w : Wing} {m : ℝ} (c : TransitionCompletion U)
    (buf : CompletionBuffer U w m) (B b N : ℝ) (bp : 0<b) (N1 : 1≤N) :
    ∃ Q≥(1:ℝ),
      ∀ {ρ : Radii} {F : Family} {φ : ℝ→ℝ} {r d : ℝ} {Sf : Plane→ℝ},
      U.valid → r∈Ioc 0 1 → (∀ x, |x|≤3*U.δ → φ x=x^2) →
      TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B c Sf →
      (∀ z, buf.χ₁ z≠0 → Sf z≤ -b) →
      ∀ {O : Set State} {h : ℝ} {g : State→ℝ→State},
      0<h → 12*h*Q≤1 → IsOpen O →
      (∀ p∈O, g p 0=(p.1,p.2+Sf p.1)) →
      (∀ p∈O, ∀ t∈Icc (-h) h, HasDerivAt (g p)
        (dividedAmbientRate w (r^2) c.κ buf.χ₁ Sf (g p t)) t) →
      (∀ p∈O, ∀ t∈Icc (-h) h, |(g p t).2-Sf (g p t).1|≤N) →
      let q := fun p t=>((g p t).1,(g p t).2-Sf (g p t).1)
      (∀ p∈O, ContDiffAt ℝ 2 (fun u=>q u h) p) ∧
      ∀ p∈O, ∀ v∈O,
        ‖fderiv ℝ (fun u=>q u h) p-fderiv ℝ (fun u=>q u h) v‖≤8*h*Q*‖p-v‖ ∧
        ‖iteratedFDeriv ℝ 2 (fun u=>q u h) p-iteratedFDeriv ℝ 2 (fun u=>q u h) v‖≤240*h*Q*‖p-v‖ ∧
        ∀ t∈Icc (-h) h,
          |((g p t).1.1-p.1.1)-((g v t).1.1-v.1.1)|≤2*|t| *(r^2*Q)*‖p-v‖ := by
  obtain ⟨Q,Q1,law⟩ := actual_retained_transverse_short_hessian c buf B b N bp N1
  refine ⟨Q,Q1,?_⟩
  intro ρ F φ r d Sf valid hr curve ref neg O h g hp small op ini rate stay
  dsimp only
  have tang : ∀ u, buf.χ₁ u≠0 →
       u.1-r^2*u.2+2*u.1*Sf u+r^2*Sf u*axisPartial (1,0) Sf u=0 := by
    intro u hu
    have old : c.χ w u=1 := (c.cut w).plateau u (buf.support₁ u hu).1
    have nz : c.χ w u≠0 := old.trans_ne one_ne_zero
    have eq := canonical_tapered_reference_axial_formula valid hr.1 curve ref nz
    rw [old] at eq
    cases w <;> simp only [Wing.sign] at eq ⊢
    · linear_combination eq
    · linear_combination -eq
  apply law valid hr curve ref neg hp small op
  · intro p ps
    rw [ini p ps]
    simp
  · intro p ps t ht
    exact completed_transverse_path tang (ref.joint.1.differentiable (by decide) _) (rate p ps t ht)
  · exact stay
