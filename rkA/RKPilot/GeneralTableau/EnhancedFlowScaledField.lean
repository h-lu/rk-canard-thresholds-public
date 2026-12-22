module
public import RKPilot.GeneralTableau.SharpLocalField
public import RKPilot.GeneralTableau.AdmissionHigherJet
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import all RKPilot.GeneralTableau.Field
import all RKPilot.GeneralTableau.BaseField
import all RKPilot.GeneralTableau.FlowWeightedField

/-! Uniform `C^8` / `C^7` bounds for the rescaled central vector field
`(f̃_J, g̃_J)`, its smoothly floored slope `Ψ̃_r`, and the Euler step map
(Part 2a of `enhanced` selection), completely independent of `J ∈ G`,
`w : Wing`, and `r ∈ (0, R_field]`. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.EnhancedFlow
open Set Filter Metric Physical ReferenceJets FlowLimit CoupledTransport.SelectedWing
  NumericRoot NumericRoot.Sharp
open scoped ContDiff Topology Nat
noncomputable section

section FiniteJets

/-- Finite-order `C^n` jet bound at `x`, supporting composition of non-analytic
smooth cutoff/floor functions (`ContDiff ℝ ∞` / `ContDiffAt ℝ (↑n)`). -/
structure FiniteJetBound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (C : ℝ) (f : E → F) (x : E) : Prop where
  regular : ContDiffAt ℝ (↑n) f x
  bound : ∀ k ≤ n, ‖iteratedFDeriv ℝ k f x‖ ≤ C

namespace FiniteJetBound

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n m : ℕ} {C D : ℝ} {f : E → F} {g : F → Y} {x : E}

theorem of_jetBound (jf : JetBound (𝕜 := ℝ) n C f x) : FiniteJetBound n C f x :=
  ⟨jf.regular.of_le (by simp), jf.bound⟩

theorem value (jf : FiniteJetBound n C f x) : ‖f x‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_zero] using jf.bound 0 (Nat.zero_le _)

theorem mono (jf : FiniteJetBound n C f x) (hm : m ≤ n) (hD : C ≤ D) :
    FiniteJetBound m D f x :=
  ⟨jf.regular.of_le (by exact_mod_cast hm), fun k hk => (jf.bound k (hk.trans hm)).trans hD⟩

theorem linear (A : E →L[ℝ] F) (hA : ‖A‖ ≤ C) (hx : ‖A x‖ ≤ C) (n : ℕ) :
    FiniteJetBound n C A x := by
  refine ⟨A.contDiff.contDiffAt, ?_⟩
  intro k _
  rcases k with _ | k
  · simpa only [norm_iteratedFDeriv_zero] using hx
  rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ A = fun _ => A by funext y; exact A.fderiv]
  by_cases hk : k = 0
  · subst hk
    simpa only [norm_iteratedFDeriv_zero] using hA
  · rw [iteratedFDeriv_const_of_ne hk, Pi.zero_apply, norm_zero]
    exact (norm_nonneg _).trans hA

theorem prodMk {g : E → Y} (jf : FiniteJetBound n C f x) (jg : FiniteJetBound n C g x) :
    FiniteJetBound n C (fun s => (f s, g s)) x := by
  refine ⟨jf.regular.prodMk jg.regular, ?_⟩
  intro k hk
  rw [iteratedFDeriv_prodMk jf.regular jg.regular (by exact_mod_cast hk),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le (jf.bound k hk) (jg.bound k hk)

theorem comp (jg : FiniteJetBound n C g (f x)) (jf : FiniteJetBound n D f x) (hD : 1 ≤ D) :
    FiniteJetBound n ((n.factorial : ℝ) * C * D ^ n) (g ∘ f) x := by
  have hC : 0 ≤ C := (norm_nonneg _).trans jg.value
  let t := {y | ContDiffAt ℝ (↑n) g y}
  have top : IsOpen t := isOpen_iff_mem_nhds.mpr fun y hy => hy.eventually (by simp)
  let s := {y | ContDiffAt ℝ (↑n) f y ∧ f y ∈ t}
  have sop : IsOpen s := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact (hy.1.eventually (by simp)).and
      ((hy.1.continuousAt).tendsto.eventually (top.mem_nhds hy.2))
  have hx : x ∈ s := ⟨jf.regular, jg.regular⟩
  have hs : ContDiffOn ℝ (↑n) f s := fun y hy => hy.1.contDiffWithinAt
  have ht : ContDiffOn ℝ (↑n) g t := fun y hy => hy.contDiffWithinAt
  refine ⟨jg.regular.comp x jf.regular, ?_⟩
  intro k hk
  have est := norm_iteratedFDerivWithin_comp_le (n := k) (ht.of_le (by exact_mod_cast hk))
    (hs.of_le (by exact_mod_cast hk)) le_rfl top.uniqueDiffOn sop.uniqueDiffOn
    (show MapsTo f s t from fun y hy => hy.2) hx
    (C := C) (D := D)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen _ top hx.2]
      exact jg.bound i (hi.trans hk))
    (fun i ip hi => by
      rw [iteratedFDerivWithin_of_isOpen _ sop hx]
      exact (jf.bound i (hi.trans hk)).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ hD ip : D ≤ D ^ i))
  rw [iteratedFDerivWithin_of_isOpen _ sop hx] at est
  exact est.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) hC)
    (pow_le_pow_right₀ hD hk) (by positivity) (by positivity))

end FiniteJetBound

/-- Uniform finite-order jet bound for a `C^∞` function on a compact set. -/
theorem compact_finite_jet_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {K : Set E} (hK : IsCompact K)
    (reg : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ x ∈ K, FiniteJetBound n C f x := by
  induction n with
  | zero =>
    obtain ⟨M, hM⟩ := hK.bddAbove_image (f := fun x => ‖f x‖)
      (fun x hx => (reg x hx).continuousAt.norm.continuousWithinAt)
    refine ⟨max 1 M, le_max_left .., fun x hx => ⟨(reg x hx).of_le (by simp), ?_⟩⟩
    intro k hk
    have eq : k = 0 := by omega
    rw [eq, norm_iteratedFDeriv_zero]
    exact (hM (mem_image_of_mem _ hx)).trans (le_max_right ..)
  | succ n ih =>
    obtain ⟨C, c1, old⟩ := ih
    obtain ⟨M, hM⟩ := hK.bddAbove_image (f := fun x => ‖iteratedFDeriv ℝ (n + 1) f x‖)
      (fun x hx => ((reg x hx).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt)
    refine ⟨max C M, c1.trans (le_max_left ..), fun x hx => ⟨(reg x hx).of_le (by simp), ?_⟩⟩
    intro k hk
    by_cases kn : k ≤ n
    · exact ((old x hx).bound k kn).trans (le_max_left ..)
    · have eq : k = n + 1 := by omega
      subst k
      exact (hM (mem_image_of_mem _ hx)).trans (le_max_right ..)

end FiniteJets

section RescaledCentralField

abbrev C3 := Fin 3 → ℂ
abbrev RealArg := Plane × ℝ

def insertArg : RealArg →L[ℝ] C3 :=
  ContinuousLinearMap.pi ![
    Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.fst ℝ Plane ℝ)),
    Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.fst ℝ Plane ℝ)),
    Complex.ofRealCLM.comp (.snd ℝ Plane ℝ)]

theorem insertArg_apply (p : RealArg) :
    insertArg p = ![(p.1.1 : ℂ), (p.1.2 : ℂ), (p.2 : ℂ)] := by
  ext i
  fin_cases i <;> rfl

theorem insertArg_bound (p : RealArg) : ‖insertArg p‖ ≤ ‖p‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg p)).2
  intro i
  rw [insertArg_apply]
  fin_cases i
  · simpa using (norm_fst_le p.1).trans (norm_fst_le p)
  · simpa using (norm_snd_le p.1).trans (norm_fst_le p)
  · simpa using norm_snd_le p

def complexScaledCoords (w : Wing) (r : ℝ) (u : C3) : C4 :=
  ![((outward w * r : ℝ) : ℂ) * u 0, ((r^2 : ℝ) : ℂ) * u 1, ((r^2 : ℝ) : ℂ), ((r^2 : ℝ) : ℂ) * u 2]

/-- Divided polynomial + holomorphic-remainder representation of `scaledRates`.
Every `1/r` and `1/r^2` factor cancels identically against the parabolic weight
at `x = ς r z, y = r^2 w, ε = r^2, λ = r^2 L`. -/
def complexScaledRates {ρ : Radii} (J : Data ρ) (w : Wing) (r : ℝ) (u : C3) : ℂ × ℂ :=
  let a := J.1
  let z := u 0
  let y := u 1
  let L := u 2
  let ς : ℂ := ((outward w : ℝ) : ℂ)
  let rc : ℂ := (r : ℂ)
  let ζ := complexScaledCoords w r u
  (z^2 - y + ς * rc * ((a 0 : ℂ) * z^3 + (a 1 : ℂ) * z * y + (a 2 : ℂ) * z + (a 3 : ℂ) * z * L)
      + extend J.2.1 ζ / rc^2,
   z + ς * rc * (-L + (a 4 : ℂ) * z^2 + (a 5 : ℂ) * y + (a 6 : ℂ))
      + ς * extend J.2.2 ζ / rc)

theorem scaledRates_real_repr {ρ : Radii} (J : Data ρ) (w : Wing) {r : ℝ} (rp : 0 < r)
    (p : RealArg) :
    realRead (complexScaledRates J w r (insertArg p)) = NumericRoot.scaledRates J w r p.2 p.1 := by
  have ec : complexScaledCoords w r (insertArg p) =
      coords (physicalChart w r p.1) (r^2) (r^2 * p.2) := by
    ext i
    fin_cases i <;> simp [complexScaledCoords, insertArg_apply, coords, physicalChart_apply]
    ring
  let X := physicalChart w r p.1
  let ζ := coords X (r^2) (r^2 * p.2)
  have eh : X.1 = outward w * (r * p.1.1) := congrArg Prod.fst (physicalChart_apply ..)
  have ev : X.2 = r^2 * p.1.2 := congrArg Prod.snd (physicalChart_apply ..)
  have hz : insertArg p 0 = (p.1.1 : ℂ) := by simp [insertArg_apply]
  have hy : insertArg p 1 = (p.1.2 : ℂ) := by simp [insertArg_apply]
  have hL : insertArg p 2 = (p.2 : ℂ) := by simp [insertArg_apply]
  have hr2 : ((r : ℂ) ^ 2) = ((r^2 : ℝ) : ℂ) := by push_cast; rfl
  rw [NumericRoot.scaledRates, rateRead_apply, scaledState_apply, physicalRates, complexScaledRates]
  dsimp only [realRead, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply]
  simp only [hz, hy, hL]
  rw [ec]
  have hc1 : ((((p.1.1 : ℂ)^2 - (p.1.2 : ℂ) + ((outward w : ℝ) : ℂ) * (r : ℂ) *
      ((J.1 0 : ℂ) * (p.1.1 : ℂ)^3 + (J.1 1 : ℂ) * (p.1.1 : ℂ) * (p.1.2 : ℂ) +
       (J.1 2 : ℂ) * (p.1.1 : ℂ) + (J.1 3 : ℂ) * (p.1.1 : ℂ) * (p.2 : ℂ)) +
      extend J.2.1 ζ / (r : ℂ)^2)).re) =
      (parts J (r^2) (r^2 * p.2) X).1 / r^2 := by
    have he1 : ((p.1.1 : ℂ)^2 - (p.1.2 : ℂ) + ((outward w : ℝ) : ℂ) * (r : ℂ) *
        ((J.1 0 : ℂ) * (p.1.1 : ℂ)^3 + (J.1 1 : ℂ) * (p.1.1 : ℂ) * (p.1.2 : ℂ) +
         (J.1 2 : ℂ) * (p.1.1 : ℂ) + (J.1 3 : ℂ) * (p.1.1 : ℂ) * (p.2 : ℂ))).re =
        p.1.1^2 - p.1.2 + outward w * r * (J.1 0 * p.1.1^3 + J.1 1 * p.1.1 * p.1.2 +
          J.1 2 * p.1.1 + J.1 3 * p.1.1 * p.2) := by
      norm_cast
    rw [Complex.add_re, hr2, Complex.div_ofReal_re, he1]
    change _ = (X.1^2 - X.2 + J.1 0 * X.1^3 + J.1 1 * X.1 * X.2 + J.1 2 * X.1 * r^2 +
      J.1 3 * X.1 * (r^2 * p.2) + (extend J.2.1 ζ).re) / r^2
    rw [eh, ev]
    cases w <;> simp [outward] <;> field_simp [rp.ne'] <;> ring
  have hc2 : ((((p.1.1 : ℂ) + ((outward w : ℝ) : ℂ) * (r : ℂ) *
      (-(p.2 : ℂ) + (J.1 4 : ℂ) * (p.1.1 : ℂ)^2 + (J.1 5 : ℂ) * (p.1.2 : ℂ) + (J.1 6 : ℂ)) +
      ((outward w : ℝ) : ℂ) * extend J.2.2 ζ / (r : ℂ))).re) =
      outward w * (parts J (r^2) (r^2 * p.2) X).2 / r := by
    have he2 : ((p.1.1 : ℂ) + ((outward w : ℝ) : ℂ) * (r : ℂ) *
        (-(p.2 : ℂ) + (J.1 4 : ℂ) * (p.1.1 : ℂ)^2 + (J.1 5 : ℂ) * (p.1.2 : ℂ) + (J.1 6 : ℂ))).re =
        p.1.1 + outward w * r * (-p.2 + J.1 4 * p.1.1^2 + J.1 5 * p.1.2 + J.1 6) := by
      norm_cast
    rw [Complex.add_re, Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, he2]
    change _ = outward w * (X.1 - r^2 * p.2 + J.1 4 * X.1^2 + J.1 5 * X.2 + J.1 6 * r^2 +
      (extend J.2.2 ζ).re) / r
    rw [eh, ev]
    cases w <;> simp [outward] <;> field_simp [rp.ne'] <;> ring
  exact Prod.ext hc1 hc2

private theorem cauchy_c3_jets {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ι → C3 → E} {A : Set ι} {a M : ℝ}
    (reg : ∀ i ∈ A, ∀ u : C3, ‖u‖ ≤ a → ContDiffAt ℂ ω (f i) u)
    (size : ∀ i ∈ A, ∀ u : C3, ‖u‖ ≤ a → ‖f i u‖ ≤ M) (n : ℕ)
    {b : ℝ} (bp : 0 < b) (ba : b < a) :
    ∃ C ≥ (1 : ℝ), ∀ i ∈ A, ∀ u : C3, ‖u‖ ≤ b → JetBound (𝕜 := ℂ) n C (f i) u := by
  induction n generalizing b with
  | zero =>
    refine ⟨max 1 M, le_max_left .., fun i hi u hu => ⟨reg i hi u (hu.trans ba.le), ?_⟩⟩
    intro k hk
    have eq : k = 0 := by omega
    rw [eq, norm_iteratedFDeriv_zero]
    exact (size i hi u (hu.trans ba.le)).trans (le_max_right ..)
  | succ n ih =>
    let e := (a - b) / 2
    have ep : 0 < e := by dsimp [e]; linarith
    obtain ⟨C, c1, old⟩ := ih (b := b + e) (by linarith) (by dsimp [e]; linarith)
    refine ⟨max C (2 * C / e), c1.trans (le_max_left ..), fun i hi u hu =>
      ⟨reg i hi u (hu.trans ba.le), ?_⟩⟩
    intro k hk
    by_cases hn : k ≤ n
    · exact ((old i hi u (hu.trans (by linarith))).bound k hn).trans (le_max_left ..)
    · have eq : k = n + 1 := by omega
      rw [eq, ← norm_fderiv_iteratedFDeriv]
      apply le_trans _ (le_max_right C (2 * C / e))
      have inside {v : C3} (hv : v ∈ ball u e) : ‖v‖ ≤ b + e := by
        rw [mem_ball, dist_eq_norm] at hv
        linarith only [norm_le_norm_sub_add v u, hv, hu]
      apply Complex.norm_fderiv_le_div_of_mapsTo_ball
        (fun v hv => ((reg i hi v ((inside hv).trans (by dsimp [e]; linarith))).differentiableAt_iteratedFDeriv
          (by simp)).differentiableWithinAt) _ ep
      intro v hv
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le ..).trans (by
        linarith only [(old i hi v (inside hv)).bound n le_rfl,
          (old i hi u (hu.trans (by linarith only [ep]))).bound n le_rfl])

/-- Uniform `(r, J, w)`-independent `C^8` bounds for the rescaled central field
`(f̃_J, g̃_J)` on `‖p‖ ≤ P + 1` for `r ∈ (0, R_field]`. -/
theorem uniform_scaled_rates_jets {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) {P : ℝ} (P1 : 1 ≤ P) :
    ∃ R_field > (0 : ℝ), ∃ M_F ≥ (1 : ℝ), R_field ≤ 1 ∧
      ∀ J ∈ G, ∀ w : Wing, ∀ r ∈ Ioc (0 : ℝ) R_field, ∀ p : RealArg, ‖p‖ ≤ P + 1 →
        JetBound (𝕜 := ℝ) 8 M_F (fun q : RealArg => NumericRoot.scaledRates J w r q.2 q.1) p := by
  obtain ⟨a, ap, a1, inc⟩ := complex_box hΩ
  obtain ⟨N, N1, bd⟩ := uniform_data_norm hn
  have inc' : closedBall (0 : C4) a ⊆ disc ρ := fun z hz i =>
    (inc (closedBall_subset_closedBall (by linarith only [ap] : a ≤ 4 * a) hz) i).trans (hΩ i).2
  let P2 := P + 2
  have P2_1 : 1 ≤ P2 := by dsimp [P2]; linarith
  let R_field := min 1 (a / (2 * P2))
  have Rp : 0 < R_field := lt_min zero_lt_one (by positivity)
  have R1 : R_field ≤ 1 := min_le_left ..
  have N0 : 0 ≤ N := zero_le_one.trans N1
  let M0 := max (P2^2 + P2 + N * (P2^3 + P2^2 + P2 + P2^2) + N / a^4 * P2^4)
    (P2 + P2 + N * (P2^2 + P2 + 1) + N / a^3 * P2^3)
  let A : Set (Data ρ × Wing × ℝ) := G ×ˢ (univ ×ˢ Ioc 0 R_field)
  let fn : (Data ρ × Wing × ℝ) → C3 → ℂ × ℂ :=
    fun t u => complexScaledRates t.1 t.2.1 t.2.2 u
  have wb {w : Wing} {r : ℝ} (hr : r ∈ Ioc 0 R_field) {u : C3} (hu : ‖u‖ ≤ P2) :
      weightedBox (r * P2) (complexScaledCoords w r u) := by
    have rp := hr.1
    have e : P2 ≤ P2^2 := by nlinarith only [P2_1]
    intro i
    fin_cases i
    · change ‖((outward w * r : ℝ) : ℂ) * u 0‖ ≤ (r * P2)^1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, outward_abs, one_mul, abs_of_pos rp, pow_one]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm u 0).trans hu) rp.le
    · change ‖((r^2 : ℝ) : ℂ) * u 1‖ ≤ (r * P2)^2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm u 1).trans (hu.trans e)) (sq_nonneg r)).trans_eq (by ring)
    · change ‖((r^2 : ℝ) : ℂ)‖ ≤ (r * P2)^2
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
      calc
        r^2 = r^2 * 1 := by ring
        _ ≤ r^2 * P2^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ P2_1) (sq_nonneg r)
        _ = (r * P2)^2 := by ring
    · change ‖((r^2 : ℝ) : ℂ) * u 2‖ ≤ (r * P2)^2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm u 2).trans (hu.trans e)) (sq_nonneg r)).trans_eq (by ring)
  have small {r : ℝ} (hr : r ∈ Ioc 0 R_field) : r * P2 < a := by
    have hr2 : r ≤ a / (2 * P2) := hr.2.trans (min_le_right ..)
    have hmul : r * P2 ≤ a / 2 := by
      have hdiv := (le_div_iff₀ (show 0 < 2 * P2 by positivity)).mp hr2
      linarith only [hdiv]
    linarith only [hmul, ap]
  have dom {w : Wing} {r : ℝ} (hr : r ∈ Ioc 0 R_field) {u : C3} (hu : ‖u‖ ≤ P2) :
      complexScaledCoords w r u ∈ disc ρ := by
    have sp : 0 < r * P2 := mul_pos hr.1 (by positivity)
    exact inc' (mem_closedBall_zero_iff.mpr
      (weightedBox_inside sp.le ((small hr).le.trans a1) (small hr).le (wb hr hu)))
  have reg : ∀ t ∈ A, ∀ u : C3, ‖u‖ ≤ P2 → ContDiffAt ℂ ω (fn t) u := by
    rintro ⟨J, w, r⟩ ⟨hJ, _, hr⟩ u hu
    obtain ⟨rf, rg⟩ := hn.2.2.2 J hJ
    have coord : ContDiffAt ℂ ω (complexScaledCoords w r) u := by
      apply contDiffAt_pi.mpr
      intro i
      fin_cases i <;> dsimp [complexScaledCoords] <;> fun_prop
    have F' := ((rf.1 _ (dom hr hu)).contDiffAt (n := ω)).comp u coord
    have S' := ((rg.1 _ (dom hr hu)).contDiffAt (n := ω)).comp u coord
    let poly : C3 → ℂ × ℂ := fun v =>
      (v 0 ^ 2 - v 1 + ((outward w : ℝ) : ℂ) * (r : ℂ) *
        ((J.1 0 : ℂ) * v 0 ^ 3 + (J.1 1 : ℂ) * v 0 * v 1 + (J.1 2 : ℂ) * v 0 + (J.1 3 : ℂ) * v 0 * v 2),
       v 0 + ((outward w : ℝ) : ℂ) * (r : ℂ) *
        (-v 2 + (J.1 4 : ℂ) * v 0 ^ 2 + (J.1 5 : ℂ) * v 1 + (J.1 6 : ℂ)))
    have hpoly : ContDiffAt ℂ ω poly u := by
      dsimp only [poly]
      fun_prop
    have hrem : ContDiffAt ℂ ω (fun v : C3 =>
        (extend J.2.1 (complexScaledCoords w r v) / (r : ℂ)^2,
         ((outward w : ℝ) : ℂ) * extend J.2.2 (complexScaledCoords w r v) / (r : ℂ))) u :=
      (F'.div_const _).prodMk ((contDiffAt_const.mul S').div_const _)
    have hsum : fn (J, w, r) = fun v => poly v +
        (extend J.2.1 (complexScaledCoords w r v) / (r : ℂ)^2,
         ((outward w : ℝ) : ℂ) * extend J.2.2 (complexScaledCoords w r v) / (r : ℂ)) := by
      funext v
      ext <;> simp [fn, complexScaledRates, poly]
    rw [hsum]
    exact hpoly.add hrem
  have size : ∀ t ∈ A, ∀ u : C3, ‖u‖ ≤ P2 → ‖fn t u‖ ≤ M0 := by
    rintro ⟨J, w, r⟩ ⟨hJ, _, hr⟩ u hu
    have rp := hr.1
    have r1 : r ≤ 1 := hr.2.trans R1
    obtain ⟨rf, rg⟩ := hn.2.2.2 J hJ
    obtain ⟨ba, bf, bg⟩ := bd J hJ
    have s0 : 0 < r * P2 := mul_pos rp (by positivity)
    have rem1 := weighted_remainder_bound (n := 3) rf ap a1 inc' bf s0 (small hr) (wb (w := w) hr hu)
    have rem2 := weighted_remainder_bound (n := 2) rg ap a1 inc' bg s0 (small hr) (wb (w := w) hr hu)
    have nu0 : ‖u 0‖ ≤ P2 := (norm_le_pi_norm u 0).trans hu
    have nu1 : ‖u 1‖ ≤ P2 := (norm_le_pi_norm u 1).trans hu
    have nu2 : ‖u 2‖ ≤ P2 := (norm_le_pi_norm u 2).trans hu
    have nrc : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos rp]
    have nς : ‖((outward w : ℝ) : ℂ)‖ = 1 := by rw [Complex.norm_real, Real.norm_eq_abs, outward_abs]
    have nςr : ‖((outward w : ℝ) : ℂ) * (r : ℂ)‖ ≤ 1 := by
      rw [norm_mul, nς, nrc, one_mul]; exact r1
    have nba (k : Fin 7) : ‖(J.1 k : ℂ)‖ ≤ N := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using ba k
    dsimp only [fn, complexScaledRates]
    rw [norm_prod_le_iff]
    constructor
    · have h1 : ‖u 0 ^ 2 - u 1‖ ≤ P2^2 + P2 := by
        refine (norm_sub_le ..).trans (add_le_add ?_ nu1)
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) nu0 2
      have h2 : ‖((outward w : ℝ) : ℂ) * (r : ℂ) *
          ((J.1 0 : ℂ) * u 0 ^ 3 + (J.1 1 : ℂ) * u 0 * u 1 +
            (J.1 2 : ℂ) * u 0 + (J.1 3 : ℂ) * u 0 * u 2)‖ ≤ N * (P2^3 + P2^2 + P2 + P2^2) := by
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) nςr).trans ?_
        have b0 : ‖(J.1 0 : ℂ) * u 0 ^ 3‖ ≤ N * P2^3 := by
          rw [norm_mul, norm_pow]; exact mul_le_mul (nba 0) (pow_le_pow_left₀ (norm_nonneg _) nu0 3) (by positivity) N0
        have b1 : ‖(J.1 1 : ℂ) * u 0 * u 1‖ ≤ N * P2^2 := by
          rw [norm_mul, norm_mul, mul_assoc]
          exact mul_le_mul (nba 1) (by nlinarith [mul_le_mul nu0 nu1 (norm_nonneg _) (by positivity)]) (by positivity) N0
        have b2 : ‖(J.1 2 : ℂ) * u 0‖ ≤ N * P2 := by
          rw [norm_mul]; exact mul_le_mul (nba 2) nu0 (norm_nonneg _) N0
        have b3 : ‖(J.1 3 : ℂ) * u 0 * u 2‖ ≤ N * P2^2 := by
          rw [norm_mul, norm_mul, mul_assoc]
          exact mul_le_mul (nba 3) (by nlinarith [mul_le_mul nu0 nu2 (norm_nonneg _) (by positivity)]) (by positivity) N0
        have bsum := (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
          (add_le_add ((norm_add_le ..).trans (add_le_add b0 b1)) b2)) b3)
        linarith only [bsum]
      have h3 : ‖extend J.2.1 (complexScaledCoords w r u) / (r : ℂ)^2‖ ≤ N / a^4 * P2^4 := by
        rw [norm_div, norm_pow, nrc]
        refine (div_le_div_of_nonneg_right rem1 (sq_nonneg r)).trans ?_
        have hrr : r^2 ≤ 1 := pow_le_one₀ rp.le r1
        calc
          N / a ^ (3 + 1) * (r * P2) ^ (3 + 1) / r ^ 2 = r ^ 2 * (N / a^4 * P2^4) := by
            field_simp [rp.ne']; ring
          _ ≤ 1 * (N / a^4 * P2^4) := mul_le_mul_of_nonneg_right hrr (by positivity)
          _ = N / a^4 * P2^4 := one_mul _
      have htot := (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add h1 h2)) h3)
      exact htot.trans (le_max_left _ _)
    · have h2 : ‖((outward w : ℝ) : ℂ) * (r : ℂ) *
          (-u 2 + (J.1 4 : ℂ) * u 0 ^ 2 + (J.1 5 : ℂ) * u 1 + (J.1 6 : ℂ))‖ ≤
          P2 + N * (P2^2 + P2 + 1) := by
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) nςr).trans ?_
        have b0 : ‖-u 2‖ ≤ P2 := by rw [norm_neg]; exact nu2
        have b4 : ‖(J.1 4 : ℂ) * u 0 ^ 2‖ ≤ N * P2^2 := by
          rw [norm_mul, norm_pow]; exact mul_le_mul (nba 4) (pow_le_pow_left₀ (norm_nonneg _) nu0 2) (by positivity) N0
        have b5 : ‖(J.1 5 : ℂ) * u 1‖ ≤ N * P2 := by
          rw [norm_mul]; exact mul_le_mul (nba 5) nu1 (norm_nonneg _) N0
        have b6 : ‖(J.1 6 : ℂ)‖ ≤ N * 1 := by rw [mul_one]; exact nba 6
        have bsum := (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
          (add_le_add ((norm_add_le ..).trans (add_le_add b0 b4)) b5)) b6)
        linarith only [bsum]
      have h3 : ‖((outward w : ℝ) : ℂ) * extend J.2.2 (complexScaledCoords w r u) / (r : ℂ)‖ ≤
          N / a^3 * P2^3 := by
        rw [norm_div, norm_mul, nς, one_mul, nrc]
        refine (div_le_div_of_nonneg_right rem2 rp.le).trans ?_
        have hrr : r^2 ≤ 1 := pow_le_one₀ rp.le r1
        calc
          N / a ^ (2 + 1) * (r * P2) ^ (2 + 1) / r = r ^ 2 * (N / a^3 * P2^3) := by
            field_simp [rp.ne']; ring
          _ ≤ 1 * (N / a^3 * P2^3) := mul_le_mul_of_nonneg_right hrr (by positivity)
          _ = N / a^3 * P2^3 := one_mul _
      have htot := (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add nu0 h2)) h3)
      exact (htot.trans_eq (by ring)).trans (le_max_right _ _)
  obtain ⟨C, c1, cjets⟩ := cauchy_c3_jets reg size 8 (b := P + 1) (by positivity) (by dsimp [P2]; linarith)
  let M_F := max 1 (((8 : ℕ).factorial : ℝ) * C * (max 1 (P + 1)) ^ 8)
  refine ⟨R_field, Rp, M_F, le_max_left .., R1, ?_⟩
  intro J hJ w r hr p hp
  have cp : JetBound (𝕜 := ℂ) 8 C (complexScaledRates J w r) (insertArg p) :=
    cjets (J, w, r) ⟨hJ, mem_univ _, hr⟩ (insertArg p) ((insertArg_bound p).trans hp)
  have rjets : JetBound (𝕜 := ℝ) 8 C (complexScaledRates J w r) (insertArg p) := by
    refine ⟨cp.regular.analyticAt.restrictScalars.contDiffAt, ?_⟩
    intro k hk
    rw [← (cp.regular.of_le (by simp : (k : ℕ∞ω) ≤ ω)).restrictScalars_iteratedFDeriv (𝕜 := ℝ),
      Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars]
    exact cp.bound k hk
  have ijet := JetBound.linear (𝕜 := ℝ) insertArg
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
      (insertArg_bound v).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 (P + 1))))
    ((insertArg_bound p).trans (hp.trans (le_max_right 1 (P + 1)))) 8
  have output := (rjets.comp ijet (le_max_left 1 (P + 1))).map realRead
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa using realRead_bound v)
  have heq : realRead ∘ complexScaledRates J w r ∘ insertArg =
      fun q : RealArg => NumericRoot.scaledRates J w r q.2 q.1 := by
    funext q
    exact scaledRates_real_repr J w hr.1 q
  rw [heq] at output
  exact output.mono le_rfl (le_max_right ..)

end RescaledCentralField

section FlooredSlope

/-- Smooth floor `≥ 1/64` on all of `ℝ` matching the identity `t ↦ t` on `[1/32, ∞)`. -/
def floorDen (t : ℝ) : ℝ :=
  (1 / 48) * (1 - Real.smoothTransition (64 * t - 1)) + t * Real.smoothTransition (64 * t - 1)

theorem floorDen_smooth : ContDiff ℝ ∞ floorDen := by
  unfold floorDen
  have htr : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (64 * t - 1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact (contDiff_const.mul (contDiff_const.sub htr)).add (contDiff_id.mul htr)

theorem floorDen_ge (t : ℝ) : (1 : ℝ) / 64 ≤ floorDen t := by
  unfold floorDen
  set s := Real.smoothTransition (64 * t - 1)
  have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
  by_cases ht : t ≤ 1 / 64
  · have hs_zero : s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hs_zero]
    norm_num
  · have ht' : 1 / 64 < t := lt_of_not_ge ht
    nlinarith only [hs0, hs1, ht']

theorem floorDen_eq_of_ge {t : ℝ} (ht : (1 : ℝ) / 32 ≤ t) : floorDen t = t := by
  unfold floorDen
  have hs : Real.smoothTransition (64 * t - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [hs]
  ring

/-- Smoothly floored scaled vector field slope `g̃_J / floorDen(f̃_J)`. -/
def flooredSlope {ρ : Radii} (J : Data ρ) (w : Wing) (r : ℝ) (p : RealArg) : ℝ :=
  (NumericRoot.scaledRates J w r p.2 p.1).2 / floorDen (NumericRoot.scaledRates J w r p.2 p.1).1

/-- Scaled Euler step outer function `(τ, (z, w, L)) ↦ z * Ψ̃_r(τ z, w, L)`. -/
def stepOuter {ρ : Radii} (J : Data ρ) (w : Wing) (r τ : ℝ) (p : RealArg) : ℝ :=
  p.1.1 * flooredSlope J w r ((τ * p.1.1, p.1.2), p.2)

theorem flooredSlope_eq_of_ge {ρ : Radii} (J : Data ρ) (w : Wing) (r : ℝ) (p : RealArg)
    (hf : 1 / 32 ≤ (NumericRoot.scaledRates J w r p.2 p.1).1) :
    flooredSlope J w r p =
      (NumericRoot.scaledRates J w r p.2 p.1).2 / (NumericRoot.scaledRates J w r p.2 p.1).1 := by
  simp only [flooredSlope, floorDen_eq_of_ge hf]

/-- Uniform `(r, J, w, τ)`-independent `FiniteJetBound` for `flooredSlope` (order 8)
and `stepOuter` (order 7) on `‖p‖ ≤ P + 1`. -/
theorem uniform_floored_slope_jets {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) {P : ℝ} (P1 : 1 ≤ P) :
    ∃ R_field > (0 : ℝ), ∃ M_F ≥ (1 : ℝ), ∃ M_Ψ ≥ (1 : ℝ), ∃ M_Φ ≥ (1 : ℝ), R_field ≤ 1 ∧
      (∀ J ∈ G, ∀ w : Wing, ∀ r ∈ Ioc (0 : ℝ) R_field, ∀ p : RealArg, ‖p‖ ≤ P + 1 →
        JetBound (𝕜 := ℝ) 8 M_F (fun q : RealArg => NumericRoot.scaledRates J w r q.2 q.1) p ∧
        FiniteJetBound 8 M_Ψ (flooredSlope J w r) p ∧
        ∀ τ ∈ Icc (0 : ℝ) 1, FiniteJetBound 7 M_Φ (stepOuter J w r τ) p) := by
  obtain ⟨R_field, Rp, M_F, MF1, R1, rjets⟩ := uniform_scaled_rates_jets hΩ hn P1
  let opRatio : Plane → ℝ := fun u => u.2 / floorDen u.1
  have opRatio_reg : ∀ u : Plane, ContDiffAt ℝ ∞ opRatio u := by
    intro u
    exact contDiffAt_snd.div ((floorDen_smooth.contDiffAt).comp u contDiffAt_fst)
      (by linarith [floorDen_ge u.1])
  obtain ⟨C_Ψ, CΨ1, hCΨ⟩ := compact_finite_jet_bound (isCompact_closedBall (0 : Plane) M_F)
    (fun u _ => opRatio_reg u) 8
  let M_Ψ := max 1 (((8 : ℕ).factorial : ℝ) * C_Ψ * M_F ^ 8)
  have MΨ1 : 1 ≤ M_Ψ := le_max_left ..
  let R_arg := max (P + 1) M_Ψ
  let opProd : Plane → ℝ := fun u => u.1 * u.2
  have opProd_reg : ∀ u : Plane, ContDiffAt ℝ ∞ opProd u := fun u => contDiffAt_fst.mul contDiffAt_snd
  obtain ⟨C_Φ, CΦ1, hCΦ⟩ := compact_finite_jet_bound (isCompact_closedBall (0 : Plane) R_arg)
    (fun u _ => opProd_reg u) 7
  let M_comp := (7 : ℕ).factorial * M_Ψ * (max 1 (P + 1)) ^ 7
  let M_in := max M_comp (max 1 (P + 1))
  let M_Φ := max 1 (((7 : ℕ).factorial : ℝ) * C_Φ * M_in ^ 7)
  have MΦ1 : 1 ≤ M_Φ := le_max_left ..
  refine ⟨R_field, Rp, M_F, MF1, M_Ψ, MΨ1, M_Φ, MΦ1, R1, ?_⟩
  intro J hJ w r hr p hp
  have hjF := rjets J hJ w r hr p hp
  refine ⟨hjF, ?_, ?_⟩
  · have fj := FiniteJetBound.of_jetBound hjF
    have hin : NumericRoot.scaledRates J w r p.2 p.1 ∈ closedBall (0 : Plane) M_F :=
      mem_closedBall_zero_iff.mpr fj.value
    have hcomp := (hCΨ _ hin).comp (f := fun q : RealArg => NumericRoot.scaledRates J w r q.2 q.1) fj MF1
    have hfn : opRatio ∘ (fun q : RealArg => NumericRoot.scaledRates J w r q.2 q.1) =
        flooredSlope J w r := rfl
    rw [hfn] at hcomp
    exact hcomp.mono le_rfl (le_max_right ..)
  · intro τ hτ
    let Sτ : RealArg →L[ℝ] RealArg :=
      (((τ • ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.fst ℝ Plane ℝ)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.fst ℝ Plane ℝ))).prod
        (.snd ℝ Plane ℝ)
    have Sτ_norm : ‖Sτ‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro q
      rw [one_mul, norm_prod_le_iff, norm_prod_le_iff]
      refine ⟨⟨?_, (norm_snd_le q.1).trans (norm_fst_le q)⟩, norm_snd_le q⟩
      change |τ * q.1.1| ≤ ‖q‖
      rw [abs_mul, abs_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans ((norm_fst_le q.1).trans (norm_fst_le q))
    have Sτ_apply (q : RealArg) : Sτ q = ((τ * q.1.1, q.1.2), q.2) := by
      ext <;> simp [Sτ, smul_eq_mul]
    have hpτ : ‖Sτ p‖ ≤ P + 1 :=
      (Sτ.le_of_opNorm_le Sτ_norm p).trans (by rw [one_mul]; exact hp)
    have hFτ := rjets J hJ w r hr (Sτ p) hpτ
    have fjFτ := FiniteJetBound.of_jetBound hFτ
    have hinτ : NumericRoot.scaledRates J w r (Sτ p).2 (Sτ p).1 ∈ closedBall (0 : Plane) M_F :=
      mem_closedBall_zero_iff.mpr fjFτ.value
    have hψ_at_τ : FiniteJetBound 8 M_Ψ (flooredSlope J w r) (Sτ p) :=
      ((hCΨ _ hinτ).comp (f := fun q : RealArg => NumericRoot.scaledRates J w r q.2 q.1) fjFτ MF1).mono
        le_rfl (le_max_right ..)
    have hS7 : FiniteJetBound 7 (max 1 (P + 1)) Sτ p :=
      FiniteJetBound.linear Sτ (Sτ_norm.trans (le_max_left ..)) (hpτ.trans (le_max_right ..)) 7
    have hψ_comp : FiniteJetBound 7 M_comp
        (fun q : RealArg => flooredSlope J w r ((τ * q.1.1, q.1.2), q.2)) p := by
      have hc := ((hψ_at_τ.mono (by decide : 7 ≤ 8) le_rfl).comp hS7 (le_max_left ..))
      simpa only [Function.comp_def, Sτ_apply] using hc
    let Zlin : RealArg →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.fst ℝ Plane ℝ)
    have Zlin_n : ‖Zlin‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun q => by simpa [Zlin] using (norm_fst_le q.1).trans (norm_fst_le q))
    have Zp : |p.1.1| ≤ P + 1 := (Real.norm_eq_abs p.1.1) ▸ ((norm_fst_le p.1).trans (norm_fst_le p)).trans hp
    have hZ7 : FiniteJetBound 7 (max 1 (P + 1)) Zlin p :=
      FiniteJetBound.linear Zlin (Zlin_n.trans (le_max_left ..))
        (by simpa [Zlin] using Zp.trans (le_max_right ..)) 7
    have hpair : FiniteJetBound 7 M_in
        (fun q : RealArg => (q.1.1, flooredSlope J w r ((τ * q.1.1, q.1.2), q.2))) p :=
      FiniteJetBound.prodMk (hZ7.mono le_rfl (le_max_right ..)) (hψ_comp.mono le_rfl (le_max_left ..))
    have hin_prod : (p.1.1, flooredSlope J w r ((τ * p.1.1, p.1.2), p.2)) ∈ closedBall (0 : Plane) R_arg := by
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      refine max_le ((Real.norm_eq_abs p.1.1).symm ▸ Zp.trans (le_max_left ..)) ?_
      rw [Real.norm_eq_abs]
      exact (Sτ_apply p ▸ hψ_at_τ.value).trans (le_max_right (P + 1) M_Ψ)
    have hM_in1 : 1 ≤ M_in := (le_max_left 1 (P + 1)).trans (le_max_right ..)
    have hres := ((hCΦ _ hin_prod).comp
      (f := fun q : RealArg => (q.1.1, flooredSlope J w r ((τ * q.1.1, q.1.2), q.2)))
      hpair hM_in1).mono le_rfl (le_max_right 1 (((7 : ℕ).factorial : ℝ) * C_Φ * M_in ^ 7))
    have heq_step : opProd ∘ (fun q : RealArg => (q.1.1, flooredSlope J w r ((τ * q.1.1, q.1.2), q.2))) =
        stepOuter J w r τ := rfl
    rwa [heq_step] at hres

end FlooredSlope

end
end RKPilot.SmallStep.CompactFold.EnhancedFlow
