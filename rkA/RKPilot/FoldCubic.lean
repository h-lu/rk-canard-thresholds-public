module
public import RKPilot.StatementA
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Tactic.Module

/-! The signed-step Taylor coefficient for the finite, possibly implicit, tableau of Theorem A. -/
@[expose] public section
namespace RKPilot.SmallStep.Cubic
open Filter Set
open scoped Topology
noncomputable section

variable {n : ℕ}

def alpha (T : Table n) : ℝ := (∑ i, T.2.1 i * T.2.2 i ^ 2) / 2 - 1 / 6
def beta (T : Table n) : ℝ := (∑ i, T.2.1 i * ∑ j, T.1 i j * T.2.2 j) - 1 / 6

/-- The paper uses the complementary tableau with negative signed time on the inverse wing. -/
theorem inverse_coordinates {T : Table n} (hT : orderTwo T) :
    orderTwo (inverseTable T) ∧ alpha (inverseTable T) = alpha T ∧
      beta (inverseTable T) = beta T := by
  have hb (i : Fin n) : T.2.1 i*(1-T.2.2 i) = T.2.1 i - T.2.1 i*T.2.2 i := by ring
  have hsum : (∑ i, T.2.1 i*(1-T.2.2 i)) = 1/2 := by
    simp_rw [hb, Finset.sum_sub_distrib, hT.2.1, hT.2.2]
    norm_num
  refine ⟨⟨fun i => ?_, hT.2.1, hsum⟩, ?_, ?_⟩
  · simp [inverseTable, Finset.sum_sub_distrib, hT.1, hT.2.1]
  · unfold alpha inverseTable
    dsimp only
    simp_rw [show ∀ i, T.2.1 i * (1 - T.2.2 i)^2 =
      T.2.1 i - 2*(T.2.1 i*T.2.2 i) + T.2.1 i * T.2.2 i^2 by intro i; ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hT.2.1, hT.2.2]
    ring
  · unfold beta inverseTable
    dsimp only
    have row (i : Fin n) : (∑ j, (T.2.1 j-T.1 i j)*(1-T.2.2 j)) =
        1/2 - T.2.2 i + ∑ j, T.1 i j*T.2.2 j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, hsum, mul_sub, mul_one, Finset.sum_sub_distrib, hT.1]
      ring
    simp_rw [row, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hT.2.1, hT.2.2]
    ring

def branched (F : Plane → Plane) (x : Plane) : Plane :=
  iteratedFDeriv ℝ 2 F x (fun _ => F x)

def chain (F : Plane → Plane) (x : Plane) : Plane :=
  fderiv ℝ F x (fderiv ℝ F x (F x))

def defect (a b : ℝ) (F : Plane → Plane) (x : Plane) : Plane :=
  a • branched F x + b • chain F x

/-- Leibniz at zero for the signed-step factor in every stage and in the output. -/
private theorem step_derivative (x : Plane) {g : ℝ → Plane} (k : ℕ)
    (hg : ContDiffAt ℝ (k + 1 : ℕ) g 0) :
    iteratedDeriv (k+1) (fun h : ℝ => x + h • g h) 0 =
      ((k + 1 : ℕ) : ℝ) • iteratedDeriv k g 0 := by
  rw [iteratedDeriv_const_add (by omega)]
  have h := iteratedDerivWithin_smul (n := k+1) (f := (id : ℝ → ℝ)) (g := g)
    (Set.mem_univ (0 : ℝ)) uniqueDiffOn_univ (by fun_prop) hg.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at h
  change iteratedDeriv (k+1) ((id : ℝ → ℝ) • g) 0 = _
  rw [h, Finset.sum_eq_single 1]
  · simp only [iteratedDeriv_id, one_ne_zero, ↓reduceIte, one_smul, Nat.choose_one_right,
      Nat.add_sub_cancel]
    exact (Nat.cast_smul_eq_nsmul ℝ _ _).symm
  · intro i _ hi
    simp [iteratedDeriv_id, hi]
  · simp

private def rates (w : Fin n → ℝ) (K : Fin n → ℝ → Plane) (h : ℝ) : Plane :=
  ∑ i, w i • K i h

private theorem rates_derivative (w : Fin n → ℝ) (K : Fin n → ℝ → Plane) (k : ℕ)
    (hK : ∀ i, ContDiffAt ℝ k (K i) 0) :
    iteratedDeriv k (rates w K) 0 = ∑ i, w i • iteratedDeriv k (K i) 0 := by
  unfold rates
  rw [iteratedDeriv_fun_sum (fun i _ => (hK i).const_smul (w i))]
  simp

private theorem rates_smooth (w : Fin n → ℝ) (K : Fin n → ℝ → Plane)
    (hK : ∀ i, ContDiffAt ℝ 3 (K i) 0) : ContDiffAt ℝ 3 (rates w K) 0 := by
  unfold rates
  fun_prop (disch := assumption)

/-- Stages start at `x + h²v`. Subtracting that translation at the output leaves the
rate increment based at `x`. Its extra cubic coefficient is exactly `DF(x)v`. -/
theorem translated_step_jet (v : Plane) {T : Table n} (hT : orderTwo T) {F : Plane → Plane} {x : Plane}
    {S : ℝ → Fin n → Plane} {φ : ℝ → Plane} (hF : ContDiffAt ℝ 3 F x)
    (hS : ∀ i, ContDiffAt ℝ 3 (fun h => S h i) 0)
    (hstage : ∀ᶠ h in 𝓝 (0 : ℝ), Stages T.1 F h (x + h^2 • v) (S h))
    (hφ : ContDiffAt ℝ 3 φ 0) (hφ0 : φ 0 = x)
    (hode : deriv φ =ᶠ[𝓝 0] F ∘ φ) :
    let Δ := fun h => stepOutput T.2.1 F h x (S h) - φ h
    Δ 0 = 0 ∧ deriv Δ 0 = 0 ∧ iteratedDeriv 2 Δ 0 = 0 ∧
      iteratedDeriv 3 Δ 0 = (6 : ℝ) • (defect (alpha T) (beta T) F x + fderiv ℝ F x v) := by
  let K (i : Fin n) : ℝ → Plane := F ∘ (fun h => S h i)
  have h0 (i : Fin n) : S 0 i = x := by simpa using hstage.self_of_nhds i
  have hK (i : Fin n) : ContDiffAt ℝ 3 (K i) 0 :=
    (h0 i ▸ hF : ContDiffAt ℝ 3 F (S 0 i)).comp 0 (hS i)
  have hshift (k : ℕ) : iteratedDeriv k (fun h : ℝ => h^2 • v) 0 =
      (if k = 2 then (2 : ℝ) else 0) • v := by
    rw [iteratedDeriv_smul_const (f := fun h : ℝ => h^2) (by fun_prop), iteratedDeriv_fun_pow_zero]
    norm_num
  have hrates (i : Fin n) : ContDiffAt ℝ 3 (fun h : ℝ => x + h • rates (T.1 i) K h) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul (rates_smooth _ K hK))
  have hrow (i : Fin n) :
      (fun h => S h i) =ᶠ[𝓝 0] fun h => (x + h • rates (T.1 i) K h) + h^2 • v := by
    filter_upwards [hstage] with h hs
    rw [hs i]
    change x + h^2 • v + h • rates (T.1 i) K h = _
    abel
  have hs1 (i : Fin n) : deriv (fun h => S h i) 0 = T.2.2 i • F x := by
    rw [← iteratedDeriv_one, (hrow i).iteratedDeriv_eq 1,
      iteratedDeriv_fun_add ((hrates i).of_le (by norm_num)) (by fun_prop), hshift,
      step_derivative x 0 ((rates_smooth _ K hK).of_le (by norm_num))]
    simp [rates, K, h0, ← Finset.sum_smul, hT.1]
  have hk1 (i : Fin n) : iteratedDeriv 1 (K i) 0 = T.2.2 i • fderiv ℝ F x (F x) := by
    rw [iteratedDeriv_one]
    change deriv (F ∘ _) 0 = _
    rw [fderiv_comp_deriv 0 (h0 i ▸ hF.differentiableAt (by norm_num)) ((hS i).differentiableAt (by norm_num)),
      h0, hs1, map_smul]
  have hs2 (i : Fin n) : iteratedDeriv 2 (fun h => S h i) 0 =
      (2 * ∑ j, T.1 i j * T.2.2 j) • fderiv ℝ F x (F x) + (2 : ℝ) • v := by
    rw [(hrow i).iteratedDeriv_eq 2,
      iteratedDeriv_fun_add ((hrates i).of_le (by norm_num)) (by fun_prop), hshift,
      step_derivative x 1 ((rates_smooth _ K hK).of_le (by norm_num)),
      rates_derivative _ K 1 (fun i => (hK i).of_le (by norm_num))]
    simp only [hk1, smul_smul, ← Finset.sum_smul, ↓reduceIte]
    module
  have hk2 (i : Fin n) : iteratedDeriv 2 (K i) 0 =
      T.2.2 i ^ 2 • branched F x + (2 * ∑ j, T.1 i j * T.2.2 j) • chain F x +
        (2 : ℝ) • fderiv ℝ F x v := by
    rw [show K i = F ∘ (fun h => S h i) from rfl, iteratedDeriv_vcomp_two
      (h0 i ▸ hF.of_le (by norm_num)) ((hS i).of_le (by norm_num)), h0, hs1, hs2, map_add, map_smul, map_smul, add_assoc]
    congr 1
    simpa [branched] using (iteratedFDeriv ℝ 2 F x).toMultilinearMap.map_smul_univ
      (fun _ => T.2.2 i) (fun _ => F x)
  have hv : deriv φ 0 = F x := by simpa [hφ0] using hode.eq_of_nhds
  have ha : iteratedDeriv 2 φ 0 = fderiv ℝ F x (F x) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, hode.deriv_eq, fderiv_comp_deriv 0
      (hφ0 ▸ hF.differentiableAt (by norm_num)) (hφ.differentiableAt (by norm_num)), hφ0, hv]
  have hj : iteratedDeriv 3 φ 0 = branched F x + chain F x := by
    rw [iteratedDeriv_succ', hode.iteratedDeriv_eq 2, iteratedDeriv_vcomp_two
      (hφ0 ▸ hF.of_le (by norm_num)) (hφ.of_le (by norm_num)), hφ0, hv, ha]
    rfl
  let out := fun h : ℝ => x + h • rates T.2.1 K h
  have hout : ContDiffAt ℝ 3 out 0 :=
    contDiffAt_const.add (contDiffAt_id.smul (rates_smooth _ K hK))
  change out 0 - φ 0 = 0 ∧ deriv (fun h => out h - φ h) 0 = 0 ∧
    iteratedDeriv 2 (fun h => out h - φ h) 0 = 0 ∧
    iteratedDeriv 3 (fun h => out h - φ h) 0 = _
  refine ⟨by simp [out, hφ0], ?_, ?_, ?_⟩
  · rw [← iteratedDeriv_one, iteratedDeriv_fun_sub (hout.of_le (by norm_num)) (hφ.of_le (by norm_num)),
      step_derivative x 0 ((rates_smooth _ K hK).of_le (by norm_num))]
    simp [rates, K, h0, ← Finset.sum_smul, hT.2.1, hv]
  · rw [iteratedDeriv_fun_sub (hout.of_le (by norm_num)) (hφ.of_le (by norm_num)),
      step_derivative x 1 ((rates_smooth _ K hK).of_le (by norm_num)), ha,
      rates_derivative _ K 1 (fun i => (hK i).of_le (by norm_num))]
    simp only [hk1, smul_smul, ← Finset.sum_smul, hT.2.2]
    module
  · rw [iteratedDeriv_fun_sub hout hφ, step_derivative x 2 (rates_smooth _ K hK), hj,
      rates_derivative _ K 2 (fun i => (hK i).of_le (by norm_num))]
    simp only [hk2, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
      defect, alpha, beta]
    simp_rw [show ∀ i, T.2.1 i * (2 * ∑ j, T.1 i j * T.2.2 j) =
      2 * (T.2.1 i * ∑ j, T.1 i j * T.2.2 j) by intro i; ring, ← Finset.mul_sum]
    rw [show (∑ i, T.2.1 i * 2) = 2 by rw [← Finset.sum_mul, hT.2.1, one_mul]]
    module

/-- The unshifted map-minus-flow derivatives at the diagonal stage germ. -/
theorem signed_step_jet {T : Table n} (hT : orderTwo T) {F : Plane → Plane} {x : Plane}
    {S : ℝ → Fin n → Plane} {φ : ℝ → Plane} (hF : ContDiffAt ℝ 3 F x)
    (hS : ∀ i, ContDiffAt ℝ 3 (fun h => S h i) 0)
    (hstage : ∀ᶠ h in 𝓝 (0 : ℝ), Stages T.1 F h x (S h))
    (hφ : ContDiffAt ℝ 3 φ 0) (hφ0 : φ 0 = x)
    (hode : deriv φ =ᶠ[𝓝 0] F ∘ φ) :
    let Δ := fun h => stepOutput T.2.1 F h x (S h) - φ h
    Δ 0 = 0 ∧ deriv Δ 0 = 0 ∧ iteratedDeriv 2 Δ 0 = 0 ∧
      iteratedDeriv 3 Δ 0 = (6 : ℝ) • defect (alpha T) (beta T) F x := by
  simpa using translated_step_jet (0 : Plane) hT hF hS (by simpa using hstage) hφ hφ0 hode

/-- Taylor expansion of the translated step after subtracting the initial translation. -/
theorem translated_step_expansion (v : Plane) {T : Table n} (hT : orderTwo T) {F : Plane → Plane} {x : Plane}
    {S : ℝ → Fin n → Plane} {φ : ℝ → Plane} (hF : ContDiffAt ℝ 3 F x)
    (hS : ∀ i, ContDiffAt ℝ 3 (fun h => S h i) 0)
    (hstage : ∀ᶠ h in 𝓝 (0 : ℝ), Stages T.1 F h (x + h^2 • v) (S h))
    (hφ : ContDiffAt ℝ 3 φ 0) (hφ0 : φ 0 = x) (hode : deriv φ =ᶠ[𝓝 0] F ∘ φ) :
    (fun h => stepOutput T.2.1 F h x (S h) - φ h - h^3 • (defect (alpha T) (beta T) F x + fderiv ℝ F x v))
      =o[𝓝 (0 : ℝ)] (fun h => h^3) := by
  let Δ := fun h => stepOutput T.2.1 F h x (S h) - φ h
  obtain ⟨hz, h1, h2, h3⟩ := translated_step_jet v hT hF hS hstage hφ hφ0 hode
  change Δ 0 = 0 at hz
  change deriv Δ 0 = 0 at h1
  change iteratedDeriv 2 Δ 0 = 0 at h2
  change iteratedDeriv 3 Δ 0 = _ at h3
  have h0 (i : Fin n) : S 0 i = x := by simpa using hstage.self_of_nhds i
  have smooth : ContDiffAt ℝ 3 Δ 0 := by
    apply ContDiffAt.sub _ hφ
    apply contDiffAt_const.add
    apply contDiffAt_id.smul
    exact ContDiffAt.sum fun i _ =>
      ((h0 i ▸ hF : ContDiffAt ℝ 3 F (S 0 i)).comp 0 (hS i)).const_smul _
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (smooth.eventually (by norm_num))
  let B := Metric.ball (0 : ℝ) ε
  have hmem : 0 ∈ B := Metric.mem_ball_self hε
  have taylor := taylor_isLittleO (n := 3) (convex_ball (0 : ℝ) ε) hmem
    (fun t ht => (hball ht).contDiffWithinAt : ContDiffOn ℝ 3 Δ B)
  have derivAt (k : ℕ) : iteratedDerivWithin k Δ B 0 = iteratedDeriv k Δ 0 :=
    iteratedDerivWithin_of_isOpen Metric.isOpen_ball hmem
  have poly (t : ℝ) : taylorWithinEval Δ 3 B 0 t = t^3 • (defect (alpha T) (beta T) F x + fderiv ℝ F x v) := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, derivAt, sub_zero, hz, h2, h3,
      iteratedDeriv_one, h1, smul_zero, zero_add, smul_smul]
    norm_num
    module
  change (fun t => Δ t - taylorWithinEval Δ 3 B 0 t) =o[𝓝[B] 0] (fun t => (t-0)^3) at taylor
  have hb : 𝓝[B] (0 : ℝ) = 𝓝 0 := nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hε)
  rw [hb] at taylor
  simpa only [poly, sub_zero] using taylor

/-- The Peano expansion of the actual RK map minus the exact flow on a two-sided signed-step germ. -/
theorem signed_step_expansion {T : Table n} (hT : orderTwo T) {F : Plane → Plane} {x : Plane}
    {S : ℝ → Fin n → Plane} {φ : ℝ → Plane} (hF : ContDiffAt ℝ 3 F x)
    (hS : ∀ i, ContDiffAt ℝ 3 (fun h => S h i) 0)
    (hstage : ∀ᶠ h in 𝓝 (0 : ℝ), Stages T.1 F h x (S h))
    (hφ : ContDiffAt ℝ 3 φ 0) (hφ0 : φ 0 = x) (hode : deriv φ =ᶠ[𝓝 0] F ∘ φ) :
    (fun h => stepOutput T.2.1 F h x (S h) - φ h - h^3 • defect (alpha T) (beta T) F x)
      =o[𝓝 (0 : ℝ)] (fun h => h^3) := by
  simpa using translated_step_expansion (0 : Plane) hT hF hS (by simpa using hstage) hφ hφ0 hode

end
end RKPilot.SmallStep.Cubic
