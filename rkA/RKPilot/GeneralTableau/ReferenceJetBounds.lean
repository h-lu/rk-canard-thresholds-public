module
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.IntervalCases

/-! Local finite jet estimates, including the nonsingular divided difference at zero. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.ReferenceJets
open Set Filter
open scoped ContDiff Topology
noncomputable section

variable {𝕜 E F Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A pointwise analytic jet with all derivatives, including order zero, bounded
by a common constant. No global extension of the underlying functions is required. -/
structure JetBound (n : ℕ) (C : ℝ) (f : E → F) (x : E) : Prop where
  regular : ContDiffAt 𝕜 ω f x
  bound : ∀ k ≤ n, ‖iteratedFDeriv 𝕜 k f x‖ ≤ C

namespace JetBound

variable {n m : ℕ} {C D : ℝ} {f : E → F} {g : F → Y} {x : E}

theorem value (j : JetBound (𝕜 := 𝕜) n C f x) : ‖f x‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_zero] using j.bound 0 (Nat.zero_le _)

theorem mono (j : JetBound (𝕜 := 𝕜) n C f x) (hm : m ≤ n) (hD : C ≤ D) :
    JetBound (𝕜 := 𝕜) m D f x :=
  ⟨j.regular,fun k hk => (j.bound k (hk.trans hm)).trans hD⟩

theorem congr (j : JetBound (𝕜 := 𝕜) n C f x) {f' : E → F} (eq : f' =ᶠ[𝓝 x] f) :
    JetBound (𝕜 := 𝕜) n C f' x :=
  ⟨j.regular.congr_of_eventuallyEq eq,fun k hk => by
    rw [(eq.iteratedFDeriv 𝕜 k).eq_of_nhds]; exact j.bound k hk⟩

theorem const (c : F) (hC : ‖c‖ ≤ C) (n : ℕ) (x : E) :
    JetBound (𝕜 := 𝕜) n C (fun _ => c) x := by
  refine ⟨contDiffAt_const,?_⟩
  intro k _
  by_cases hk : k = 0
  · subst k
    simpa only [norm_iteratedFDeriv_zero] using hC
  · rw [iteratedFDeriv_const_of_ne hk,Pi.zero_apply,norm_zero]
    exact (norm_nonneg _).trans hC

theorem linear (A : E →L[𝕜] F) (hA : ‖A‖ ≤ C) (hx : ‖A x‖ ≤ C) (n : ℕ) :
    JetBound (𝕜 := 𝕜) n C A x := by
  refine ⟨A.contDiff.contDiffAt,?_⟩
  intro k _
  rcases k with _ | k
  · simpa only [norm_iteratedFDeriv_zero] using hx
  rw [← norm_iteratedFDeriv_fderiv,show fderiv 𝕜 A = fun _ => A by
    funext y; exact A.fderiv]
  exact (const (𝕜 := 𝕜) A hA k x).bound k le_rfl

theorem prodMk {g : E → Y} (jf : JetBound (𝕜 := 𝕜) n C f x) (jg : JetBound (𝕜 := 𝕜) n C g x) :
    JetBound (𝕜 := 𝕜) n C (fun s => (f s,g s)) x := by
  refine ⟨jf.regular.prodMk jg.regular,?_⟩
  intro k hk
  rw [iteratedFDeriv_prodMk jf.regular jg.regular (by simp),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le (jf.bound k hk) (jg.bound k hk)

theorem map (jf : JetBound (𝕜 := 𝕜) n C f x) (A : F →L[𝕜] Y) (hA : ‖A‖ ≤ 1) :
    JetBound (𝕜 := 𝕜) n C (A ∘ f) x :=
  ⟨A.contDiff.contDiffAt.comp x jf.regular,fun k hk =>
    (A.norm_iteratedFDeriv_comp_left jf.regular (by simp)).trans
      ((mul_le_mul hA (jf.bound k hk) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))⟩

theorem fderiv (jf : JetBound (𝕜 := 𝕜) (n+1) C f x) :
    JetBound (𝕜 := 𝕜) n C (fderiv 𝕜 f) x :=
  ⟨jf.regular.fderiv_right (m := ω) (by simp),fun k hk => by
    rw [norm_iteratedFDeriv_fderiv]; exact jf.bound (k+1) (by omega)⟩

/-- Composition on local open neighbourhoods. Only values of the jets at
the two points enter the quantitative bound. -/
theorem comp (jg : JetBound (𝕜 := 𝕜) n C g (f x))
    (jf : JetBound (𝕜 := 𝕜) n D f x) (hD : 1 ≤ D) :
    JetBound (𝕜 := 𝕜) n ((n.factorial : ℝ)*C*D^n) (g ∘ f) x := by
  have hC : 0 ≤ C := (norm_nonneg _).trans jg.value
  let t := {y | ContDiffAt 𝕜 ω g y}
  have top : IsOpen t := isOpen_iff_mem_nhds.mpr fun y hy => hy.eventually (by simp)
  let s := {y | ContDiffAt 𝕜 ω f y ∧ f y ∈ t}
  have sop : IsOpen s := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact (hy.1.eventually (by simp)).and (hy.1.continuousAt.tendsto.eventually (top.mem_nhds hy.2))
  have hx : x ∈ s := ⟨jf.regular,jg.regular⟩
  have hs : ContDiffOn 𝕜 ω f s := fun y hy => hy.1.contDiffWithinAt
  have ht : ContDiffOn 𝕜 ω g t := fun y hy => hy.contDiffWithinAt
  refine ⟨jg.regular.comp x jf.regular,?_⟩
  intro k hk
  have est := norm_iteratedFDerivWithin_comp_le (n := k) ht hs (by simp) top.uniqueDiffOn sop.uniqueDiffOn
    (show MapsTo f s t from fun y hy => hy.2) hx
    (C := C) (D := D)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen _ top hx.2]; exact jg.bound i (hi.trans hk))
    (fun i ip hi => by
      rw [iteratedFDerivWithin_of_isOpen _ sop hx]
      exact (jf.bound i (hi.trans hk)).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ hD ip : D ≤ D^i))
  rw [iteratedFDerivWithin_of_isOpen _ sop hx] at est
  exact est.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) hC)
    (pow_le_pow_right₀ hD hk) (by positivity) (by positivity))

end JetBound

/-- Uniform finite jets of one smooth function on a compact subset of its
regularity region. Used for the fixed rational operations, not for an
uncontrolled family of critical curves. -/
theorem compact_jet_bound {f : E → F} {K : Set E} (hK : IsCompact K)
    (reg : ∀ x ∈ K, ContDiffAt 𝕜 ω f x) (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ x ∈ K, JetBound (𝕜 := 𝕜) n C f x := by
  induction n with
  | zero =>
    obtain ⟨M,hM⟩ := hK.bddAbove_image (f := fun x => ‖f x‖)
      (fun x hx => (reg x hx).continuousAt.norm.continuousWithinAt)
    refine ⟨max 1 M,le_max_left ..,fun x hx => ⟨reg x hx,?_⟩⟩
    intro k hk
    have eq : k = 0 := by omega
    rw [eq,norm_iteratedFDeriv_zero]
    exact (hM (mem_image_of_mem _ hx)).trans (le_max_right ..)
  | succ n ih =>
    obtain ⟨C,c1,old⟩ := ih
    obtain ⟨M,hM⟩ := hK.bddAbove_image (f := fun x => ‖iteratedFDeriv 𝕜 (n+1) f x‖)
      (fun x hx => ((reg x hx).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt)
    refine ⟨max C M,c1.trans (le_max_left ..),fun x hx => ⟨reg x hx,?_⟩⟩
    intro k hk
    by_cases kn : k ≤ n
    · exact ((old x hx).bound k kn).trans (le_max_left ..)
    · have eq : k = n+1 := by omega
      subst k
      exact (hM (mem_image_of_mem _ hx)).trans (le_max_right ..)

section Real

variable {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]

theorem JetBound.deriv {n : ℕ} {C : ℝ} {f : ℝ → F₀} {x : ℝ}
    (j : JetBound (𝕜 := ℝ) (n+1) C f x) :
    JetBound (𝕜 := ℝ) n C (deriv f) x := by
  refine ⟨j.regular.derivWithin (m := ω) (by simp),?_⟩
  intro k hk
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ'] using
    j.bound (k+1) (by omega)

theorem JetBound.real_id {C x : ℝ} (c1 : 1 ≤ C) (hx : |x| ≤ C) (n : ℕ) :
    JetBound (𝕜 := ℝ) n C (fun s : ℝ => s) x :=
  (JetBound.linear (ContinuousLinearMap.id ℝ ℝ) (by simpa using c1)
    (by simpa using hx) n)

private theorem divided_identity (f : ℝ → ℝ) {x : ℝ} (reg : ContDiffAt ℝ ω f x)
    {k : ℕ} (hk : k ≤ 2) :
    iteratedDeriv (k+1) f x =
      x * iteratedDeriv (k+1) (dslope f 0) x + (k+1 : ℕ)*iteratedDeriv k (dslope f 0) x := by
  let D := dslope f 0
  have smooth : ContDiffAt ℝ ω D x := (reg.analyticAt.dslope 0).contDiffAt
  have eq : f = fun s => s*D s + f 0 := by
    funext s
    have e := sub_smul_dslope f 0 s
    simp only [sub_zero,smul_eq_mul] at e
    linarith only [e]
  have hf : ContDiffAt ℝ (↑(k+1)) (fun s => s*D s) x :=
    contDiffAt_id.mul (smooth.of_le (by simp))
  calc
    iteratedDeriv (k+1) f x = iteratedDeriv (k+1) (fun s => s*D s + f 0) x := congrArg (fun v => iteratedDeriv (k+1) v x) eq
    _ = iteratedDeriv (k+1) (fun s => s*D s) x := by
      rw [iteratedDeriv_fun_add hf contDiffAt_const,iteratedDeriv_const]
      simp
    _ = _ := by
      rw [iteratedDeriv_fun_mul (f := fun s : ℝ => s) (g := D) contDiffAt_id (smooth.of_le (by simp))]
      interval_cases k <;> norm_num [Finset.sum_range_succ,iteratedDeriv_fun_id,iteratedDeriv_zero] <;> ring

/-- Three physical derivatives on an interval containing zero bound the
derivatives of the analytic divided difference through order two, without
a negative power of the abscissa. For order k differentiate the product of
the k-th divided derivative and x^(k+1), then use the mean value estimate. -/
theorem divided_jet {f : ℝ → ℝ} {δ C x : ℝ} (hx : |x| < δ)
    (jet : ∀ s, |s| < δ → JetBound (𝕜 := ℝ) 3 C f s) :
    JetBound (𝕜 := ℝ) 2 C (dslope f 0) x := by
  let D := dslope f 0
  have reg (s) (hs : |s| < δ) : ContDiffAt ℝ ω D s :=
    ((jet s hs).regular.analyticAt.dslope 0).contDiffAt
  have c0 : 0 ≤ C := (norm_nonneg _).trans (jet x hx).value
  refine ⟨reg x hx,?_⟩
  intro k hk
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  have fbd (s) (hs : |s| < δ) : |iteratedDeriv (k+1) f s| ≤ C := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] using
      (jet s hs).bound (k+1) (by omega)
  by_cases nz : x = 0
  · subst x
    have e := divided_identity f (jet 0 hx).regular hk
    rw [zero_mul,zero_add] at e
    have b := fbd 0 hx
    rw [e,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((k+1 : ℕ):ℝ))] at b
    have k1 : (1:ℝ) ≤ (k+1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    exact (le_mul_of_one_le_left (abs_nonneg _) k1).trans b
  let P := fun s : ℝ => s^(k+1)*iteratedDeriv k D s
  have loc (s : ℝ) (hs : s ∈ uIcc 0 x) : |s| ≤ |x| := by
    simpa only [sub_zero] using abs_sub_left_of_mem_uIcc hs
  have der (s : ℝ) (hs : s ∈ uIcc 0 x) : HasDerivAt P (s^k*iteratedDeriv (k+1) f s) s := by
    have rd := (reg s ((loc s hs).trans_lt hx))
    have di : HasDerivAt (iteratedDeriv k D) (iteratedDeriv (k+1) D s) s := by
      rw [iteratedDeriv_succ]
      exact ((show DifferentiableAt ℝ (iteratedDeriv k D) s by
        rw [iteratedDeriv_eq_equiv_comp]
        exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.toContinuousLinearEquiv.differentiableAt.comp s
          (rd.differentiableAt_iteratedFDeriv (by simp)))).hasDerivAt
    have law := ((hasDerivAt_id' s).pow (k+1)).mul di
    convert law using 1
    rw [divided_identity f (jet s ((loc s hs).trans_lt hx)).regular hk]
    simp only [D, Pi.pow_apply, Nat.add_sub_cancel, pow_succ, mul_one]
    ring
  have b := (convex_uIcc (0:ℝ) x).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := P)
    (C := C*|x|^k) (fun s hs => (der s hs).differentiableAt) (fun s hs => by
      rw [(der s hs).deriv,Real.norm_eq_abs,abs_mul,abs_pow]
      exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (loc s hs) _) (fbd s ((loc s hs).trans_lt hx))
        (abs_nonneg _) (by positivity)).trans_eq (mul_comm ..)) left_mem_uIcc right_mem_uIcc
  have pzero : P 0 = 0 := by simp [P]
  rw [pzero,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at b
  change |x^(k+1)*iteratedDeriv k D x| ≤ _ at b
  rw [abs_mul,abs_pow] at b
  have bb : |x|^(k+1)*|iteratedDeriv k D x| ≤ |x|^(k+1)*C := b.trans_eq (by rw [pow_succ]; ring)
  exact le_of_mul_le_mul_left bb (pow_pos (abs_pos.mpr nz) _)

end Real
end
end RKPilot.SmallStep.CompactFold.ReferenceJets
