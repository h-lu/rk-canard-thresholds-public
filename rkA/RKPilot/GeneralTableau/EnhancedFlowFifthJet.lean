module
public import RKPilot.GeneralTableau.AdmissionBridgeFlowWing
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Uniform `C_x^5 C_L^2` weighted estimates on the closed collar and bridge
rectangles (Part 1 of `enhanced` selection).

We prove:
1. Order-5/2 weighted bounds `physical_mixed_from_local_five`, `glued_mixed_five`,
   and `collar_mixed_five` on every RK approximant using the available `C^7` local
   and collar jets (`5 + 2 = 7`).
2. `derivWithin_le_of_lipschitz_Icc`, `commute_dx_dL_on_rect`,
   `commute_dx_dL_two_on_rect`, and `ode_fifth_jet_upgrade` bootstrapping
   `C^6` + `jetBounds 4 2` + exact ODE slope + Lipschitz `mixed 4 j` into
   literal `jetBounds 5 2` including all closed-interval endpoints.
3. `flow_bridge_of_actual_steps_five`: upgrades
   `AdmissionJets.flow_bridge_of_actual_steps` so that the actual flow witness `Zf`
   satisfies `admittedGraphs U' φ r Zf 5 (P + max B D)` with no enlargement of
   the collar/bridge jet constant. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.EnhancedFlow
open Set Filter Metric Physical ReferenceJets FlowLimit CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning AdmissionJets
open scoped ContDiff Topology
noncomputable section

section OrderFiveLocal

/-- Scaled `(5, 2)` mixed jet estimates from `C^7` local ambient extensions at
the closed faces of `I ×ˢ Λ`, matching `AdmissionJets.physical_mixed_from_local`
at one higher spatial order (`5 + 2 = 7`). -/
theorem physical_mixed_from_local_five {I Λ : Set ℝ} {g : Graph} {φ : ℝ → ℝ}
    {r B P : ℝ} (w : Wing) (rp : 0 < r) (r1 : r ≤ 1) (B0 : 0 ≤ B) (P0 : 0 ≤ P)
    (uniX : UniqueDiffOn ℝ I) (uniL : UniqueDiffOn ℝ Λ)
    (curve : ∀ x ∈ I, JetBound (𝕜 := ℝ) 7 P φ x)
    (loc : ∀ q ∈ I ×ˢ Λ, ∃ f : Plane → ℝ,
      let p := (outward w * q.1 / r, q.2)
      ContDiffAt ℝ 7 f p ∧ (∀ k ≤ 7, ‖iteratedFDeriv ℝ k f p‖ ≤ B) ∧
      Function.uncurry g =ᶠ[𝓝[I ×ˢ Λ] q] fun b => φ b.1 + r^2 * f (outward w * b.1 / r, b.2)) :
    jetBounds g I Λ 5 2 (fun i => (P + B) / r ^ (i - 2)) := by
  let A : Plane →L[ℝ] Plane :=
    ((outward w / r) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  have ax (b : Bool) : ‖A (partialDir b)‖ = if b then 1 / r else 1 := by
    cases b <;> simp [A, partialDir, Prod.norm_def, Real.norm_eq_abs,
      show |outward w| = 1 by cases w <;> norm_num [outward], abs_of_pos rp, rp.le]
  have idnorm (b : Bool) : ‖(ContinuousLinearMap.id ℝ Plane) (partialDir b)‖ = 1 := by
    cases b <;> norm_num [partialDir, Prod.norm_def]
  intro i hi j hj
  let ds := List.replicate i true ++ List.replicate j false
  let d := I ×ˢ Λ
  have len : ds.length ≤ 7 := by simp [ds]; omega
  let v := mixed I Λ i j g
  have germ (q : Plane) (hq : q ∈ d) :
      ∃ F : Plane → ℝ, Function.uncurry v =ᶠ[𝓝[d] q] F ∧
        ContDiffAt ℝ (↑(7 - i - j)) F q ∧ |F q| ≤ (P + B) / r ^ (i - 2) := by
    obtain ⟨f, fr, fb, eq⟩ := loc q hq
    let ψ := φ ∘ X
    let F := fun t : Plane => ψ t + r^2 * f (A t)
    have aj (b : Plane) : A b = (outward w * b.1 / r, b.2) := by
      apply Prod.ext
      · change outward w / r * b.1 = outward w * b.1 / r; ring
      · rfl
    have eq' : Function.uncurry g =ᶠ[𝓝[d] q] F := by
      refine eq.trans (Eventually.of_forall fun b => ?_)
      change φ b.1 + r^2 * f (outward w * b.1 / r, b.2) = φ b.1 + r^2 * f (A b)
      rw [aj b]
    have tr : ContDiffAt ℝ 7 f (A q) := (aj q).symm ▸ fr
    have cr := (curve q.1 hq.1).regular.of_le (by simp : (7 : ℕ∞ω) ≤ ω)
    have pr : ContDiffAt ℝ 7 ψ q := cr.comp q X.contDiff.contDiffAt
    have sr : ContDiffAt ℝ 7 (f ∘ A) q := tr.comp q A.contDiff.contDiffAt
    have reg : ContDiffAt ℝ 7 F q := pr.add (sr.const_smul (r^2))
    obtain ⟨read, regular⟩ := local_word_germ uniX uniL eq' reg ds len
    rw [word_mixed] at read
    have eqn : 7 - ds.length = 7 - i - j := by simp [ds]; omega
    rw [eqn] at regular
    refine ⟨axisWord ds F, read, regular, ?_⟩
    obtain ⟨k, kl, dirs, value, prod⟩ := ambient_word_value ds (reg.of_le (by exact_mod_cast len))
    have k7 : k ≤ 7 := kl ▸ len
    have fder : ‖iteratedFDeriv ℝ k f (A q)‖ ≤ B := by rw [aj q]; exact fb k k7
    have prod1 : (∏ m, ‖dirs m‖) = 1 := by
      have e := prod (ContinuousLinearMap.id ℝ Plane)
      rw [show (fun b => ‖(ContinuousLinearMap.id ℝ Plane) (partialDir b)‖) =
          (fun _ : Bool => (1 : ℝ)) from funext idnorm] at e
      simpa [ds, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate] using e
    have prodA : (∏ m, ‖A (dirs m)‖) = (1 / r) ^ i := by
      rw [prod A]
      simp [ds, ax, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
    have Xn : ‖X‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun p => by simpa [X] using norm_fst_le p)
    have ψbound : ‖iteratedFDeriv ℝ k ψ q‖ ≤ P := by
      have b := affine_jet_norm (g := φ) (L := X) (c := 0) (x := q) (k := k)
        (by rw [zero_add]; exact cr.of_le (by exact_mod_cast k7)) P0
        (by rw [zero_add]; exact (curve q.1 hq.1).bound k k7) Xn
      rw [show (fun p => φ (0 + X p)) = ψ by funext p; rw [zero_add]; rfl, one_pow, mul_one] at b
      exact b
    have φpart := (iteratedFDeriv ℝ k ψ q).le_of_opNorm_le ψbound dirs
    rw [prod1, mul_one] at φpart
    have fpart := (iteratedFDeriv ℝ k f (A q)).le_of_opNorm_le fder (fun m => A (dirs m))
    rw [prodA] at fpart
    have eqd : iteratedFDeriv ℝ k (f ∘ A) q =
        (iteratedFDeriv ℝ k f (A q)).compContinuousLinearMap (fun _ => A) := by
      simpa only [zero_add, Function.comp_def] using affine_jet A 0 q k
        (by rw [zero_add]; exact tr.of_le (by exact_mod_cast k7))
    rw [value, show F = (fun t => ψ t + r^2 • (f ∘ A) t) from rfl,
      fun_iteratedFDeriv_add_apply (pr.of_le (by exact_mod_cast k7))
        ((sr.of_le (by exact_mod_cast k7)).const_smul _),
      iteratedFDeriv_const_smul_apply' (sr.of_le (by exact_mod_cast k7)), eqd]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have b : |(iteratedFDeriv ℝ k ψ q) dirs +
        r^2 * (iteratedFDeriv ℝ k f (A q)) (fun m => A (dirs m))| ≤ P + r^2 * (B * (1 / r) ^ i) := by
      refine (abs_add_le ..).trans (add_le_add φpart ?_)
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact mul_le_mul_of_nonneg_left fpart (sq_nonneg r)
    have pow : r ^ (i - 2) ≤ 1 := pow_le_one₀ rp.le r1
    have pbound : P ≤ P / r ^ (i - 2) := le_div_self P0 (pow_pos rp _) pow
    have nbound : r^2 * (B * (1 / r) ^ i) ≤ B / r ^ (i - 2) := by
      by_cases i2 : 2 ≤ i
      · have e : (1 / r) ^ i = (1 / r) ^ (i - 2) * (1 / r) ^ 2 := by
          rw [← pow_add, show i - 2 + 2 = i by omega]
        rw [e]
        simp only [div_pow, one_pow]
        field_simp [rp.ne']
        exact le_rfl
      · have i2' : i ≤ 2 := by omega
        have e : i - 2 = 0 := by omega
        rw [e, pow_zero, div_one]
        have b' : r^2 * (1 / r) ^ i ≤ 1 := by
          rw [one_div, inv_pow, ← div_eq_mul_inv]
          apply (div_le_iff₀ (pow_pos rp _)).mpr
          simpa using pow_le_pow_of_le_one rp.le r1 i2'
        nlinarith only [mul_le_mul_of_nonneg_left b' B0]
    exact b.trans (by rw [add_div]; exact add_le_add pbound nbound)
  refine ⟨fun q hq => ?_, ?_⟩
  · obtain ⟨F, eq, reg, _⟩ := germ q hq
    exact reg.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem eq hq
  intro x hx L hL
  let q : Plane := (x, L)
  have hq : q ∈ d := ⟨hx, hL⟩
  obtain ⟨F, eq, reg, bd⟩ := germ q hq
  refine ⟨?_, fun ip => ?_, fun _ jq => ?_⟩
  · have same : mixed I Λ i j g x L = F q := eq.eq_of_nhdsWithin hq
    rw [same]
    exact bd
  · have df := (reg.differentiableAt (by exact_mod_cast (show 7 - i - j ≠ 0 by omega))).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x L))
    exact df.differentiableAt.differentiableWithinAt.congr_of_eventuallyEq_of_mem (slice_x_eq eq hq) hx
  · have df := (reg.differentiableAt (by exact_mod_cast (show 7 - i - j ≠ 0 by omega))).hasFDerivAt.comp_hasDerivAt L
      ((hasDerivAt_const L x).prodMk (hasDerivAt_id' L))
    exact df.differentiableAt.differentiableWithinAt.congr_of_eventuallyEq_of_mem (slice_L_eq eq hq) hL

/-- Order-5/2 weighted bounds on the numerical glued bridge graph of every
RK approximant (`5 + 2 = 7`). -/
theorem glued_mixed_five {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ}
    {U : Uniform} {w : Wing} {d r h A E M W C K Q ℓ B D P : ℝ}
    {S : Plane → ℝ} {e : Plane ≃ₜ Plane} {a : ℝ → ℝ} {N : ℝ → ℕ} {y : ℝ → ℝ}
    (g : HighBridgeSeed T J φ U w d r h A E M W C K Q ℓ B S e a N y)
    (valid : U.valid) (rp : 0 < r) (r1 : r ≤ 1) (B0 : 0 ≤ B) (_D0 : 0 ≤ D) (P0 : 0 ≤ P)
    (small : U.driftHi * h * r^2 < U.δ / 8)
    (curve : ∀ x, |x| < 3 * U.δ → JetBound (𝕜 := ℝ) 7 P φ x)
    (jets : ∀ L ∈ Icc U.Llo U.Lhi, ∀ t ∈ Icc (3 * U.δ / 4) (a L), ∀ i ≤ N L + 1,
      let q := scaledPhase T J φ w d r h S i
      ∃ c : TargetChart q (t, L), ContDiffAt ℝ 7 c.phase (target q (t, L)) ∧
        ContDiffAt ℝ 7 c.height (target q (t, L)) ∧
        ∀ k ≤ 7, ‖iteratedFDeriv ℝ k c.height (target q (t, L))‖ ≤ D) :
    jetBounds (fun x L => gluedHeight T J φ U w d r h S a N (outward w * x, L))
      (bridge U.δ w) (Icc U.Llo U.Lhi) 5 2 (fun i => (P + max B D) / r ^ (i - 2)) := by
  apply physical_mixed_from_local_five w rp r1 (B0.trans (le_max_left B D)) P0
  · cases w <;> simp only [bridge] <;> apply uniqueDiffOn_Icc <;> linarith only [valid.1]
  · exact uniqueDiffOn_Icc valid.2.1
  · intro x hx
    have absx : |x| < 3 * U.δ := by
      cases w <;> simp only [bridge, mem_Icc] at hx <;>
        exact abs_lt.mpr ⟨by linarith only [hx.1, valid.1], by linarith only [hx.2, valid.1]⟩
    exact curve x absx
  · intro q hq
    exact g.glued_local valid rp r1 B0 small curve jets q hq

/-- Order-5/2 weighted bounds on the numerical collar excess of every RK approximant. -/
theorem collar_mixed_five {U : Uniform} {φ : ℝ → ℝ} {S : Plane → ℝ} {r B : ℝ}
    (valid : U.valid) (w : Wing) (jet : boundedJointJet 7 B S) :
    jetBounds (fun x L => (φ x + r^2 * S (x, L)) - φ x) (collar U.δ w) (Icc U.Llo U.Lhi)
      5 2 (fun _ => B * r^2) := by
  apply literal_mixed_bounds (n := 7) (f := fun p => r^2 * S p) (by decide)
    (collar_uniqueDiff valid w) (uniqueDiffOn_Icc valid.2.1)
  · intro p _
    change φ p.1 + r^2 * S p - φ p.1 = r^2 * S p
    ring
  · exact scaled_joint_jet jet

end OrderFiveLocal

section ClosedRectangleCalculus

/-- A Lipschitz function on a nontrivial closed interval `[a, b]` has bounded
within-derivative everywhere on `[a, b]`, including at both closed endpoints. -/
theorem derivWithin_le_of_lipschitz_Icc {a b M x h' : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (_M0 : 0 ≤ M)
    (lip : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |h u - h v| ≤ M * |u - v|)
    (hx : x ∈ Icc a b) (hd : HasDerivWithinAt h h' (Icc a b) x) :
    |h'| ≤ M := by
  have hxcl : x ∈ closure (Icc a b \ {x}) := by
    by_cases hax : a < x
    · have hsub : Ico a x ⊆ Icc a b \ {x} := fun y hy => ⟨⟨hy.1, hy.2.le.trans hx.2⟩, hy.2.ne⟩
      refine closure_mono hsub ?_
      rw [closure_Ico hax.ne]
      exact ⟨hax.le, le_rfl⟩
    · have hxa : x = a := le_antisymm (not_lt.mp hax) hx.1
      subst hxa
      have hsub : Ioc x b ⊆ Icc x b \ {x} := fun y hy => ⟨⟨hy.1.le, hy.2⟩, hy.1.ne'⟩
      refine closure_mono hsub ?_
      rw [closure_Ioc hab.ne]
      exact ⟨le_rfl, hab.le⟩
  have : NeBot (𝓝[Icc a b \ {x}] x) := mem_closure_iff_nhdsWithin_neBot.mp hxcl
  have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hd).norm
  have hbd : ∀ᶠ y in 𝓝[Icc a b \ {x}] x, ‖slope h x y‖ ≤ M := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hy.2
    rw [slope_def_field, Real.norm_eq_abs, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hne)).mpr (lip y hy.1 x hx)
  simpa only [Real.norm_eq_abs] using le_of_tendsto ht hbd

theorem rect_closure_interior {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Icc a b ×ˢ Icc c d ⊆ closure (interior (Icc a b ×ˢ Icc c d)) := by
  rw [interior_prod_eq, interior_Icc, interior_Icc, closure_prod_eq,
    closure_Ioo hab.ne, closure_Ioo hcd.ne]

/-- Exact symmetry of `dx I` and `dL Λ` on a closed rectangle `I ×ˢ Λ` for any
`C^2` graph, including at all boundary faces and corners. -/
theorem commute_dx_dL_on_rect {a b c d : ℝ} {G : Graph}
    (hab : a < b) (hcd : c < d)
    (hG : ContDiffOn ℝ 2 (Function.uncurry G) (Icc a b ×ˢ Icc c d)) :
    EqOn (Function.uncurry (dx (Icc a b) (dL (Icc c d) G)))
      (Function.uncurry (dL (Icc c d) (dx (Icc a b) G))) (Icc a b ×ˢ Icc c d) := by
  let I := Icc a b
  let Λ := Icc c d
  let s := I ×ˢ Λ
  have uniI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have uniL : UniqueDiffOn ℝ Λ := uniqueDiffOn_Icc hcd
  have uni : UniqueDiffOn ℝ s := uniI.prod uniL
  have subCl : s ⊆ closure (interior s) := rect_closure_interior hab hcd
  have diffG : DifferentiableOn ℝ (Function.uncurry G) s := hG.differentiableOn (by decide)
  have hL : ContDiffOn ℝ 1 (Function.uncurry (dL Λ G)) s :=
    partial_within_regular uniI uniL hG false
  have hx : ContDiffOn ℝ 1 (Function.uncurry (dx I G)) s :=
    partial_within_regular uniI uniL hG true
  have eqL : EqOn (Function.uncurry (dL Λ G))
      ((ContinuousLinearMap.apply ℝ ℝ (0, 1)) ∘ fderivWithin ℝ (Function.uncurry G) s) s :=
    partial_within_column uniI uniL diffG false
  have eqx : EqOn (Function.uncurry (dx I G))
      ((ContinuousLinearMap.apply ℝ ℝ (1, 0)) ∘ fderivWithin ℝ (Function.uncurry G) s) s :=
    partial_within_column uniI uniL diffG true
  have hdf := hG.fderivWithin (m := 1) uni (by decide)
  rintro ⟨x, L⟩ hp
  have lhs_fd : fderivWithin ℝ (Function.uncurry (dL Λ G)) s (x, L) (1, 0) =
      fderivWithin ℝ (fderivWithin ℝ (Function.uncurry G) s) s (x, L) (1, 0) (0, 1) := by
    have df := (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp_hasFDerivWithinAt (x, L)
      ((hdf.differentiableOn one_ne_zero (x, L) hp).hasFDerivWithinAt)
    have d_rhs := (df.congr eqL (eqL hp)).fderivWithin (uni (x, L) hp)
    rw [d_rhs]
    rfl
  have hsymm : fderivWithin ℝ (fderivWithin ℝ (Function.uncurry G) s) s (x, L) (1, 0) (0, 1) =
      fderivWithin ℝ (fderivWithin ℝ (Function.uncurry G) s) s (x, L) (0, 1) (1, 0) :=
    ((hG (x, L) hp).isSymmSndFDerivWithinAt (by simp) uni (subCl hp) hp).eq (1, 0) (0, 1)
  have rhs_fd : fderivWithin ℝ (Function.uncurry (dx I G)) s (x, L) (0, 1) =
      fderivWithin ℝ (fderivWithin ℝ (Function.uncurry G) s) s (x, L) (0, 1) (1, 0) := by
    have df := (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp_hasFDerivWithinAt (x, L)
      ((hdf.differentiableOn one_ne_zero (x, L) hp).hasFDerivWithinAt)
    have d_rhs := (df.congr eqx (eqx hp)).fderivWithin (uni (x, L) hp)
    rw [d_rhs]
    rfl
  change Function.uncurry (partialWithin I Λ true (dL Λ G)) (x, L) =
    Function.uncurry (partialWithin I Λ false (dx I G)) (x, L)
  rw [partial_within_column uniI uniL (hL.differentiableOn one_ne_zero) true hp,
    partial_within_column uniI uniL (hx.differentiableOn one_ne_zero) false hp]
  exact (lhs_fd.trans hsymm).trans rhs_fd.symm

/-- Iterated symmetry `dx I ((dL Λ)^[2] G) = (dL Λ)^[2] (dx I G)` on `I ×ˢ Λ`. -/
theorem commute_dx_dL_two_on_rect {a b c d : ℝ} {G : Graph}
    (hab : a < b) (hcd : c < d)
    (hG : ContDiffOn ℝ 3 (Function.uncurry G) (Icc a b ×ˢ Icc c d)) :
    EqOn (Function.uncurry (dx (Icc a b) ((dL (Icc c d))^[2] G)))
      (Function.uncurry ((dL (Icc c d))^[2] (dx (Icc a b) G))) (Icc a b ×ˢ Icc c d) := by
  let I := Icc a b
  let Λ := Icc c d
  let s := I ×ˢ Λ
  have uniI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have uniL : UniqueDiffOn ℝ Λ := uniqueDiffOn_Icc hcd
  have h1 : ContDiffOn ℝ 2 (Function.uncurry (dL Λ G)) s :=
    partial_within_regular uniI uniL hG false
  have c1 : EqOn (Function.uncurry (dx I (dL Λ G))) (Function.uncurry (dL Λ (dx I G))) s :=
    commute_dx_dL_on_rect hab hcd (hG.of_le (by decide))
  have c2 : EqOn (Function.uncurry (dx I (dL Λ (dL Λ G))))
      (Function.uncurry (dL Λ (dx I (dL Λ G)))) s :=
    commute_dx_dL_on_rect hab hcd h1
  rintro ⟨x, L⟩ hp
  have c1L : EqOn (Function.uncurry (dL Λ (dx I (dL Λ G))))
      (Function.uncurry (dL Λ (dL Λ (dx I G)))) s := by
    intro q hq
    change derivWithin (fun l => dx I (dL Λ G) q.1 l) Λ q.2 =
      derivWithin (fun l => dL Λ (dx I G) q.1 l) Λ q.2
    exact derivWithin_congr (fun l hl => c1 (show (q.1, l) ∈ s from ⟨hq.1, hl⟩)) (c1 hq)
  exact (c2 hp).trans (c1L hp)

/-- Slice `EqOn` is preserved by `dx I`. -/
theorem eqOn_dx {I Λ : Set ℝ} {G H : Graph}
    (hGH : EqOn (Function.uncurry G) (Function.uncurry H) (I ×ˢ Λ)) :
    EqOn (Function.uncurry (dx I G)) (Function.uncurry (dx I H)) (I ×ˢ Λ) := by
  intro q hq
  change derivWithin (fun t => G t q.2) I q.1 = derivWithin (fun t => H t q.2) I q.1
  exact derivWithin_congr (fun t ht => hGH (show (t, q.2) ∈ I ×ˢ Λ from ⟨ht, hq.2⟩)) (hGH hq)

/-- Slice `EqOn` is preserved by `(dx I)^[k]`. -/
theorem eqOn_dx_iterate {I Λ : Set ℝ} {G H : Graph} (k : ℕ)
    (hGH : EqOn (Function.uncurry G) (Function.uncurry H) (I ×ˢ Λ)) :
    EqOn (Function.uncurry ((dx I)^[k] G)) (Function.uncurry ((dx I)^[k] H)) (I ×ˢ Λ) := by
  induction k generalizing G H with
  | zero => exact hGH
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact eqOn_dx (ih hGH)

/-- Slice `EqOn` is preserved by `(dL Λ)^[j]`. -/
theorem eqOn_dL_iterate {I Λ : Set ℝ} {G H : Graph} (j : ℕ)
    (hGH : EqOn (Function.uncurry G) (Function.uncurry H) (I ×ˢ Λ)) :
    EqOn (Function.uncurry ((dL Λ)^[j] G)) (Function.uncurry ((dL Λ)^[j] H)) (I ×ˢ Λ) := by
  induction j generalizing G H with
  | zero => exact hGH
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have step := ih hGH
    intro q hq
    change derivWithin (fun l => ((dL Λ)^[j] G) q.1 l) Λ q.2 =
      derivWithin (fun l => ((dL Λ)^[j] H) q.1 l) Λ q.2
    exact derivWithin_congr (fun l hl => step (show (q.1, l) ∈ I ×ˢ Λ from ⟨hq.1, hl⟩)) (step hq)

theorem ode_fifth_jet_upgrade {a b c d : ℝ} {I Λ : Set ℝ} {G : Graph} {Ψ : Plane → ℝ}
    {bound : ℕ → ℝ}
    (hab : a < b) (hI : I = Icc a b) (hcd : c < d) (hΛ : Λ = Icc c d) (hb5 : 0 ≤ bound 5)
    (rg : ContDiffOn ℝ 6 (Function.uncurry G) (I ×ˢ Λ))
    (jb4 : jetBounds G I Λ 4 2 bound)
    (ode : EqOn (Function.uncurry (dx I G)) Ψ (I ×ˢ Λ))
    (rΨ : ContDiffOn ℝ 6 Ψ (I ×ˢ Λ))
    (lip4 : ∀ j ≤ 2, ∀ x ∈ I, ∀ y ∈ I, ∀ L ∈ Λ,
      |mixed I Λ 4 j G x L - mixed I Λ 4 j G y L| ≤ bound 5 * |x - y|) :
    jetBounds G I Λ 5 2 bound := by
  subst hI hΛ
  let s := Icc a b ×ˢ Icc c d
  have uniX : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have uniL : UniqueDiffOn ℝ (Icc c d) := uniqueDiffOn_Icc hcd
  have dx_dL_eq (j : ℕ) (hj : j ≤ 2) :
      EqOn (Function.uncurry (dx (Icc a b) ((dL (Icc c d))^[j] G)))
        (Function.uncurry ((dL (Icc c d))^[j] (Function.curry Ψ))) s := by
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · exact ode
    · exact (commute_dx_dL_on_rect hab hcd (rg.of_le (by decide))).trans
        (eqOn_dL_iterate 1 ode)
    · exact (commute_dx_dL_two_on_rect hab hcd (rg.of_le (by decide))).trans
        (eqOn_dL_iterate 2 ode)
  have hΨ_reg (j : ℕ) (hj : j ≤ 2) :
      ContDiffOn ℝ 4 (Function.uncurry ((dL (Icc c d))^[j] (Function.curry Ψ))) s := by
    have hw := word_within_regular (g := Function.curry Ψ) (n := 6) uniX uniL rΨ
      (List.replicate j false) (by simp; omega)
    have hfold : withinWord (Icc a b) (Icc c d) (List.replicate j false) (Function.curry Ψ) =
        (dL (Icc c d))^[j] (Function.curry Ψ) := by
      simpa [mixed] using word_mixed (Icc a b) (Icc c d) (Function.curry Ψ) 0 j
    rw [hfold] at hw
    have hsub : 6 - (List.replicate j false).length ≥ 4 := by simp; omega
    exact hw.of_le (by exact_mod_cast hsub)
  have diff4 (j : ℕ) (hj : j ≤ 2) {x L : ℝ} (hx : x ∈ Icc a b) (hL : L ∈ Icc c d) :
      DifferentiableWithinAt ℝ (mixed (Icc a b) (Icc c d) 4 j G · L) (Icc a b) x := by
    let H := (dL (Icc c d))^[j] (Function.curry Ψ)
    have h3reg : ContDiffOn ℝ 1 (Function.uncurry ((dx (Icc a b))^[3] H)) s := by
      have hw := word_within_regular (g := H) (n := 4) uniX uniL (hΨ_reg j hj)
        (List.replicate 3 true) (by simp)
      have hfold : withinWord (Icc a b) (Icc c d) (List.replicate 3 true) H =
          (dx (Icc a b))^[3] H := by
        simpa [mixed] using word_mixed (Icc a b) (Icc c d) H 3 0
      rw [hfold] at hw
      exact hw.of_le (by simp)
    have heq4 : EqOn (Function.uncurry (mixed (Icc a b) (Icc c d) 4 j G))
        (Function.uncurry ((dx (Icc a b))^[3] H)) s := by
      have h4def : mixed (Icc a b) (Icc c d) 4 j G =
          (dx (Icc a b))^[3] (dx (Icc a b) ((dL (Icc c d))^[j] G)) := by
        change (dx (Icc a b))^[3 + 1] ((dL (Icc c d))^[j] G) = _
        rw [Function.iterate_succ']
        rfl
      rw [h4def]
      exact eqOn_dx_iterate 3 (dx_dL_eq j hj)
    have hslice : (mixed (Icc a b) (Icc c d) 4 j G · L) =ᶠ[𝓝[Icc a b] x]
        fun t => ((dx (Icc a b))^[3] H) t L :=
      slice_x_eq (p := (x, L)) (eventually_nhdsWithin_of_forall fun _ h => heq4 h) ⟨hx, hL⟩
    have hdf := (h3reg.differentiableOn one_ne_zero (x, L) ⟨hx, hL⟩).hasFDerivWithinAt
    have hdx := hdf.comp_hasDerivWithinAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x L)).hasDerivWithinAt
      (fun t ht => show (t, L) ∈ s from ⟨ht, hL⟩)
    exact hdx.differentiableWithinAt.congr_of_eventuallyEq_of_mem hslice hx
  have cont5 (j : ℕ) (hj : j ≤ 2) :
      ContinuousOn (Function.uncurry (mixed (Icc a b) (Icc c d) 5 j G)) s := by
    let H := (dL (Icc c d))^[j] (Function.curry Ψ)
    have h4reg : ContDiffOn ℝ 0 (Function.uncurry ((dx (Icc a b))^[4] H)) s := by
      have hw := word_within_regular (g := H) (n := 4) uniX uniL (hΨ_reg j hj)
        (List.replicate 4 true) (by simp)
      have hfold : withinWord (Icc a b) (Icc c d) (List.replicate 4 true) H =
          (dx (Icc a b))^[4] H := by
        simpa [mixed] using word_mixed (Icc a b) (Icc c d) H 4 0
      rw [hfold] at hw
      exact hw.of_le (by simp)
    have heq5 : EqOn (Function.uncurry (mixed (Icc a b) (Icc c d) 5 j G))
        (Function.uncurry ((dx (Icc a b))^[4] H)) s := by
      have h5def : mixed (Icc a b) (Icc c d) 5 j G =
          (dx (Icc a b))^[4] (dx (Icc a b) ((dL (Icc c d))^[j] G)) := by
        change (dx (Icc a b))^[4 + 1] ((dL (Icc c d))^[j] G) = _
        rw [Function.iterate_succ']
        rfl
      rw [h5def]
      exact eqOn_dx_iterate 4 (dx_dL_eq j hj)
    exact h4reg.continuousOn.congr heq5
  intro i hi j hj
  by_cases hi4 : i ≤ 4
  · obtain ⟨hc, hpt⟩ := jb4 i hi4 j hj
    refine ⟨hc, fun x hx L hL => ?_⟩
    obtain ⟨hb, _, hLdiff⟩ := hpt x hx L hL
    refine ⟨hb, fun ip5 => ?_, hLdiff⟩
    by_cases ip4 : i < 4
    · exact (hpt x hx L hL).2.1 ip4
    · have hi_eq : i = 4 := by omega
      subst hi_eq
      exact diff4 j hj hx hL
  · have hi_eq : i = 5 := by omega
    subst hi_eq
    refine ⟨cont5 j hj, fun x hx L hL => ?_⟩
    refine ⟨?_, fun hlt => (Nat.lt_irrefl 5 hlt).elim, fun _ => by omega⟩
    have hdiff := diff4 j hj hx hL
    have hderiv : HasDerivWithinAt (mixed (Icc a b) (Icc c d) 4 j G · L)
        (mixed (Icc a b) (Icc c d) 5 j G x L) (Icc a b) x := by
      change HasDerivWithinAt (mixed (Icc a b) (Icc c d) 4 j G · L)
        (derivWithin (mixed (Icc a b) (Icc c d) 4 j G · L) (Icc a b) x) (Icc a b) x
      exact hdiff.hasDerivWithinAt
    exact derivWithin_le_of_lipschitz_Icc hab hb5 (fun u hu v hv => lip4 j hj u hu v hv L hL)
      hx hderiv

/-- Pointwise limit of `jetBounds 5 2` graphs inherits `jetBounds 4 2` and the
`B 5`-Lipschitz bound on every 4th spatial derivative `(4, j)` for `j ≤ 2`. -/
theorem lipschitz_fourth_of_joint_limit {ι : Type*} (u : Ultrafilter ι) {a b c d : ℝ}
    {I Λ : Set ℝ} {f : ι → Graph} {g : Graph} {B : ℕ → ℝ}
    (hab : a < b) (hI : I = Icc a b) (hcd : c < d) (hΛ : Λ = Icc c d)
    (rg : ContDiffOn ℝ 6 (Function.uncurry g) (I ×ˢ Λ))
    (rf : ∀ α, ContDiffOn ℝ 6 (Function.uncurry (f α)) (I ×ˢ Λ))
    (lim : ∀ p ∈ I ×ˢ Λ, ∀ k ≤ 6, Tendsto
      (fun α => iteratedFDerivWithin ℝ k (Function.uncurry (f α)) (I ×ˢ Λ) p)
      (u : Filter ι)
      (𝓝 (iteratedFDerivWithin ℝ k (Function.uncurry g) (I ×ˢ Λ) p)))
    (mixed5 : ∀ α, jetBounds (f α) I Λ 5 2 B) :
    jetBounds g I Λ 4 2 B ∧
      ∀ j ≤ 2, ∀ x ∈ I, ∀ y ∈ I, ∀ L ∈ Λ,
        |mixed I Λ 4 j g x L - mixed I Λ 4 j g y L| ≤ B 5 * |x - y| := by
  subst hI hΛ
  let s := Icc a b ×ˢ Icc c d
  have uniX : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have uniL : UniqueDiffOn ℝ (Icc c d) := uniqueDiffOn_Icc hcd
  have jb4 : jetBounds g (Icc a b) (Icc c d) 4 2 B :=
    mixed_of_joint_limit u uniX uniL rg rf lim fun α i hi j hj =>
      ⟨(mixed5 α i (by omega) j hj).1, fun x hx L hL =>
        ⟨((mixed5 α i (by omega) j hj).2 x hx L hL).1,
         fun hi4 => ((mixed5 α i (by omega) j hj).2 x hx L hL).2.1 (by omega),
         ((mixed5 α i (by omega) j hj).2 x hx L hL).2.2⟩⟩
  refine ⟨jb4, fun j hj x hx y hy L hL => ?_⟩
  let ds := List.replicate 4 true ++ List.replicate j false
  have len : ds.length ≤ 6 := by simp [ds]; omega
  obtain ⟨k, klen, v, val⟩ := word_within_value uniX uniL ds
  have k6 : k ≤ 6 := klen ▸ len
  have val_eq (G : Graph) (sm : ContDiffOn ℝ 6 (Function.uncurry G) s) (z : ℝ) (hz : z ∈ Icc a b) :
      mixed (Icc a b) (Icc c d) 4 j G z L = iteratedFDerivWithin ℝ k (Function.uncurry G) s (z, L) v := by
    have e := val G (sm.of_le (by exact_mod_cast k6)) (z, L) ⟨hz, hL⟩
    rw [word_mixed] at e
    exact e
  have tpt (z : ℝ) (hz : z ∈ Icc a b) :
      Tendsto (fun α => mixed (Icc a b) (Icc c d) 4 j (f α) z L) (u : Filter ι)
        (𝓝 (mixed (Icc a b) (Icc c d) 4 j g z L)) := by
    have tl := ((continuous_eval_const v).tendsto _).comp (lim (z, L) ⟨hz, hL⟩ k k6)
    rw [← val_eq g rg z hz] at tl
    exact tl.congr' (Eventually.of_forall fun α => (val_eq (f α) (rf α) z hz).symm)
  have lip_α (α : ι) : |mixed (Icc a b) (Icc c d) 4 j (f α) x L -
      mixed (Icc a b) (Icc c d) 4 j (f α) y L| ≤ B 5 * |x - y| := by
    have m4 := mixed5 α 4 (by decide) j hj
    have hdiff : ∀ z ∈ Icc a b, DifferentiableWithinAt ℝ (mixed (Icc a b) (Icc c d) 4 j (f α) · L) (Icc a b) z :=
      fun z hz => (m4.2 z hz L hL).2.1 (by decide)
    have hbd : ∀ z ∈ Icc a b,
        ‖derivWithin (mixed (Icc a b) (Icc c d) 4 j (f α) · L) (Icc a b) z‖ ≤ B 5 := by
      intro z hz
      exact ((mixed5 α 5 le_rfl j hj).2 z hz L hL).1
    simpa only [Real.norm_eq_abs] using
      (convex_Icc a b).norm_image_sub_le_of_norm_derivWithin_le hdiff hbd hy hx
  exact le_of_tendsto ((tpt x hx).sub (tpt y hy)).abs (Eventually.of_forall lip_α)

end ClosedRectangleCalculus

section UpgradedBridge

theorem bridge_endpoints (valid : 0 < δ) (w : Wing) :
    ∃ a b : ℝ, a < b ∧ bridge δ w = Icc a b := by
  cases w
  · exact ⟨-δ, 0, by linarith, rfl⟩
  · exact ⟨0, δ, valid, rfl⟩

theorem collar_endpoints (valid : 0 < δ) (w : Wing) :
    ∃ a b : ℝ, a < b ∧ collar δ w = Icc a b := by
  cases w
  · exact ⟨-2 * δ, -δ / 2, by linarith, rfl⟩
  · exact ⟨δ / 2, 2 * δ, by linarith, rfl⟩

/-- Upgrades `AdmissionJets.flow_bridge_of_actual_steps` to export
`jetBounds (Function.curry g) (bridge U.δ w) Λ 5 2` and
`jetBounds (fun x L => (φ x + r^2 * Sf (x, L)) - φ x) (collar U.δ w) Λ 5 2`
without any enlargement of the collar/bridge constants. -/
theorem flow_bridge_of_actual_steps_five {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ}
    {U : Uniform} {w : Wing} {d r A E M W C K Q ℓ B D P Bt Kf : ℝ}
    {h : ℕ → ℝ} {S : ℕ → Plane → ℝ} {e : ℕ → Plane ≃ₜ Plane}
    {a : ℕ → ℝ → ℝ} {N : ℕ → ℝ → ℕ} {y : ℕ → ℝ → ℝ}
    (u : Ultrafilter ℕ)
    (valid : U.valid) (region : U.stageRegion = ball 0 d) (graphRegion : U.graphRegion = ball 0 (d / 2))
    (lo : U.driftLo = 1 / 16) (hi : U.driftHi = 1) (dp : 0 < d)
    (rp : 0 < r) (r1 : r ≤ 1) (B0 : 0 ≤ B) (D0 : 0 ≤ D) (P0 : 0 ≤ P) (Kf0 : 0 ≤ Kf)
    (rows : A06.RowBound T.1 Bt) (inv : A06.RowBound (inverseTable T).1 Bt)
    (wt : ∑ i, |T.2.1 i| ≤ Bt) (ord : orderTwo T)
    (bound : ∀ L ∈ Icc U.Llo U.Lhi, ∀ p, ‖p‖ ≤ d → ‖vector J (r^2) (r^2 * L) p‖ ≤ Kf)
    (lip : ∀ L ∈ Icc U.Llo U.Lhi, ∀ p q, ‖p‖ ≤ d → ‖q‖ ≤ d →
      ‖vector J (r^2) (r^2 * L) p - vector J (r^2) (r^2 * L) q‖ ≤ Kf * ‖p - q‖)
    (physReg : ∀ x ∈ collar U.δ w ∪ bridge U.δ w, ∀ L ∈ Icc U.Llo U.Lhi, ∀ qy,
      ‖(x, qy)‖ ≤ 3 * d / 8 → ContDiffAt ℝ ω (physicalRates J) ((x, qy), (r^2, r^2 * L)))
    (curve : ∀ x, |x| < 3 * U.δ → JetBound (𝕜 := ℝ) 7 P φ x)
    (hp : ∀ i, 0 < h i) (hlim : Tendsto h (u : Filter ℕ) (𝓝 0))
    (small : ∀ i, U.driftHi * h i * r^2 < U.δ / 8)
    (seed : ∀ i, HighBridgeSeed T J φ U w d r (h i) A E M W C K Q ℓ B (S i) (e i) (a i) (N i) (y i))
    (jets : ∀ i, ∀ L ∈ Icc U.Llo U.Lhi, ∀ t ∈ Icc (3 * U.δ / 4) (a i L), ∀ k ≤ N i L + 1,
      let q := scaledPhase T J φ w d r (h i) (S i) k
      ∃ c : TargetChart q (t, L), ContDiffAt ℝ 7 c.phase (target q (t, L)) ∧
        ContDiffAt ℝ 7 c.height (target q (t, L)) ∧
        ∀ m ≤ 7, ‖iteratedFDeriv ℝ m c.height (target q (t, L))‖ ≤ D)
    (room : ∀ i, ∀ x ∈ collar U.δ w ∪ bridge U.δ w, ∀ L ∈ Icc U.Llo U.Lhi,
      ‖(x, gluedHeight T J φ U w d r (h i) (S i) (a i) (N i) (outward w * x, L))‖ ≤ 3 * d / 8) :
    ∃ Sf g : Plane → ℝ, FlowCollarData J U φ w d r B Sf ∧
      jetBounds (fun x L => (φ x + r^2 * Sf (x, L)) - φ x) (collar U.δ w) (Icc U.Llo U.Lhi)
        5 2 (fun _ => B * r^2) ∧
      (∀ p ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi, g p = φ p.1 + r^2 * Sf p) ∧
      jetBounds (Function.curry g) (bridge U.δ w) (Icc U.Llo U.Lhi) 5 2
        (fun i => (P + max B D) / r ^ (i - 2)) ∧
      (∀ x ∈ collar U.δ w ∪ bridge U.δ w, ∀ L ∈ Icc U.Llo U.Lhi, ‖(x, g (x, L))‖ ≤ 3 * d / 8 ∧
        let v := parts J (r^2) (r^2 * L) (x, g (x, L))
        r^2 * v.2 = derivWithin (fun t => g (t, L)) (collar U.δ w ∪ bridge U.δ w) x * v.1 ∧
          v.1 ∈ Icc (r^2 / 16) (3 * r^2)) ∧
      (∀ p, Tendsto (fun i => S i p) (u : Filter ℕ) (𝓝 (Sf p))) ∧
      (∀ p ∈ (collar U.δ w ∪ bridge U.δ w) ×ˢ Icc U.Llo U.Lhi,
        Tendsto (fun i => gluedHeight T J φ U w d r (h i) (S i) (a i) (N i) (outward w * p.1, p.2))
          (u : Filter ℕ) (𝓝 (g p))) := by
  obtain ⟨Sf, g, flowCollar, same, _bridge4, lawAll, Slim, hgLim, _⟩ :=
    flow_bridge_of_actual_steps u valid region graphRegion lo hi dp rp r1 B0 D0 P0 Kf0
      rows inv wt ord bound lip curve hp hlim small seed jets room
  let I := collar U.δ w ∪ bridge U.δ w
  let Λ := Icc U.Llo U.Lhi
  let s := I ×ˢ Λ
  let f := fun i (p : Plane) => gluedHeight T J φ U w d r (h i) (S i) (a i) (N i) (outward w * p.1, p.2)
  let J₀ := P + max B D * (1 / r) ^ 7
  have J0 : 0 ≤ J₀ := by dsimp [J₀]; positivity
  have uniX := paste_unique valid.1 w
  have uniL : UniqueDiffOn ℝ Λ := uniqueDiffOn_Icc valid.2.1
  have conv : Convex ℝ s := (paste_convex valid.1 w).prod (convex_Icc ..)
  have uni := uniX.prod uniL
  have smooth (i : ℕ) : ContDiffOn ℝ 7 (f i) s ∧ ∀ p ∈ s, ∀ k ≤ 7, ‖iteratedFDerivWithin ℝ k (f i) s p‖ ≤ J₀ :=
    (seed i).paste_joint valid rp r1 B0 P0 (small i) curve (jets i)
  obtain ⟨g', g'Reg, _g'Bound, g'Lim, g'Jets⟩ :=
    convex_joint_limit (f := f) u 6 conv uni J0 (fun i => (smooth i).1) (fun i => (smooth i).2)
  have gg' : EqOn g g' s := fun p hp => tendsto_nhds_unique (hgLim p hp) (g'Lim p hp)
  have gReg : ContDiffOn ℝ 6 g s := g'Reg.congr gg'
  have gJets (p : Plane) (hp : p ∈ s) (k : ℕ) (hk : k ≤ 6) :
      Tendsto (fun i => iteratedFDerivWithin ℝ k (f i) s p) (u : Filter ℕ)
        (𝓝 (iteratedFDerivWithin ℝ k g s p)) := by
    have e : iteratedFDerivWithin ℝ k g s p = iteratedFDerivWithin ℝ k g' s p :=
      iteratedFDerivWithin_congr gg' hp k
    rw [e]
    exact g'Jets p hp k hk
  let Ψ : Plane → ℝ := fun q =>
    r^2 * (parts J (r^2) (r^2 * q.2) (q.1, g q)).2 / (parts J (r^2) (r^2 * q.2) (q.1, g q)).1
  have rΨ : ContDiffOn ℝ 6 Ψ s := by
    intro q hq
    have hrm : ‖(q.1, g q)‖ ≤ 3 * d / 8 := (lawAll q.1 hq.1 q.2 hq.2).1
    have hpr : ContDiffAt ℝ ω (physicalRates J) ((q.1, g q), (r^2, r^2 * q.2)) :=
      physReg q.1 hq.1 q.2 hq.2 (g q) hrm
    have harg : ContDiffWithinAt ℝ 6 (fun z : Plane => ((z.1, g z), (r^2, r^2 * z.2))) s q := by
      have hgq : ContDiffWithinAt ℝ 6 g s q := gReg q hq
      exact (contDiffWithinAt_fst.prodMk hgq).prodMk
        (contDiffWithinAt_const.prodMk (contDiffWithinAt_const.mul contDiffWithinAt_snd))
    have hparts : ContDiffWithinAt ℝ 6 (fun z : Plane => parts J (r^2) (r^2 * z.2) (z.1, g z)) s q := by
      simpa only [Function.comp_def, physicalRates] using
        (hpr.of_le (by simp : (6 : ℕ∞ω) ≤ ω)).comp_contDiffWithinAt q harg
    have hnz : (parts J (r^2) (r^2 * q.2) (q.1, g q)).1 ≠ 0 := by
      have hv := (lawAll q.1 hq.1 q.2 hq.2).2.2.1
      linarith only [hv, sq_pos_of_pos rp]
    exact (contDiffWithinAt_const.mul hparts.snd).div hparts.fst hnz
  have hg_ode (x : ℝ) (hx : x ∈ I) (L : ℝ) (hL : L ∈ Λ) :
      dx I (Function.curry g) x L = Ψ (x, L) := by
    have hlaw := (lawAll x hx L hL).2
    have hnz : (parts J (r^2) (r^2 * L) (x, g (x, L))).1 ≠ 0 := by
      linarith only [hlaw.2.1, sq_pos_of_pos rp]
    exact eq_div_of_mul_eq hnz hlaw.1.symm
  -- 1. Upgrade bridge bounds to (5, 2)
  have bridgeUni := bridge_unique valid.1 w
  let K := bridge U.δ w
  let t := K ×ˢ Λ
  have tsub : t ⊆ s := fun p hp => ⟨Or.inr hp.1, hp.2⟩
  have tUni := bridgeUni.prod uniL
  obtain ⟨ab, bb, hbridge_ab, hbridge_K⟩ := bridge_endpoints valid.1 w
  have hb5_nonneg : 0 ≤ (P + max B D) / r ^ (5 - 2) := by
    have hB0 : 0 ≤ max B D := B0.trans (le_max_left B D)
    positivity
  have hbridge5 : jetBounds (Function.curry g) K Λ 5 2 (fun i => (P + max B D) / r ^ (i - 2)) := by
    have hlim_t : ∀ p ∈ t, ∀ k ≤ 6, Tendsto
        (fun i => iteratedFDerivWithin ℝ k (Function.uncurry (Function.curry (f i))) t p)
        (u : Filter ℕ) (𝓝 (iteratedFDerivWithin ℝ k (Function.uncurry (Function.curry g)) t p)) := by
      intro p hp k hk
      change Tendsto (fun i => iteratedFDerivWithin ℝ k (f i) t p) (u : Filter ℕ)
        (𝓝 (iteratedFDerivWithin ℝ k g t p))
      rw [iteratedFDerivWithin_subset tsub tUni uni (gReg.of_le (by exact_mod_cast hk)) hp]
      exact (gJets p (tsub hp) k hk).congr' (Eventually.of_forall fun i =>
        (iteratedFDerivWithin_subset tsub tUni uni
          ((smooth i).1.of_le (by exact_mod_cast (show k ≤ 7 by omega))) hp).symm)
    have hb4_lip := lipschitz_fourth_of_joint_limit (g := Function.curry g)
      (f := fun i => Function.curry (f i)) u hbridge_ab hbridge_K valid.2.1 rfl
      (gReg.mono tsub) (fun i => ((smooth i).1.of_le (by decide : (6 : ℕ∞ω) ≤ 7)).mono tsub)
      hlim_t (fun i => glued_mixed_five (seed i) valid rp r1 B0 D0 P0 (small i) curve (jets i))
    apply ode_fifth_jet_upgrade (G := Function.curry g) hbridge_ab hbridge_K valid.2.1 rfl
      hb5_nonneg (gReg.mono tsub) hb4_lip.1 _ (rΨ.mono tsub) hb4_lip.2
    rintro ⟨x, L⟩ ⟨hx, hL⟩
    have hdf : DifferentiableWithinAt ℝ (fun v => g (v, L)) I x :=
      ((gReg.differentiableOn (by decide) (x, L) ⟨Or.inr hx, hL⟩).hasFDerivWithinAt.comp_hasDerivWithinAt x
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x L)).hasDerivWithinAt
        (fun v hv => show (v, L) ∈ s from ⟨hv, hL⟩)).differentiableWithinAt
    have hd_sub : derivWithin (fun v => g (v, L)) K x = derivWithin (fun v => g (v, L)) I x :=
      (hdf.hasDerivWithinAt.mono (fun v hv => Or.inr hv)).derivWithin (bridgeUni x hx)
    change derivWithin (fun v => g (v, L)) K x = Ψ (x, L)
    rw [hd_sub]
    exact hg_ode x (Or.inr hx) L hL
  -- 2. Upgrade collar excess bounds to (5, 2)
  let Icol := collar U.δ w
  have colUni := collar_uniqueDiff valid w
  obtain ⟨ac, bc, hcol_ab, hcol_eq⟩ := collar_endpoints valid.1 w
  let Gcol : Graph := fun x L => (φ x + r^2 * Sf (x, L)) - φ x
  let Gcol_i : ℕ → Graph := fun i x L => (φ x + r^2 * S i (x, L)) - φ x
  let Ψcol : Plane → ℝ := fun q => Ψ q - deriv φ q.1
  have colConv : Convex ℝ (Icol ×ˢ Λ) := by
    dsimp only [Icol]
    rw [hcol_eq]
    exact (convex_Icc ac bc).prod (convex_Icc ..)
  have rGcol_i (i : ℕ) : ContDiffOn ℝ 7 (Function.uncurry (Gcol_i i)) (Icol ×ˢ Λ) := by
    have hfun : Function.uncurry (Gcol_i i) = fun p : Plane => r^2 * S i p := by
      ext ⟨x, L⟩; simp [Gcol_i]
    rw [hfun]
    exact (contDiff_const.mul (seed i).joint.1).contDiffOn
  have hcol_cap (i : ℕ) (p : Plane) (hp : p ∈ Icol ×ˢ Λ) (k : ℕ) (hk : k ≤ 7) :
      ‖iteratedFDerivWithin ℝ k (Function.uncurry (Gcol_i i)) (Icol ×ˢ Λ) p‖ ≤ B * r^2 := by
    have hfun : Function.uncurry (Gcol_i i) = fun q : Plane => r^2 * S i q := by
      ext ⟨x, L⟩; simp [Gcol_i]
    rw [hfun, iteratedFDerivWithin_eq_iteratedFDeriv (colUni.prod uniL)
      ((contDiff_const.mul (seed i).joint.1).contDiffAt.of_le (by exact_mod_cast hk)) hp]
    change ‖iteratedFDeriv ℝ k (fun q : Plane => r^2 • S i q) p‖ ≤ B * r^2
    rw [iteratedFDeriv_const_smul_apply' ((seed i).joint.1.contDiffAt.of_le (by exact_mod_cast hk)),
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left ((seed i).joint.2 p k hk) (sq_nonneg r)).trans_eq (by ring)
  obtain ⟨Gc', Gc'Reg, _Gc'Bd, Gc'Lim, Gc'Jets⟩ :=
    convex_joint_limit (f := fun i => Function.uncurry (Gcol_i i)) u 6 colConv (colUni.prod uniL)
      (by positivity : 0 ≤ B * r^2) rGcol_i hcol_cap
  have hGc_eq : EqOn (Function.uncurry Gcol) Gc' (Icol ×ˢ Λ) := by
    intro p hp
    have hlim_g : Tendsto (fun i => Function.uncurry (Gcol_i i) p) (u : Filter ℕ)
        (𝓝 (Function.uncurry Gcol p)) := by
      change Tendsto (fun i => (φ p.1 + r^2 * S i p) - φ p.1) (u : Filter ℕ)
        (𝓝 ((φ p.1 + r^2 * Sf p) - φ p.1))
      exact (((Slim p).const_mul (r^2)).const_add (φ p.1)).sub_const (φ p.1)
    exact tendsto_nhds_unique hlim_g (Gc'Lim p hp)
  have rGcol : ContDiffOn ℝ 6 (Function.uncurry Gcol) (Icol ×ˢ Λ) := Gc'Reg.congr hGc_eq
  have hcol_lim : ∀ p ∈ Icol ×ˢ Λ, ∀ k ≤ 6, Tendsto
      (fun i => iteratedFDerivWithin ℝ k (Function.uncurry (Gcol_i i)) (Icol ×ˢ Λ) p)
      (u : Filter ℕ)
      (𝓝 (iteratedFDerivWithin ℝ k (Function.uncurry Gcol) (Icol ×ˢ Λ) p)) := by
    intro p hp k hk
    rw [iteratedFDerivWithin_congr hGc_eq hp k]
    exact Gc'Jets p hp k hk
  have rΨcol : ContDiffOn ℝ 6 Ψcol (Icol ×ˢ Λ) := by
    refine (rΨ.mono (show Icol ×ˢ Λ ⊆ s from fun p hp => ⟨Or.inl hp.1, hp.2⟩)).sub ?_
    intro q hq
    have hqx : |q.1| < 3 * U.δ :=
      (collar_coordinate_bound valid w hq.1).trans_lt (by linarith only [valid.1])
    have dφ : ContDiffAt ℝ 6 (deriv φ) q.1 :=
      (curve q.1 hqx).deriv.regular.of_le (by simp : (6 : ℕ∞ω) ≤ ω)
    exact (dφ.comp q contDiffAt_fst).contDiffWithinAt
  have hcol5 : jetBounds Gcol Icol Λ 5 2 (fun _ => B * r^2) := by
    have h4l := lipschitz_fourth_of_joint_limit u hcol_ab hcol_eq valid.2.1 rfl rGcol
      (fun i => (rGcol_i i).of_le (by decide : (6 : ℕ∞ω) ≤ 7)) hcol_lim
      (fun i => collar_mixed_five valid w (seed i).joint)
    apply ode_fifth_jet_upgrade hcol_ab hcol_eq valid.2.1 rfl (by positivity) rGcol h4l.1 _ rΨcol h4l.2
    rintro ⟨x, L⟩ ⟨hx, hL⟩
    have hdf : DifferentiableWithinAt ℝ (fun v => g (v, L)) I x :=
      ((gReg.differentiableOn (by decide) (x, L) ⟨Or.inl hx, hL⟩).hasFDerivWithinAt.comp_hasDerivWithinAt x
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x L)).hasDerivWithinAt
        (fun v hv => show (v, L) ∈ s from ⟨hv, hL⟩)).differentiableWithinAt
    have hd_sub : derivWithin (fun v => g (v, L)) Icol x = derivWithin (fun v => g (v, L)) I x :=
      (hdf.hasDerivWithinAt.mono (fun v hv => Or.inl hv)).derivWithin (colUni x hx)
    have hqx : |x| < 3 * U.δ :=
      (collar_coordinate_bound valid w hx).trans_lt (by linarith only [valid.1])
    have hdφ : HasDerivWithinAt φ (deriv φ x) Icol x :=
      ((curve x hqx).regular.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt
    have hdg : HasDerivWithinAt (fun v => g (v, L)) (Ψ (x, L)) Icol x := by
      have hs : HasDerivWithinAt (fun v => g (v, L)) (derivWithin (fun v => g (v, L)) Icol x) Icol x :=
        (hdf.mono (fun v hv => Or.inl hv)).hasDerivWithinAt
      have hdy : derivWithin (fun v => g (v, L)) I x = Ψ (x, L) := hg_ode x (Or.inl hx) L hL
      rw [hd_sub, hdy] at hs
      exact hs
    have hd_diff := hdg.sub hdφ
    have hcongr : ∀ v ∈ Icol, Gcol v L = g (v, L) - φ v := by
      intro v hv
      simp only [Gcol, same (v, L) ⟨hv, hL⟩]
    have heq_G : HasDerivWithinAt (Gcol · L) (Ψcol (x, L)) Icol x :=
      hd_diff.congr hcongr (hcongr x hx)
    exact heq_G.derivWithin (colUni x hx)
  exact ⟨Sf, g, flowCollar, hcol5, same, hbridge5, lawAll, Slim, hgLim⟩

end UpgradedBridge

end
end RKPilot.SmallStep.CompactFold.EnhancedFlow
