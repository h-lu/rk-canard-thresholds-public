module
public import RKPilot.GeneralTableau.DotMatchedJetParameter
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical AdmissionJets MatchedCollar EnhancedFlow
open scoped ContDiff Topology
noncomputable section

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E × ℝ → Y} {x : E} {t : ℝ} {m k : ℕ} {C : ℝ}

/-- The finite-order version of AdmissionJets.slice_jet. -/
theorem finite_slice_jet {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : E × P → Y} {x : E} {p : P}
    (reg : ContDiffAt ℝ (↑m) f (x,p)) (k : ℕ) (hk : k ≤ m) :
    iteratedFDeriv ℝ k (fun a => f (a,p)) x =
      (iteratedFDeriv ℝ k f (x,p)).compContinuousLinearMap (fun _ => ContinuousLinearMap.inl ℝ E P) := by
  let L := ContinuousLinearMap.inl ℝ E P
  let g := fun a : E × P => f (a+(0,p))
  have ep : L x+(0,p)=(x,p) := by simp [L]
  have gp : ContDiffAt ℝ (↑m) g (L x) :=
    (ep.symm ▸ reg).comp (L x) (by fun_prop)
  let O := {a | ContDiffAt ℝ (↑m) g a}
  have op : IsOpen O := isOpen_iff_mem_nhds.mpr fun a ha => ha.eventually (by simp)
  have regO : ContDiffOn ℝ (↑m) g O := fun a ha => ha.contDiffWithinAt
  have hL := op.preimage L.continuous
  have e := L.iteratedFDerivWithin_comp_right regO op.uniqueDiffOn hL.uniqueDiffOn gp
    (show (↑k : ℕ∞ω) ≤ ↑m by exact_mod_cast hk)
  rw [iteratedFDerivWithin_of_isOpen _ hL (show x ∈ L ⁻¹' O from gp),
    iteratedFDerivWithin_of_isOpen _ op (show L x ∈ O from gp)] at e
  change iteratedFDeriv ℝ k (g ∘ L) x =
    (iteratedFDeriv ℝ k g (L x)).compContinuousLinearMap (fun _ => L) at e
  have eq : (g ∘ L) = fun a => f (a,p) := by funext a; simp [g,L]
  rw [eq,show iteratedFDeriv ℝ k g (L x) = iteratedFDeriv ℝ k f (x,p) by
    unfold g; rw [iteratedFDeriv_comp_add_right]; simp [L]] at e
  exact e

theorem finite_slice {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : E × P → Y} {p : P} (r : FiniteJetBound m C f (x,p)) :
    FiniteJetBound m C (fun a => f (a,p)) x := by
  refine ⟨r.regular.comp x (contDiffAt_id.prodMk contDiffAt_const),fun k hk => ?_⟩
  rw [finite_slice_jet r.regular k hk]
  apply ContinuousMultilinearMap.opNorm_le_bound ((norm_nonneg _).trans r.value)
  intro v
  simpa [Prod.norm_def] using (iteratedFDeriv ℝ k f (x,p)).le_of_opNorm_le
    (r.bound k hk) (fun i => (v i,(0:P)))

theorem finite_jet_parameter (n m : ℕ) {h : ℝ} (hp : 0 ≤ h) (cp : 0 ≤ C)
    (r : ∀ t ∈ Icc 0 h, FiniteJetBound (m+n) C f (x,t))
    (zero : ∀ i < n, ∀ᶠ y in 𝓝 x, iteratedDeriv i (fun s => f (y,s)) 0 = 0) :
    FiniteJetBound m (C*h^n) (fun y => f (y,h)) x := by
  induction n generalizing f h with
  | zero =>
    simp only [pow_zero,mul_one]
    exact finite_slice (r h ⟨hp,le_rfl⟩)
  | succ n ih =>
    have r' (s) (hs : s ∈ Icc 0 h) :
        FiniteJetBound (m+n) C (timeColumn f) (x,s) := timeColumn_bound (r s hs)
    have one (s) (hs : s ∈ Icc 0 h) := (r s hs).regular.of_le
      (show (1:ℕ∞ω) ≤ ↑(m+n.succ) by exact_mod_cast (show 1 ≤ m+n.succ by omega))
    have zero' (i) (hi : i<n) : ∀ᶠ y in 𝓝 x,
        iteratedDeriv i (fun s => timeColumn f (y,s)) 0 = 0 := by
      have reg := one 0 ⟨le_rfl,hp⟩
      have o : IsOpen {p | ContDiffAt ℝ 1 f p} :=
        isOpen_iff_mem_nhds.mpr fun _ r => r.eventually (by simp)
      have yh : ContinuousAt (fun y => (y,(0:ℝ))) x := by fun_prop
      filter_upwards [zero (i+1) (by omega), yh.eventually (o.mem_nhds reg)] with y hy g
      have t0 : ContinuousAt (fun s => (y,s)) (0:ℝ) := by fun_prop
      have eq : deriv (fun s => f (y,s)) =ᶠ[𝓝 (0:ℝ)] fun s => timeColumn f (y,s) := by
        filter_upwards [t0.eventually (o.mem_nhds g)] with s hs
        exact (timeColumn_deriv (ContDiffAt.differentiableAt hs one_ne_zero)).deriv
      rwa [iteratedDeriv_succ',eq.iteratedDeriv_eq] at hy
    refine ⟨(finite_slice (r h ⟨hp,le_rfl⟩)).regular.of_le
      (by exact_mod_cast (show m ≤ m+n.succ by omega)),fun k hk => ?_⟩
    let g := fun s => iteratedFDeriv ℝ k (fun y => f (y,s)) x
    let d := fun s => iteratedFDeriv ℝ k (fun y => timeColumn f (y,s)) x
    have der (s) (hs : s ∈ Icc 0 h) : HasDerivAt g (d s) s :=
      hasDerivAt_state_jet k ((r s hs).regular.of_le
        (by exact_mod_cast (show k+1≤m+n.succ by omega)))
    have bd (s) (hs : s ∈ Icc 0 h) : ‖d s‖ ≤ C*h^n :=
      ((ih hs.1 (fun v hv => r' v ⟨hv.1,hv.2.trans hs.2⟩) zero').bound k hk).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 n) cp)
    have a := (convex_Icc (0:ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (der s hs).hasDerivWithinAt) bd ⟨le_rfl,hp⟩ ⟨hp,le_rfl⟩
    have eq : (fun y => f (y,0)) =ᶠ[𝓝 x] fun _ => 0 := by
      simpa only [iteratedDeriv_zero,EventuallyEq] using zero 0 (by omega)
    have z : g 0 = 0 := by
      unfold g
      rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds]
      by_cases e : k = 0
      · subst k; apply norm_eq_zero.mp; rw [norm_iteratedFDeriv_zero,norm_zero]
      · rw [iteratedFDeriv_const_of_ne e,Pi.zero_apply]
    rw [z,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hp, mul_assoc,← pow_succ] at a
    exact a

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
