module
public import RKPilot.GeneralTableau.ReferenceJetBounds
public import RKPilot.GeneralTableau.BaseField
import all RKPilot.GeneralTableau.BaseField
import all RKPilot.GeneralTableau.Field
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-! Uniform higher physical rate jets from the holomorphic data class. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical ReferenceJets
open scoped ContDiff Topology
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)}

/-- Repeated Cauchy estimates with a strictly nested pair of radii at
each order. The constant is uniform over the entire given family. -/
private theorem cauchy_family_jets {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ι → C4 → E} {A : Set ι} {a M : ℝ}
    (reg : ∀ J ∈ A, ∀ z, ‖z‖ ≤ a → ContDiffAt ℂ ω (f J) z)
    (size : ∀ J ∈ A, ∀ z, ‖z‖ ≤ a → ‖f J z‖ ≤ M) (n : ℕ)
    {b : ℝ} (bp : 0 < b) (ba : b < a) :
    ∃ C ≥ (1:ℝ), ∀ J ∈ A, ∀ z, ‖z‖ ≤ b → JetBound (𝕜 := ℂ) n C (f J) z := by
  induction n generalizing b with
  | zero =>
    refine ⟨max 1 M,le_max_left ..,fun J hj z hz => ⟨reg J hj z (hz.trans ba.le),?_⟩⟩
    intro k hk
    have eq : k = 0 := by omega
    rw [eq,norm_iteratedFDeriv_zero]
    exact (size J hj z (hz.trans ba.le)).trans (le_max_right ..)
  | succ n ih =>
    let e := (a-b)/2
    have ep : 0 < e := by dsimp [e]; linarith
    obtain ⟨C,c1,old⟩ := ih (b := b+e) (by linarith) (by dsimp [e]; linarith)
    refine ⟨max C (2*C/e),c1.trans (le_max_left ..),fun J hj z hz =>
      ⟨reg J hj z (hz.trans ba.le),?_⟩⟩
    intro k hk
    by_cases hn : k ≤ n
    · exact ((old J hj z (hz.trans (by linarith))).bound k hn).trans (le_max_left ..)
    · have eq : k = n+1 := by omega
      rw [eq,← norm_fderiv_iteratedFDeriv]
      apply le_trans _ (le_max_right C (2*C/e))
      exact derivative_on_inner ep
        (fun u hu => (reg J hj u (hu.trans (by dsimp [e]; linarith))).differentiableAt_iteratedFDeriv (by simp))
        (fun u hu => (old J hj u hu).bound n le_rfl) hz

/-- For every finite order, one bound controls the real state and parameter
derivatives on the half box, uniformly over the normalized compact class.
Restriction of scalars, insertion of real coordinates, and taking real
parts preserve uniform bounds at every fixed finite order. -/
theorem uniform_rate_jets (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    {a K η : ℝ} (box : FieldBox Ω ρ G a K η) (n : ℕ) :
    ∃ D ≥ (1:ℝ), ∀ J ∈ G, ∀ p : Plane × Plane, ‖p‖ ≤ a/2 →
      JetBound (𝕜 := ℝ) n D (physicalRates J) p := by
  have ap := box.radius_pos
  have inc : closedBall (0:C4) a ⊆ disc ρ := fun z hz i =>
    (box.contained z (by simpa using hz) i).trans (hΩ i).2
  obtain ⟨M,_,bound⟩ := rates_bounded hn inc
  have reg (J) (hj : J ∈ G) (z : C4) (hz : ‖z‖ ≤ a) : ContDiffAt ℂ ω (complexParts J) z := by
    have h := (rates_analytic hn hj (inc (by simpa using hz))).contDiffAt (n := ω)
    exact (h.fst.sub (contDiffAt_apply ℂ (fun _ : Fin 4 => ℂ) 1 z)).prodMk h.snd
  have size (J) (hj : J ∈ G) (z : C4) (hz : ‖z‖ ≤ a) : ‖complexParts J z‖ ≤ M+a := by
    have b := bound J hj z (by simpa using hz)
    exact norm_prod_le_iff.mpr ⟨(norm_sub_le ..).trans
      (add_le_add ((norm_fst_le _).trans b) ((norm_le_pi_norm z 1).trans hz)),
      ((norm_snd_le _).trans b).trans (by linarith)⟩
  obtain ⟨C,c1,cjets⟩ := cauchy_family_jets reg size n (b := a/2) (half_pos ap) (by linarith)
  refine ⟨max 1 ((n.factorial : ℝ)*C*1^n),le_max_left ..,?_⟩
  intro J hj p hp
  have cp := cjets J hj _ ((insert_bound p).trans hp)
  have rjets : JetBound (𝕜 := ℝ) n C (complexParts J) (insertCoords p) := by
    refine ⟨cp.regular.analyticAt.restrictScalars.contDiffAt,?_⟩
    intro k hk
    rw [← (cp.regular.of_le (by simp : (k : ℕ∞ω) ≤ ω)).restrictScalars_iteratedFDeriv (𝕜 := ℝ),
      Function.comp_apply,ContinuousMultilinearMap.norm_restrictScalars]
    exact cp.bound k hk
  have ijet := JetBound.linear (𝕜 := ℝ) insertCoords
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using insert_bound v)
    ((insert_bound p).trans (hp.trans (by linarith only [box.radius_le_one]))) n
  have output := (rjets.comp ijet le_rfl).map extractRe
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using extract_bound v)
  rw [physical_repr]
  exact output.mono le_rfl (le_max_right ..)

end
end RKPilot.SmallStep.CompactFold
