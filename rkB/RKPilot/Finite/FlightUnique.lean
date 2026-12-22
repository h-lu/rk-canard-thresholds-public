module
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Uniqueness on a compact time interval from local regularity along just one of the flights. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

theorem autonomous_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {k : ℝ} {γ σ : ℝ → E}
    (hg : ∀ t ∈ Icc 0 k, HasDerivWithinAt γ (F (γ t)) (Icc 0 k) t)
    (hs : ∀ t ∈ Icc 0 k, HasDerivWithinAt σ (F (σ t)) (Icc 0 k) t)
    (init : γ 0 = σ 0)
    (reg : ∀ t ∈ Icc 0 k, ContDiffAt ℝ 1 F (γ t)) : EqOn γ σ (Icc 0 k) := by
  have cg := HasDerivWithinAt.continuousOn hg
  have cs := HasDerivWithinAt.continuousOn hs
  let s := {t | γ t = σ t}
  have cl : IsClosed (s ∩ Icc 0 k) := by
    rw [inter_comm]
    exact (cg.prodMk cs).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
  change Icc 0 k ⊆ s
  apply cl.Icc_subset_of_forall_mem_nhdsWithin init
  rintro x ⟨(eq : γ x = σ x),hx⟩
  have a := Ico_subset_Icc_self hx
  have nh : Icc 0 k ∈ 𝓝[>] x :=
    mem_of_superset (Icc_mem_nhdsGT hx.2) (Icc_subset_Icc_left hx.1)
  obtain ⟨L,v,hv,hL⟩ := (reg x a).exists_lipschitzOnWith
  have hv' : v ∈ 𝓝 (σ x) := eq ▸ hv
  have g : ContinuousWithinAt γ (Ioi x) x := (cg x a).mono_of_mem_nhdsWithin nh
  have u : ContinuousWithinAt σ (Ioi x) x := (cs x a).mono_of_mem_nhdsWithin nh
  obtain ⟨y,hy,sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (inter_mem nh (inter_mem (g hv) (u hv')))
  have m : Icc x y ⊆ Icc 0 k ∩ (γ ⁻¹' v ∩ σ ⁻¹' v) := by
    intro t ht
    rcases ht.1.eq_or_lt with e|e
    · rw [← e]; exact ⟨a,show γ x ∈ v from mem_of_mem_nhds hv,show σ x ∈ v from mem_of_mem_nhds hv'⟩
    · exact sub ⟨e,ht.2⟩
  have q : Icc x y ⊆ Icc 0 k := m.trans inter_subset_left
  have near (t) (ht : t ∈ Ico x y) : Icc 0 k ∈ 𝓝[≥] t :=
    mem_of_superset (Icc_mem_nhdsGE ht.2) ((Icc_subset_Icc_left ht.1).trans q)
  have uniq : EqOn γ σ (Icc x y) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => v) (fun _ _ => hL)
      (cg.mono q) (fun t ht => (hg _ (q (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin (near t ht))
      (fun _ ht => (m (Ico_subset_Icc_self ht)).2.1)
      (cs.mono q) (fun t ht => (hs _ (q (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin (near t ht))
      (fun _ ht => (m (Ico_subset_Icc_self ht)).2.2) eq
  exact mem_of_superset (Icc_mem_nhdsGT hy) (fun _ ht => uniq ht)

end
end RKPilot.Physical.Finite
