module
public import RKPilot.Finite.MethodRetune

/-! One-sided, parameter-uniform Taylor limits. The Cauchy mean value theorem allows repeated removal of a vanishing derivative without extending a positive-step family through zero. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

abbrev near {P : Type} (l : Filter P) := (𝓝[>] (0:ℝ)) ×ˢ l

variable {P : Type} {l : Filter P} {E : Type} [TopologicalSpace E]

theorem positive (l : Filter P) : ∀ᶠ a in near l, 0 < a.1 :=
  tendsto_fst.eventually self_mem_nhdsWithin

theorem tends_zero (l : Filter P) : Tendsto Prod.fst (near l) (𝓝 0) :=
  tendsto_fst.mono_right nhdsWithin_le_nhds

theorem tends_input {p : E} : Tendsto id (near (𝓝 p)) (𝓝 (0,p)) :=
  (tends_zero _).prodMk_nhds tendsto_snd

theorem all_short {M : ℝ × P → Prop} (a : ∀ᶠ v in near l, M v) :
    ∀ᶠ v in near l, ∀ s ∈ Ioc (0:ℝ) v.1, M (s,v.2) := by
  obtain ⟨r,hr,p,hp,d⟩ := eventually_prod_iff.mp a
  obtain ⟨k,hk,b⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hr
  filter_upwards [tendsto_fst.eventually
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 k from Ioc_mem_nhdsGT hk),
    tendsto_snd.eventually hp] with v e f
  exact fun s hs => d (b ⟨hs.1,hs.2.trans e.2⟩) f

theorem power_step {f g : ℝ × P → ℝ} {c : ℝ} {n : ℕ}
    (a : ∀ᶠ p in l, f (0,p) = 0 ∧ ContinuousAt (fun t => f (t,p)) 0)
    (d : ∀ᶠ v in near l, HasDerivAt (fun t => f (t,v.2)) (g v) v.1)
    (b : Tendsto (fun v => g v / v.1^n) (near l) (𝓝 c)) :
    Tendsto (fun v => f v / v.1^(n+1)) (near l) (𝓝 (c/(n+1))) := by
  rw [tendsto_def]
  intro s hs
  change ∀ᶠ v in near l, f v / v.1^(n+1) ∈ s
  have u := (b.div_const (n+1:ℝ)).eventually (eventually_mem_set.mpr hs)
  filter_upwards [positive l,tendsto_snd.eventually a,all_short d,all_short u] with v hv ha hd hu
  let F := fun t => f (t,v.2)
  have fc : ContinuousOn F (Icc 0 v.1) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|h
    · exact ha.2.continuousWithinAt
    exact (hd t ⟨h,ht.2⟩).continuousAt.continuousWithinAt
  obtain ⟨t,ht,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F (fun t => g (t,v.2)) hv fc
    (fun t h => hd t (Ioo_subset_Ioc_self h)) (fun t => t^(n+1)) (fun t => (n+1:ℝ)*t^n)
    (by fun_prop) (fun t _ => by simpa using! (hasDerivAt_id' t).pow (n+1))
  simp only [F,ha.1,zero_pow (Nat.succ_ne_zero n),sub_zero] at e
  have eq : f v / v.1^(n+1) = g (t,v.2) / t^n / (n+1) := by
    have p := ht.1
    field_simp
    linarith only [e]
  exact eq.symm ▸ (show g (t,v.2) / t^n / (n+1) ∈ s from hu t (Ioo_subset_Ioc_self ht))

theorem quotient {f g : ℝ × P → ℝ} {c : ℝ}
    (a : ∀ᶠ p in l, f (0,p) = 0 ∧ ContinuousAt (fun t => f (t,p)) 0)
    (d : ∀ᶠ v in near l, HasDerivAt (fun t => f (t,v.2)) (g v) v.1)
    (b : Tendsto g (near l) (𝓝 c)) :
    Tendsto (fun v => f v / v.1) (near l) (𝓝 c) := by
  simpa using power_step (n := 0) a d (c := c) (by simpa using b)

/-- Two component version in the product norm of the physical plane. -/
theorem pair_step {f g : ℝ × P → Plane} {c : Plane} {n : ℕ}
    (a : ∀ᶠ p in l, f (0,p) = 0 ∧ ContinuousAt (fun t => f (t,p)) 0)
    (d : ∀ᶠ v in near l, HasDerivAt (fun t => f (t,v.2)) (g v) v.1)
    (b : Tendsto (fun v => (v.1^n)⁻¹ • g v) (near l) (𝓝 c)) :
    Tendsto (fun v => (v.1^(n+1))⁻¹ • f v) (near l) (𝓝 ((n+1:ℝ)⁻¹ • c)) := by
  rw [nhds_prod_eq] at b
  have l₁ := power_step (f := fun v => (f v).1) (g := fun v => (g v).1) (c := c.1) (n := n)
    (a.mono fun _ h => ⟨congrArg Prod.fst h.1,h.2.fst⟩) (d.mono fun _ h => first_deriv h)
    (by simpa only [Prod.smul_fst,smul_eq_mul,div_eq_inv_mul] using b.fst)
  have l₂ := power_step (f := fun v => (f v).2) (g := fun v => (g v).2) (c := c.2) (n := n)
    (a.mono fun _ h => ⟨congrArg Prod.snd h.1,h.2.snd⟩) (d.mono fun _ h => second_deriv h)
    (by simpa only [Prod.smul_snd,smul_eq_mul,div_eq_inv_mul] using b.snd)
  simpa only [div_eq_inv_mul] using! l₁.prodMk_nhds l₂

end Trace

end
end RKPilot.Physical.Finite
