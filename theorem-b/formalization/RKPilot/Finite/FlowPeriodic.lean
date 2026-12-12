module
public import RKPilot.Finite.FlowShooting

/-! Joint smoothness of the inlet as a function of the slow parameter and attack, including the faces of the box. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Shooting
open Operator
variable {w : Wing} {η p z u v x : ℝ}

theorem shots (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    let a : Shot := ((η,p),incident w η p (-1))
    ∃ G : Shot → Curve ℝ, (∀ t : Time, G a t = incident w η p (coord t)) ∧
      ContDiffAt ℝ 2 G a ∧ ∀ᶠ q in 𝓝 a, Sol (system w) Prod.snd q (extend (G q)) ∧
        MapsTo (extend (G q)) (Icc 0 1) band := by
  intro a
  have m := (incident_spec w he hp).2.comp coord_maps
  obtain ⟨G,h,c,s⟩ := solve_curve (by fun_prop) (rescale w he hp)
    (fun t ht => system_smooth w he _ _ (inside_band (m ht)))
  have nearby : ∀ᶠ q in 𝓝 a, ∀ t : Time, G q t ∈ band := by
    apply compact_eventually
    intro t
    have cont : ContinuousAt (fun q : Shot × Time => G q.1 q.2) (a,t) :=
      (c.continuousAt.comp (f := Prod.fst) (x := (a,t)) continuous_fst.continuousAt).eval
        continuous_snd.continuousAt
    have b : G a t ∈ inside := (h t).symm ▸ (m t.property)
    exact cont.eventually (Icc_mem_nhds (lt_of_lt_of_le (by norm_num) b.1)
      (lt_of_le_of_lt b.2 (by norm_num)))
  refine ⟨G,h,c,?_⟩
  filter_upwards [nearby,s] with q hq qs
  exact ⟨qs.1,fun t _ => hq (atTime t)⟩

theorem eval_smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → Curve ℝ}
    {a : P} (c : ContDiffAt ℝ 2 G a) (t : ℝ) :
    ContDiffAt ℝ 2 (fun q => extend (G q) t) a :=
  (ContinuousMap.evalCLM ℝ (M := ℝ) (atTime t)).contDiff.contDiffAt.comp a c

theorem incident_germ (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hx : x ∈ fullTurn) :
    ∃ f : Plane → ℝ, ContDiffAt ℝ 2 f (η,p) ∧
      ∀ᶠ q in 𝓝 (η,p), q.1 ∈ slowBox → q.2 ∈ pBox → f q = incident w q.1 q.2 x := by
  let a := (η,p)
  let z := incident w η p (-1)
  obtain ⟨G,h,c,s⟩ := shots w he hp
  let F : Shot → ℝ := fun q => extend (G q) 1 - q.2
  have d : ContDiffAt ℝ 2 F (a,z) := (eval_smooth c 1).sub contDiffAt_snd
  have ez : F (a,z) = 0 := by
    change G (a,z) (atTime 1) - z = 0
    rw [h,atTime_val (by constructor <;> norm_num),show coord 1 = 1 by norm_num [coord],
      ← (incident_spec w he hp).1.periodic]
    exact sub_self z
  have slope : deriv (fun t => F (a,t)) z ≤ -(1/2) := by
    have ct : ContDiffAt ℝ 2 (fun t => (a,t)) z := by fun_prop
    apply slope_upper ((d.comp z ct).differentiableAt (by decide))
    have ss := s.self_of_nhds
    filter_upwards [(ct.continuousAt.eventually s).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht e
    have r := return_bound he hp ss.1 ht.1 ss.2 ht.2 e
    change extend (G (a,t)) 1-t-(extend (G (a,z)) 1-z) ≤ _
    linarith only [r]
  obtain ⟨g,b,dg,l,_⟩ := local_root (by decide) d ez (by linarith only [slope])
  let f := fun q => (q,g q)
  have j : ContDiffAt ℝ 2 f a := contDiffAt_id.prodMk dg
  have k := eval_smooth c (clock x)
  change ∀ᶠ q in 𝓝 (a,z), _ at s
  change ContDiffAt ℝ 2 (fun q => extend (G q) (clock x)) (a,z) at k
  rw [← b] at k s
  change ContDiffAt ℝ 2 (fun q => extend (G q) (clock x)) (f a) at k
  refine ⟨fun q => extend (G (f q)) (clock x),k.comp a j,?_⟩
  filter_upwards [j.continuousAt.eventually s,l] with q hq eq
  intro e r
  have arc := restore hq.1 hq.2 (sub_eq_zero.mp eq)
  exact (incident_spec w e r).1.unique arc e r hx

end Shooting

end
end RKPilot.Physical.Finite
