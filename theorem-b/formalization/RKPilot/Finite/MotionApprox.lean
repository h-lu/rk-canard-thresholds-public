module
public import RKPilot.Finite.MotionPair

/-! Estimate the selected root through order two using two tests at affine perturbations of the trial attack. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff

namespace Lane

open Road
variable {l : Lane} {P : ℝ → ℝ} {S : Wing → Surface}

theorem safe_path {a b : ℝ} (h : ContDiffAt ℝ 2 P 0) (v : P 0+a ∈ interior pBox) :
    ∃ p, Path p ∧ Jet p (P 0+a) (deriv P 0+b) (deriv (deriv P) 0) ∧
      p =ᶠ[𝓝 0] fun t => P t+(a+t*b) := by
  classical
  let f := fun t => P t+(a+t*b)
  have i : Jet f (P 0+a) (deriv P 0+b) (deriv (deriv P) 0) := by
    simpa only [smul_eq_mul,add_zero] using (Jet.of_smooth h).add (Jet.line a b)
  let g := fun t => if f t ∈ pBox then f t else P 0+a
  have e : g =ᶠ[𝓝 0] f := by
    rw [← i.value] at v
    filter_upwards [i.first.continuousAt.eventually (mem_interior_iff_mem_nhds.mp v)] with t ht
    simp [g,ht]
  refine ⟨g,⟨fun t => ?_,(i.congr e).smooth⟩,i.congr e,e⟩
  unfold g
  split
  · assumption
  exact interior_subset v

abbrev narrow : ℝ := 1/10^196
abbrev move : ℝ := 3/10^189

structure Trial (l : Lane) (P : ℝ → ℝ) (S : Wing → Surface) : Prop where
  smooth : ContDiffAt ℝ 2 P 0
  comp : ∀ w, Carry.Comparison ((l.model 0).setup w) (P 0) (centralPath (S w)) narrow
  common : trace (S .repelling) =ᶠ[𝓝 0] trace (S .attracting)
  normal : ∀ p, ∀ h : Path p, |p 0 - P 0| ≤ move →
    |deriv p 0-deriv P 0| ≤ 2/10^110 → deriv (deriv p) 0 = deriv (deriv P) 0 →
    ∀ w, (l.road h w).Profile (S w)
  first : ∀ p, ∀ h : Path p, ∀ a : ℝ, |a| ≤ move →
    (p =ᶠ[𝓝 0] fun t => P t+(a+t*0)) →
    ∀ w, (l.road h w).Tangent (S w) fineTol
  second : ∀ p, ∀ h : Path p, ∀ a b : ℝ, |a| ≤ move → |b| ≤ 2/10^110 →
    (p =ᶠ[𝓝 0] fun t => P t+(a+t*b)) →
    ∀ w, (l.road h w).Tangent (S w) coarseTol ∧ (l.road h w).Curvature (S w)

namespace Trial
variable (r : l.Trial P S)
include r

theorem value : |l.chosen 0-P 0| ≤ move :=
  (Carry.root_bound (l.model 0) r.comp r.common.self_of_nhds).trans (by norm_num [narrow,move])

theorem tangent : |deriv l.chosen 0-deriv P 0| ≤ 2/10^110 := by
  have a := safe_path (a := l.chosen 0-P 0) (b := 0) r.smooth
    (by rw [add_sub_cancel]; exact l.room 0)
  rw [add_sub_cancel,add_zero] at a
  obtain ⟨p,h,e,i⟩ := a
  have b := show |p 0-P 0| ≤ move by rw [e.value]; exact r.value
  have m : l.Match h S := ⟨r.normal p h b (by rw [e.first.deriv]; norm_num) e.second.deriv,r.common⟩
  exact m.first e (r.first p h _ r.value i)

theorem curvature : |deriv (deriv l.chosen) 0-deriv (deriv P) 0| ≤ 2/10^36 := by
  have a := safe_path (a := l.chosen 0-P 0) (b := deriv l.chosen 0-deriv P 0) r.smooth
    (by rw [add_sub_cancel]; exact l.room 0)
  rw [add_sub_cancel,add_sub_cancel] at a
  obtain ⟨p,h,e,i⟩ := a
  have b := show |p 0-P 0| ≤ move by rw [e.value]; exact r.value
  have c := show |deriv p 0-deriv P 0| ≤ 2/10^110 by rw [e.first.deriv]; exact r.tangent
  have m : l.Match h S := ⟨r.normal p h b c e.second.deriv,r.common⟩
  have v := r.second p h _ _ r.value r.tangent i
  exact m.second e (fun w => (v w).1) (fun w => (v w).2)

end Trial

end Lane

end Motion

end
end RKPilot.Physical.Finite
