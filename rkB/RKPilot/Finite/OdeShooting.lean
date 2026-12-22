module
public import RKPilot.Finite.OdeCurve
public import RKPilot.Finite.FlightUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The selected initial value solution is smooth as a curve-valued function of the parameters. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Operator
open scoped ContDiff
variable {E F P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

variable {field : P × ℝ × E → E} {initial : P → E} {p : P} {g h : ℝ → E}

def shoot (field : P × ℝ × E → E) (initial : P → E) (p : P) :=
  Classical.epsilon (Sol field initial p)

omit [CompleteSpace E] in
theorem Sol.unique (hg : Sol field initial p g) (hh : Sol field initial p h)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 field (p,t,g t)) :
    EqOn g h (Icc 0 1) := by
  let F := fun z : ℝ × E => ((1:ℝ),field (p,z))
  let lift := fun (x : ℝ → E) t => (t,x t)
  have law (y : ℝ → E) (hy : Sol field initial p y) (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivWithinAt (lift y) (F (lift y t)) (Icc 0 1) t :=
    (hasDerivWithinAt_id _ _).prodMk (hy.2 t ht)
  have a : lift g 0 = lift h 0 := Prod.ext rfl (hg.1.trans hh.1.symm)
  have b (t) (ht : t ∈ Icc 0 1) : ContDiffAt ℝ 1 F (lift g t) := by
    have c : ContDiffAt ℝ 1 (fun z : ℝ × E => (p,z)) (lift g t) :=
      contDiffAt_const.prodMk contDiffAt_id
    exact contDiffAt_const.prodMk (((hf t ht).of_le (by decide)).comp _ c)
  intro t ht
  exact congrArg Prod.snd (autonomous_unique (law g hg) (law h hh) a b ht)

omit [CompleteSpace E] in
theorem Sol.chosen (hg : Sol field initial p g)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 field (p,t,g t)) :
    EqOn (shoot field initial p) g (Icc 0 1) :=
  (hg.unique (Classical.epsilon_spec ⟨g,hg⟩) hf).symm

theorem shoot_smooth [CompleteSpace P] (hi : ContDiffAt ℝ 2 initial p)
    (hg : Sol field initial p g)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 field (p,t,g t))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 2 (fun q => shoot field initial q t) p := by
  obtain ⟨G,_,c,s⟩ := solve_curve hi hg hf
  refine (((ContinuousMap.evalCLM ℝ (M := E) (atTime t)).contDiff.contDiffAt.comp p c).congr_of_eventuallyEq ?_)
  filter_upwards [s] with q hq
  exact hq.1.chosen hq.2 ht

theorem shoot_law [CompleteSpace P] (hi : ContDiffAt ℝ 2 initial p)
    (hg : Sol field initial p g)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 field (p,t,g t)) :
    ∀ᶠ q in 𝓝 p, Sol field initial q (shoot field initial q) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 field (q,t,shoot field initial q t) := by
  obtain ⟨_,_,_,s⟩ := solve_curve hi hg hf
  filter_upwards [s] with q hq
  have b := hq.1.chosen hq.2
  refine ⟨⟨(b (by constructor <;> norm_num)).trans hq.1.1,fun t ht => ?_⟩,fun t ht => ?_⟩
  · rw [b ht]
    exact (hq.1.2 t ht).congr b (b ht)
  rw [b ht]; exact hq.2 _ ht

end Operator

end
end RKPilot.Physical.Finite
