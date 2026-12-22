module
public import RKPilot.Finite.SeriesDual

/-! Exact vanishing of the first step derivative of the attack and height polynomials for the required three-node row sums. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

variable {K : Type} [CommRing K] {p q d : Poly K} {a : Data K} {b : Vector K} {n m : ℕ}

namespace Data

theorem quiet {a : Data K} (h : Nil a) (e : a.c+a.c+(a.c+a.c) = 1) (x s : K) :
    a.height x s = a.still.height x s ∧ a.column s = a.still.column s := by
  obtain ⟨v,k⟩ := h.still e depth
  simp only [height,graph_eq,column_eq _ x,v,k]
  exact ⟨rfl,trivial⟩

theorem map_node {L : Type} [CommRing L] (a : Data K) (f : K →+* L) (i : Stage) :
    f (a.node i) = (a.map f).node i := by
  fin_cases i <;> simp [node,map,Matrix.cons_val]

open TrivSqZeroExt DualNumber

variable {a : Data ℂ}
structure Order (a : Data ℂ) : Prop where
  unit : a.c+a.c+(a.c+a.c) = 1
  rows : ∀ i, ∑ j, a.A i j = a.node i

theorem Order.nil (h : a.Order) : Nil (a.germ.map jet) := by
  rw [germ_jet]
  refine ⟨eps_mul_eps,fun i => ?_⟩
  change ∑ j, inlHom ℂ ℂ (a.A i j) = (a.map (inlHom ℂ ℂ)).node i
  rw [← map_sum,h.rows,map_node]

theorem Order.quiet (h : a.Order) (x s : ℂ) :
    jet (a.germ.height (constGerm x) (constGerm s)) = inlHom ℂ ℂ (a.still.height x s) ∧
    jet (a.germ.column (constGerm s)) = inlHom ℂ ℂ (a.still.column s) := by
  have e : (a.germ.map jet).still = a.still.map (inlHom ℂ ℂ) := by
    rw [germ_jet]
    simp [sweep,still,map]
  have k := quarter_down (inlHom ℂ ℂ) h.unit
  have l : (a.germ.map jet).c+(a.germ.map jet).c+
      ((a.germ.map jet).c+(a.germ.map jet).c) = 1 := by rw [germ_jet]; exact k
  rw [map_height,map_column,map_height,map_column,jet_const,jet_const,← e]
  exact Data.quiet h.nil l _ _

theorem Order.derivatives (h : a.Order) (x s : ℂ) :
    HasDerivAt (fun z => (a.sweep z).height x s) 0 0 ∧
    HasDerivAt (fun z => (a.sweep z).column s) 0 0 := by
  have z {g : hol 0} {b : ℂ} (e : jet g = inlHom ℂ ℂ b) : HasDerivAt g.1 0 0 := by
    have k : deriv g.1 0 = 0 := congrArg TrivSqZeroExt.snd e
    exact (show DifferentiableAt ℂ g.1 0 from g.2).hasDerivAt.congr_deriv k
  rw [← (a.as_germ x s).1,← (a.as_germ x s).2]
  exact ⟨z (h.quiet x s).1,z (h.quiet x s).2⟩

end Data

end Series

end
end RKPilot.Physical.Finite
