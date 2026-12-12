module
public import RKPilot.Finite.SeriesRead
public import Mathlib.Algebra.DualNumber

/-! The derivative at zero is exactly the evaluation on dual numbers, for both selected components. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

variable {K : Type} [CommRing K] {p q d : Poly K} {a : Data K} {b : Vector K} {n m : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def smooth (v : E) : Subring (E → ℝ) where
  carrier := {f | ContDiffAt ℝ 2 f v}
  mul_mem' := by
    intro f g h k
    exact (show ContDiffAt ℝ 2 f v from h).mul (show ContDiffAt ℝ 2 g v from k)
  one_mem' := by change ContDiffAt ℝ 2 (fun _ => (1:ℝ)) v; exact contDiffAt_const
  zero_mem' := by change ContDiffAt ℝ 2 (fun _ => (0:ℝ)) v; exact contDiffAt_const
  add_mem' := by
    intro f g h k
    exact (show ContDiffAt ℝ 2 f v from h).add (show ContDiffAt ℝ 2 g v from k)
  neg_mem' := by
    intro f h
    exact (show ContDiffAt ℝ 2 f v from h).neg

def hol (v : ℂ) : Subring (ℂ → ℂ) where
  carrier := {f | DifferentiableAt ℂ f v}
  mul_mem' := fun h k => DifferentiableAt.mul h k
  one_mem' := differentiableAt_const _
  zero_mem' := differentiableAt_const _
  add_mem' := fun h k => DifferentiableAt.add h k
  neg_mem' := fun h => DifferentiableAt.neg h

open TrivSqZeroExt DualNumber
def jet : hol 0 →+* DualNumber ℂ where
  toFun f := ⟨f.1 0,deriv f.1 0⟩
  map_one' := by
    apply TrivSqZeroExt.ext
    · rfl
    change deriv (fun _ : ℂ => (1:ℂ)) 0 = 0
    simp
  map_zero' := by
    apply TrivSqZeroExt.ext
    · rfl
    change deriv (fun _ : ℂ => (0:ℂ)) 0 = 0
    simp
  map_add' := by
    intro f g
    apply TrivSqZeroExt.ext
    · rfl
    exact deriv_add (show DifferentiableAt ℂ f.1 0 from f.2)
      (show DifferentiableAt ℂ g.1 0 from g.2)
  map_mul' := by
    intro f g
    apply TrivSqZeroExt.ext
    · rfl
    change deriv (f.1*g.1) 0 = f.1 0*deriv g.1 0 + deriv f.1 0*g.1 0
    rw [deriv_mul (show DifferentiableAt ℂ f.1 0 from f.2)
      (show DifferentiableAt ℂ g.1 0 from g.2),add_comm]

def constGerm (r : ℂ) : hol 0 := ⟨fun _ => r,differentiableAt_const _⟩
def stepGerm : hol 0 := ⟨fun z => z,differentiableAt_id⟩

theorem jet_const (r : ℂ) : jet (constGerm r) = inlHom ℂ ℂ r := by
  apply TrivSqZeroExt.ext
  · rfl
  change deriv (fun _ : ℂ => r) 0 = 0
  simp

theorem jet_step : jet stepGerm = ε := by
  apply TrivSqZeroExt.ext
  · rfl
  change deriv (fun z : ℂ => z) 0 = 1
  simp

namespace Data
def sweep (a : Data K) (t : K) := { a with h := t }
def germ (a : Data ℂ) : Data (hol 0) :=
  ⟨constGerm a.c,stepGerm,fun i j => constGerm (a.A i j)⟩
def ev (z : ℂ) : hol 0 →+* ℂ :=
  (Pi.evalRingHom (fun _ : ℂ => ℂ) z).comp (hol 0).subtype

theorem germ_jet (a : Data ℂ) : a.germ.map jet = (a.map (inlHom ℂ ℂ)).sweep ε := by
  simp only [germ,map,sweep,jet_step,jet_const]

theorem as_germ (a : Data ℂ) (x s : ℂ) :
    (a.germ.height (constGerm x) (constGerm s)).1 = (fun z => (a.sweep z).height x s) ∧
    (a.germ.column (constGerm s)).1 = (fun z => (a.sweep z).column s) := by
  constructor
  · funext z; exact a.germ.map_height (ev z) (constGerm x) (constGerm s)
  funext z; exact a.germ.map_column (ev z) (constGerm s)

end Data

end Series

end
end RKPilot.Physical.Finite
