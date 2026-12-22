module
public import RKPilot.Finite.TinyNodes

/-! The weighted derivative of the implicit stage rates is half the derivative of the vector field at the corrected landing point. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

namespace Focus
open Pack (Book Key)
open Pack.Certificate

namespace Tiny
open Carry (central extended tip sharp origin)
open Trace (selected)

open Flight
attribute [local irreducible] Data.trial
namespace Start
variable (s : Start) {k : ℂ}

def field (p : ℂ × Pair) := velocity s.a.S p.1 p.2
def base : ℂ × Pair := (s.a.B 0,chart s.a.w s.x s.z)
def change := fderiv ℂ s.field s.base ((0:ℂ),s.vector)

theorem field_diff : DifferentiableAt ℂ s.field s.base := by
  have a : 1-s.base.2.1 ≠ 0 := denom_ne ((axis_le s.a.w s.loc).trans (by norm_num))
  unfold field velocity gain drift top Flight.factor
  fun_prop (disch := exact a)

theorem U_deriv : HasDerivAt s.U s.change 0 := by
  let f := fun k => (s.a.B 0,chart s.a.w (s.X k) (s.Z k))
  have j : HasDerivAt f (0,s.vector) 0 := (hasDerivAt_const _ _).prodMk s.end_deriv
  have a : f 0 = s.base := by simp [f,base]
  have h := s.field_diff.hasFDerivAt
  rw [← a] at h
  unfold change
  rw [← a]
  exact h.comp_hasDerivAt 0 j

theorem stage_slope (i : Stage) :
    HasDerivAt (fun k => s.stages k i) (s.a.node i • s.change) 0 := by
  let f := fun k => (s.a.B k,s.stageAt i k)
  have j : HasDerivAt f (s.a.node i • ((0:ℂ),s.vector)) 0 := by
    apply (s.price_flat.prodMk (s.stage_deriv i)).congr_deriv
    ext <;> simp
  have a : f 0 = s.base := by simp [f,base]
  have h := s.field_diff.hasFDerivAt
  rw [← a] at h
  have d := h.comp_hasDerivAt 0 j
  rw [map_smul,a] at d
  exact d.congr_of_eventuallyEq (small_near.mono fun _ b => s.stage_eq i b.le)

theorem average : HasDerivAt s.R ((1/2:ℂ) • s.change) 0 := by
  have i (j : Stage) (_ : j ∈ Finset.univ) : HasDerivAt (fun k => (weights j:ℂ) • s.stages k j)
      ((weights j:ℂ) • s.a.node j • s.change) 0 := (s.stage_slope j).const_smul (weights j:ℂ)
  have l := HasDerivAt.fun_sum i
  simp only [← mul_smul,← Finset.sum_smul,s.a.mean_node] at l
  exact l

theorem X_second : HasDerivAt (deriv s.X) (s.a.dx s.change) 0 := by
  refine (s.X_jet s.average).2.congr_deriv ?_
  simp only [Anchor.dx,Prod.smul_fst,smul_eq_mul]
  ring

theorem Z_second :
    HasDerivAt (deriv s.Z) (s.a.dz s.x s.change+2*s.a.dz₂ s.u) 0 := by
  refine (s.Z_jet s.average).2.congr_deriv ?_
  simp only [R_zero,Anchor.dz,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

end Start

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite
