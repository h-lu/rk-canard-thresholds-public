module
public import RKPilot.Finite.TinyAverage

/-! The determinant of endpoint velocity and the physical field has a double zero for the original tableau on both wings. -/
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

def horizontal (k : ℂ) := s.a.vx (s.X k) (s.Z k)
def vertical (k : ℂ) := s.a.vz (s.X k) (s.Z k)
def cross (k : ℂ) := deriv s.Z k * s.horizontal k - deriv s.X k * s.vertical k

@[simp] theorem horizontal_zero : s.horizontal 0 = s.a.dx s.u := by
  change s.a.dx (s.U 0) = _
  rw [s.U_zero]

@[simp] theorem vertical_zero : s.vertical 0 = s.a.dz s.x s.u := by
  change s.a.dz (s.X 0) (s.U 0) = _
  rw [s.X_zero,s.U_zero]

theorem horizontal_first : HasDerivAt s.horizontal (s.a.dx s.change) 0 :=
  s.a.dx_diff s.U_deriv

theorem vertical_first : HasDerivAt s.vertical (s.a.dz s.x s.change+2*s.a.dz₂ s.u) 0 := by
  have j := (dfst s.end_deriv).const_mul 2
  have l := (dfst s.U_deriv).const_mul s.a.σ
  have v := ((dsnd s.U_deriv).const_mul s.a.σ).div_const 10
  apply (((j.mul l).sub v).const_mul (81/200:ℂ)).congr_deriv
  simp only [X_zero,U_zero,chart,vector,Anchor.dz,Anchor.dz₂]
  ring

theorem cross_zero : s.cross 0 = 0 := by
  rw [cross,s.Z_first.deriv,s.X_first.deriv,horizontal_zero,vertical_zero]
  ring

theorem cross_flat : HasDerivAt s.cross 0 0 := by
  apply ((s.Z_second.mul s.horizontal_first).sub (s.X_second.mul s.vertical_first)).congr_deriv
  rw [s.Z_first.deriv,s.X_first.deriv,horizontal_zero,vertical_zero]
  ring

theorem gap_velocity : HasDerivAt s.gap
    (s.a.dz s.x s.u - deriv (s.a.G 0) s.x * s.a.dx s.u) 0 := by
  have i : DifferentiableAt ℂ (s.a.G 0) (s.X 0) :=
    graph_diff _ _ (differentiableAt_const _) (differentiableAt_const _)
      (differentiableAt_const _) (differentiableAt_const _) differentiableAt_id
  rw [funext s.gap_eq]
  apply (s.Z_first.sub (i.hasDerivAt.comp 0 s.X_first)).congr_deriv
  rw [s.X_zero]

end Start

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite
