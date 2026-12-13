module
public import RKPilot.Finite.TinyNormal

/-! A quadratic bound on the transverse component of the moving endpoint velocity on the step disk. -/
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
namespace Anchor
variable (a : Anchor)

variable {k : ℂ}

theorem rate_diff (h : ‖k‖ < 1/100) : DifferentiableAt ℂ a.launch.U k := by
  have j := h.trans (by norm_num : (1:ℝ)/100 < 1/10)
  have m := (room a.w a.middle.slow (a.pcap.trans (by norm_num))
    (a.X_le j.le) ((a.Z_le h.le).trans (by norm_num))).1
  have l : Tube (chart a.w (a.launch.X k) (a.launch.Z k)) :=
    ⟨m.x.trans (by norm_num),m.height.trans (by norm_num)⟩
  apply velocity_diff (p := fun r => chart a.w (a.launch.X r) (a.launch.Z r)) (differentiableAt_const a.S) (differentiableAt_const (a.B 0)) _ l
  exact ((a.launch.X_diff j).const_mul _).prodMk ((a.launch.Z_diff j).const_mul _)

theorem cross_diff (h : ‖k‖ < 1/100) : DifferentiableAt ℂ a.launch.cross k := by
  have j := h.trans (by norm_num : (1:ℝ)/100 < 1/10)
  have i : ∀ᶠ u in 𝓝 k, ‖u‖ < 1/10 := continuousAt_id.norm.eventually (gt_mem_nhds j)
  have x := (analytic (f := a.launch.X) (i.mono fun _ => a.launch.X_diff)).deriv.differentiableAt
  have z := (analytic (f := a.launch.Z) (i.mono fun _ => a.launch.Z_diff)).deriv.differentiableAt
  have c := a.rate_diff h
  have m : DifferentiableAt ℂ a.launch.horizontal k := (a.dx_diff c.hasDerivAt).differentiableAt
  have n : DifferentiableAt ℂ a.launch.vertical k := by
    change DifferentiableAt ℂ (fun r => a.dz (a.launch.X r) (a.launch.U r)) k
    have u := a.launch.X_diff j
    unfold dz Flight.axis
    fun_prop
  exact (z.mul m).sub (x.mul n)

theorem cross_quadratic (h : ‖k‖ ≤ 1/1000) :
    ‖a.launch.cross k‖ ≤ a.W*(1/10^168)*‖k‖^2 := by
  have j : Cauchy.Hol a.launch.cross (1/1000) :=
    fun _ i => (a.cross_diff ((Cauchy.disk.mp i).trans_lt (by norm_num))).differentiableWithinAt
  refine Cauchy.quadratic j (by norm_num) a.launch.cross_zero a.launch.cross_flat ?_ h
  intro x hx
  exact (a.cross_le (hx.le.trans (by norm_num))).trans_eq (by ring)

end Anchor

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite
