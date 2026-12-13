module
public import RKPilot.Finite.TinyJet

/-! Pass the mean stage-rate derivative to the two endpoint columns. The moving graph correction affects neither column. -/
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

theorem small_near : ∀ᶠ k in 𝓝 (0:ℂ), ‖k‖ < 1/10 :=
  continuousAt_id.norm.eventually (gt_mem_nhds (by norm_num))

namespace Anchor
variable (a : Anchor)

variable {f : ℂ → Pair} {v : Pair} {k x : ℂ}
theorem dx_diff (j : HasDerivAt f v k) :
    HasDerivAt (fun r => a.dx (f r)) (a.dx v) k :=
  (((dfst j).const_mul _).const_mul _).const_mul _

theorem dz_diff (x : ℂ) (j : HasDerivAt f v k) :
    HasDerivAt (fun r => a.dz x (f r)) (a.dz x v) k :=
  ((((dfst j).const_mul _).const_mul _).sub (((dsnd j).const_mul _).div_const _)).const_mul _

theorem dz₂_diff (h : DifferentiableAt ℂ f k) :
    DifferentiableAt ℂ (fun r => a.dz₂ (f r)) k :=
  (((h.fst.const_mul _).pow 2).const_mul _).const_mul _

end Anchor

namespace Start
variable (s : Start) {k : ℂ}

def extra (k : ℂ) := s.a.liftZ k s.x - s.a.liftZ k (s.X k)

theorem extra_eq (k : ℂ) : s.Z k =
    s.z + k*s.a.dz s.x (s.R k) + k^2*s.a.dz₂ (s.R k) + s.extra k := by
  rw [Z,Y_eq,initial,extra]
  ring

theorem extra_small (h : ‖k‖ ≤ 1/10) : ‖s.extra k‖ ≤ ‖k‖^3 := by
  have i := addZ_lip s.a.w s.a.middle (h.trans (by norm_num))
    (s.loc.trans (by norm_num)) (s.X_le h)
  rw [norm_sub_rev s.x] at i
  refine i.trans ((mul_le_mul_of_nonneg_left (s.X_dist h) (by positivity)).trans ?_)
  linarith only [pow_nonneg (norm_nonneg k) 3]

theorem extra_hol : AnalyticAt ℂ s.extra 0 := by
  apply analytic
  filter_upwards [small_near] with k hk
  have j := s.moving_diff hk
  have a : DifferentiableAt ℂ (fun r => s.a.G 0 (s.X r)) k :=
    graph_diff s.a.w s.a.t (differentiableAt_const _) (differentiableAt_const _)
      (differentiableAt_const _) (differentiableAt_const 0) (s.X_diff hk)
  exact (addZ_diff s.a.w s.a.q s.a.d s.a.t s.a.y s.x k).sub (j.sub a)

theorem R_diff (h : ‖k‖ < 1/10) : DifferentiableAt ℂ s.R k := by
  unfold R
  exact DifferentiableAt.fun_sum fun j _ =>
    (differentiableAt_const (weights j:ℂ)).smul (differentiableAt_pi.mp (s.stages_diff h) j)

theorem X_jet {v : Pair} (d : HasDerivAt s.R v 0) :
    HasDerivAt s.X (s.a.dx (s.R 0)) 0 ∧ HasDerivAt (deriv s.X) (2*s.a.dx v) 0 := by
  have a := analytic (f := fun k => s.a.dx (s.R k))
    (small_near.mono fun _ h => (s.a.dx_diff (s.R_diff h).hasDerivAt).differentiableAt)
  rw [show s.X = fun k => s.x + k*s.a.dx (s.R k) from funext s.X_eq]
  exact times s.x a (s.a.dx_diff d)

theorem Z_jet {v : Pair} (d : HasDerivAt s.R v 0) :
    HasDerivAt s.Z (s.a.dz s.x (s.R 0)) 0 ∧
      HasDerivAt (deriv s.Z) (2*s.a.dz s.x v+2*s.a.dz₂ (s.R 0)) 0 := by
  have a := analytic (f := fun k => s.a.dz s.x (s.R k))
    (small_near.mono fun _ h => (s.a.dz_diff s.x (s.R_diff h).hasDerivAt).differentiableAt)
  have b := analytic (f := fun k => s.a.dz₂ (s.R k))
    (small_near.mono fun _ h => s.a.dz₂_diff (s.R_diff h))
  exact expansion2 s.z a b s.extra_hol (s.a.dz_diff _ d) (by simp [extra])
    (small_near.mono fun _ h => s.extra_small h.le) s.extra_eq

end Start

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite
