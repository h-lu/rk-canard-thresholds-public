module
public import RKPilot.Finite.TinyTangent

/-! Control of the normal velocity by one more short step from the corrected landing point. -/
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

theorem derivative_estimate {f : ℂ → ℂ} {b : ℝ} {k : ℂ}
    (h : ∀ z, ‖z‖ < 1/10 → DifferentiableAt ℂ f z)
    (e : ∀ z, ‖z‖ ≤ 1/10 → ‖f z‖ ≤ b) (j : ‖k‖ ≤ 1/100) :
    ‖deriv f k‖ ≤ 100*b := by
  have i (z : ℂ) (hz : ‖z‖ ≤ 1/100) : ‖k+z‖ < 1/10 :=
    (norm_add_le ..).trans_lt (by linarith)
  have a : Cauchy.Hol (fun z => f (k+z)) (1/100) := by
    intro z hz
    exact ((h _ (i z (Cauchy.disk.mp hz))).comp z
      (differentiableAt_const _ |>.add differentiableAt_id)).differentiableWithinAt
  have g : HasDerivAt (fun z : ℂ => k+z) 1 0 := (hasDerivAt_id' _).const_add k
  have m : HasDerivAt (fun z => f (k+z)) (deriv f k) 0 := by
    simpa [Function.comp_def] using
      ((h _ (i 0 (by norm_num))).hasDerivAt.comp 0 g)
  rw [← m.deriv]
  exact (a.first (by norm_num) (fun z hz => e _ (i z hz).le)).trans_eq (by ring)

namespace Anchor
variable (a : Anchor)

variable {k : ℂ}

def land (a : Anchor) (h : ‖k‖ ≤ 1/100) : Start :=
  ⟨a,a.launch.X k,a.launch.Z k,a.X_le (h.trans (by norm_num)),a.Z_le h⟩

theorem x_velocity (h : ‖k‖ ≤ 1/100) : ‖deriv a.launch.X k‖ ≤ 3 :=
  (derivative_estimate (fun _ => a.launch.X_diff) (fun _ => a.X_le) h).trans (by norm_num)

theorem gap_velocity (h : ‖k‖ ≤ 1/100) : ‖deriv a.launch.gap k‖ ≤ a.W*(1/10^176) :=
  (derivative_estimate (fun _ => a.launch.gap_diff) (fun _ => a.gap_le) h).trans_eq (by ring)

theorem gap_landed (h : ‖k‖ ≤ 1/100) :
    ‖a.launch.vertical k - deriv (a.G 0) (a.launch.X k)*a.launch.horizontal k‖ ≤
      a.W*(1/10^175) := by
  let s := a.land h
  have g : ‖s.z - s.a.G 0 s.x‖ ≤ a.W*(1/10^178) := by
    have i := a.gap_le (h.trans (by norm_num))
    rw [Start.gap_eq] at i
    exact i
  have i := derivative_estimate (fun _ => s.gap_diff) (fun _ => s.gap_le)
    (k := 0) (by norm_num)
  rw [s.gap_velocity.deriv] at i
  exact i.trans (by linarith only [a.W_min,g])

theorem identity (h : ‖k‖ ≤ 1/100) :
    a.launch.cross k = deriv a.launch.gap k*a.launch.horizontal k - deriv a.launch.X k*
      (a.launch.vertical k-deriv (a.G 0) (a.launch.X k)*a.launch.horizontal k) := by
  let s := a.launch
  have i : DifferentiableAt ℂ (a.G 0) (s.X k) :=
    graph_diff _ _ (differentiableAt_const _) (differentiableAt_const _)
      (differentiableAt_const _) (differentiableAt_const _) differentiableAt_id
  have b := h.trans_lt (by norm_num : (1:ℝ)/100 < 1/10)
  have l : deriv s.gap k = deriv s.Z k-deriv (a.G 0) (s.X k)*deriv s.X k := by
    rw [funext s.gap_eq]
    exact ((s.Z_diff b).hasDerivAt.sub (i.hasDerivAt.comp k (s.X_diff b).hasDerivAt)).deriv
  unfold s at l
  rw [l,Start.cross]
  ring

theorem cross_le (h : ‖k‖ ≤ 1/100) : ‖a.launch.cross k‖ ≤ a.W*(1/10^174) := by
  have j : ‖a.launch.horizontal k‖ ≤ 1/10^4 :=
    a.dx_bound (a.raw_bound (a.X_le (h.trans (by norm_num))) ((a.Z_le h).trans (by norm_num)))
  rw [a.identity h]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul]
  have l := a.W_pos
  exact (add_le_add (mul_le_mul (a.gap_velocity h) j (norm_nonneg _) (by positivity))
    (mul_le_mul (a.x_velocity h) (a.gap_landed h) (norm_nonneg _) (by norm_num))).trans
      (by linarith only [l])

end Anchor

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite
