module
public import RKPilot.Finite.TinySpeed

/-! Bounds for the corrected endpoint and the analytic gap, measured before passage to the spatial ODE. -/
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

theorem X_diff (h : ‖k‖ < 1/10) : DifferentiableAt ℂ s.X k := (s.endpoint_diff h).fst
theorem Y_diff (h : ‖k‖ < 1/10) : DifferentiableAt ℂ s.Y k := (s.endpoint_diff h).snd

theorem moving_diff (h : ‖k‖ < 1/10) :
    DifferentiableAt ℂ (fun i => s.a.G i (s.X i)) k :=
  graph_diff s.a.w s.a.t (differentiableAt_const _) (differentiableAt_const _)
    (differentiableAt_const _) differentiableAt_id (s.X_diff h)

theorem Z_diff (h : ‖k‖ < 1/10) : DifferentiableAt ℂ s.Z k :=
  (s.Y_diff h).sub ((s.moving_diff h).sub (graph_diff s.a.w s.a.t
    (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _)
    (differentiableAt_const 0) (s.X_diff h)))

theorem gap_diff (h : ‖k‖ < 1/10) : DifferentiableAt ℂ s.gap k :=
  (s.Y_diff h).sub (s.moving_diff h)

theorem X_dist (h : ‖k‖ ≤ 1/10) : ‖s.X k-s.x‖ ≤ ‖k‖*(1/10^4) := by
  rw [X_eq,add_sub_cancel_left,norm_mul]
  exact mul_le_mul_of_nonneg_left (s.a.dx_bound (s.R_le h)) (norm_nonneg _)

theorem X_le (h : ‖k‖ ≤ 1/10) : ‖s.X k‖ ≤ 4/100 := by
  linarith only [norm_sub_norm_le (s.X k) s.x,s.X_dist h,s.loc,h]

theorem Z_dist (h : ‖k‖ ≤ 1/10) : ‖s.Z k-s.z‖ ≤ 2*‖k‖ := by
  have i := s.R_le h
  have b := h.trans (by norm_num : (1:ℝ)/10 ≤ 1)
  have e (x : ℂ) (v : ‖x‖ ≤ 4/100) : ‖s.a.liftZ k x‖ ≤ ‖k‖^2 :=
    addZ_le s.a.w s.a.middle b (v.trans (by norm_num))
  have j := e s.x (s.loc.trans (by norm_num))
  have l := e (s.X k) (s.X_le h)
  rw [Z,Y_eq,initial,show ∀ x y z u v : ℂ, x+y+z+u-v-x = y+z+u-v by intros; ring]
  refine (norm_sub_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add (norm_add_le ..) le_rfl)) l).trans ?_)
  simp only [norm_mul,norm_pow]
  linarith only [j,mul_le_mul_of_nonneg_left (s.a.dz_bound s.loc i) (norm_nonneg k),
    mul_le_mul_of_nonneg_left (s.a.dz₂_bound i) (sq_nonneg ‖k‖),
    mul_le_mul_of_nonneg_left h (norm_nonneg k),norm_nonneg k]

theorem gap_eq (k : ℂ) : s.gap k = s.Z k - s.a.G 0 (s.X k) := by
  change s.Y k - s.a.G k (s.X k) =
    s.Y k-(s.a.G k (s.X k)-s.a.G 0 (s.X k))-s.a.G 0 (s.X k)
  ring

theorem gap_le (h : ‖k‖ ≤ 1/10) :
    ‖s.gap k‖ ≤ 2*‖s.z - s.a.G 0 s.x‖ + 1/10^188 := by
  have u := s.ready h
  have a := Flight.defect s.a.w s.a.middle u.duration u.attack s.loc u.height
  have i : s.initial k-graph s.a.w s.a.q s.a.d s.a.t s.a.y k s.x = s.z - s.a.G 0 s.x := by
    unfold initial Anchor.liftZ addZ Anchor.G
    ring
  rw [i] at a
  refine a.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul h (add_le_add (s.a.price_distance k) le_rfl) (by positivity)
    (by norm_num)).trans (by norm_num)

end Start

namespace Anchor
variable (a : Anchor) {k : ℂ}

theorem X_le (h : ‖k‖ ≤ 1/10) : ‖a.launch.X k‖ ≤ 3/100 := by
  have i := norm_sub_norm_le (a.launch.X k) a.launch.x
  have j : ‖a.launch.x‖ ≤ 24/1000 := a.xcap
  linarith only [i,j,a.launch.X_dist h,h]

theorem Z_le (h : ‖k‖ ≤ 1/100) : ‖a.launch.Z k‖ ≤ 6/10 := by
  have i := norm_sub_norm_le (a.launch.Z k) a.launch.z
  have j : ‖a.launch.z‖ ≤ 46/100 := a.zcap
  linarith only [i,j,a.launch.Z_dist (h.trans (by norm_num)),h]

theorem gap_le (h : ‖k‖ ≤ 1/10) : ‖a.launch.gap k‖ ≤ a.W*(1/10^178) := by
  have j : ‖a.launch.z - a.launch.a.G 0 a.launch.x‖ ≤ a.W*(1/10^179) := by
    rw [show a.launch.z = (a.z:ℂ) from rfl, show a.launch.a = a from rfl,
      show a.launch.x = (a.D:ℂ) from rfl, G]
    rw [← Complex.ofReal_zero,graph_real,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact a.zm
  refine (a.launch.gap_le h).trans ?_
  linarith only [a.W_min,j]
end Anchor

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite
