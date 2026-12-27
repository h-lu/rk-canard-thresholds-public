module
public import RKPilot.Finite.RayTable

/-! Surface derivatives along the initial distance, the parameter direction, and their combinations. -/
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

open Motion Scan
open scoped Matrix.Norms.Elementwise
namespace Ray
variable {x v : Point} {t : ℝ} {w : Wing} (l : Ray t x v)

open Line (Q D Y)
variable {b : ℝ} {j : Plane} {r : ℂ}
attribute [local irreducible] surface Data.trial

def tau (j : Plane) (r : ℂ) := r*(j.1:ℂ)
def position (b : ℝ) (j : Plane) (r : ℂ) := (b:ℂ)+r*j.2
def graphLine (t : ℝ) (x v : Point) (w : Wing) (b : ℝ) (j : Plane) (r : ℂ) :=
  surf t x v w (tau j r) (position b j r)
def Short (j : Plane) := |j.1| ≤ 1 ∧ |j.2| ≤ 1

theorem short (h : size Motion.scale j ≤ 1) : Short j := by
  have k := (Motion.norm_le (by norm_num [Motion.scale]) j).trans h
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at k
  exact k

theorem tau_bound (h : Short j) (r : ℂ) : ‖tau j r‖ ≤ ‖r‖ := by
  rw [tau,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) h.1

theorem position_bound (i : b ∈ Carry.central) (h : Short j) (r : ℂ) :
    ‖position b j r‖ ≤ 24/1000+‖r‖ := by
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg i.1]
  exact add_le_add i.2 (mul_le_of_le_one_right (norm_nonneg _) h.2)

theorem graph_real (t : ℝ) (x v : Point) (w : Wing) (b : ℝ) (j : Plane) (r : ℝ) :
    graphLine t x v w b j r = (S t x v w (Motion.base b+r • j):ℂ) := by
  have u : Motion.base b+r • j = (r*j.1,b+r*j.2) := by ext <;> simp [Motion.base]
  rw [u,← surf_real]
  unfold graphLine tau position
  push_cast; rfl

include l

theorem graph_diff (w : Wing) (b : ℝ) (h : ‖tau j r‖ ≤ 1/25) :
    DifferentiableAt ℂ (graphLine t x v w b j) r := by
  have a : DifferentiableAt ℂ (tau j) r := by unfold tau; fun_prop
  have p : DifferentiableAt ℂ (position b j) r := by unfold position; fun_prop
  exact Flight.graph_diff w t ((line_diff _ _ _).comp r a) ((line_diff _ _ _).comp r a)
    ((line_diff _ _ _).comp r a) ((l.K_diff h).comp r a) p

theorem surface_cost (w : Wing) (i : b ∈ Carry.central) (h : Short j) :
    Cauchy.Estimate (fun z => graphLine t x v w b j z-81/400) (1/40) (53/1000) := by
  refine ⟨by norm_num,fun z hz => ((l.graph_diff w b
    ((tau_bound h z).trans ((Cauchy.disk.mp hz).trans (by norm_num)))).sub
      (differentiableAt_const _)).differentiableWithinAt,?_⟩
  intro z hz
  have u := (tau_bound h z).trans (hz.trans (by norm_num : (1/40:ℝ) ≤ 1/25))
  exact Flight.graph_center w (l.panel u) (l.K_bound u)
    ((position_bound i h z).trans (by linarith))

theorem sheet_bounds (w : Wing) (i : b ∈ Carry.central) (h : Short j) :
    |lin (S t x v w) (Motion.base b) j| ≤ 5 ∧ |quad (S t x v w) (Motion.base b) j| ≤ 10^20 := by
  have e := (Jet.along (l.trial_smooth w b) j).sub (Jet.const (81/400:ℝ))
  have c := l.surface_cost w i h
  have m : Cauchy.Mirror (fun z => graphLine t x v w b j z-81/400)
      (fun r => S t x v w (Motion.base b+r • j)-81/400) :=
    Eventually.of_forall fun r => by simp [graph_real]
  have a := c.first m
  have d := c.second m
  rw [e.first.deriv,sub_zero] at a
  rw [e.second.deriv,sub_zero] at d
  exact ⟨a.trans (by norm_num),d.trans (by norm_num)⟩

theorem side_bound (w : Wing) (i : b ∈ Carry.central) : |side (S t x v w) b| ≤ 5 :=
  (l.sheet_bounds w i (show Short Motion.vertical by norm_num [Short,Motion.vertical])).1

theorem first_bound (w : Wing) (i : b ∈ Carry.central) : First (S t x v w) b Motion.scale (10^4) :=
  axis_size ((l.sheet_bounds w i (show Short Motion.horizontal by norm_num [Short,Motion.horizontal])).1.trans
    (by norm_num)) ((l.side_bound w i).trans (by norm_num))

theorem second_bound (w : Wing) (i : b ∈ Carry.central) : Second (S t x v w) b Motion.scale (10^20) :=
  second_from_unit (by norm_num [Motion.scale]) fun _ k => (l.sheet_bounds w i (short k)).2
end Ray


end Focus

end Inner

end
end RKPilot.Physical.Finite
