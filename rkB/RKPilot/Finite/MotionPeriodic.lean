module
public import RKPilot.Finite.MotionMax

/-! Quantitative bounds for the first two derivatives of the selected periodic inlet in terms of derivatives of a single mixed step. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
open Circle
variable {w : Wing} {x y z : ℝ}

abbrev scale : ℝ := 10^20

structure Charge (f : Rule) (k x z : ℝ) : Prop where
  lateral : |(lin f (base x,z) (horizontal,0)).1| ≤ 10^9*k
  vertical : |(lin f (base x,z) (horizontal,0)).2| ≤ 10^9*k
  curve : ∀ u : Plane, ∀ v : ℝ, |v| ≤ 10^4*size scale u →
    |(quad f (base x,z) (u,v)).1| ≤ 10^72*k*size scale u^2 ∧
    |(quad f (base x,z) (u,v)).2| ≤ 10^72*k*size scale u^2

theorem axis_size {Z : Surface} (h : |param Z x| ≤ 10^19)
    (s : |side Z x| ≤ 5070) : First Z x scale (10^4) := by
  have e : (10:ℝ)^4 = 1+9999 := by norm_num
  rw [e]
  exact first_from_axes (h.trans (by norm_num [scale])) (s.trans (by norm_num)) (by norm_num) (by norm_num)

namespace Charge
variable {f : Rule} {Z H : Surface} {k : ℝ} (a : Charge f k x (Z (base x)))
include a

theorem cost (kp : 0 < k) (s : |side H y| ≤ 5070) :
    |off (side H y) (lin f (lift Z x) (horizontal,0))| ≤ 10^13*k :=
  (off_le s a.lateral a.vertical).trans (by linarith only [kp])

theorem hessian (kp : 0 < k) (s : |side H y| ≤ 5070) (p : |param Z x| ≤ 10^19)
    (q : |side Z x| ≤ 5070) (u : Plane) :
    |off (side H y) (quad f (lift Z x) (along Z x u))| ≤ 10^76*k*size scale u^2 := by
  have d := a.curve u _ (axis_size p q u)
  exact (off_le s d.1 d.2).trans (by linarith only [mul_nonneg kp.le (sq_nonneg (size scale u))])

end Charge

namespace Road
variable (r : Road w)
def PeriodicCost := ∀ x ∈ fullTurn, Charge r.outerStep r.start.k x (r.incident (base x))

namespace PeriodicCost
variable {r : Road w} (a : r.PeriodicCost)
include a

theorem slope (z : ℝ) : |param r.incident z| ≤ 10^15 := by
  obtain ⟨x,hx,g⟩ := r.param_max
  refine (g z).trans ?_
  have b := (r.outer_graph hx).param_step (r.outer_factor hx) (g x)
    ((a x hx).cost r.start.kpos ((r.outer_side (r.wrap x)).trans (by norm_num)))
  apply (mul_le_mul_iff_right₀ r.start.kpos).mp
  linarith only [b,r.start.kpos]

theorem invertible (h : x ∈ fullTurn) :
    Invert r.outerStep r.incident x scale (1-7/1000*r.start.k) := by
  have b := r.start.kpos
  refine invert (τ := 5/10000*r.start.k) (by linarith [r.start.step.2])
    (by linarith) (by positivity) (by linarith only [r.outer_base h]) ?_
  rw [land_horizontal]
  exact scalar_charge (r.outer_up h (r.outer_height x)).1 (a.slope x) (a x h).lateral
    (by unfold scale; linarith only [b])

theorem bend (z : ℝ) : Second r.incident z scale (10^80) := by
  obtain ⟨x,hx,u,hu,v⟩ := r.second_max (show 1 ≤ scale by norm_num [scale])
  let M := |quad r.incident (base (r.wrap x)) u|
  have c : 0 ≤ M := abs_nonneg _
  have k := r.start.kpos
  have e (p : ℝ) : |side r.incident p| ≤ 5070 := (r.outer_side p).trans (by norm_num)
  have s (p : ℝ) : |param r.incident p| ≤ 10^19 := (a.slope p).trans (by norm_num)
  have m : M ≤ 10^80 := by
    by_contra! g
    have d := (r.outer_graph hx).second_step (a.invertible hx) (r.outer_factor hx) (v x)
      ((a x hx).hessian k (e (r.wrap x)) (s x) (e x))
      (A := M-10^70*r.start.k) (by
        have h : 0 ≤ (M-10^70*r.start.k)*r.start.k^2 :=
          mul_nonneg (by linarith only [g,r.start.step.2]) (sq_nonneg _)
        change (1-_*r.start.k)*M+_ ≤ _
        linarith only [mul_lt_mul_of_pos_right g k,h,k,sq_nonneg r.start.k])
      (by linarith only [g,r.start.step.2])
    have j : M ≤ M-10^70*r.start.k := (d u).trans
      (mul_le_of_le_one_right (by linarith [r.start.step.2])
        (by simpa using pow_le_pow_left₀ (size_ge scale u) hu 2))
    linarith
  exact fun t => (v z t).trans (mul_le_mul_of_nonneg_right m (sq_nonneg _))

end PeriodicCost
end Road

end Motion

end
end RKPilot.Physical.Finite
