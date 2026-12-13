module
public import RKPilot.Finite.InnerChart

/-! A factor of 64 in every unit of weighted degree converts the exact polynomial tests into uniform bounds on the complex disk. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

open Pack (Slot Key Form)
variable {a : Knobs} {p : Form} {r : ℝ}

theorem cost_split (u : Slot) :
    (1/64:ℝ)^Pack.level u * Pack.radius 5 u =
    ((1/64)^2/1600)^u.1.1 * ((1/64)^4/16)^u.1.2.1 * ((1/64)^4/16)^u.1.2.2.1 *
    ((1/64)^4/2048)^u.1.2.2.2.1 * ((1/64)^8/256)^u.1.2.2.2.2 *
    ((1/64)/5)^u.2.1 * (1/12)^u.2.2 := by
  simp only [Pack.radius,Pack.weight,Pack.level,Pack.cost,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    pow_add,pow_mul,mul_inv,div_eq_mul_inv,mul_pow,inv_pow]
  ring

namespace Knobs.Allowed
variable (e : a.Allowed)
include e

theorem power (u : Slot) : ‖a.scalar u‖ * small.cost (u.2.1,u.1.1) ≤
    (1/64:ℝ)^Pack.level u * Pack.radius 5 u := by
  rw [cost_split]
  simp only [scalar,norm_mul,norm_pow,norm_div,norm_one,Disk.cost]
  norm_num only [Complex.norm_ofNat]
  rw [show (1/16:ℝ)^u.1.1*‖a.p‖^u.1.2.1*‖a.t‖^u.1.2.2.1*‖a.r‖^u.1.2.2.2.1*
      ‖a.d‖^u.1.2.2.2.2*(1/2)^u.2.1*(‖a.h‖/12)^u.2.2*(small.x^u.2.1*small.s^u.1.1) =
      (small.s*(1/16))^u.1.1 * ‖a.p‖^u.1.2.1 * ‖a.t‖^u.1.2.2.1 * ‖a.r‖^u.1.2.2.2.1 *
      ‖a.d‖^u.1.2.2.2.2 * (small.x*(1/2))^u.2.1 * (‖a.h‖/12)^u.2.2 from by
      simp only [mul_pow]; ring]
  have := small.hx
  have := small.hs
  gcongr
  all_goals norm_num [small]
  all_goals linarith only [e.step,e.gain,e.moment,e.middle,e.chain]

theorem cell (u : Slot) (z : ℤ) (m : ℕ)
    (j : m ≤ Pack.level u) :
    mass (a.read (single u z)) ≤ (1/64:ℝ)^m*(|(z:ℝ)| * Pack.radius 5 u) := by
  rw [mass,Knobs.read_cell,Disk.mass_single,norm_mul,Complex.norm_intCast,
    mul_assoc,mul_left_comm ((1/64:ℝ)^m)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (e.power u).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) j) (Pack.radius_nn ..))

theorem shrink (p : Form) (n : ℕ) (h : ∀ i ∈ p.coeff.support, n ≤ Pack.level i) :
    mass (a.read p) ≤ (1/64:ℝ)^n*Pack.size 5 p := by
  conv_lhs => rw [← Pack.decompose p,map_sum]
  refine (small.mass_sum _ _).trans ?_
  unfold Pack.size Finsupp.sum
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => e.cell i _ n (h i hi)

theorem read_le (p : Form) : mass (a.read p) ≤ Pack.size 5 p := by
  simpa using e.shrink p 0 (fun _ _ => Nat.zero_le _)

theorem residual (q : Pack.Quiet p) (w : Pack.Limit p 1 (10^5)) :
    mass (a.read p) ≤ 1/10^40 :=
  (e.shrink p 25 q).trans ((mul_le_mul_of_nonneg_left w.size_le
    (by norm_num)).trans (by norm_num))

end Knobs.Allowed

end Inner

end
end RKPilot.Physical.Finite
