module
public import RKPilot.Finite.FlightUnits

/-! Exact conjugacy of the two rate maps and of their selected solutions on the physical domain. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner.Flight
open Series

open scoped Matrix.Norms.Elementwise
variable {w : Wing} {T : Method} {D z k η p : ℝ}

theorem rate_original (w : Wing) (η p k D z : ℝ) (v : Plane)
    (h : 0 < RK.stageU w η k D v.1) :
    velocity (9/8*η) (price (9/8*η) p)
        (chart w (D-η*k*v.1:ℝ) (RK.excess η k D z v.1 v.2)) =
      ratePair w (RK.rate w η p k D z v) := by
  let x := axis w (D-η*k*v.1:ℝ)
  let U := RK.stageU w η k D v.1
  let Y := RK.stageY w η k D z v.2
  have g : (b:ℂ)+U = (3/5)*(1-x) := by
    unfold U x RK.stageU RK.startU axis u b
    push_cast; ring
  have i : (b:ℂ)+U ≠ 0 := by
    exact_mod_cast (show (0:ℝ) < b+U from add_pos (by norm_num [b]) h).ne'
  have j : 1-x ≠ 0 := by intro l; rw [g,l,mul_zero] at i; exact i rfl
  have l : (U:ℂ) = 2/5-3/5*x := by
    unfold U x RK.stageU RK.startU axis u
    push_cast; ring
  have r : (response U:ℂ) = 2/3*gain x := by
    unfold response gain top
    push_cast; rw [g,l]; field_simp; ring
  have m' : drift x (price (9/8*η) p) =
      -(20/9)*((chartAttack η p:ℂ)*response U-m) := by
    rw [r]
    unfold drift gain top price cp chartAttack u m
    push_cast; field_simp; ring
  have a : factor (9/8*η) (chart w (D-η*k*v.1:ℝ) (RK.excess η k D z v.1 v.2)) =
      25/9*Y := by
    unfold Y RK.stageY prey RK.startU u b
    simp only [factor,chart,axis,RK.excess]
    cases w <;> simp only [Wing.sign] <;> push_cast <;> ring
  change (gain x*(200/81*(RK.excess η k D z v.1 v.2:ℂ)),10*drift x (price (9/8*η) p)*_) = _
  rw [a,m']
  have w2 : (w.sign:ℂ)*w.sign = 1 := by cases w <;> norm_num [Wing.sign]
  change _ = (100/27*((response U*RK.excess η k D z v.1 v.2:ℝ):ℂ),
    -(500/243)*(w.sign:ℂ)*((30*w.sign*(chartAttack η p*response U-m)*Y:ℝ):ℂ))
  push_cast
  apply Prod.ext
  · dsimp only; rw [r]; ring
  dsimp only
  linear_combination (5000/81:ℂ)*((chartAttack η p:ℂ)*response U-m)*Y*w2

theorem act_original (d : RK.Domain w T η p k D z) :
    let X := encode w (RK.solved w T η p k D z)
    act (frame w T k) (9/8*η) (price (9/8*η) p) (chart w D z) X = X := by
  let X := RK.solved w T η p k D z
  have j : RK.iterate w T η p k D z X = X := d.solution.2.1
  funext i
  have b := RK.product_le (d.rows i).le X
  have u : ‖RK.product ((orient T w).1 i) X‖ ≤ 3003/1000 :=
    b.trans (by linarith only [show ‖X‖ < 3 from d.norm_solved])
  have v := d.stage_U (RK.dot_mem u).1
  have e : 0 < RK.stageU w η k D (RK.product ((orient T w).1 i) X).1 :=
    lt_of_lt_of_le (by norm_num [RKPilot.Enclosure.box]) v.1
  change velocity _ _ (stage _ _ _ (encode w X) i) = ratePair w (X i)
  rw [mix_original,rate_original _ _ _ _ _ _ _ e]
  exact congrArg (ratePair w) (congrFun j i)
end Inner.Flight


end
end RKPilot.Physical.Finite
