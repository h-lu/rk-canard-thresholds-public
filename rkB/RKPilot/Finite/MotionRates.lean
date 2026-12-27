module
public import RKPilot.Finite.MotionStage

/-! Estimates for the actual three coupled stages, their mean, and the affine physical endpoint. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
namespace Stages
open RK RKPilot.Enclosure LeanCert.Core
variable {w : Wing} {f : ℝ → Inp} {X : ℝ → Rate} {v : ℝ → Plane}

namespace Data
variable (h : Data w f)
include h

theorem explicit {d r : ℝ} (a : Bound v (3003/1000) d (10^7)) (hd : d ≤ 2*10^6)
    (hr : 20000 ≤ r) (hr' : r ≤ 10^6) (z : Bound (Z f v) 4 (r-200) (10^12)) :
    Bound (velocity w f v) 400 r (10^18) := by
  have i := a.widen le_rfl hd le_rfl
  have y := h.stage_height i
  have p := h.response_bound i
  have l := p.mul z
  have j := ((h.attack.mul p).sub (Bound.real m (a := 1) (by norm_num [m])))
  have g := (j.scale_by (30*w.sign)).mul y
  rw [abs_mul,show |w.sign|=1 by cases w <;> norm_num [Wing.sign]] at g
  apply Bound.pair (l.widen (by norm_num) (by linarith) ?_)
    (g.widen (by norm_num) (by norm_num; linarith) (by norm_num))
  linarith only [hr']

omit h in
theorem action {j : ℝ → Rate} {l : ℝ}
    (b : ∀ i, Bound (fun t => velocity w f
      (fun t => RK.product ((orient (f t).1 w).1 i) (j t)) t) 400 l (10^18)) :
    Bound (fun t => Stages.apply w (f t,j t)) 400 l (10^18) := by
  simp only [Stages.apply,RK.residual,sub_sub_cancel]
  exact Bound.pi b

theorem row_bound {j : ℝ → Rate} {a b : ℝ} (c : Bound j 3 a b) (i : Index) :
    Bound (fun t => RK.product ((orient (f t).1 w).1 i) (j t))
      (3003/1000) (3*(1*3+2*a)) (3*(1*3+2*1*a+2*b)) := by
  have g := h.dom
  unfold legal at g
  exact (Bound.product (j := fun t => (orient (f t).1 w).1 i) (h.table i) c).revalue
    (g.row c.value i)

theorem speed : ‖deriv (all w f) 0‖ ≤ 200000 := by
  have l := h.dom
  unfold legal at l
  have m : Bound (fun t => Stages.apply w (f t,all w f 0)) 400 20000 (10^18) := by
    apply action
    intro i
    have r := h.row_bound (Bound.const (all w f 0) (a := 3) l.norm_solved.le) i
    have v := r.widen le_rfl le_rfl (by norm_num : _ ≤ (10:ℝ)^7)
    exact h.explicit v (by norm_num) (by norm_num) (by norm_num)
      (h.excess_bound v (by norm_num) (by norm_num) (by norm_num))
  exact ((fixed h.smooth h.dom).speed m.first).trans (by norm_num)

theorem stages_bound : Bound (all w f) 3 200000 (10^19) := by
  have l := h.dom
  unfold legal at l
  have j := Jet.line (all w f 0) (deriv (all w f) 0)
  have c := j.bound (a := 3) (c := 0) l.norm_solved.le h.speed (by simp)
  have q := fixed h.smooth h.dom
  refine ⟨q.output,l.norm_solved.le,h.speed,?_⟩
  have m : Bound (fun t => Stages.apply w (f t,all w f 0+t • deriv (all w f) 0))
      400 (10^6) (10^18) := by
    apply action
    intro i
    have r := h.row_bound c i
    have v := r.widen le_rfl le_rfl (by norm_num : _ ≤ (10:ℝ)^7)
    exact h.explicit v (by norm_num) (by norm_num) (by norm_num)
      (h.excess_bound v (by norm_num) (by norm_num) (by norm_num))
  exact (q.accel m.second).trans (by norm_num)

def mean (w : Wing) (f : ℝ → Inp) (t : ℝ) :=
  RK.product (f t).1.2.1 (all w f t)

theorem mean_bound : Bound (mean w f) (3003/1000) (10^6) (10^20) := by
  have l := h.avg
  have a : ‖mean w f 0‖ ≤ 3003/1000 :=
    (product_le l _).trans (by linarith only [h.stages_bound.value])
  exact ((Bound.product (j := fun t => (f t).1.2.1) h.weights h.stages_bound).revalue a).widen
    le_rfl (by norm_num) (by norm_num)

theorem output : Bound (fun t => Circle.rawStep w (((f t).1,(f t).2.1,(f t).2.2.1,(f t).2.2.2.1),(f t).2.2.2.2)) 4 (10^6) (10^25) := by
  have m := h.mean_bound
  have b := h.dist.sub ((h.slow.mul h.step).mul m.fst)
  apply Bound.pair (b.widen (by norm_num) (by norm_num) (by norm_num))
  exact h.excess_bound m (by norm_num) (by norm_num) (by norm_num)

end Data

end Stages

end Motion

end
end RKPilot.Physical.Finite
