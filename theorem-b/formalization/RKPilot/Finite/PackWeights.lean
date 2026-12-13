module
public import RKPilot.Finite.PackRules

/-! Bounds on the scaled tableau and on the exact elementary variables used in the integer checks. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

open Checked
variable {p : Checked} {a : ℤ} {m : ℝ}

theorem x_bound : Limit (single (0,1,0) 1) (-1) (1/5) :=
  (Limit.atom _ _ (by norm_num [level])).up le_rfl (by norm_num [radius,weight])
theorem h_bound : Limit (single (0,0,1) 1) 1 (1/12) :=
  (Limit.atom _ _ (by norm_num [level])).up le_rfl (by norm_num [radius,weight])
theorem s_bound : Limit (single (sKey,0,0) 1) (-2) (1/1600) :=
  (Limit.atom _ _ (by norm_num [level,cost,sKey])).up le_rfl (by norm_num [radius,weight,sKey])
theorem p_bound : Limit (single (pKey,0,0) 1) 0 (1/16) :=
  (Limit.atom _ _ (by norm_num [level,cost,pKey])).up le_rfl (by norm_num [radius,weight,pKey])
theorem t_bound : Limit (single (tKey,0,0) 1) 0 (1/16) :=
  (Limit.atom _ _ (by norm_num [level,cost,tKey])).up le_rfl (by norm_num [radius,weight,tKey])
theorem r_bound : Limit (single (rKey,0,0) 1) 0 (1/2048) :=
  (Limit.atom _ _ (by norm_num [level,cost,rKey])).up le_rfl (by norm_num [radius,weight,rKey])
theorem rr_bound : Limit (single (rrKey,0,0) 1) 0 (1/2048^2) :=
  (Limit.atom _ _ (by norm_num [level,cost,rrKey])).up le_rfl (by norm_num [radius,weight,rrKey])
theorem d_bound : Limit (single (dKey,0,0) 1) 0 (1/256) :=
  (Limit.atom _ _ (by norm_num [level,cost,dKey])).up le_rfl (by norm_num [radius,weight,dKey])

theorem base_bound : Limit Input.base.f (-1) (1/5) := by
  simpa only [Input.base,f_xmul,f_num,Nat.cast_one,mul_one] using x_bound

structure Three (f : Rates) (m : ℝ) : Prop where
  a : Limit f.a.f 0 m
  b : Limit f.b.f 0 m
  c : Limit f.c.f 0 m

namespace Three
variable {f : Rates} (h : Three f m)
include h

theorem component (i : Fin 3) : Limit (f.get i).f 0 m := by
  fin_cases i
  · exact h.a
  · exact h.b
  exact h.c

theorem nn : 0 ≤ m := (size_nonneg _ _).trans h.a.size_le

theorem sum : Limit (sum3 f).f 0 (4*m) :=
  ((h.a.add (h.b.times 2)).add h.c).up le_rfl (by push_cast; linarith)

theorem skew : Limit (sk f).f 0 (2*m) := (h.c.sub h.a).up le_rfl (by linarith)
theorem second : Limit (se f).f 0 (4*m) :=
  ((h.a.sub (h.b.times 2)).add h.c).up le_rfl (by push_cast; linarith)

theorem base : Limit (dev f).f 0 (26/100*m) :=
  ((d_bound.mul h.skew).add (p_bound.mul h.second)).up le_rfl (by linarith only [h.nn])

theorem extra : Limit (edge f).f 0 (14/100*m) :=
  ((t_bound.mul h.skew).add ((rr_bound.mul h.second).times 6321)).up le_rfl
    (by push_cast; linarith only [h.nn])

theorem row (i : Fin 3) : Limit ((rows f).get i).f 0 (72*m) := by
  fin_cases i
  · exact (((h.a.times 2).sub (h.b.times 2)).add ((h.base.add h.extra).times 48)).up le_rfl
      (by push_cast; linarith only [h.nn])
  · have j := (h.base.add ((r_bound.mul h.second).times 43)).times 48
    exact ((((h.a.times 13).add (h.b.times 12)).sub h.c).add j).up le_rfl
      (by push_cast; linarith only [h.nn])
  exact ((((h.a.times 12).add (h.b.times 26)).add (h.c.times 10)).add
    ((h.base.sub h.extra).times 48)).up le_rfl (by push_cast; linarith only [h.nn])

end Three

structure Good (q : Input) : Prop where
  valid : Book.valid q.w = true
  charge : (Book.load q.w : ℝ) ≤ 4*Book.quota
  B : Limit q.attack.f 0 (1/200)
  fast : Three q.f 2
  normal : Three q.u (11/100)

end Pack

end
end RKPilot.Physical.Finite
