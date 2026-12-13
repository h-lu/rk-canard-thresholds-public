module
public import RKPilot.Finite.MotionImplicit

/-! Uniform derivative budgets for the rational rate equations at the actual scaled physical arguments. -/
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

structure Data (w : Wing) (f : ℝ → Inp) : Prop where
  smooth : ContDiffAt ℝ 2 f 0
  dom : legal w (f 0)
  avg : ∑ i, |(f 0).1.2.1 i| ≤ 1001/1000
  table : ∀ i j, Bound (fun t => (orient (f t).1 w).1 i j) 2 1 1
  weights : ∀ i, Bound (fun t => (f t).1.2.1 i) 1 1 1
  slow : Bound (fun t => (f t).2.1) (1/500000) (1/100000) (1/100000)
  tilt : Bound (fun t => (f t).2.2.1) 1 1 1
  step : Bound (fun t => (f t).2.2.2.1) (1/4) 1 1
  dist : Bound (fun t => (f t).2.2.2.2.1) (21/100) 1 1
  high : Bound (fun t => (f t).2.2.2.2.2) 1 10000 1

def sourceU (w : Wing) (f : ℝ → Inp) (t : ℝ) := startU w (f t).2.2.2.2.1
def U (w : Wing) (f : ℝ → Inp) (v : ℝ → Plane) (t : ℝ) :=
  stageU w (f t).2.1 (f t).2.2.2.1 (f t).2.2.2.2.1 (v t).1
def P (w : Wing) (f : ℝ → Inp) (v : ℝ → Plane) (t : ℝ) := response (U w f v t)
def Y (w : Wing) (f : ℝ → Inp) (v : ℝ → Plane) (t : ℝ) :=
  stageY w (f t).2.1 (f t).2.2.2.1 (f t).2.2.2.2.1 (f t).2.2.2.2.2 (v t).2
def Z (f : ℝ → Inp) (v : ℝ → Plane) (t : ℝ) :=
  excess (f t).2.1 (f t).2.2.2.1 (f t).2.2.2.2.1 (f t).2.2.2.2.2 (v t).1 (v t).2
def velocity (w : Wing) (f : ℝ → Inp) (v : ℝ → Plane) (t : ℝ) :=
  rate w (f t).2.1 (f t).2.2.1 (f t).2.2.2.1 (f t).2.2.2.2.1 (f t).2.2.2.2.2 (v t)

namespace Data
variable (h : Data w f)
include h

theorem start : Bound (sourceU w f) (7/10) 1 1 := by
  have m := (Bound.real u (a := 2/5) (by norm_num [u])).add (h.dist.scale_by w.sign)
  exact m.widen (by rw [show |w.sign|=1 by cases w <;> norm_num [Wing.sign]]; norm_num) (by rw [show |w.sign|=1 by cases w <;> norm_num [Wing.sign]]; norm_num)
    (by rw [show |w.sign|=1 by cases w <;> norm_num [Wing.sign]]; norm_num)

theorem attack : Bound (fun t => chartAttack (f t).2.1 (f t).2.2.1) 2 1 1 :=
  ((Bound.real (27/20) (a := 27/20) (by norm_num)).add
    (h.slow.mul h.tilt)).widen (by norm_num) (by norm_num) (by norm_num)

theorem stage (a : Bound v (3003/1000) (2*10^6) (10^7)) :
    Bound (U w f v) 1 3 (10^4) := by
  have e := h.start.sub (((h.slow.scale_by w.sign).mul h.step).mul a.fst)
  exact e.widen (by rw [show |w.sign|=1 by cases w <;> norm_num [Wing.sign]]; norm_num) (by rw [show |w.sign|=1 by cases w <;> norm_num [Wing.sign]]; norm_num)
    (by rw [show |w.sign|=1 by cases w <;> norm_num [Wing.sign]]; norm_num)

theorem response_bound (a : Bound v (3003/1000) (2*10^6) (10^7)) :
    Bound (P w f v) 1 50 (10^6) := by
  have d := (Bound.real b (a := 1/5) (by norm_num [b])).add (h.stage a)
  have e := dot_mem a.value
  have g := h.dom
  unfold legal at g
  have i : U w f v 0 ∈ box (1939/10000) (6061/10000) := g.stage_U e.1
  have l : P w f v 0 ∈ box (49/100) (753/1000) := g.stage_P e.1
  norm_num [box,IntervalRat.mem_def] at i l
  have p : 1/3 ≤ b + U w f v 0 := by unfold b; linarith only [i.1]
  have o : 0 < b + U w f v 0 := by linarith
  have s := d.inv o.ne' (d := 3) (by
    rw [abs_inv,abs_of_pos o,inv_le_iff_one_le_mul₀ o]; linarith)
  have j := (h.stage a).mul s
  unfold P response at l ⊢
  simp only [div_eq_mul_inv] at l ⊢
  exact (j.revalue (d := 1) (by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [l.1,l.2])).widen le_rfl (by norm_num) (by norm_num)

theorem stage_height (a : Bound v (3003/1000) (2*10^6) (10^7)) :
    Bound (Y w f v) 4 10 (10^6) := by
  have m := ((Bound.real 1 (a := 1) (by norm_num)).sub h.start).mul
    ((Bound.real b (a := 1/5) (by norm_num [b])).add h.start)
  have e := m.add (h.slow.mul (h.high.add ((h.step.mul a.snd).divide 30)))
  exact e.widen (by norm_num) (by norm_num) (by norm_num)

theorem excess_bound {a b c r s : ℝ} (j : Bound v a b c)
    (m : 1+1/30*(1/4*a)+2*(21/100)*(1/4)*a+1/500000*(1/4)*(1/4)*a*a ≤ 4)
    (hb : 10000+1/30*(a+1/4*b)+(2*(1/4)+2*(21/100))*a+2*(21/100)*(1/4)*b+
      (1/100000*(1/4)*(1/4)+1/500000*(1/4)+1/500000*(1/4))*a*a+
      2*(1/500000*(1/4)*(1/4))*a*b ≤ r)
    (hc : 1+1/30*(a+2*b+1/4*c)+(2*(1/4)+4+2*(21/100))*a+
      2*(2*(1/4)+2*(21/100))*b+2*(21/100)*(1/4)*c+
      (1/100000*(1/4)*(1/4)+4*(1/100000)*(1/4)+2*(1/500000)*(1/4)+2*(1/500000))*a*a+
      4*(1/100000*(1/4)*(1/4)+2*(1/500000)*(1/4))*a*b+
      2*(1/500000*(1/4)*(1/4))*(a*c+b*b) ≤ s) :
    Bound (Z f v) 4 r s := by
  have j₁ := h.high.add ((h.step.mul j.snd).divide 30)
  have j₂ := ((h.dist.scale_by 2).mul h.step).mul j.fst
  have j₃ := (((h.slow.mul h.step).mul h.step).mul j.fst).mul j.fst
  apply ((j₁.sub j₂).add j₃).widen <;> norm_num <;> linarith only [m,hb,hc]

end Data

end Stages

end Motion

end
end RKPilot.Physical.Finite
