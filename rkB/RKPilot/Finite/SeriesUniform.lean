module
public import RKPilot.Finite.SeriesDefect

/-! A common complex disk and a uniform absolute bound on all seven cleared residuals. The exponent is obtained by scaling the weighted grading. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

variable {K : Type} [NormedCommRing K] [NormOneClass K] {a : Data K} {n : ℕ} {d : Disk} {b : Vector K}

namespace Size
variable (u : Size d n) (h : Params a) (v : Safe d n b)
include u h v

theorem top (i : Stage) : d.mass ((a.rule n).top b i) ≤ 12/10 :=
  (d.sub (d.sub d.mass_one.le (u.shift h v i)) (d.mul (h.half d n) (u.shift h v i))).trans
    (by norm_num)

theorem factor (i : Stage) : d.mass ((a.rule n).factor b i) ≤ 2 :=
  (d.add (d.sub d.mass_one.le (d.power u.x 2)) (d.mul u.s
    (d.sub (u.W h v) (h.mix (u.slow_mass (a := a) v) n i)))).trans (by norm_num)

theorem residualF (i : Stage) : d.mass ((a.rule n).residualF b i) ≤ 2 :=
  (d.sub (d.mul (d.sub d.mass_one.le (u.shift h v i)) (v.fastMass i))
    (d.mul (u.top h v i) (d.add (u.W h v) (u.gap h v i)))).trans (by norm_num)

theorem residualG (i : Stage) : d.mass ((a.rule n).residualG b i) ≤ 2 :=
  (d.sub (d.mul (d.sub d.mass_one.le (u.shift h v i)) (u.slow_mass v i))
    (d.mul (d.sub (u.shift h v i) (d.mul v.attack (u.top h v i))) (u.factor h v i))).trans
      (by norm_num)

theorem residualW : d.mass ((a.rule n).residualW b) ≤ 2 :=
  (d.sub (u.descent h v) (h.mean v.normalMass n)).trans (by norm_num)

end Size

def disk : Disk := ⟨1/10,7/10^6,by norm_num,by norm_num⟩
def depth : ℕ := 12000
theorem budget : Size disk depth := by constructor <;> norm_num [disk,depth]

theorem factor_small : (19/20:ℝ)^depth ≤ 1/10^260 := by
  calc
    _ ≤ (19/20:ℝ)^(46*260) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
    _ = ((19/20:ℝ)^46)^260 := pow_mul .. 
    _ ≤ (1/10:ℝ)^260 :=
      pow_le_pow_left₀ (by positivity) (by norm_num : (19/20:ℝ)^46 ≤ 1/10) _
    _ = _ := by rw [div_pow,one_pow]

structure Window (x s : K) : Prop where
  space : ‖x‖ ≤ 55/1000
  slow : ‖s‖ ≤ 23/10^7

namespace Window
variable {x s : K} (e : Window x s)
include e
theorem small {p : Poly K} (z : High depth p) (b : disk.mass p ≤ 2) :
    ‖atPoint x s p‖ ≤ 2/10^260 := by
  have g : ‖x‖ ≤ (19/20:ℝ)^10*disk.x := e.space.trans (by norm_num [disk])
  have l : ‖s‖ ≤ (19/20:ℝ)^21*disk.s := e.slow.trans (by norm_num [disk])
  exact (Disk.discard z g l (by constructor <;> norm_num)).trans
    ((mul_le_mul factor_small b (disk.nn _) (by positivity)).trans (by rw [div_mul_eq_mul_div,one_mul]))

theorem point (p : Poly K) : ‖atPoint x s p‖ ≤ disk.mass p :=
  Disk.eval_le p (e.space.trans (by norm_num [disk])) (e.slow.trans (by norm_num [disk]))

variable (h : Params a)
include h
theorem fast (i : Stage) :
    ‖atPoint x s ((a.rule depth).residualF (a.trial depth) i)‖ ≤ 2/10^260 :=
  e.small (a.orderF depth i) (budget.residualF h (budget.trial h) i)

theorem slow_rate (i : Stage) :
    ‖atPoint x s ((a.rule depth).residualG (a.trial depth) i)‖ ≤ 2/10^260 :=
  e.small (a.orderG depth i h.unit) (budget.residualG h (budget.trial h) i)

theorem descent :
    ‖atPoint x s ((a.rule depth).residualW (a.trial depth))‖ ≤ 2/10^260 :=
  e.small (a.orderW depth h.unit) (budget.residualW h (budget.trial h))

end Window

end Series

end
end RKPilot.Physical.Finite
