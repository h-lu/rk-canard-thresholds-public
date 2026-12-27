module
public import RKPilot.Finite.SeriesDivisor

/-! Uniform bounds for the stage rates and graph inputs on the enlarged parameter disks. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

variable {K : Type} [NormedCommRing K] [NormOneClass K] {a : Data K} {n : ℕ} {d : Disk} {b : Vector K}

structure Params (a : Data K) : Prop where
  unit : (a.c+a.c)+(a.c+a.c) = 1
  quarter : ‖a.c‖ ≤ 1/4
  step : ‖a.h‖ ≤ 101/100
  table : ∀ i, ∑ j, ‖a.A i j‖ ≤ 101/100

structure Size (d : Disk) (n : ℕ) : Prop where
  space : d.x = 1/10
  slow : d.s ≤ 2/10^4
  budget : n*d.s ≤ 85/1000

structure Safe (d : Disk) (n : ℕ) (b : Vector K) : Prop extends Bound n b where
  v : d.mass b.V ≤ 55/1000
  attack : d.mass b.B ≤ 11/1000
  joint : d.mass ((X+X)*b.V + b.B) ≤ 11/1000
  normalMass : ∀ i, d.mass (b.U i) ≤ 18/1000
  fastMass : ∀ i, d.mass (b.F i) ≤ 7/10

namespace Params
omit [NormOneClass K]
variable (h : Params a)
include h
theorem c (d : Disk) (n : ℕ) : d.mass (a.rule n).c ≤ 1/4 :=
  (d.mass_C _).le.trans h.quarter
theorem half (d : Disk) (n : ℕ) : d.mass (a.rule n).half ≤ 1/2 :=
  (d.add (h.c d n) (h.c d n)).trans (by norm_num)
theorem h_mass (d : Disk) (n : ℕ) : d.mass (a.rule n).h ≤ 101/100 :=
  (d.mass_C _).le.trans h.step
theorem mean {f : Stage → Poly K} {M : ℝ} (j : ∀ i, d.mass (f i) ≤ M) (n : ℕ) :
    d.mass ((a.rule n).mean f) ≤ M :=
  (d.mul (h.c d n) (d.add (d.add (d.add (j 0) (j 1)) (j 1)) (j 2))).trans (by linarith)
theorem mix {f : Stage → Poly K} {M : ℝ} (j : ∀ i, d.mass (f i) ≤ M) (n : ℕ) (i : Stage) :
    d.mass ((a.rule n).mix f i) ≤ 103/100*M := by
  have v := (d.nn _).trans (j 0)
  have k : d.mass (∑ u, (a.rule n).A i u*f u) ≤ 101/100*M := by
    refine (d.mass_sum _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (h.table i) v))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun u _ => d.mul (d.mass_C _).le (j u)
  exact (d.mul (h.h_mass d n) k).trans (by linarith)
end Params

namespace Size

variable (u : Size d n)
include u
theorem x : d.mass (X : Poly K) ≤ 1/10 := (d.mass_X.trans u.space).le
theorem x2 : d.mass ((X : Poly K)+X) ≤ 1/5 := (d.add u.x u.x).trans (by norm_num)
theorem s : d.mass (S : Poly K) ≤ 2/10^4 := d.mass_S.le.trans u.slow
omit u in
theorem inverse {p : Poly K} (e : d.mass p ≤ 101/1000) :
    d.mass (inv n p) ≤ 1113/1000 := by
  refine (d.mass_inv p n (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-d.mass p)]; linarith
variable (h : Params a)
include h
theorem line : d.mass (a.rule n).line ≤ 575/1000 :=
  (d.add (h.half d n) (d.mul (d.add (h.half d n) (h.c d n)) u.x)).trans (by norm_num)

variable (v : Safe d n b)
include v
theorem W : d.mass ((a.rule n).W b) ≤ 63/100 := (d.add (u.line h) v.v).trans (by norm_num)

theorem shift (i : Stage) : d.mass ((a.rule n).shift b i) ≤ 101/1000 :=
  (d.add u.x (d.mul u.s (h.mix v.fastMass n i))).trans (by norm_num)

theorem J (i : Stage) : d.mass ((a.rule n).J b i) ≤ 113/1000 :=
  (d.mul (u.shift h v i) (inverse (u.shift h v i))).trans (by norm_num)

theorem drift (i : Stage) : d.mass ((a.rule n).drift b i) ≤ 18/10^5 :=
  (d.mul (d.mul (d.mul u.s (h.mix v.fastMass n i)) (inverse (u.x.trans (by norm_num))))
    (inverse (u.shift h v i))).trans (by norm_num)

theorem gain (i : Stage) : d.mass ((a.rule n).gain b i) ≤ 1057/1000 :=
  (d.sub d.mass_one.le (d.mul (h.half d n) (u.J h v i))).trans (by norm_num)

theorem gap (i : Stage) : d.mass ((a.rule n).gap b i) ≤ 1865/10^5 :=
  (d.add (h.mix v.normalMass n i) (d.mul u.s (d.power (h.mix v.fastMass n i) 2))).trans
    (by norm_num)

omit h in
theorem slow_mass (i : Stage) : d.mass ((a.rule n).slow b i) ≤ 158/1000 :=
  (d.sub (d.mul u.x2 (v.fastMass i)) (v.normalMass i)).trans (by norm_num)

theorem fast (i : Stage) : d.mass ((a.rule n).fast b i) ≤ 7/10 :=
  (d.mul (u.gain h v i) (d.add (u.W h v) (u.gap h v i))).trans (by norm_num)

end Size

end Series

end
end RKPilot.Physical.Finite
