module
public import RKPilot.Finite.TraceReach

/-! A distance-dependent exponential majorant independent of the number of RK stages before the first hit. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

open Circle

def cost (η L : ℝ) := (8+L)/(η*(2/100))
def factor (η L D : ℝ) := Real.exp (cost η L*(1/20-D))

variable {η L D k d ε : ℝ}

theorem factor_one (h : 0 < η) (l : 0 ≤ L) (a : D ∈ corridor) : 1 ≤ factor η L D :=
  Real.one_le_exp_iff.mpr (mul_nonneg (by unfold cost; positivity) (sub_nonneg.mpr a.2))

theorem gain (h : 0 < η) (l : 0 ≤ L) (a : D ∈ corridor) (t : 0 < k)
    (u : d ≤ D-η*k*(2/100)) :
    (1+(7+L)*k)*factor η L D + k ≤ factor η L d := by
  have f := factor_one h l a
  have b : cost η L*(η*k*(2/100)) = (8+L)*k := by unfold cost; field_simp
  have e : (8+L)*k ≤ cost η L*(D-d) :=
    b ▸ (mul_le_mul_of_nonneg_left (by linarith only [u] : η*k*(2/100) ≤ D-d)
      (by unfold cost; positivity : 0 ≤ cost η L))
  have c : 1+(8+L)*k ≤ Real.exp (cost η L*(D-d)) := by
    linarith only [e,Real.add_one_le_exp (cost η L*(D-d))]
  have q := mul_le_mul_of_nonneg_right c (show 0 ≤ factor η L D by linarith)
  have z : Real.exp (cost η L*(D-d))*factor η L D = factor η L d := by
    unfold factor
    rw [← Real.exp_add]
    congr 1
    ring
  rw [z] at q
  linarith only [q,mul_le_mul_of_nonneg_left f t.le]

variable {r : Circle.Setup} {p z : ℝ} {n : ℕ} {g : ℝ → ℝ}

theorem Tracks.late (a : Tracks r p g L ε) (l : 0 ≤ L) (e : 0 < ε)
    (start : ∀ d ∈ entranceBand, |r.entry p d-g (angle d)| ≤ ε*r.k^2)
    (h : r.Reach p n D z) : |z-g (angle D)| ≤ factor r.η L D*(ε*r.k^2) := by
  induction h with
  | @seed _ d hp hd =>
    exact (start d hd).trans (le_mul_of_one_le_left (by positivity)
      (factor_one r.epos l ⟨by linarith [hd.1],hd.2⟩))
  | @step _ d v prev hn ih =>
    have j := a (angle d) (angle_tail prev.loc) v prev.high
    rw [jump] at j
    have m := j (angle_tail ⟨hn,prev.progress.2.1.le.trans prev.loc.2⟩)
    have t := r.kpos
    have u := gain r.epos l prev.loc t prev.progress.1
    have c := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1+(7+L)*r.k)
    dsimp only at m
    linarith only [m,c,mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ ε*r.k^2)]

theorem Tracks.terminal (a : Tracks r p g L ε) (l : 0 ≤ L) (e : 0 < ε) (hp : p ∈ pBox)
    (start : ∀ d ∈ entranceBand, |r.entry p d-g (angle d)| ≤ ε*r.k^2) :
    |r.terminal p-g 0| ≤ factor r.η L 0*(ε*r.k^2) := by
  obtain ⟨_,b⟩ := r.covered hp
  have h := a.late l e start (b 0 (by constructor <;> norm_num))
  simpa [angle,Setup.terminal] using h

end Trace

end
end RKPilot.Physical.Finite
