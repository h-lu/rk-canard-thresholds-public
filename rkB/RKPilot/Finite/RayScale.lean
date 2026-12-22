module
public import RKPilot.Finite.RayTrial
public import RKPilot.Finite.FocusFlow

/-! Bounds on the moving physical normalization and on the slow derivative along the parameter line. -/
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

attribute [local irreducible] Data.trial
def still (t : ℝ) (x v : Point) (r : ℝ) :=
  stillError x.1.1 x.2.1 t (x.1.2+r*v.1.2)
def divisor (x v : Point) (r : ℝ) :=
  cp * normalizedFactor (x.1.2+r*v.1.2) (duration x v r)

include l
theorem still_jet :
    ContDiffAt ℝ 2 (still t x v) 0 ∧ |still t x v 0| ≤ 3/10^189 ∧
      |deriv (still t x v) 0| ≤ 1/10^52 ∧
      (v.1.2 = 0 → deriv (deriv (still t x v)) 0 = 0) := by
  have c := still_smooth x.1.1 x.2.1 t l.inside.1.2
  let f := stillError x.1.1 x.2.1 t
  let a := fun r : ℝ => x.1.2+r*v.1.2
  have e : a 0 = x.1.2 := by simp [a]
  have b : ContDiffAt ℝ 2 f (a 0) := by rw [e]; exact c
  have g := line_jet x.1.2 v.1.2
  refine ⟨b.comp _ g.smooth,by simpa [still,stillError] using flow_value l.valid,?_,?_⟩
  · have i := (b.differentiableAt (by decide)).hasDerivAt.comp 0 g.first
    change |deriv (f ∘ a) 0| ≤ _
    rw [i.deriv,e,abs_mul]
    exact (mul_le_mul (still_derivative l.valid l.inside.1.2) l.y (abs_nonneg _)
      (by norm_num)).trans (by norm_num)
  intro h
  have j : still t x v = fun _ => stillError x.1.1 x.2.1 t x.1.2 := by ext; simp [still,h]
  rw [j]
  exact (Jet.const _).second.deriv

theorem divisor_bound : Bound (divisor x v) (1/10^22) (1/10^22) (1/10^22) := by
  have y : Bound (fun r => x.1.2+r*v.1.2) 2 (1/4) 0 :=
    (line_jet x.1.2 v.1.2).bound (by
      rw [Real.norm_eq_abs,abs_of_pos l.positive]
      exact l.valid.arg.2.trans (by norm_num [yMax])) l.y norm_zero.le
  have i := l.time_bounds
  let c := cp * normalizedFactor 1 1
  have a : |c| ≤ 1/10^24 := by norm_num [c,cp,normalizedFactor,u,e]
  have b := (Bound.real c a).mul ((i.mul i).mul y)
  have m : divisor x v = (fun r => c*(duration x v r*duration x v r*(x.1.2+r*v.1.2))) := by
    ext r
    unfold divisor c normalizedFactor
    ring
  rw [m]
  exact b.widen (by norm_num) (by norm_num) (by norm_num)

theorem divisor_low : 3/10^31 ≤ divisor x v 0 := by
  simp only [divisor,zero_mul,add_zero,duration_zero]
  have h := Carry.scale_lower l.valid.arg (step x)
  linarith only [h,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/160) l.band_k.1 2]

theorem reciprocal :
    Bound (fun r => (divisor x v r)⁻¹) (10^31/3) (10^40) (10^50) := by
  have u : 0 < divisor x v 0 := lt_of_lt_of_le (by norm_num) l.divisor_low
  have b : |(divisor x v 0)⁻¹| ≤ 10^31/3 := by
    rw [abs_of_pos (inv_pos.mpr u),inv_le_comm₀ u (by norm_num)]
    exact le_trans (by norm_num) l.divisor_low
  exact (l.divisor_bound.inv u.ne' b).widen le_rfl (by norm_num) (by norm_num)
end Ray


end Focus

end Inner

end
end RKPilot.Physical.Finite
