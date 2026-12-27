module
public import RKPilot.Finite.RayScale
public import RKPilot.Finite.FocusRead

/-! Pass both physical errors through the exact normalization on the original parameter lines. -/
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

attribute [local irreducible] Data.trial offer stillError

theorem difference (t q d y z : ℝ) (hy : 0 < y) :
    normalized q d t y z-trial q d t y z =
      (cp * Lh (Physical.lift q d t) y (kStep y z) - offer q d t y (kStep y z) -
        stillError q d t y)*(cp * normalizedFactor y (kStep y z))⁻¹ := by
  have j := trial_eq q d t hy (kStep y z)
  rw [inverse_z hy] at j
  rw [j,normalized,stillError,Trace.selected]
  rw [show (Lh (Physical.lift q d t) y (kStep y z)-Lf y)/normalizedFactor y (kStep y z) =
    cp*(Lh (Physical.lift q d t) y (kStep y z)-Lf y)/(cp*normalizedFactor y (kStep y z)) from
      (mul_div_mul_left _ _ scale_pos.ne').symm]
  rw [← sub_div,div_eq_mul_inv]
  ring

include l

theorem equal : path (Scan.F t - center t) x v =ᶠ[𝓝 0] fun r =>
    (path (attackError t) x v r-still t x v r)*(divisor x v r)⁻¹ := by
  filter_upwards [l.near] with r hr
  have p := l.box r
  rw [hr] at p
  have pos : x+r • v = point x v r := rfl
  have coord : x.1.2+r*v.1.2 = (point x v r).1.2 := by simp [point]
  let a := point x v r
  have y : 0 < a.1.2 := argument_pos p.2.1
  have i : still t x v r = stillError a.1.1 a.2.1 t a.1.2 := by
    rw [still, coord, stillError, stillError, same_offer x.1.1 x.2.1 t a.1.1 a.2.1 t]
  simp only [i, path, pos, Pi.sub_apply, Scan.F, center, attackError, divisor, coord,
    duration, Scan.step]
  exact difference t a.1.1 a.2.1 a.1.2 a.2.2 y

theorem read_tangent : |deriv (path (Scan.F t-center t) x v) 0| ≤ 1/10^7 := by
  obtain ⟨a,b,c,_⟩ := l.attack_bounds
  obtain ⟨i,j,k,_⟩ := l.still_jet
  have m := (Jet.of_smooth a).sub (Jet.of_smooth i)
  have d := (m.mul l.reciprocal.jet).congr l.equal
  rw [d.first.deriv]
  refine (abs_add_le ..).trans (add_le_add
    (Chord.Samples.product ((abs_sub ..).trans (add_le_add c k)) l.reciprocal.value)
    (Chord.Samples.product ((abs_sub ..).trans (add_le_add b j)) l.reciprocal.first)
    |>.trans (by norm_num))

theorem read_curvature (h : v.1.2 = 0) :
    |deriv (deriv (path (Scan.F t-center t) x v)) 0| ≤ 1/10^5 := by
  obtain ⟨a,b,c,f⟩ := l.attack_bounds
  obtain ⟨i,j,k,g⟩ := l.still_jet
  have m := (Jet.of_smooth a).sub (Jet.of_smooth i)
  have d := (m.mul l.reciprocal.jet).congr l.equal
  rw [d.second.deriv,g h,sub_zero]
  have v₀ := Chord.Samples.product f (show |(divisor x v 0)⁻¹| ≤ 10^31/3 from l.reciprocal.value)
  have v₁ := Chord.Samples.product (Chord.Samples.product (show |(2:ℝ)| ≤ 2 by norm_num)
    ((abs_sub ..).trans (add_le_add c k))) l.reciprocal.first
  have v₂ := Chord.Samples.product ((abs_sub ..).trans (add_le_add b j)) l.reciprocal.second
  exact (Chord.Samples.sum (Chord.Samples.sum v₀ v₁) v₂).trans (by norm_num)
end Ray


end Focus

end Inner

end
end RKPilot.Physical.Finite
