module
public import RKPilot.Finite.FocusInterior

/-! Continuity of both directional derivatives up to the boundary, followed by polarization. -/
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

open Scan Motion
open scoped Matrix.Norms.Elementwise
variable {q d t y z : ℝ} {x v : Point} {f : Point → ℝ}

namespace Tracking
variable (a : Tracking t) (l : Line t x v)
include a l

theorem closed (c : ContDiffAt ℝ 2 f x) (e : represents (Scan.F t) f x) :
    |lin (f-main t) x v| ≤ 4/10^7 ∧
    (v.1.2 = 0 → |quad (f-main t) x v| ≤ 3/10^5) := by
  have : (𝓝[bulk] x).NeBot := dense_bulk l.valid l.band
  have h : ∀ᶠ y in 𝓝[bulk] x, |lin (f-main t) y v| ≤ 4/10^7 ∧
      (v.1.2 = 0 → |quad (f-main t) y v| ≤ 3/10^5) := by
    filter_upwards [self_mem_nhdsWithin,(c.eventually (by decide)).filter_mono nhdsWithin_le_nhds,
      (eventually_eventually_nhds.mpr e).filter_mono nhdsWithin_le_nhds] with y hy cy ey'
    have j := bulk_box hy
    exact a.inner ⟨⟨j.1,j.2.2.1,l.valid.moment_mem,j.2.1⟩,hy.2.2,l.q,l.y,l.d,l.z⟩ hy cy ey'
  have b : ContDiffAt ℝ 2 (f-main t) x := c.sub (main_smooth t (argument_pos l.valid.arg))
  have u := b.fderiv_right (m := 1) (by decide)
  have p : ContinuousAt (fun y => |lin (f-main t) y v|) x :=
    (u.continuousAt.clm_apply continuousAt_const).abs
  have i : ContinuousAt (fun y => |quad (f-main t) y v|) x :=
    (((u.fderiv_right (m := 0) (by decide)).continuousAt.clm_apply
      continuousAt_const).clm_apply continuousAt_const).abs
  exact ⟨le_of_tendsto p.continuousWithinAt (h.mono fun _ => And.left),
    fun k => le_of_tendsto i.continuousWithinAt (h.mono fun _ b => b.2 k)⟩

theorem linear (c : ContDiffAt ℝ 2 f x) (e : represents (Scan.F t) f x) :
    |(fderiv ℝ (bundle (f-main t)) x v).1| ≤ 4/10^7 := by
  have b : ContDiffAt ℝ 2 (f-main t) x := c.sub (main_smooth t (argument_pos l.valid.arg))
  rw [read_column b]; exact (a.closed l c e).1

theorem cross (c : ContDiffAt ℝ 2 f x) (e : represents (Scan.F t) f x)
    (u : v.1.2 = 0) (w : v.2.2 = 0) :
    |(fderiv ℝ (bundle (f-main t)) x v).2| ≤ 1/10^4 := by
  have b : ContDiffAt ℝ 2 (f-main t) x := c.sub (main_smooth t (argument_pos l.valid.arg))
  have z : Line t x ez := by refine ⟨l.valid,l.band,?_,?_,?_,?_⟩ <;> norm_num [ez]
  have j : Line t x (v+ez) := by
    refine ⟨l.valid,l.band,?_,?_,?_,?_⟩ <;> simp [ez,u,w,l.q,l.d]
  have g := abs_le.mp ((a.closed l c e).2 u)
  have h := abs_le.mp ((a.closed z c e).2 rfl)
  have i := abs_le.mp ((a.closed j c e).2 (by simp [ez,u]))
  rw [abs_le]
  constructor <;> linarith only [polarization b v,g.1,g.2,h.1,h.2,i.1,i.2]

end Tracking

end Focus

end Inner

end
end RKPilot.Physical.Finite
