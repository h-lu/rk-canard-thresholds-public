module
public import RKPilot.Finite.FocusGerm

/-! Transfer directional tolerances from the open physical box to both closed control faces. -/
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

def bulk := (interior qRange ×ˢ interior yRange) ×ˢ (interior dRange ×ˢ Icc (1/4:ℝ) 4)

theorem bulk_box (b : x ∈ bulk) : x ∈ Scan.box :=
  ⟨interior_subset b.1.1,interior_subset b.1.2,interior_subset b.2.1,
    band_step (interior_subset b.1.2) b.2.2⟩

theorem bulk_open (b : x ∈ bulk) : Scan.box ∈ 𝓝 x := by
  have i : Continuous (fun x : Point => x.2.2) := by fun_prop
  have j : Continuous (fun x : Point => 80*x.1.2) := by fun_prop
  have h := bulk_box b
  filter_upwards [continuous_fst.fst.continuousAt.eventually (mem_interior_iff_mem_nhds.mp b.1.1),
    continuous_fst.snd.continuousAt.eventually (mem_interior_iff_mem_nhds.mp b.1.2),
    continuous_snd.fst.continuousAt.eventually (mem_interior_iff_mem_nhds.mp b.2.1),
    i.continuousAt.eventually (lt_mem_nhds h.2.2.2.1),
    i.continuousAt.eventually_lt j.continuousAt h.2.2.2.2] with a hq hy hd hz hl
  exact ⟨hq,hy,hd,hz,hl⟩

theorem dense_bulk (s : Slice q d t y) (a : z ∈ Icc (1/4) 4) :
    (𝓝[bulk] (pt q d y z)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot,bulk,closure_prod_eq,closure_prod_eq,closure_prod_eq,
    qRange,yRange,dRange,interior_Icc,interior_Icc,interior_Icc,closure_Ioo (by norm_num),
    closure_Ioo (by norm_num [yMin,yMax]),closure_Ioo (by norm_num),isClosed_Icc.closure_eq]
  exact ⟨⟨s.gain_mem,s.arg⟩,s.chain_mem,a⟩

structure Tracking (t : ℝ) : Prop where
  value : ∀ q d y, Slice q d t y → ∀ z ∈ Ioc 0 (80*y),
    |normalized q d t y z - trial q d t y z| ≤ 1/10^5
  first : ∀ x ∈ bulk, ∀ v, Line t x v → |deriv (path (Scan.F t-center t) x v) 0| ≤ 1/10^7
  second : ∀ x ∈ bulk, ∀ v, Line t x v → v.1.2 = 0 →
    |deriv (deriv (path (Scan.F t-center t) x v)) 0| ≤ 1/10^5

theorem reading (h : x ∈ bulk) (e : represents (Scan.F t) f x) (v : Point) :
    path (f-main t) x v =ᶠ[𝓝 0] fun r =>
      path (Scan.F t-center t) x v r + path (center t-main t) x v r := by
  have c : Tendsto (fun r : ℝ => x+r • v) (𝓝 0) (𝓝 x) := by
    simpa using (Jet.line x v).first.continuousAt.tendsto
  filter_upwards [c.eventually e,c.eventually (bulk_open h)] with r hr b
  simp only [path,Pi.sub_apply,hr b,sub_add_sub_cancel]

namespace Tracking
variable (a : Tracking t) (l : Line t x v)
include a l

theorem inner (h : x ∈ bulk) (c : ContDiffAt ℝ 2 f x) (e : represents (Scan.F t) f x) :
    |lin (f-main t) x v| ≤ 4/10^7 ∧
    (v.1.2 = 0 → |quad (f-main t) x v| ≤ 3/10^5) := by
  have i := Jet.along (f := f-main t) (c.sub (main_smooth t (argument_pos l.valid.arg))) v
  have j := Jet.of_smooth (l.strong.smooth (Line.mirror ..))
  have k : path (Scan.F t-center t) x v =ᶠ[𝓝 0] fun r =>
      path (f-main t) x v r - path (center t-main t) x v r := by
    filter_upwards [reading h e v] with r hr
    rw [hr,add_sub_cancel_right]
  have u := (i.sub j).congr k
  have p := a.first x h v l
  rw [u.first.deriv,abs_le] at p
  constructor
  · rw [abs_le]
    constructor <;> linarith only [p.1,p.2,(abs_le.mp l.first).1,(abs_le.mp l.first).2]
  intro b
  have q' := a.second x h v l b
  rw [u.second.deriv,abs_le] at q'
  rw [abs_le]
  constructor <;> linarith only [q'.1,q'.2,(abs_le.mp l.second).1,(abs_le.mp l.second).2]

end Tracking

end Focus

end Inner

end
end RKPilot.Physical.Finite
