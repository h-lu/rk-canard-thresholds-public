module
public import RKPilot.Finite.MotionFactors

/-! Horizontal compression along the actual graph and the normal estimate for the physical step. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
open Circle
variable {w : Wing} {x y z : ℝ}

namespace Road
variable (r : Road w)

theorem outer_base (h : x ∈ fullTurn) :
    1-65/10000*r.start.k ≤ (land r.outerStep r.incident x vertical).2 := by
  have c := ((r.outer_graph h).projected vertical).1
  have d := (parts c).2
  rw [← d.deriv]
  apply slope_lower d.differentiableAt
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [side_line,side_line,add_zero,sub_zero]
  have v := (r.start.proj_bound (r.valid 0) (r.start.inlet_spec (r.valid 0)).toAdmissible
    (show x ≤ x+t by linarith only [show 0 < t from ht])).1
  rwa [add_sub_cancel_left] at v

theorem link (h : x ∈ corridor) (d : 0 ≤ r.arrive x) :
    Carry.Link r.start.η r.start.k x (r.arrive x) := by
  obtain ⟨_,l⟩ := r.start.covered (r.valid 0)
  exact Carry.reach_link (l _ h) d

theorem raw_base (h : x ∈ run) (d : r.arrive x ∈ run) :
    RK.compression r.start.η r.start.k x ≤ (land r.raw r.inner x vertical).2 := by
  have c := ((r.raw_graph h d).projected vertical).1
  have g := (parts c).2
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp g).1
  have a : ∀ᶠ t : ℝ in 𝓝 0, x+t ∈ run :=
    (continuous_const.add continuous_id).continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa using h))
  filter_upwards [a.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht k
  rw [slope_def_field,side_line,side_line,add_zero,sub_zero,le_div_iff_of_neg (show t < 0 from k)]
  let u := r.start.source (r.valid 0) (Setup.wide (run_sub h)) (r.inner_height (run_sub h))
  let v := r.start.source (r.valid 0) (Setup.wide (run_sub ht)) (r.inner_height (run_sub ht))
  have i : u.Close := h.2.le
  have j : v.Safe := r.start.sheet_track (r.valid 0) (run_sub ht)
  have l := show x+t ≤ x by linarith only [show t < 0 from k]
  have e : |u.Fi-v.Fi| ≤ (12+76/100*RK.cap x)*(x-(x+t)) :=
    (i.on_graph j rfl l (r.start.sheet_slope (r.valid 0) (run_sub h) (run_sub ht) l)).1
  change (x+t-r.start.η*r.start.k*v.Fi)-(x-r.start.η*r.start.k*u.Fi) ≤ _
  unfold RK.compression
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp e).2 (mul_pos r.start.epos r.start.kpos).le]

theorem raw_normal (h : x ∈ corridor) {v : ℝ} (b : |v| ≤ Carry.roof x) (a : z ∈ inside) :
    |off v (lin r.raw (base x,z) up)| ≤ Carry.normal r.start.η r.start.k x := by
  obtain ⟨f,g⟩ := r.raw_up h a
  exact (off_le b f g).trans_eq (by unfold Carry.normal; ring)

theorem raw_factor (h : x ∈ run) (d : r.arrive x ∈ run) :
    |factor r.raw r.inner r.inner x (r.arrive x)| ≤ Carry.normal r.start.η r.start.k x := by
  have a := r.link (run_sub h) d.1.le
  exact r.raw_normal (run_sub h) ((r.inner_side d).trans
    ((Carry.cap_le d.1.le).trans (Carry.roof_incr d.1.le a.fall.le))) (r.inner_height (run_sub h))

end Road

end Motion

end
end RKPilot.Physical.Finite
