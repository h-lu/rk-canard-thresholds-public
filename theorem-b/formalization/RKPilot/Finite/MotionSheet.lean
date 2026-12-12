module
public import RKPilot.Finite.MotionRoad

/-! The two actual invariant graph equations on their smooth domains and their compatibility on the overlap. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
open Circle
variable {w : Wing} {x y z : ℝ}

theorem deriv_bound {g : ℝ → ℝ} {b v : ℝ} (h : HasDerivAt g v 0)
    (d : ∀ᶠ t in 𝓝[>] 0, |g t-g 0| ≤ b*t) : |v| ≤ b := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h).2.abs
  filter_upwards [d,self_mem_nhdsWithin] with t e k
  rw [slope_def_field,sub_zero,abs_div,abs_of_pos (show 0 < t from k),div_le_iff₀ k]
  exact e

theorem deriv_left {g : ℝ → ℝ} {b v : ℝ} (h : HasDerivAt g v 0)
    (d : ∀ᶠ t in 𝓝[<] 0, |g 0-g t| ≤ b*(-t)) : |v| ≤ b := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h).1.abs
  filter_upwards [d,self_mem_nhdsWithin] with t e k
  rw [slope_def_field,sub_zero,abs_div,abs_of_neg (show t < 0 from k),div_le_iff₀ (neg_pos.mpr k),
    abs_sub_comm]
  exact e

theorem side_line (x t : ℝ) : base x + t • vertical = base (x+t) := by
  simp [base,vertical]

namespace Road
variable (r : Road w)

theorem outer_height (x : ℝ) : r.incident (base x) ∈ inside :=
  (r.start.inlet_spec (r.valid 0)).strip _

theorem inner_height (h : x ∈ corridor) : r.inner (base x) ∈ inside :=
  (r.start.sheet_track (r.valid 0) h).high

theorem outer_side (x : ℝ) : |side r.incident x| ≤ 1300 := by
  apply deriv_bound (Jet.along (r.inlet x) vertical).first
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [side_line,side_line,add_zero]
  have a := (r.start.inlet_spec (r.valid 0)).cone (x+t) x
  rwa [add_sub_cancel_left,abs_of_pos (show 0 < t from ht)] at a

theorem inner_side (h : x ∈ run) : |side r.inner x| ≤ RK.cap x := by
  apply deriv_left (Jet.along (r.sheet h) vertical).first
  have a : ∀ᶠ t : ℝ in 𝓝 0, x+t ∈ run :=
    (continuous_const.add continuous_id).continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa using h))
  filter_upwards [a.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht k
  rw [side_line,side_line,add_zero]
  have b := r.start.sheet_slope (r.valid 0) (run_sub h) (run_sub ht) (by linarith [show t < 0 from k])
  rwa [sub_add_cancel_left] at b

theorem outer_graph (h : x ∈ fullTurn) :
    Graph r.outerStep r.incident r.incident x (r.wrap x) := by
  refine ⟨r.inlet x,r.outer_smooth h (r.outer_height x),r.inlet _,rfl,?_⟩
  exact Eventually.of_forall fun a => ((r.setup a.1).inlet_spec (r.valid a.1)).image a.2 |>.symm

theorem raw_graph (h : x ∈ run) (d : r.arrive x ∈ run) :
    Graph r.raw r.inner r.inner x (r.arrive x) := by
  have z := r.sheet h
  have a := r.raw_smooth (run_sub h) (r.inner_height (run_sub h))
  refine ⟨z,a,r.sheet d,rfl,?_⟩
  have e : ContinuousAt (fun u => (r.raw (u,r.inner u)).1) (base x) :=
    (a.continuousAt.comp (f := fun p => (p,r.inner p)) (continuousAt_id.prodMk z.continuousAt)).fst
  have l : ∀ᶠ u in 𝓝 (base x), u.2 ∈ run := continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds h)
  filter_upwards [l,e.eventually (isOpen_Ioo.mem_nhds d)] with t ht he
  exact (r.setup t.1).sheet_step (r.valid t.1) (run_sub ht) (show (r.raw (t,r.inner t)).1 ∈ run from he).1.le

theorem entry_jets (h : x ∈ run) (l : 418/10000 < x) (u : Plane) :
    lin r.inner (base x) u = lin r.incident (base (angle x)) (u.1,angle u.2) ∧
    quad r.inner (base x) u = quad r.incident (base (angle x)) (u.1,angle u.2) := by
  have a := Jet.along (r.sheet h) u
  have b := Jet.along (r.inlet (angle x)) (u.1,angle u.2)
  have m : (fun t : ℝ => r.inner (base x+t • u)) =ᶠ[𝓝 0]
      (fun t : ℝ => r.incident (base (angle x)+t • (u.1,angle u.2))) := by
    have g : Continuous (fun t : ℝ => x+t*u.2) := by fun_prop
    have i : ∀ᶠ t : ℝ in 𝓝 0, x+t*u.2 ∈ Ioo (418/10000) (1/20) :=
      g.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa using And.intro l h.2))
    filter_upwards [i] with t ht
    simp only [inner,incident,base,Prod.snd_add,Prod.fst_add,plane_fst,plane_snd,zero_add]
    rw [(r.setup _).sheet_entry (r.valid _) (Ioo_subset_Ioc_self ht),Setup.entry]
    congr 1; unfold angle; ring
  exact (a.unique (b.congr m)).2

end Road

end Motion

end
end RKPilot.Physical.Finite
