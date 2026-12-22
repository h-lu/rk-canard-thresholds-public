module
public import RKPilot.Finite.TraceSecants

/-! Source-weighted blending of time maps. Cancellation through degree two removes the change of the field at the blended target. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Motion

variable {V W : Source → Plane} {f g : Data → Plane} {E D : Plane} {s : Source}

theorem lifted_dt (e : g =ᶠ[𝓝 ((0:ℝ),s)] f) :
    dt g =ᶠ[𝓝 ((0:ℝ),s)] dt f := by
  filter_upwards [eventually_eventually_nhds.mpr e] with v h
  have c : Continuous (fun t : ℝ => (t,v.2)) := by fun_prop
  exact (show (fun t => g (t,v.2)) =ᶠ[𝓝 v.1] fun t => f (t,v.2)
    from c.continuousAt.eventually h).deriv_eq

theorem congr (h : Motion V f s E) (e : g =ᶠ[𝓝 ((0:ℝ),s)] f) (u : W =ᶠ[𝓝 s] V) :
    Motion W g s E := by
  have v : Tendsto (fun a : Data => (a.2.1,g a)) (near (𝓝 s)) (𝓝 s) :=
    (continuous_fst.continuousAt.tendsto.comp tendsto_snd).prodMk_nhds
      (h.tends.congr' (tends_input.eventually e.symm))
  have d := lifted_dt e
  refine ⟨h.velocity.congr_of_eventuallyEq u,h.smooth.congr_of_eventuallyEq e,?_,?_⟩
  · have c : Continuous (fun p : Source => ((0:ℝ),p)) := by fun_prop
    filter_upwards [c.continuousAt.eventually d,c.continuousAt.eventually e,h.start,u]
      with p a b j k
    exact ⟨b.trans j.1,(a.trans j.2).trans k.symm⟩
  apply h.limit.congr'
  filter_upwards [tends_input.eventually e,tends_input.eventually d,v.eventually u] with q a b c
  unfold errorRate atOutput
  dsimp only [id_eq] at a b
  rw [b,c,a]

def mix (b : Source → ℝ) (f g : Data → Plane) (v : Data) :=
  f v + b v.2 • (g v - f v)

variable (h : Motion V f s E) (a : Motion V g s D) {b : Source → ℝ}
include h a

theorem dt_mix (b : Source → ℝ) : ∀ᶠ v in 𝓝 ((0:ℝ),s),
    dt (mix b f g) v = dt f v + b v.2 • (dt g v-dt f v) := by
  filter_upwards [h.smooth.eventually (by decide),a.smooth.eventually (by decide)] with v l r
  have i := time_deriv l (by decide)
  have j := time_deriv r (by decide)
  exact (i.add ((j.sub i).const_smul (b v.2))).deriv

theorem blend (c : ContDiffAt ℝ 2 b s) : Motion V (mix b f g) s (E + b s • (D-E)) := by
  have u := h.dt_mix a b
  have m : ContDiffAt ℝ 2 (mix b f g) (0,s) :=
    h.smooth.add ((c.comp (0,s) contDiffAt_snd).smul (a.smooth.sub h.smooth))
  have z : mix b f g (0,s) = s.2 := by simp [mix,h.starts,a.starts]
  refine ⟨h.velocity,m,?_,?_⟩
  · have d : Continuous (fun p : Source => ((0:ℝ),p)) := by fun_prop
    filter_upwards [h.start,a.start,d.continuousAt.eventually u] with p i j l
    rw [l]
    simp [mix,i.1,i.2,j.1,j.2]
  have w : Tendsto (fun v : Data => b v.2) (near (𝓝 s)) (𝓝 (b s)) :=
    c.continuousAt.tendsto.comp tendsto_snd
  have mt : Tendsto (mix b f g) (near (𝓝 s)) (𝓝 s.2) :=
    z ▸ m.continuousAt.tendsto.comp tends_input
  have v := (a.close_two h)
  have t := field_small h.velocity a.tends h.tends v
  have l : Tendsto (fun v : Data => (v.1^2)⁻¹ • (mix b f g v - f v)) (near (𝓝 s)) (𝓝 0) := by
    have j := w.smul v
    rw [smul_zero] at j
    apply j.congr'
    filter_upwards with x
    rw [mix,add_sub_cancel_left,smul_comm]
  have j := field_small h.velocity mt h.tends l
  have r := (h.limit.add (w.smul ((a.limit.sub h.limit).add t))).sub j
  rw [add_zero,sub_zero] at r
  apply r.congr'
  filter_upwards [tends_input.eventually u] with x hx
  dsimp only [id_eq] at hx
  simp only [errorRate,hx,smul_sub,smul_add,smul_comm (b x.2) ((x.1^2)⁻¹)]
  abel

end Motion

namespace Frame
variable (r : Frame) {s : Source} {k : ℝ} {X : Plane}

def switched (a : Data) := Motion.mix (fun s => Circle.gate s.2.1) r.flow r.step a
def inputTrees (s : Source) := Circle.gate s.2.1 • r.projected s

theorem turn_motion (h : warm s) :
    Motion r.turn r.switched s (3 • r.inputTrees s) := by
  by_cases b : s.2.1 ∈ Circle.window
  · have ok := r.active_domain (interior_subset h.1) (Circle.window_arc b)
      (interior_subset h.2) (left_mem_Icc.mpr (by norm_num))
    have a : r.turn =ᶠ[𝓝 s] r.raw := by
      have i : s.2.1 ∈ Ioo (-57/100) (-8/100) := by
        constructor <;> linarith only [b.1,b.2]
      have c : Continuous (fun v : Source => v.2.1) := by fun_prop
      filter_upwards [c.continuousAt.eventually (isOpen_Ioo.mem_nhds i)] with v hv
      exact (r.raw_agree (s := v) (Ioo_subset_Icc_self hv)).symm
    have m := (r.raw_motion ok).congr EventuallyEq.rfl a
    have c : ContDiff ℝ 2 (fun v : Source => Circle.gate v.2.1) :=
      (Circle.envelope_smooth ..).comp (by fun_prop)
    have j := (r.flow_motion h).blend m c.contDiffAt
    rw [zero_add,sub_zero,smul_comm] at j
    exact j
  have off : ∀ᶠ x in 𝓝 s.2.1, Circle.gate x = 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds b] with x hx
    exact Classical.byContradiction fun u => hx (Circle.gate_window u)
  rw [inputTrees,off.self_of_nhds,zero_smul,smul_zero]
  apply (r.flow_motion h).congr _ EventuallyEq.rfl
  have c : Continuous (fun v : Data => v.2.2.1) := by fun_prop
  filter_upwards [c.continuousAt.eventually off] with v hv
  simp [switched,Motion.mix,hv]

theorem switched_eq (hk : k ∈ stepRange) (h : s.1 ∈ pBox) (z : s.2.2 ∈ Circle.tube)
    (x : s.2.1 ∈ Circle.patch) :
    r.switched (k,s) = (r.setup hk).advance s.1 s.2 := by
  rw [(r.setup hk).advance_patch h x z]
  have e : r.flow (k,s) = (r.setup hk).exactFlow s.1 s.2 := Circle.exact_eq _ r.slow h hk z
  unfold switched Motion.mix
  rw [e,r.step_eq hk s.1 s.2]
  rfl

end Frame

end Trace

end
end RKPilot.Physical.Finite
