module
public import RKPilot.Finite.TraceMotion

/-! Right time derivative of the actual completed flow, obtained by comparison to a single fixed flight. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

def warm (s : Source) : Prop := s.1 ∈ interior pBox ∧ s.2.2 ∈ interior Circle.tube

theorem warm_near {s : Source} (h : warm s) : ∀ᶠ b in 𝓝 s, warm b :=
  (continuous_fst.continuousAt.eventually (isOpen_interior.mem_nhds h.1)).and
    ((continuous_snd.comp continuous_snd).continuousAt.eventually (isOpen_interior.mem_nhds h.2))

theorem inside_open {z : ℝ} (h : z ∈ inside) : z ∈ interior Circle.tube := by
  rw [Circle.tube,interior_Icc]
  exact ⟨lt_of_lt_of_le (by norm_num) h.1,lt_of_le_of_lt h.2 (by norm_num)⟩

theorem first_step : ∀ᶠ k in 𝓝[>] (0:ℝ), k ∈ stepRange :=
  Ioc_mem_nhdsGT (by norm_num)

namespace Frame
open Circle Operator
variable (r : Frame) {s : Source} {k : ℝ}

def flow (a : Data) := trueFlow r.w (r.η,a.2.1,a.1,a.2.2)
def reference (s : Source) := path r.w r.η s.1 1 s.2

theorem turn_smooth : ContDiff ℝ 2 r.turn :=
  (velocity_smooth r.w).comp (by fun_prop : ContDiff ℝ 2 (fun v : Source => (r.η,v)))

theorem initial_sol (s : Source) :
    Sol (clockField r.w) startTime (r.η,s.1,0,s.2) (fun _ => s.2) := by
  refine ⟨rfl,fun t _ => ?_⟩
  simp only [clockField,zero_smul]
  exact (hasDerivAt_const _ _).hasDerivWithinAt

theorem flow_zero (s : Source) : r.flow (0,s) = s.2 :=
  (r.initial_sol s).chosen (fun _ _ => (clock_smooth r.w).contDiffAt)
    (right_mem_Icc.mpr zero_le_one)

theorem flow_smooth (s : Source) : ContDiffAt ℝ 2 r.flow (0,s) := by
  have a : ContDiff ℝ 2 (fun v : Data => (r.η,v.2.1,v.1,v.2.2)) := by fun_prop
  have b : ContDiffAt ℝ 2 (trueFlow r.w) (r.η,s.1,0,s.2) :=
    shoot_smooth (by unfold startTime; fun_prop) (r.initial_sol s)
      (fun _ _ => (clock_smooth r.w).contDiffAt) (right_mem_Icc.mpr zero_le_one)
  exact b.comp (0,s) a.contDiffAt

theorem reference_law (h : warm s) : Journey r.w r.η s.1 1 s.2 (r.reference s) :=
  journey r.w r.slow (interior_subset h.1) (by constructor <;> norm_num) (interior_subset h.2)

theorem velocity_reg (s : Source) : ContDiff ℝ 1 (velocity r.w r.η s.1) := by
  let i : Plane → Source := fun Y => (s.1,Y)
  have a : ContDiff ℝ 1 i := contDiff_const.prodMk contDiff_id
  have b := (r.turn_smooth.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).comp a
  dsimp only [Function.comp_def,turn,i] at b
  exact b

theorem path_equal {γ σ : ℝ → Plane} (a : Journey r.w r.η s.1 k s.2 γ)
    (j : Journey r.w r.η s.1 1 s.2 σ) (hk : k ∈ Ioc 0 1) : γ k = σ k := by
  have sub : Icc (0:ℝ) k ⊆ Icc 0 1 := Icc_subset_Icc_right hk.2
  have b : flight (velocity r.w r.η s.1) k σ :=
    ⟨hk.1.le,fun t ht => (j.law.2 t (sub ht)).mono sub⟩
  exact flight_unique a.law b (a.start.trans j.start.symm)
    (fun _ _ => (r.velocity_reg s).contDiffAt) (right_mem_Icc.mpr hk.1.le)

theorem arrive_path (h : warm s) (hk : k ∈ Ioc 0 1) : arrive r.w r.η s.1 k s.2 = r.reference s k := by
  have j := r.reference_law h
  have v : k ∈ stepRange := ⟨hk.1,hk.2.trans (by norm_num)⟩
  have a := journey r.w r.slow (interior_subset h.1) v (interior_subset h.2)
  exact r.path_equal (s := s) a j hk

theorem flow_path (h : warm s) (hk : k ∈ Icc 0 1) : r.flow (k,s) = r.reference s k := by
  rcases hk.1.eq_or_lt with b|b
  · subst k
    exact (r.flow_zero s).trans (r.reference_law h).start.symm
  have e : k ∈ stepRange := ⟨b,hk.2.trans (by norm_num)⟩
  exact (exact_eq r.w r.slow (interior_subset h.1) e (interior_subset h.2)).trans
    (r.arrive_path h ⟨b,hk.2⟩)

theorem flow_deriv (h : warm s) (hk : k ∈ Icc 0 1) :
    HasDerivWithinAt (fun v => r.flow (v,s)) (atOutput r.turn r.flow (k,s)) (Icc 0 1) k := by
  rw [atOutput,r.flow_path h hk]
  exact ((r.reference_law h).law.2 k hk).congr (fun _ => r.flow_path h) (r.flow_path h hk)

theorem flow_dt_zero (h : warm s) : dt r.flow (0,s) = r.turn s := by
  have b := r.flow_deriv h (left_mem_Icc.mpr zero_le_one)
  rw [atOutput,r.flow_zero] at b
  have m := uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num) 0 (left_mem_Icc.mpr zero_le_one)
  exact ((time_deriv (r.flow_smooth s) (by decide)).hasDerivWithinAt.derivWithin m).symm.trans
    (b.derivWithin m)

theorem flow_motion (h : warm s) : Motion r.turn r.flow s 0 := by
  refine ⟨r.turn_smooth.contDiffAt,r.flow_smooth s,
    (warm_near h).mono fun v hv => ⟨r.flow_zero v,r.flow_dt_zero hv⟩,?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_fst.eventually (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)),
    tendsto_snd.eventually (warm_near h)] with a ha hw
  have e := ((r.flow_deriv hw (Ioo_subset_Icc_self ha)).hasDerivAt
    (Icc_mem_nhds ha.1 ha.2)).deriv
  rw [errorRate,dt,e,sub_self,smul_zero]

end Frame

end Trace

end
end RKPilot.Physical.Finite
