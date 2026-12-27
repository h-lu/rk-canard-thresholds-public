module
public import RKPilot.Finite.MotionTransfer

/-! Take the one-sided limit in physical distance and estimate derivatives of the actual fixed-section reading. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
open Circle
open Carry (tip central extended collar sharp)
variable {w : Wing} {x y z : ℝ} {r : Road w} {S : Surface}

namespace Road
variable {b : ℝ}

def boundary (r : Road w) (t : ℝ) := (r.setup t).terminal (r.p t)
def trace (S : Surface) (t : ℝ) := S (t,0)
def difference (r : Road w) (S : Surface) (t : ℝ) := r.boundary t - trace S t

theorem zero_core : (0:ℝ) ∈ central := by constructor <;> norm_num [tip]
theorem horizontal_size : size scale horizontal = scale := by norm_num [size,horizontal,scale]

theorem trace_jets (a : ContDiffAt ℝ 2 S (base 0)) :
    Jet (trace S) (S (base 0)) (lin S (base 0) horizontal) (quad S (base 0) horizontal) := by
  apply (Jet.along a horizontal).congr
  exact Eventually.of_forall fun t => by simp [trace,base,horizontal]

theorem weight_cont (r : Road w) : Tendsto r.weight (𝓝[>] 0) (𝓝 1) := by
  have c : Continuous r.weight := by unfold weight sharp; fun_prop
  have q : r.weight 0 = 1 := Carry.sharp_zero _
  rw [← q]
  exact c.continuousWithinAt.tendsto

theorem boundary_rep (r : Road w) :
    ∃ G, ContDiffAt ℝ 2 G (base 0) ∧ r.boundary =ᶠ[𝓝 0] trace G ∧
      ∀ᶠ t in 𝓝[>] 0, t ∈ run ∧ t ∈ central ∧ G =ᶠ[𝓝 (base t)] r.inner := by
  have z := Carry.central_sub zero_core
  obtain ⟨g,c,e⟩ := r.inner_germ z
  refine ⟨g,c,?_,?_⟩
  · have h : Continuous (fun t : ℝ => (t,(0:ℝ))) := by fun_prop
    filter_upwards [(h.continuousAt (x := 0)).eventually e] with t ht
    exact (ht z).symm
  have i : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ run ∧ t ∈ central := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (show 0 < tip by norm_num [tip]))] with t ht hv
    exact ⟨⟨ht,lt_trans hv (by norm_num [tip])⟩,⟨(show 0 < t from ht).le,(show t < tip from hv).le⟩⟩
  have a := base_cont.continuousAt (x := 0) |>.eventually e.eventually_nhds
  filter_upwards [i,a.filter_mono nhdsWithin_le_nhds] with t h v
  refine ⟨h.1,h.2,?_⟩
  have q : ∀ᶠ u in 𝓝 (base t), u.2 ∈ run :=
    continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds h.1)
  filter_upwards [q,v] with u hu vu
  exact vu (run_sub hu)

theorem boundary_smooth (r : Road w) : ContDiffAt ℝ 2 r.boundary 0 := by
  obtain ⟨g,c,e,_⟩ := r.boundary_rep
  exact (trace_jets c).smooth.congr_of_eventuallyEq e

namespace Profile
variable (a : r.Profile S)
include a

theorem section_error : |r.difference S 0| ≤ valueTol := a.comparison.terminal

theorem transfer_first (hb : fineTol ≤ b) (p : r.Tangent S b) :
    |deriv (r.difference S) 0| ≤ b*scale := by
  obtain ⟨g,c,e,u⟩ := r.boundary_rep
  let f := error g S
  have s : ContDiffAt ℝ 2 f (base 0) := c.sub (a.smooth 0 zero_core)
  have m := (trace_jets s).congr (show r.difference S =ᶠ[𝓝 0] trace f from
    e.mono fun t ht => congrArg (· - trace S t) ht)
  have j : ContinuousAt (fun t => |lin f (base t) horizontal|) 0 :=
    (((s.continuousAt_fderiv (by decide)).comp (f := base) base_cont.continuousAt).clm_apply
      continuousAt_const).abs
  rw [m.first.deriv]
  have l := (r.weight_cont.mul_const b).mul_const scale
  rw [one_mul] at l
  apply le_of_tendsto_of_tendsto (j.continuousWithinAt (s := Ioi 0)).tendsto l
  filter_upwards [u] with t ht
  have eq : f =ᶠ[𝓝 (base t)] error r.inner S := ht.2.2.sub EventuallyEq.rfl
  rw [lin,eq.fderiv_eq]
  simpa only [horizontal_size,lin] using a.propagate_first ht.1 ht.2.1 hb p horizontal

theorem transfer_second (p : r.Tangent S coarseTol) (q : r.Curvature S) :
    |deriv (deriv (r.difference S)) 0| ≤ bendTol*scale^2 := by
  obtain ⟨g,c,e,u⟩ := r.boundary_rep
  let f := error g S
  have s : ContDiffAt ℝ 2 f (base 0) := c.sub (a.smooth 0 zero_core)
  have m := (trace_jets s).congr (show r.difference S =ᶠ[𝓝 0] trace f from
    e.mono fun t ht => congrArg (· - trace S t) ht)
  have j : ContinuousAt (fun t => |quad f (base t) horizontal|) 0 :=
    ((quad_cont (u := horizontal) s).comp (f := fun t : ℝ => (t,horizontal))
      (continuousAt_id.prodMk continuousAt_const)).abs
  have l := (r.weight_cont.mul_const bendTol).mul_const (scale^2)
  rw [one_mul] at l
  rw [m.second.deriv]
  apply le_of_tendsto_of_tendsto (j.continuousWithinAt (s := Ioi 0)).tendsto l
  filter_upwards [u] with t ht
  have eq : f =ᶠ[𝓝 (base t)] error r.inner S := ht.2.2.sub EventuallyEq.rfl
  rw [quad,eq.fderiv.fderiv_eq]
  simpa only [horizontal_size,quad] using a.propagate_second ht.1 ht.2.1 p q horizontal

end Profile
end Road

end Motion

end
end RKPilot.Physical.Finite
