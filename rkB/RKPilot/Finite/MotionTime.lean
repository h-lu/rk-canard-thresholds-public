module
public import RKPilot.Finite.MotionVariations

/-! Restrict the trajectory estimates to the original time map at the actual, moving, positive step. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
namespace Flight
open Circle Operator RKPilot.Enclosure LeanCert.Core
variable {w : Wing} {b : ℝ} {η p k x z : ℝ → ℝ} {X V : Plane}

theorem time_bound {a : ℝ → TimeData}
    (ctrl : Inputs (fun t => (a t).1) (fun t => (a t).2.1) (fun t => (a t).2.2.1))
    (initial : Bound (fun t => startTime (a t)) 2 10000 1) (hz : (startTime (a 0)).2 ∈ inside)
    (w : Wing) : Bound (fun t => trueFlow w (a t)) 3 1700000 (10^39) := by
  have c : ContDiffAt ℝ 2 a 0 :=
    ctrl.slow.smooth.prodMk (ctrl.tilt.smooth.prodMk (ctrl.step.smooth.prodMk initial.smooth))
  have h : Sol (clockField w) startTime (a 0)
      (fun t => path w (a 0).1 (a 0).2.1 (a 0).2.2.1 (startTime (a 0)) ((a 0).2.2.1*t)) :=
    path_sol w ctrl.arg ctrl.pin ctrl.adm (inside_tube hz)
  obtain ⟨G,e,m,r⟩ := solve_curve (by unfold startTime; fun_prop) h
    (fun _ _ => (clock_smooth w).contDiffAt)
  have j := journey w ctrl.arg ctrl.pin ctrl.adm (X := startTime (a 0)) (inside_tube hz)
  have s := c.continuousAt.eventually r
  have o : Orbit w a (G ∘ a) := by
    refine ⟨ctrl,c,initial,m.comp 0 c,s.mono fun _ l => l.1,fun t => ?_⟩
    rw [Function.comp_apply,e]
    exact j.interior ctrl.arg ctrl.pin hz _ ⟨mul_nonneg ctrl.adm.1.le t.property.1,
      mul_le_of_le_one_right ctrl.adm.1.le t.property.2⟩
  let t := atTime 1
  have b := (Jet.of_smooth o.path).linear (ContinuousMap.evalCLM ℝ t)
  have v : ‖G (a 0) t‖ ≤ 3 := by
    rw [e,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    have hv : ‖startTime (a 0)‖ ≤ 2 := initial.value
    have i : |(startTime (a 0)).1| ≤ 2 := (le_max_left ..).trans hv
    have l : (a 0).2.2.1*t.val ∈ Icc 0 (a 0).2.2.1 :=
      ⟨mul_nonneg ctrl.adm.1.le t.property.1,mul_le_of_le_one_right ctrl.adm.1.le t.property.2⟩
    have d := j.x_bound ctrl.arg l
    have k := j.interior ctrl.arg ctrl.pin hz _ l
    have q : (a 0).2.2.1*t.val ≤ 5/2 := l.2.trans ctrl.adm.2
    rw [max_le_iff,abs_le,abs_le]
    obtain ⟨u,v⟩ := abs_le.mp i
    obtain ⟨n,y⟩ := abs_le.mp d
    constructor <;> constructor <;> linarith only [u,v,n,y,k.1,k.2,q,ctrl.adm.2]
  apply (b.bound v (o.speed t) (o.bend t)).congr
  filter_upwards [s] with u hu
  exact hu.1.chosen hu.2 (right_mem_Icc.mpr zero_le_one)

end Flight

end Motion

end
end RKPilot.Physical.Finite
