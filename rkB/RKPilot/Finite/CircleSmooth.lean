module
public import RKPilot.Finite.OdeShooting
public import RKPilot.Finite.CirclePath

/-! Smooth parameter dependence of the time map, using the completed velocity on the unwrapped chart. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

open Operator
variable {η p k : ℝ} {X : Plane}

@[fun_prop] theorem smooth_weight : ContDiff ℝ 2 weight := by
  unfold weight
  apply ContDiff.mul <;> apply (Real.smoothTransition.contDiff (n := 2)).comp <;> fun_prop

private def unclipped (w : Wing) (η p x z : ℝ) : Plane :=
  (η*(weight x * response (sourceU w x) / width * z + unused x * (35/100)),
   weight x * (response (sourceU w x) * tilt w η p x * prey (sourceU w x)) +
     unused x * (15/100 * chartAttack η p / 2) -
   (weight x * (response (sourceU w x) * (2*distU x - η*tilt w η p x)) + unused x*(1/2))*z)

theorem weight_zero {x : ℝ} (h : x ∉ ramp) : weight x = 0 := by
  rw [ramp,Set.mem_Icc,not_and_or,not_le,not_le] at h
  exact weight_off (h.imp le_of_lt le_of_lt)

private theorem unclipped_eq (w : Wing) (η p x z : ℝ) :
    velocity w η p (x,z) = unclipped w η p x z := by
  by_cases h : x ∈ ramp
  · simp only [velocity,base,vertical,active,intercept,damping,unclipped,localX_eq h]
  simp [velocity,base,vertical,active,intercept,damping,unclipped,weight_zero h]

set_option maxHeartbeats 500000 in
theorem velocity_smooth (w : Wing) :
    ContDiff ℝ 2 (fun v : ℝ × ℝ × Plane => velocity w v.1 v.2.1 v.2.2) := by
  have eq : (fun v : ℝ × ℝ × Plane => velocity w v.1 v.2.1 v.2.2) =
      fun v => unclipped w v.1 v.2.1 v.2.2.1 v.2.2.2 := funext fun _ => unclipped_eq ..
  rw [eq,contDiff_iff_contDiffAt]
  intro v
  by_cases h : v.2.2.1 ∈ ramp
  · have d := source_pos w h
    have m : 0 < b+sourceU w v.2.2.1 := add_pos (by norm_num [b]) d
    unfold unclipped unused response tilt prey distU chartAttack
    unfold sourceU at *
    fun_prop (disch := first | exact d.ne' | exact m.ne')
  · have a : ContDiff ℝ 2 (fun v : ℝ × ℝ × Plane =>
        (v.1*(35/100),15/100*chartAttack v.1 v.2.1/2 - 1/2*v.2.2.2)) := by
      unfold chartAttack; fun_prop
    refine a.contDiffAt.congr_of_eventuallyEq ?_
    have c : Continuous (fun v : ℝ × ℝ × Plane => v.2.2.1) := by fun_prop
    filter_upwards [c.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds h)] with y hy
    simp [unclipped,unused,weight_zero hy]

abbrev TimeData := ℝ × ℝ × ℝ × Plane
def clockField (w : Wing) (a : TimeData × ℝ × Plane) :=
  a.1.2.2.1 • velocity w a.1.1 a.1.2.1 a.2.2
def startTime (a : TimeData) := a.2.2.2
def trueFlow (w : Wing) (a : TimeData) :=
  shoot (clockField w) startTime a 1

theorem clock_smooth (w : Wing) : ContDiff ℝ 2 (clockField w) := by
  have s : ContDiff ℝ 2 (fun v : TimeData × ℝ × Plane => (v.1.1,v.1.2.1,v.2.2)) := by fun_prop
  exact ContDiff.smul (by fun_prop : ContDiff ℝ 2 (fun v : TimeData × ℝ × Plane => v.1.2.2.1))
    ((velocity_smooth w).comp s)

theorem path_sol (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hk : k ∈ stepRange)
    (hx : X.2 ∈ tube) :
    Sol (clockField w) startTime (η,p,k,X) (fun t => path w η p k X (k*t)) := by
  have h := journey w he hp hk hx
  have m : MapsTo (fun t => k*t) (Icc 0 1) (Icc 0 k) :=
    fun _ ht => ⟨mul_nonneg hk.1.le ht.1,mul_le_of_le_one_right hk.1.le ht.2⟩
  refine ⟨by simpa only [mul_zero,startTime] using h.start,fun t ht => ?_⟩
  have d : HasDerivAt (fun s => k*s) k t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul k
  exact (h.law.2 _ (m ht)).scomp t d.hasDerivWithinAt m

theorem exact_eq (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hk : k ∈ stepRange)
    (hx : X.2 ∈ tube) : trueFlow w (η,p,k,X) = arrive w η p k X := by
  have h := (path_sol w he hp hk hx).chosen (fun _ _ => (clock_smooth w).contDiffAt)
    (right_mem_Icc.mpr zero_le_one)
  simpa only [trueFlow,arrive,mul_one] using h

theorem exact_smooth (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hk : k ∈ stepRange)
    (hx : X.2 ∈ tube) : ContDiffAt ℝ 2 (trueFlow w) (η,p,k,X) :=
  shoot_smooth (by unfold startTime; fun_prop) (path_sol w he hp hk hx)
    (fun _ _ => (clock_smooth w).contDiffAt) (right_mem_Icc.mpr zero_le_one)

end Circle

end
end RKPilot.Physical.Finite
