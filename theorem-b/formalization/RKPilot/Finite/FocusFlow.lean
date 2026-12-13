module
public import RKPilot.Finite.FocusBend
public import RKPilot.Finite.FlowRegular

/-! Slow derivative of the error in the real flow root. The neighborhoods used to differentiate are only needed at interior slow values. -/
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

attribute [local irreducible] Data.trial
variable {q d t y : ℝ}

def stillError (q d t y : ℝ) := Trace.selected y - offer q d t y 0

theorem still_smooth (q d t : ℝ) (hy : y ∈ interior yRange) :
    ContDiffAt ℝ 2 (stillError q d t) y := by
  have a : ContDiffAt ℝ 2 (fun y => offer q d t y 0) y :=
    (real_smooth .repelling t contDiffAt_const contDiffAt_const contDiffAt_id
      contDiffAt_const (contDiffAt_const (c := 0)) (argument_pos (interior_subset hy))).2
  obtain ⟨g,_,j,m⟩ := flow_root_germ (interior_subset hy)
  refine ((contDiffAt_const (c := cp) |>.mul j).sub a).congr_of_eventuallyEq ?_
  filter_upwards [m,mem_interior_iff_mem_nhds.mp hy] with x hx h
  rw [stillError,Trace.selected,← hx h]

theorem still_derivative (s : Scan.Slice q d t y) (hy : y ∈ interior yRange) :
    |deriv (stillError q d t) y| ≤ 1/10^52 := by
  have u (z) (hz : z ∈ yRange) : Scan.Slice q d t z :=
    ⟨s.gain_mem,s.chain_mem,s.moment_mem,hz⟩
  refine Chord.dyadic (interior_subset hy) ?_ (fun z hz => flow_value (u z hz))
    ((still_smooth q d t hy).differentiableAt (by decide))
  intro v i p h
  have m := Chord.selected_bend s.arg i p (show |y+v-y| ≤ 2*|v| by
    rw [add_sub_cancel_left]; linarith)
  have j : Chord.avg y (y+v) = y+v/2 := by unfold Chord.avg; ring
  have a := Chord.avg_mem s.arg i
  rw [j] at m a
  have e : |v/2| ≤ 1/25 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have b := offer_bend (u _ a) e
  rw [add_sub_cancel_right,show y+v/2+v/2 = y+v by ring,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at b
  unfold stillError
  rw [sub_add_sub_comm,mul_sub,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add m b).trans (by linarith only [sq_nonneg |v|]))

end Focus

end Inner

end
end RKPilot.Physical.Finite
