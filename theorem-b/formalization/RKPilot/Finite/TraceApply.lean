module
public import RKPilot.Finite.TraceLoop

/-! Construction of the two corrected comparison graphs from one linear solution. Its value at zero governs the actual first hit. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Column
open Circle
variable {w : Wing} {η p x c δ : ℝ} {H : Input} (r : Frame)

theorem periodic_trial (hp : p ∈ interior pBox) (C : Column r.w r.η p (physicalInput c r.δ)) :
    PeriodicTrial r p c (repeatTurn (incident r.w r.η p)) (repeatTurn C.loop) := by
  have v := interior_subset hp
  exact ⟨repeat_per _,repeat_per _,fun x hx => r.turn_consistent
    ⟨hp,inside_open (repeat_inside r.w r.slow v x)⟩ (repeat_profile r v hx)
    (repeat_jet r.w r.slow v hx C)⟩

theorem tail_subset : tailArc ⊆ across := Icc_subset_Icc_left (by norm_num [beginRaw])

theorem tail_law (C : Column w η p (physicalInput c δ)) {Z : ℝ → ℝ}
    (e : EqOn Z (joined w η p) across) (hx : x ∈ tailArc) :
    -pathD w η p x*C.path x + pathQ w η p (physicalInput c δ) x =
      rawODE w η p c δ Z x (C.path x) := by
  have a : crest ≤ x := le_trans (by norm_num [crest]) hx.1
  simp only [pathD,pathQ,physicalInput,rawODE,e (tail_subset hx),ramp_one a,one_mul,
    drive,Field.force,sourceTerm]
  ring

theorem trial_exists (hp : p ∈ interior pBox) (C : Column r.w r.η p (physicalInput c r.δ)) :
    ∃ Z W, EqOn Z (joined r.w r.η p) across ∧ EqOn W C.path across ∧ RawTrial r p c Z W := by
  have v := interior_subset hp
  obtain ⟨Z,e,z⟩ := raw_extend r v
  have m := pathD_cont r.w r.slow v
  have n := pathQ_cont r.w r.slow v (physicalInput c r.δ)
  have b := extend_slope (F := fun x y => -pathD r.w r.η p x*y + pathQ r.w r.η p
      (physicalInput c r.δ) x) C.sol (by norm_num [beginRaw]) ((m.neg.mul C.sol.cont).add n)
  obtain ⟨W,i,d⟩ := b
  refine ⟨Z,W,e,i,?_,fun x hx => ⟨_,(z x hx).strict⟩,fun x hx => ⟨_,d x (tail_subset hx)⟩⟩
  intro x hx
  have t : Z x ∈ interior tube := by rw [e (tail_subset hx)]; exact join_open r.w r.slow v (tail_subset hx)
  refine r.raw_consistent ⟨hp,t⟩ (raw_tail hx) (z x hx) ?_
  rw [i (tail_subset hx),← C.tail_law e hx]
  exact d x (tail_subset hx)

theorem response (hp : p ∈ interior pBox) (C : Column r.w r.η p (physicalInput c r.δ)) :
    Response r p c (finalExcess r.w r.η p) (C.path 0) := by
  obtain ⟨Z,W,a,b,d⟩ := trial_exists r hp C
  have v := interior_subset hp
  have j : (0:ℝ) ∈ across := by constructor <;> norm_num [beginRaw]
  rw [← joined_zero,a j |>.symm,b j |>.symm]
  refine response_of_trials (periodic_trial r hp C) d ?_
  intro u h
  have t := wide_plateau (entranceBand_sub h)
  have s : angle u ∈ Ico beginRaw (-11/100) :=
    ⟨le_trans (by norm_num [beginRaw]) t.1.le,t.2⟩
  have i : angle u ∈ across := ⟨s.1,s.2.le.trans (by norm_num)⟩
  rw [a i,b i,join_overlap r.w r.slow v t,C.coincide r.slow v s,
    repeat_value C.closed (turn_across i),repeat_value (incident_spec r.w r.slow v).1.periodic
      (turn_across i)]
  exact ⟨rfl,rfl⟩

def combine (A : Column w η p control) (B : Column w η p fitted) (T : Column w η p unitChain)
    (c δ : ℝ) : Column w η p (physicalInput c δ) where
  loop := fun x => c*A.loop x + B.loop x + δ*T.loop x
  path := fun x => c*A.path x + B.path x + δ*T.path x
  closed := by rw [A.closed,B.closed,T.closed]
  start := by rw [A.start,B.start,T.start]
  periodic := by
    intro x hx
    apply ((((A.periodic x hx).const_mul c).add (B.periodic x hx)).add
      ((T.periodic x hx).const_mul δ)).congr_deriv
    simp only [loopQ,sourceTerm,control,fitted,unitChain,physicalInput]
    ring
  sol := by
    intro x hx
    apply ((((A.sol x hx).const_mul c).add (B.sol x hx)).add
      ((T.sol x hx).const_mul δ)).congr_deriv
    simp only [pathQ,sourceTerm,control,fitted,unitChain,physicalInput]
    ring

end Column

end Trace

end
end RKPilot.Physical.Finite
