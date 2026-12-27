module
public import RKPilot.Finite.FocusContinuity

/-! Direct normalization away from the open end. The remaining interval needs a common flow correction. -/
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

variable {q d t y k : ℝ}

abbrev splitStep : ℝ := 1/10^72

theorem positive (s : Scan.Slice q d t y) (h : k ∈ stepRange) (l : splitStep ≤ k) :
    |normalized q d t y (zStep y k)-trial q d t y (zStep y k)| ≤ 1/10^16 := by
  rw [trial_eq q d t (argument_pos s.arg)]
  apply Carry.scale_reading s.arg h.1
  have a := abs_le.mp (step_value s h)
  have b := abs_le.mp (flow_value s)
  have v := pow_le_pow_left₀ (by norm_num [splitStep]) l 2
  unfold splitStep at v
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,v]

theorem corrected (s : Scan.Slice q d t y) (m : Model (lift q d t) y k)
    {g : Wing → ℝ → ℝ}
    (h : Carry.Corrected m (offer q d t y k-offer q d t y 0) g) :
    |normalized q d t y (zStep y k)-trial q d t y (zStep y k)| ≤ 1/10^16 := by
  rw [trial_eq q d t (argument_pos s.arg)]
  exact h.reading

end Focus

end Inner

end
end RKPilot.Physical.Finite
