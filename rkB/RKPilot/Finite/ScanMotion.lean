module
public import RKPilot.Finite.ScanRates

/-! Motion of the unique stationary equality with the gain and slow parameters. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Scan
open scoped Matrix.Norms.Elementwise
variable {q d t y k z : ℝ}

namespace Region
variable (r : Region t) (hq : q ∈ qRange) (hy : y ∈ yRange)

include r hy in
theorem gain_continuous :
    ContinuousOn (fun q => level q t y) qRange ∧
    ContinuousOn (fun q => location q t y) qRange := by
  constructor <;> intro q hq <;> obtain ⟨_,d,_⟩ := r.gain_rates hq hy
  · exact (first_within d).continuousWithinAt
  exact (second_within d).continuousWithinAt

include r hy in
theorem gain_monotone :
    StrictMonoOn (fun q => level q t y) qRange ∧
    StrictMonoOn (fun q => location q t y) qRange := by
  have c := r.gain_continuous hy
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Icc ..) c.1
    intro q h
    obtain ⟨v,d,b,_⟩ := r.gain_rates (interior_subset h) hy
    exact b.trans_eq ((first_within d).hasDerivAt (mem_interior_iff_mem_nhds.mp h)).deriv.symm
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) c.2
  intro q h
  obtain ⟨v,d,_,b⟩ := r.gain_rates (interior_subset h) hy
  exact (lt_trans (by norm_num) b.1).trans_eq
    ((second_within d).hasDerivAt (mem_interior_iff_mem_nhds.mp h)).deriv.symm

include r hy in
theorem through_gain (h : q ∈ interior qRange) :
    ∀ᶠ q' in 𝓝 q,
      (q' < q → stepZeros (lift q' (level q t y) t) y (5/2) = ∅) ∧
      (q < q' → pair (lift q' (level q t y) t) y) := by
  have a := interior_subset h
  have b := (r.data q a y hy).chosen
  have u := (r.gain_monotone hy).1
  filter_upwards [mem_interior_iff_mem_nhds.mp h] with p hp
  have c := (r.data p hp y hy).chosen
  exact ⟨fun lt => c.above _ b.hd (u hp a lt),fun lt => c.below _ b.hd (u a hp lt)⟩

include r hq in
theorem slow_continuous : ContinuousOn (level q t) yRange := by
  intro y hy
  obtain ⟨_,d,_⟩ := r.slow_rates hq hy
  exact (first_within d).continuousWithinAt

include r hq in
theorem slow_monotone : StrictAntiOn (level q t) yRange := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) (r.slow_continuous hq)
  intro y h
  have hy := interior_subset h
  obtain ⟨_,d,b⟩ := r.slow_rates hq hy
  have n := neg_of_mul_neg_right (b.2.trans (by norm_num)) (argument_pos hy).le
  exact ((first_within d).hasDerivAt (mem_interior_iff_mem_nhds.mp h)).deriv.trans_lt n

include r hq in
theorem through_slow (hd : d ∈ dRange) (h : level q t yMax < d ∧ d < level q t yMin) :
    ∃! yc, yc ∈ Ioo yMin yMax ∧ level q t yc = d ∧
      ∀ y ∈ yRange, (y < yc → pair (lift q d t) y) ∧
        (yc < y → stepZeros (lift q d t) y (5/2) = ∅) := by
  obtain ⟨u,b,e⟩ := intermediate_value_Ioo' (show yMin ≤ yMax from y_min.2)
    (r.slow_continuous hq) (show d ∈ Ioo _ _ from h)
  have c : u ∈ yRange := Ioo_subset_Icc_self b
  have a := r.slow_monotone hq
  refine ⟨u,⟨b,e,?_⟩,?_⟩
  · intro v hv
    have m := (r.data q hq v hv).chosen
    exact ⟨fun l => m.below d hd (e.symm.trans_lt (a hv c l)),
      fun l => m.above d hd ((a c hv l).trans_eq e)⟩
  rintro v ⟨hv,vz,_⟩
  exact a.injOn (Ioo_subset_Icc_self hv) c (vz.trans e.symm)

include r hq in
theorem face (h : y ∈ ({yMin,yMax} : Set ℝ)) (e : d = level q t y) :
    stationary (lift q d t) y (kStep y (location q t y)) := by
  have a : y ∈ yRange := by
    simp only [mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl|rfl
    · exact y_min
    exact y_max
  rw [e]
  exact (r.data q hq y a).chosen.stationary_at

end Region

end Scan

end
end RKPilot.Physical.Finite
