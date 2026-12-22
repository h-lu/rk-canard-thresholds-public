module
public import RKPilot.StatementB
public import RKPilot.Finite.ScanMark
public import RKPilot.Finite.TraceLaw
public import RKPilot.Finite.RayRead
public import RKPilot.Finite.TinyCubic

/-! Theorem B. Step equalities over the slow interval. -/
@[expose] public section
namespace RKPilot.Physical

open RKPilot.Physical.Finite
open RKPilot.Physical.Finite.Scan

/-- The two step regimes share the same trial function. In the central region
the first two derivatives are bounds for the true selected roots. -/
theorem Finite.tracking (t : ℝ) : Inner.Focus.Tracking t := by
  constructor
  · intro q d y s z h
    have i := Inner.Focus.Tiny.value s (k_valid s.arg h)
    rw [inverse_z (argument_pos s.arg)] at i
    exact i.trans (by norm_num)
  · intro x hx v l
    exact (show Inner.Focus.Ray t x v from ⟨l,hx⟩).read_tangent
  intro x hx v l hv
  exact (show Inner.Focus.Ray t x v from ⟨l,hx⟩).read_curvature hv

theorem Finite.region {t : ℝ} (ht : t ∈ tRange) : Region t :=
  (tracking t).region ht

/-- Step equalities over the slow interval, in the original physical units. -/
theorem theoremB : RKPilot.Physical.Statement := by
  refine ⟨physical_realization,physical_section_regularity,physical_trace_law,
    level,location,?_,?_,?_,?_⟩
  · exact fun _ hq _ ht _ hy => (region ht).count hq hy
  · exact fun _ hq _ ht _ hd => ⟨(region ht).through_slow hq hd,fun _ => (region ht).face hq⟩
  · exact fun _ ht _ => (region ht).marked
  exact fun _ _ _ _ _ _ _ _ _ h _ c => step_cutoff _ _ h c

end RKPilot.Physical
