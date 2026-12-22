module
public import RKPilot.Finite.TraceChain

/-! The right trace in the frozen statement for every physical lifted table. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

open Trace

theorem physical_trace_law : RKPilot.Physical.traceLaw := by
  classical
  let f := fun x => if h : x ∈ yRange then (solutions x h).B else 0
  let g := fun x => if h : x ∈ yRange then (solutions x h).T else 0
  refine ⟨fun η => f (2^19*η),fun η => g (2^19*η),ratio,ratio_strict,?_⟩
  intro y hy
  have i : 2^19*eta y = y := by unfold eta; ring
  simp only [i,f,g,hy,↓reduceDIte]
  obtain ⟨l,r⟩ := Transfer.B_bounds hy (solutions y hy)
  have u := Transfer.T_bound hy (solutions y hy)
  refine ⟨l,r,u,ratio_bound hy r u,?_⟩
  exact fun _ hq _ hd _ ht => ⟨negative hy r u hd,Family.limit hy (solutions y hy) hq hd ht⟩

end
end RKPilot.Physical.Finite
