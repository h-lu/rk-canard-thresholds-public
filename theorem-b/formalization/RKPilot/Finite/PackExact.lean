module
public import RKPilot.Finite.Certificate.Graph
public import RKPilot.Finite.Certificate.StageF0
public import RKPilot.Finite.Certificate.StageF1
public import RKPilot.Finite.Certificate.StageF2
public import RKPilot.Finite.Certificate.StageG0
public import RKPilot.Finite.Certificate.StageG1
public import RKPilot.Finite.Certificate.StageG2

/-! Kernel verification of all seven exact low-degree identities assembled from the disjoint checks. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

namespace Certificate

theorem zeroF (i : Fin 3) : Quiet (data.checkF i).f := by
  refine (checked.checkF i).check (data.checkF i).proof ?_
  fin_cases i
  · exact clearF0
  · exact clearF1
  exact clearF2

theorem zeroG (i : Fin 3) : Quiet (data.checkG i).f := by
  refine (checked.checkG i).check (data.checkG i).proof ?_
  fin_cases i
  · exact clearG0
  · exact clearG1
  exact clearG2

theorem zeroW : Quiet data.checkW.f :=
  checked.checkW.check data.checkW.proof clearW

end Certificate

end Pack

end
end RKPilot.Physical.Finite
