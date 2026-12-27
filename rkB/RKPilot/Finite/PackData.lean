module
public import RKPilot.Finite.PackRules
public import RKPilot.Finite.Certificate.DataW
public import RKPilot.Finite.Certificate.DataB
public import RKPilot.Finite.Certificate.DataF0
public import RKPilot.Finite.Certificate.DataF1
public import RKPilot.Finite.Certificate.DataF2
public import RKPilot.Finite.Certificate.DataU0
public import RKPilot.Finite.Certificate.DataU1
public import RKPilot.Finite.Certificate.DataU2

/-! The concrete eight input polynomials in scaled integer coordinates. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

namespace Certificate
def data : Input :=
  ⟨bookW,bookB,⟨bookF0,bookF1,bookF2⟩,⟨bookU0,bookU1,bookU2⟩⟩
end Certificate

end Pack

end
end RKPilot.Physical.Finite
