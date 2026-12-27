module
public import RKPilot.Finite.PackGraphResidues

/-! Exact check of the translated polynomial, split into disjoint coefficient sets. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 32000
set_option maxHeartbeats 50000000

theorem W_19 : graphBatch data.checkW.code 19 = true :=
  Residues.graphBatch_of_zeroOn Residues.cachedW (by decide +kernel)

end RKPilot.Physical.Finite.Pack.Certificate
