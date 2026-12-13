module
public import RKPilot.Finite.PackPartition

/-! Exact check of the translated polynomial, split into disjoint coefficient sets. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 32000
set_option maxHeartbeats 50000000

theorem W_12 : graphBatch data.checkW.code 12 = true := by decide +kernel

end RKPilot.Physical.Finite.Pack.Certificate
