module
public import RKPilot.Finite.PackBatch

/-! A bounded portion of the exact stage residual check. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
theorem G0_2 : batch (data.checkG 0).code 2 = true := by decide +kernel

end RKPilot.Physical.Finite.Pack.Certificate
