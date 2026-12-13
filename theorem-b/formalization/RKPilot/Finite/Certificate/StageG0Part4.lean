module
public import RKPilot.Finite.PackBatch

/-! A bounded portion of the exact stage residual check. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
theorem G0_7 : batch (data.checkG 0).code 7 = true := by decide +kernel

end RKPilot.Physical.Finite.Pack.Certificate
