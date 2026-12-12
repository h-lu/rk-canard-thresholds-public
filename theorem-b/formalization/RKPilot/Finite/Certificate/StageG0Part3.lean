module
public import RKPilot.Finite.PackBatch

/-! A bounded portion of the exact stage residual check. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
theorem G0_3 : batch (data.checkG 0).code 3 = true := by decide +kernel
theorem G0_4 : batch (data.checkG 0).code 4 = true := by decide +kernel
theorem G0_5 : batch (data.checkG 0).code 5 = true := by decide +kernel
theorem G0_6 : batch (data.checkG 0).code 6 = true := by decide +kernel

end RKPilot.Physical.Finite.Pack.Certificate
