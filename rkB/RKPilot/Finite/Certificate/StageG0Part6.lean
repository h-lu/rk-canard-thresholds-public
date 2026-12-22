module
public import RKPilot.Finite.PackBatch

/-! A bounded portion of the exact stage residual check. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
theorem G0_9 : batch (data.checkG 0).code 9 = true := by decide +kernel
theorem G0_10 : batch (data.checkG 0).code 10 = true := by decide +kernel
theorem G0_11 : batch (data.checkG 0).code 11 = true := by decide +kernel
theorem G0_12 : batch (data.checkG 0).code 12 = true := by decide +kernel
theorem G0_13 : batch (data.checkG 0).code 13 = true := by decide +kernel
theorem G0_14 : batch (data.checkG 0).code 14 = true := by decide +kernel
theorem G0_15 : batch (data.checkG 0).code 15 = true := by decide +kernel

end RKPilot.Physical.Finite.Pack.Certificate
