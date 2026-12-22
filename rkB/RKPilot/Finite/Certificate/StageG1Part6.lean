module
public import RKPilot.Finite.PackBatch

/-! A bounded portion of the exact stage residual check. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
theorem G1_9 : batch (data.checkG 1).code 9 = true := by decide +kernel
theorem G1_10 : batch (data.checkG 1).code 10 = true := by decide +kernel
theorem G1_11 : batch (data.checkG 1).code 11 = true := by decide +kernel
theorem G1_12 : batch (data.checkG 1).code 12 = true := by decide +kernel
theorem G1_13 : batch (data.checkG 1).code 13 = true := by decide +kernel
theorem G1_14 : batch (data.checkG 1).code 14 = true := by decide +kernel
theorem G1_15 : batch (data.checkG 1).code 15 = true := by decide +kernel

end RKPilot.Physical.Finite.Pack.Certificate
