module
public import RKPilot.Finite.PackBatch

/-! A bounded portion of the exact stage residual check. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
theorem G2_9 : batch (data.checkG 2).code 9 = true := by decide +kernel
theorem G2_10 : batch (data.checkG 2).code 10 = true := by decide +kernel
theorem G2_11 : batch (data.checkG 2).code 11 = true := by decide +kernel
theorem G2_12 : batch (data.checkG 2).code 12 = true := by decide +kernel
theorem G2_13 : batch (data.checkG 2).code 13 = true := by decide +kernel
theorem G2_14 : batch (data.checkG 2).code 14 = true := by decide +kernel
theorem G2_15 : batch (data.checkG 2).code 15 = true := by decide +kernel

end RKPilot.Physical.Finite.Pack.Certificate
