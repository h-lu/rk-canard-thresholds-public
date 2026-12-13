module
public import RKPilot.Finite.PackBatch

/-! A bounded portion of the exact stage residual check. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
theorem G1_3 : batch (data.checkG 1).code 3 = true := by decide +kernel
theorem G1_4 : batch (data.checkG 1).code 4 = true := by decide +kernel
theorem G1_5 : batch (data.checkG 1).code 5 = true := by decide +kernel
theorem G1_6 : batch (data.checkG 1).code 6 = true := by decide +kernel

end RKPilot.Physical.Finite.Pack.Certificate
