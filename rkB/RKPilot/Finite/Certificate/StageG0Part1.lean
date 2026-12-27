module
public import RKPilot.Finite.PackStageResidues

/-! A bounded portion of the exact stage residual check. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
theorem G0_1 : batch (data.checkG 0).code 1 = true :=
  Residues.batch_of_zeroOn (Residues.cachedG 0) (by decide +kernel)

end RKPilot.Physical.Finite.Pack.Certificate
