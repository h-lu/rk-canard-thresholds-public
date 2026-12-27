module
public import RKPilot.Finite.PackStageResidues

/-! A bounded portion of the exact stage residual check. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
theorem G2_0 : batch (data.checkG 2).code 0 = true :=
  Residues.batch_of_zeroOn (Residues.cachedG 2) (by decide +kernel)

end RKPilot.Physical.Finite.Pack.Certificate
