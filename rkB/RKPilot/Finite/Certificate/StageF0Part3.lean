module
public import RKPilot.Finite.PackStageResidues

/-! A bounded portion of the exact stage residual check. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
theorem F0_3 : batch (data.checkF 0).code 3 = true :=
  Residues.batch_of_zeroOn (Residues.cachedF 0) (by decide +kernel)
theorem F0_4 : batch (data.checkF 0).code 4 = true :=
  Residues.batch_of_zeroOn (Residues.cachedF 0) (by decide +kernel)
theorem F0_5 : batch (data.checkF 0).code 5 = true :=
  Residues.batch_of_zeroOn (Residues.cachedF 0) (by decide +kernel)
theorem F0_6 : batch (data.checkF 0).code 6 = true :=
  Residues.batch_of_zeroOn (Residues.cachedF 0) (by decide +kernel)

end RKPilot.Physical.Finite.Pack.Certificate
