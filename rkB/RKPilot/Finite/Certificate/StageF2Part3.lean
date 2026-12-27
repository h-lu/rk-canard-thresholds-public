module
public import RKPilot.Finite.PackStageResidues

/-! A bounded portion of the exact stage residual check. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
theorem F2_3 : batch (data.checkF 2).code 3 = true :=
  Residues.batch_of_zeroOn (Residues.cachedF 2) (by decide +kernel)
theorem F2_4 : batch (data.checkF 2).code 4 = true :=
  Residues.batch_of_zeroOn (Residues.cachedF 2) (by decide +kernel)
theorem F2_5 : batch (data.checkF 2).code 5 = true :=
  Residues.batch_of_zeroOn (Residues.cachedF 2) (by decide +kernel)
theorem F2_6 : batch (data.checkF 2).code 6 = true :=
  Residues.batch_of_zeroOn (Residues.cachedF 2) (by decide +kernel)

end RKPilot.Physical.Finite.Pack.Certificate
