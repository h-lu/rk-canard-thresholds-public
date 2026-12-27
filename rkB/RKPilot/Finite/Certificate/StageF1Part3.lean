module
public import RKPilot.Finite.PackStageResidues

/-! A bounded portion of the exact stage residual check. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
theorem F1_3 : batch (data.checkF 1).code 3 = true :=
  Residues.batch_of_zeroOn (Residues.cachedF 1) (by decide +kernel)
theorem F1_4 : batch (data.checkF 1).code 4 = true :=
  Residues.batch_of_zeroOn (Residues.cachedF 1) (by decide +kernel)
theorem F1_5 : batch (data.checkF 1).code 5 = true :=
  Residues.batch_of_zeroOn (Residues.cachedF 1) (by decide +kernel)
theorem F1_6 : batch (data.checkF 1).code 6 = true :=
  Residues.batch_of_zeroOn (Residues.cachedF 1) (by decide +kernel)

end RKPilot.Physical.Finite.Pack.Certificate
