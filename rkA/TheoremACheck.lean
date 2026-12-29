module

import Lean
import RKPilot.StatementA
import RKPilot.GeneralTableau.DotMatchedTheoremA

set_option warningAsError true
set_option autoImplicit false

/-- Check the original statement by ordinary imports, without redefining it. -/
theorem verifiedTheoremA : RKPilot.SmallStep.Statement :=
  RKPilot.SmallStep.CompactFold.CommonGeometry.theorem_A

open Lean in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for a in ← collectAxioms `verifiedTheoremA do
    unless allowed.contains a do
      throwError "Unexpected axiom in Theorem A: {a}"

#print axioms verifiedTheoremA
