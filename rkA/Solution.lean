module

public import RKPilot.GeneralTableau.DotMatchedTheoremA

@[expose] public section
/-- Frozen RK paper Theorem A. -/
theorem RKPilotRegistry.theorem_A : RKPilot.SmallStep.Statement := RKPilot.SmallStep.CompactFold.CommonGeometry.theorem_A
