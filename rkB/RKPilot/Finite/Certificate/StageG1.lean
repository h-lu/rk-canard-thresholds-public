module
public import RKPilot.Finite.Certificate.StageG1Part0
public import RKPilot.Finite.Certificate.StageG1Part1
public import RKPilot.Finite.Certificate.StageG1Part2
public import RKPilot.Finite.Certificate.StageG1Part3
public import RKPilot.Finite.Certificate.StageG1Part4
public import RKPilot.Finite.Certificate.StageG1Part5
public import RKPilot.Finite.Certificate.StageG1Part6

/-! A bounded portion of the exact stage residual check. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
theorem clearG1 : test (data.checkG 1).code = true := by
  apply by_batch
  intro j
  fin_cases j
  · exact G1_0
  · exact G1_1
  · exact G1_2
  · exact G1_3
  · exact G1_4
  · exact G1_5
  · exact G1_6
  · exact G1_7
  · exact G1_8
  · exact G1_9
  · exact G1_10
  · exact G1_11
  · exact G1_12
  · exact G1_13
  · exact G1_14
  · exact G1_15

end RKPilot.Physical.Finite.Pack.Certificate
