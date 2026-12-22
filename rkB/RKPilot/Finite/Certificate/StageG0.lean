module
public import RKPilot.Finite.Certificate.StageG0Part0
public import RKPilot.Finite.Certificate.StageG0Part1
public import RKPilot.Finite.Certificate.StageG0Part2
public import RKPilot.Finite.Certificate.StageG0Part3
public import RKPilot.Finite.Certificate.StageG0Part4
public import RKPilot.Finite.Certificate.StageG0Part5
public import RKPilot.Finite.Certificate.StageG0Part6

/-! A bounded portion of the exact stage residual check. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
theorem clearG0 : test (data.checkG 0).code = true := by
  apply by_batch
  intro j
  fin_cases j
  · exact G0_0
  · exact G0_1
  · exact G0_2
  · exact G0_3
  · exact G0_4
  · exact G0_5
  · exact G0_6
  · exact G0_7
  · exact G0_8
  · exact G0_9
  · exact G0_10
  · exact G0_11
  · exact G0_12
  · exact G0_13
  · exact G0_14
  · exact G0_15

end RKPilot.Physical.Finite.Pack.Certificate
