module
public import RKPilot.Finite.Certificate.StageG2Part0
public import RKPilot.Finite.Certificate.StageG2Part1
public import RKPilot.Finite.Certificate.StageG2Part2
public import RKPilot.Finite.Certificate.StageG2Part3
public import RKPilot.Finite.Certificate.StageG2Part4
public import RKPilot.Finite.Certificate.StageG2Part5
public import RKPilot.Finite.Certificate.StageG2Part6

/-! A bounded portion of the exact stage residual check. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
theorem clearG2 : test (data.checkG 2).code = true := by
  apply by_batch
  intro j
  fin_cases j
  · exact G2_0
  · exact G2_1
  · exact G2_2
  · exact G2_3
  · exact G2_4
  · exact G2_5
  · exact G2_6
  · exact G2_7
  · exact G2_8
  · exact G2_9
  · exact G2_10
  · exact G2_11
  · exact G2_12
  · exact G2_13
  · exact G2_14
  · exact G2_15

end RKPilot.Physical.Finite.Pack.Certificate
