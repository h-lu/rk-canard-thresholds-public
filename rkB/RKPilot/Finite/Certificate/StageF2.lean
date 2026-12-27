module
public import RKPilot.Finite.Certificate.StageF2Part0
public import RKPilot.Finite.Certificate.StageF2Part1
public import RKPilot.Finite.Certificate.StageF2Part2
public import RKPilot.Finite.Certificate.StageF2Part3
public import RKPilot.Finite.Certificate.StageF2Part4
public import RKPilot.Finite.Certificate.StageF2Part5
public import RKPilot.Finite.Certificate.StageF2Part6

/-! A bounded portion of the exact stage residual check. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
theorem clearF2 : test (data.checkF 2).code = true := by
  apply by_batch
  intro j
  fin_cases j
  · exact F2_0
  · exact F2_1
  · exact F2_2
  · exact F2_3
  · exact F2_4
  · exact F2_5
  · exact F2_6
  · exact F2_7
  · exact F2_8
  · exact F2_9
  · exact F2_10
  · exact F2_11
  · exact F2_12
  · exact F2_13
  · exact F2_14
  · exact F2_15

end RKPilot.Physical.Finite.Pack.Certificate
