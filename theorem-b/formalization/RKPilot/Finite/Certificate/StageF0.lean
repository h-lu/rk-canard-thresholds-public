module
public import RKPilot.Finite.Certificate.StageF0Part0
public import RKPilot.Finite.Certificate.StageF0Part1
public import RKPilot.Finite.Certificate.StageF0Part2
public import RKPilot.Finite.Certificate.StageF0Part3
public import RKPilot.Finite.Certificate.StageF0Part4
public import RKPilot.Finite.Certificate.StageF0Part5
public import RKPilot.Finite.Certificate.StageF0Part6

/-! A bounded portion of the exact stage residual check. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
theorem clearF0 : test (data.checkF 0).code = true := by
  apply by_batch
  intro j
  fin_cases j
  · exact F0_0
  · exact F0_1
  · exact F0_2
  · exact F0_3
  · exact F0_4
  · exact F0_5
  · exact F0_6
  · exact F0_7
  · exact F0_8
  · exact F0_9
  · exact F0_10
  · exact F0_11
  · exact F0_12
  · exact F0_13
  · exact F0_14
  · exact F0_15

end RKPilot.Physical.Finite.Pack.Certificate
