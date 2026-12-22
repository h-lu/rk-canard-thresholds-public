module
public import RKPilot.Finite.Certificate.StageF1Part0
public import RKPilot.Finite.Certificate.StageF1Part1
public import RKPilot.Finite.Certificate.StageF1Part2
public import RKPilot.Finite.Certificate.StageF1Part3
public import RKPilot.Finite.Certificate.StageF1Part4
public import RKPilot.Finite.Certificate.StageF1Part5
public import RKPilot.Finite.Certificate.StageF1Part6

/-! A bounded portion of the exact stage residual check. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
theorem clearF1 : test (data.checkF 1).code = true := by
  apply by_batch
  intro j
  fin_cases j
  · exact F1_0
  · exact F1_1
  · exact F1_2
  · exact F1_3
  · exact F1_4
  · exact F1_5
  · exact F1_6
  · exact F1_7
  · exact F1_8
  · exact F1_9
  · exact F1_10
  · exact F1_11
  · exact F1_12
  · exact F1_13
  · exact F1_14
  · exact F1_15

end RKPilot.Physical.Finite.Pack.Certificate
