module
public import RKPilot.Finite.Certificate.GraphPart0
public import RKPilot.Finite.Certificate.GraphPart1
public import RKPilot.Finite.Certificate.GraphPart2
public import RKPilot.Finite.Certificate.GraphPart3
public import RKPilot.Finite.Certificate.GraphPart4
public import RKPilot.Finite.Certificate.GraphPart5
public import RKPilot.Finite.Certificate.GraphPart6
public import RKPilot.Finite.Certificate.GraphPart7
public import RKPilot.Finite.Certificate.GraphPart8
public import RKPilot.Finite.Certificate.GraphPart9
public import RKPilot.Finite.Certificate.GraphPart10
public import RKPilot.Finite.Certificate.GraphPart11
public import RKPilot.Finite.Certificate.GraphPart12
public import RKPilot.Finite.Certificate.GraphPart13
public import RKPilot.Finite.Certificate.GraphPart14
public import RKPilot.Finite.Certificate.GraphPart15
public import RKPilot.Finite.Certificate.GraphPart16
public import RKPilot.Finite.Certificate.GraphPart17
public import RKPilot.Finite.Certificate.GraphPart18
public import RKPilot.Finite.Certificate.GraphPart19
public import RKPilot.Finite.Certificate.GraphPart20
public import RKPilot.Finite.Certificate.GraphPart21
public import RKPilot.Finite.Certificate.GraphPart22
public import RKPilot.Finite.Certificate.GraphPart23
public import RKPilot.Finite.Certificate.GraphPart24
public import RKPilot.Finite.Certificate.GraphPart25
public import RKPilot.Finite.Certificate.GraphPart26
public import RKPilot.Finite.Certificate.GraphPart27
public import RKPilot.Finite.Certificate.GraphPart28
public import RKPilot.Finite.Certificate.GraphPart29
public import RKPilot.Finite.Certificate.GraphPart30
public import RKPilot.Finite.Certificate.GraphPart31

/-! Exact check of the translated polynomial, split into disjoint coefficient sets. -/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Certificate
set_option maxRecDepth 32000
set_option maxHeartbeats 50000000

theorem clearW : test data.checkW.code = true := by
  apply by_graph
  intro j
  fin_cases j
  · exact W_0
  · exact W_1
  · exact W_2
  · exact W_3
  · exact W_4
  · exact W_5
  · exact W_6
  · exact W_7
  · exact W_8
  · exact W_9
  · exact W_10
  · exact W_11
  · exact W_12
  · exact W_13
  · exact W_14
  · exact W_15
  · exact W_16
  · exact W_17
  · exact W_18
  · exact W_19
  · exact W_20
  · exact W_21
  · exact W_22
  · exact W_23
  · exact W_24
  · exact W_25
  · exact W_26
  · exact W_27
  · exact W_28
  · exact W_29
  · exact W_30
  · exact W_31

end RKPilot.Physical.Finite.Pack.Certificate
