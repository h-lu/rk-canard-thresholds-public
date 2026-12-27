module
public import RKPilot.Finite.InnerCompare
public import RKPilot.Finite.SeriesQuadratic

/-! The low attack coefficient list, with an exact split for the signed polynomial and two checks on the remaining absolute sums. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

namespace Focus
open Pack (Book Key)
open Pack.Certificate

abbrev Cell := Key × ℕ
def cells : List Cell := Pack.keys.flatMap fun i => (bookB i).map (Prod.mk i)

def chosen : List Cell := [
  ((2,0,0,0,1),56623106), ((3,0,0,0,1),6370099202), ((3,0,0,1,0),68174217219),
  ((3,0,1,0,0),905969669), ((3,0,1,0,0),2831155203), ((3,1,0,0,0),3170893827),
  ((4,0,0,0,0),1358955526), ((4,0,0,0,0),2434794500), ((4,0,0,0,1),1004352307202),
  ((4,0,0,1,0),15222328786947), ((4,0,1,0,0),9059696645), ((4,0,1,0,0),660074397699),
  ((4,1,0,0,0),708015292419), ((5,0,0,0,0),76780930054), ((5,0,0,0,0),1235657688068),
  ((5,0,0,1,0),3622249552674819), ((5,0,1,0,0),162661757091843),
  ((5,1,0,0,0),168476723380227), ((6,0,0,0,0),461634039448580)]

def dynamic (c : Cell) := Book.degH c.2 != 0
def rest := (cells.filter dynamic).filter fun c => !chosen.contains c
def leading (c : Cell) := c.1.1 == 1
def other := cells.filter fun c => !(leading c)
def quota : ℕ := 10^48

def num (c : Cell) : ℕ :=
  let i := c.1
  Book.mag c.2*23^i.1*3^i.2.1*2^i.2.2.1*2^i.2.2.2.1*6^i.2.2.2.2

def den (c : Cell) (m l : ℕ) : ℕ :=
  let i := c.1
  160000000^i.1 * (10^9)^i.2.1 * (10^9)^i.2.2.1 * (10^11)^i.2.2.2.1 *
    (10^18)^i.2.2.2.2 * 12^Book.degH c.2 * m^(Book.degH c.2-l)

def charge (m l : ℕ) (c : Cell) := quota*num c / den c m l + 1
def bill (m l : ℕ) (s : List Cell) := (s.map (charge m l)).sum

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem spatial : (cells.all fun c => Book.degX c.2 == 0) = true := by decide +kernel
theorem starts : cells.filter leading = [((1,0,0,0,0),12288)] := by decide +kernel
theorem selection : (cells.filter dynamic).filter chosen.contains = chosen := by decide +kernel
theorem square : ((cells.filter dynamic).all fun c => 2 ≤ Book.degH c.2) = true := by decide +kernel
theorem basic : bill 1 0 other ≤ 9*10^36 := by decide +kernel
theorem tight : bill 8 2 rest ≤ 3*10^8 := by decide +kernel
theorem full : bill 1 2 rest ≤ 8*10^12 := by decide +kernel

end Focus

end Inner

end
end RKPilot.Physical.Finite
