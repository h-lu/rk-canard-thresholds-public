module
public import RKPilot.Finite.PackRowCache

/-!
Seven tables have enough entries to benefit from grouping terms by spatial
degree. Each witness is checked once on every admissible key. The equality
concerns only `input`. All polynomial and bound checks use the original data.
-/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Residues
open Certificate
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000

def rowsF0 := Tree.book (rk_group_rows dataF0)
def rowsF1 := Tree.book (rk_group_rows dataF1)
def rowsF2 := Tree.book (rk_group_rows dataF2)
def rowsU0 := Tree.book (rk_group_rows dataU0)
def rowsU1 := Tree.book (rk_group_rows dataU1)
def rowsU2 := Tree.book (rk_group_rows dataU2)
def rowsW := Tree.book (rk_group_rows dataW)

theorem rowsF0_eq : input bookF0 = input rowsF0 := sameRows_eq (by decide +kernel)
theorem rowsF1_eq : input bookF1 = input rowsF1 := sameRows_eq (by decide +kernel)
theorem rowsF2_eq : input bookF2 = input rowsF2 := sameRows_eq (by decide +kernel)
theorem rowsU0_eq : input bookU0 = input rowsU0 := sameRows_eq (by decide +kernel)
theorem rowsU1_eq : input bookU1 = input rowsU1 := sameRows_eq (by decide +kernel)
theorem rowsU2_eq : input bookU2 = input rowsU2 := sameRows_eq (by decide +kernel)
theorem rowsW_eq : input bookW = input rowsW := sameRows_eq (by decide +kernel)

def cache : Input := ⟨rowsW,bookB,⟨rowsF0,rowsF1,rowsF2⟩,⟨rowsU0,rowsU1,rowsU2⟩⟩

theorem fast_eq : data.F.map input = cache.F.map input := by
  simp only [data, cache, Triple.map, rowsF0_eq, rowsF1_eq, rowsF2_eq]

theorem normal_eq : data.U.map input = cache.U.map input := by
  simp only [data, cache, Triple.map, rowsU0_eq, rowsU1_eq, rowsU2_eq]

end
end RKPilot.Physical.Finite.Pack.Residues
