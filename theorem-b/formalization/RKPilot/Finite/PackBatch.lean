module
public import RKPilot.Finite.PackData

/-! Partition the coefficient checks into slices to limit peak memory in the kernel. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

def bucket (i : Key) : Fin 16 :=
  let t := i.2.2.1
  let d := i.2.2.2.2
  ⟨(if d = 0 then t else if d = 1 then 7+t else if d = 2 then 12+t else 15) % 16,
      Nat.mod_lt _ (by decide)⟩

def batch (v : Code) (j : Fin 16) : Bool :=
  (keys.filter fun i => bucket i == j).all fun i => v i % modulus i == 0

theorem by_batch (v : Code) (h : ∀ j, batch v j = true) : test v = true := by
  apply List.all_eq_true.mpr
  intro i hi
  exact List.all_eq_true.mp (h (bucket i)) i (List.mem_filter.mpr ⟨hi,by simp⟩)

end Pack

end
end RKPilot.Physical.Finite
