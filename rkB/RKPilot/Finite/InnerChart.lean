module
public import RKPilot.Finite.PackGraph
public import Mathlib.Analysis.Complex.Basic

/-! Evaluation of the integer trial at independent complex table coordinates. The two slow and spatial variables remain formal. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

open Pack (Slot Key Form)
abbrev P := Poly ℂ
def small : Disk := ⟨1/160,23/10^7,by norm_num,by norm_num⟩
def mass := small.mass (K := ℂ)

structure Knobs where
  h : ℂ
  p : ℂ
  t : ℂ
  r : ℂ
  d : ℂ

namespace Knobs
variable (a : Knobs)

structure Allowed (a : Knobs) : Prop where
  step : ‖a.h‖ ≤ 1
  gain : ‖a.p‖ ≤ 3/10^9
  moment : ‖a.t‖ ≤ 2/10^9
  middle : ‖a.r‖ ≤ 2/10^11
  chain : ‖a.d‖ ≤ 6/10^18

def scalar (u : Slot) :=
  (1/16:ℂ)^u.1.1*a.p^u.1.2.1*a.t^u.1.2.2.1*a.r^u.1.2.2.2.1*a.d^u.1.2.2.2.2*
    (1/2:ℂ)^u.2.1*(a.h/12)^u.2.2

theorem scalar_add (u v : Slot) : a.scalar (u+v) = a.scalar u*a.scalar v := by
  simp only [scalar,Prod.fst_add,Prod.snd_add,pow_add]; ring
@[simp] theorem scalar_zero : a.scalar 0 = 1 := by simp [scalar]

def mon : Multiplicative Slot →* P where
  toFun i := single (i.toAdd.2.1,i.toAdd.1.1) (a.scalar i.toAdd)
  map_one' := by change single 0 (a.scalar 0) = _; rw [scalar_zero]; rfl
  map_mul' := by
    intro i j
    change single _ (a.scalar (i.toAdd+j.toAdd)) = _
    rw [a.scalar_add,single_mul_single]
    rfl

def read : Form →+* P := (AddMonoidAlgebra.lift ℤ P Slot a.mon).toRingHom

theorem read_cell (u : Slot) (z : ℤ) :
    a.read (single u z) = single (u.2.1,u.1.1) ((z:ℂ)*a.scalar u) := by
  change (AddMonoidAlgebra.lift ℤ P Slot a.mon) (single u z) = _
  rw [lift_single]
  change z • single (u.2.1,u.1.1) (a.scalar u) = _
  rw [smul_single,zsmul_eq_mul]

theorem read_x : a.read (single (0,1,0) 1) = C (1/2)*X := by
  simp [a.read_cell,C,X,single_mul_single,scalar]
theorem read_s : a.read (single (Pack.sKey,0,0) 1) = C (1/16)*S := by
  simp [a.read_cell,C,S,single_mul_single,scalar,Pack.sKey]
theorem read_h : a.read (single (0,0,1) 1) = C (a.h/12) := by
  simp [a.read_cell,C,scalar]; rfl
theorem read_p : a.read (single (Pack.pKey,0,0) 1) = C a.p := by
  simp [a.read_cell,C,scalar,Pack.pKey]; rfl
theorem read_t : a.read (single (Pack.tKey,0,0) 1) = C a.t := by
  simp [a.read_cell,C,scalar,Pack.tKey]; rfl
theorem read_r : a.read (single (Pack.rKey,0,0) 1) = C a.r := by
  simp [a.read_cell,C,scalar,Pack.rKey]; rfl
theorem read_rr : a.read (single (Pack.rrKey,0,0) 1) = C (a.r^2) := by
  simp [a.read_cell,C,scalar,Pack.rrKey]; rfl
theorem read_d : a.read (single (Pack.dKey,0,0) 1) = C a.d := by
  simp [a.read_cell,C,scalar,Pack.dKey]; rfl

end Knobs

end Inner

end
end RKPilot.Physical.Finite
