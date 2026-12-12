module
public import RKPilot.Finite.TinyField

/-! Exact identification of the complex corrected endpoint with the selected real RK step, up to the last projected landing. -/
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

namespace Tiny
open Carry (central extended tip sharp origin)
open Trace (selected)

open Flight
attribute [local irreducible] Data.trial

variable {k : ℝ}
theorem short (h : k ∈ Ioc 0 splitStep) : k ∈ stepRange :=
  ⟨h.1,h.2.trans (by norm_num [splitStep])⟩

theorem disk (h : k ∈ Icc 0 splitStep) : ‖(k:ℂ)‖ ≤ 1/1000 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2.trans (by norm_num [splitStep])

namespace Anchor
variable (a : Anchor)

def xReal (k : ℝ) := (a.launch.X k).re
def zReal (k : ℝ) := (a.launch.Z k).re
def error (k : ℝ) := a.zReal k-track a.w a.y (a.xReal k)

def cost (k : ℝ) := selected a.y + shift a.q a.d a.t a.y k
def start (k : ℝ) := patched a.q a.d a.t a.y k a.w a.D
def landAt (k : ℝ) := actual a.w a.q a.d a.t a.y k (a.cost k) a.D (a.start k)

@[simp] theorem real_zero : a.xReal 0 = a.D ∧ a.zReal 0 = a.z := by
  simp only [xReal,zReal,Complex.ofReal_zero,Start.X_zero,Start.Z_zero,launch,Complex.ofReal_re,and_self]

theorem error_zero : a.error 0 = 0 := by
  rw [error,a.real_zero.1,a.real_zero.2,z,sub_self]

theorem agreed (h : k ∈ Ioc 0 splitStep) :
    a.launch.endpoint k = (((a.landAt k).1:ℂ),((a.landAt k).2:ℂ)) := by
  have i := Ioc_subset_Icc_self (short h)
  have j := domain a.w a.slice i (price_cap a.slice h) a.loc
    (patched_values a.w a.slice h (extended_sub a.loc))
  have l : a.price k = (a.cost k:ℂ) := by rw [price,addP_real,cost,Complex.ofReal_add]; rfl
  have m : a.launch.initial k = (a.start k:ℂ) := by
    change (a.z:ℂ) + addZ a.w a.q a.d a.t a.y k a.D = _
    rw [addZ_real,start,patched,Complex.ofReal_add]; rfl
  change run a.w a.q a.d a.t a.y k (a.price k) a.D (a.launch.initial k) = _
  rw [l,m]
  exact run_real j (small_D (extended_sub a.loc)) ((data a.middle (room_k i)).direction a.w)

theorem reading (h : k ∈ Ioc 0 splitStep) :
    a.launch.X k = ((a.landAt k).1:ℂ) ∧
      a.launch.Z k = (((a.landAt k).2-move a.w a.q a.d a.t a.y k (a.landAt k).1:ℝ):ℂ) := by
  have x : a.launch.X k = ((a.landAt k).1:ℂ) := congrArg Prod.fst (a.agreed h)
  have y : a.launch.Y k = ((a.landAt k).2:ℂ) := congrArg Prod.snd (a.agreed h)
  refine ⟨x,?_⟩
  rw [Start.Z,y,x,Complex.ofReal_sub]
  exact congrArg (fun v => ((a.landAt k).2:ℂ)-v) (addZ_real ..)

theorem read_error (h : k ∈ Ioc 0 splitStep) :
    a.error k = (a.landAt k).2 - patched a.q a.d a.t a.y k a.w (a.landAt k).1 := by
  rw [error,xReal,zReal,(a.reading h).1,(a.reading h).2,Complex.ofReal_re,Complex.ofReal_re,patched]
  ring

theorem real_image (h : k ∈ Icc 0 splitStep) :
    a.launch.X k = (a.xReal k:ℂ) ∧ a.launch.Z k = (a.zReal k:ℂ) ∧ a.xReal k ∈ extended := by
  rcases h.1.eq_or_lt with e|j
  · subst k
    rw [Complex.ofReal_zero,Start.X_zero,Start.Z_zero,a.real_zero.1,a.real_zero.2]
    exact ⟨rfl,rfl,extended_sub a.loc⟩
  have u : k ∈ Ioc 0 splitStep := ⟨j,h.2⟩
  have v := a.reading u
  simp only [xReal,zReal,v.1,v.2,Complex.ofReal_re,true_and]
  let m := Model.lifted a.slice.gain_mem a.slice.chain_mem a.slice.moment_mem a.slice.arg (short u)
  have b := (m.setup a.w).raw_progress (price_cap a.slice u)
    (Circle.Setup.wide (Carry.central_sub a.loc))
    (patched_values a.w a.slice u (extended_sub a.loc))
  have c : a.D-3/10^6 ≤ (a.landAt k).1 ∧ (a.landAt k).1 < a.D := ⟨b.2.2,b.2.1⟩
  exact ⟨by linarith only [a.loc.1,c.1],c.2.le.trans a.loc.2⟩

theorem real_bound (h : k ∈ Icc 0 splitStep) : a.zReal k ∈ lastBand := by
  have j := a.launch.Z_dist ((disk h).trans (by norm_num))
  change ‖a.launch.Z k-(a.z:ℂ)‖ ≤ _ at j
  rw [(a.real_image h).2.1,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le] at j
  constructor <;> linarith only [j.1,j.2,disk h,a.z_mem.1,a.z_mem.2]

end Anchor

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite
