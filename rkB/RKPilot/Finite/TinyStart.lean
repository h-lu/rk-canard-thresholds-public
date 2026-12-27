module
public import RKPilot.Finite.TinyPatch

/-! Step-dependent perturbations at an arbitrary complex starting point in a neighborhood of the matching trajectory. -/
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

structure Start where
  a : Anchor
  x : ℂ
  z : ℂ
  loc : ‖x‖ ≤ 3/100
  height : ‖z‖ ≤ 6/10

namespace Anchor
variable (a : Anchor)

theorem xcap : ‖(a.D:ℂ)‖ ≤ 24/1000 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a.loc.1]; exact a.loc.2

theorem zcap : ‖(a.z:ℂ)‖ ≤ 46/100 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (lt_of_lt_of_le (by norm_num) a.z_mem.1)]
  exact a.z_mem.2

theorem pcap : ‖(a.p:ℂ)‖ ≤ 3/10 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [a.p_mem.1,a.p_mem.2]

def launch : Start := ⟨a,a.D,a.z,a.xcap.trans (by norm_num),a.zcap.trans (by norm_num)⟩

def G (k x : ℂ) := graph a.w a.q a.d a.t a.y k x
def price (k : ℂ) := (a.p:ℂ)+addP a.q a.d a.t a.y k
def liftZ (k : ℂ) := addZ a.w a.q a.d a.t a.y k
def table (k : ℂ) := inward a.w (scheme a.q a.d a.t k)
def S := slow a.y
def B (k : ℂ) := Flight.price a.S (a.price k)

@[simp] theorem price_zero : a.price 0 = a.p := by simp [price]
@[simp] theorem liftZ_zero (x : ℂ) : a.liftZ 0 x = 0 := addZ_zero ..

theorem price_diff : Differentiable ℂ a.price :=
  (addP_diff a.middle).const_add _

theorem price_le {k : ℂ} (h : ‖k‖ ≤ 1/10) : ‖a.price k‖ ≤ 1 := by
  exact (norm_add_le ..).trans ((add_le_add a.pcap
    ((addP_le a.middle (h.trans (by norm_num))).trans
      (pow_le_pow_left₀ (norm_nonneg _) h 2))).trans (by norm_num))

theorem price_distance (k : ℂ) :
    ‖a.price k-ladder a.q a.d a.t a.y k‖ ≤ 3/10^189 := by
  rw [price,addP,add_sub_assoc,sub_right_comm]
  simp only [sub_self,zero_sub,← sub_eq_add_neg]
  rw [← Complex.ofReal_zero,ladder_real,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact flow_value a.slice
end Anchor

namespace Start
variable (s : Start) {k : ℂ}

def initial (k : ℂ) := s.z+s.a.liftZ k s.x
def pointAt (k : ℂ) := chart s.a.w s.x (s.initial k)
def stages (k : ℂ) := solve (s.a.table k) s.a.S (s.a.B k) (s.pointAt k)
def endpoint (k : ℂ) := run s.a.w s.a.q s.a.d s.a.t s.a.y k (s.a.price k) s.x (s.initial k)
def X (k : ℂ) := (s.endpoint k).1
def Y (k : ℂ) := (s.endpoint k).2
def Z (k : ℂ) := s.Y k-s.a.liftZ k (s.X k)
def gap (k : ℂ) := s.Y k-s.a.G k (s.X k)

@[simp] theorem initial_zero : s.initial 0 = s.z := by simp [initial]

theorem initial_diff : Differentiable ℂ s.initial :=
  (addZ_diff s.a.w _ _ _ _ _).const_add _

theorem initial_le (h : ‖k‖ ≤ 1/10) : ‖s.initial k‖ ≤ 7/10 := by
  have i := addZ_le s.a.w s.a.middle (h.trans (by norm_num)) (s.loc.trans (by norm_num))
  exact (norm_add_le ..).trans ((add_le_add s.height
    (i.trans (pow_le_pow_left₀ (norm_nonneg _) h 2))).trans (by norm_num))

theorem ready (h : ‖k‖ ≤ 1/10) :
    Ready s.a.q s.a.d s.a.t s.a.y k (s.a.price k) s.x (s.initial k) :=
  ⟨s.a.middle,h.trans (by norm_num),s.a.price_le h,s.loc,s.initial_le h⟩

theorem smooth (h : ‖k‖ ≤ 1/10) :
    Smooth (fun _ => s.a.q) (fun _ => s.a.d) s.a.t (fun _ => s.a.y) id s.a.price
      (fun _ => s.x) s.initial k :=
  ⟨s.ready h,differentiableAt_const _,differentiableAt_const _,differentiableAt_const _,
    differentiableAt_id,s.a.price_diff k,differentiableAt_const _,s.initial_diff k⟩

theorem endpoint_diff (h : ‖k‖ < 1/10) : DifferentiableAt ℂ s.endpoint k :=
  run_diff s.a.w ((continuousAt_id.norm.eventually (ge_mem_nhds h)).mono fun _ => s.smooth)

theorem stages_diff (h : ‖k‖ < 1/10) : DifferentiableAt ℂ s.stages k :=
  Arc.solve_diff ((continuousAt_id.norm.eventually (ge_mem_nhds h)).mono fun _ i =>
    (s.smooth i).arc s.a.w)

theorem fixed (h : ‖k‖ ≤ 1/10) :
    act (s.a.table k) s.a.S (s.a.B k) (s.pointAt k) (s.stages k) = s.stages k :=
  ((s.smooth h).arc s.a.w).room.fixed ((s.smooth h).arc s.a.w).table

theorem stages_le (h : ‖k‖ ≤ 1/10) : ‖s.stages k‖ ≤ 12 :=
  ((s.smooth h).arc s.a.w).room.bound ((s.smooth h).arc s.a.w).table

end Start

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite
