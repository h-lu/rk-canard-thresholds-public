module
public import RKPilot.Finite.CarryBracket

/-! Uniform local error after the change from affine physical heights to graph coordinates. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Carry
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff
variable {w : Wing} {T : Method} {η k D d f p z : ℝ}

open Trace
variable {X Y : Plane} {V : Plane → Plane}


open Trace.Field Circle
variable {x y : ℝ} {Z g : ℝ → ℝ} {r : Setup}

def Two (r : Setup) := ∃ δ, Moments (orient r.T r.w) δ

theorem lifted_two {q d t y : ℝ} (m : Model (lift q d t) y k) (w : Wing) :
    Two (m.setup w) := ⟨δ₀*d,moments w q d t⟩

theorem discrete_dist (r : Setup) (hp : p ∈ pBox) (hx : x ∈ rawArc) (hz : z ∈ tube) :
    (r.discrete p (x,z)).1 ∈ driftArc x := by
  let a := r.data hp hx hz
  have i := a.Fi_pos (by change 45/1000 ≤ z; linarith only [hz.1])
  have u : a.Fi ∈ box (-11/1000) (44/100) := a.Fi_mem
  norm_num [box,IntervalRat.mem_def] at u
  change x+r.k*(r.η*a.Fi/width) ∈ driftArc x
  have j := r.epos
  have k := r.kpos
  have n : 0 ≤ a.Fi := le_trans (by norm_num) i
  have g := mul_le_mul r.step.2 (mul_le_mul r.slow.2 u.2 n (by norm_num))
    (mul_nonneg j.le n) (by norm_num)
  rw [← mul_div_assoc]
  constructor
  · unfold width; exact le_add_of_nonneg_right (by positivity)
  unfold width
  linarith only [g]

theorem affine_estimate (m : Two r) (hp : p ∈ pBox) (hx : x ∈ rawArc)
    (h : Ride r.w r.η p r.k x Z g) :
    let Y := r.discrete p (x,Z x)
    ‖point r.η (sourceU r.w Y.1) Y.2 -
      point r.η (sourceU r.w (g r.k)) (Z (g r.k))‖ ≤ 3*10^6*r.k^3 := by
  have hz := h.z (left_mem_Icc.mpr (by linarith))
  let a := r.data hp hx hz
  obtain ⟨δ,b⟩ := m
  have e := (exact_short a r.slow b).compare (h.physical r.slow r.step)
    (by rw [h.start,source_eq]; rfl) (h.physical_site r.slow)
  rw [true_end] at e
  dsimp only
  rw [source_eq r.w (r.discrete p (x,Z x)).1,(r.data_next hp hx hz).1,(r.data_next hp hx hz).2]
  exact e

theorem restore (he : η ∈ slowBox) (w : Wing) {x y z v : ℝ}
    (hx : x ∈ across) (hy : y ∈ across) {B : ℝ}
    (e : ‖point η (sourceU w x) z - point η (sourceU w y) v‖ ≤ B) :
    |x-y| ≤ 3*B ∧ |z-v| ≤ 10^7*B := by
  have n := (norm_nonneg _).trans e
  rw [Prod.norm_def,max_le_iff] at e
  simp only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,point] at e
  have d := Higher.U_range w hx
  have f := Higher.U_range w hy
  have a : |2*u-sourceU w x-sourceU w y| ≤ 1 := by
    have j : 2*u-sourceU w x-sourceU w y ∈ box (-1) 1 := by unfold u; flow_bound
    norm_num [box,IntervalRat.mem_def] at j
    rw [abs_le]; constructor <;> linarith only [j.1,j.2]
  have b : |prey (sourceU w x)-prey (sourceU w y)| ≤ B := by
    rw [show prey (sourceU w x)-prey (sourceU w y) =
      (sourceU w x-sourceU w y)*(2*u-sourceU w x-sourceU w y) by rw [prey_eq,prey_eq]; ring,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) a).trans e.1
  constructor
  · have t : sourceU w x - sourceU w y = -w.sign*width*(x-y) := by unfold sourceU; ring
    have l := e.1
    rw [t,abs_mul,abs_mul,abs_of_pos (show 0 < width by norm_num [width])] at l
    cases w <;> norm_num [Wing.sign,width] at l <;> linarith only [l,n]
  have j : |η*(z-v)| ≤ 2*B := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp b).1,(abs_le.mp b).2,(abs_le.mp e.2).1,(abs_le.mp e.2).2]
  rw [abs_mul,abs_of_pos (slow_pos he)] at j
  linarith only [j,n,mul_le_mul_of_nonneg_right he.1 (abs_nonneg (z-v))]

theorem local_cubic (m : Two r) (hp : p ∈ pBox) (hx : x ∈ rawArc)
    (h : Ride r.w r.η p r.k x Z g) :
    let Y := r.discrete p (x,Z x)
    |Y.1-g r.k| ≤ 10^7*r.k^3 ∧ |Y.2-Z (g r.k)| ≤ 10^14*r.k^3 := by
  have hz := h.z (left_mem_Icc.mpr (by linarith))
  have v := restore r.slow r.w (h.region (discrete_dist r hp hx hz))
    (h.region (h.travel (right_mem_Icc.mpr r.kpos.le))) (affine_estimate m hp hx h)
  dsimp only
  constructor <;> linarith only [v.1,v.2,pow_pos r.kpos 3]

end Carry

end
end RKPilot.Physical.Finite
