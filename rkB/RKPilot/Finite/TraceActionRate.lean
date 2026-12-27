module
public import RKPilot.Finite.TraceSigns

/-! The action density up to an absolute error. The finite geometric correction is kept as a polynomial identity. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Higher
open RKPilot.Enclosure LeanCert.Core
variable {U η p z x : ℝ} {w : Wing}

def main (w : Wing) (x : ℝ) := 2*width*distU x/leading (sourceU w x)
def res (w : Wing) (η p x : ℝ) :=
  let U := sourceU w x
  let z := joined w η p x
  width/(z*z) * (w.sign*p*prey U - 2*distU x*phi η U z*(2 + η*phi η U z/leading U))

theorem density (w : Wing) (m : Match η p) (h : x ∈ actionArc) :
    η*pathD w η p x = main w x + η*res w η p x := by
  have u := turn_positive w (turn_across (action_sub h))
  have f := f_range w (action_sub h)
  have k : 0 < prey (sourceU w x) := lt_of_lt_of_le (by norm_num [box]) f.1
  have g : 0 < leading (sourceU w x) := by unfold leading; positivity
  have e := slow_pos m.slow
  have z := last_height (join_high w m.slow m.param (action_sub h))
  have t : 9/20*distU x/sourceU w x*prey (sourceU w x) = 2*distU x*leading (sourceU w x) := by
    unfold leading; ring
  unfold pathD main res rawA tilt
  dsimp only
  rw [mul_assoc width,add_mul,t]
  unfold phi
  field_simp
  ring

theorem res_bound (w : Wing) (m : Match η p) (h : x ∈ actionArc) :
    res w η p x ∈ box (-70) 70 := by
  have u := action_sub h
  have a := z_bound w m h
  have b := phi_bound w m h
  have f := f_range w u
  have d := D_range u
  have g := (global_boxes w u).1
  have n := sign_mem w
  have i := slow_rat m.slow
  have k := p_rat m.param
  unfold res width
  dsimp only
  flow_bound

theorem main_mem (w : Wing) (h : x ∈ actionArc) : main w x ∈ box 0 (16/10) := by
  have d := D_range (action_sub h)
  have g := (global_boxes w (action_sub h)).1
  unfold main width
  flow_bound

theorem pathD_pos (w : Wing) (m : Match η p) (hx : x ∈ Icc riseStart inner) :
    0 < pathD w η p x := by
  have h : x ∈ actionArc := ⟨hx.1,hx.2.trans inner_lt.le⟩
  have e := slow_pos m.slow
  have d := res_bound w m h
  have g := (global_boxes w (action_sub h)).1
  norm_num [box,IntervalRat.mem_def] at d g
  have j : 1/50 < main w x := by
    rw [main,lt_div_iff₀ (by linarith [g.1])]
    have i := hx.2
    unfold inner at i
    unfold width distU
    unfold width
    linarith only [i,g.2]
  have a : 0 < η*pathD w η p x := by
    rw [density w m h]
    linarith only [mul_le_mul_of_nonneg_left d.1 e.le,m.slow.2,j]
  exact pos_of_mul_pos_right a e.le

abbrev baseSq : ℝ := 9/25
def ratioD (D : ℝ) := D*D/baseSq
def poly (s : ℝ) := 1+s*(1+s*(1+s*(1+s*(1+s))))
def partialRate (w : Wing) (D : ℝ) := 80/9 * (u+w.sign*D)*D/baseSq*poly (ratioD D)
def residualD (w : Wing) (η p x : ℝ) := η*pathD w η p x - width*partialRate w (distU x)

theorem prey_dist (w : Wing) (x : ℝ) :
    prey (sourceU w x) = baseSq-distU x*distU x := by
  rw [prey_eq,source_eq,add_sub_cancel_left,sq,mul_mul_mul_comm,sign_sq,one_mul]

theorem correction_poly (w : Wing) (hx : x ∈ actionArc) :
    width*partialRate w (distU x) = main w x * (1-ratioD (distU x)^6) := by
  have f := f_range w (action_sub hx)
  have n : 0 < prey (sourceU w x) := lt_of_lt_of_le (by norm_num [box]) f.1
  have u := turn_positive w (turn_across (action_sub hx))
  have e : (1-ratioD (distU x)^6) =
      prey (sourceU w x)/baseSq * poly (ratioD (distU x)) := by
    rw [prey_dist]
    unfold baseSq poly ratioD
    ring
  rw [e,partialRate,← source_eq]
  unfold main leading baseSq
  field_simp
  ring

theorem residualD_bound (w : Wing) (m : Match η p) (h : x ∈ actionArc) :
    |residualD w η p x| ≤ 1/5000 := by
  have a := res_bound w m h
  have b := main_mem w h
  have d := D_range (action_sub h)
  have r : ratioD (distU x) ∈ box 0 (14/100) := by unfold ratioD baseSq; flow_bound
  have e := slow_rat m.slow
  have k : residualD w η p x = η*res w η p x + main w x*ratioD (distU x)^6 := by
    rw [residualD,density w m h,correction_poly w h]
    ring
  have j : residualD w η p x ∈ box (-(1/5000)) (1/5000) := by
    rw [k,show ∀ z : ℝ, z^6=z*z*z*z*z*z by intro; ring]
    flow_bound
  norm_num [box,IntervalRat.mem_def] at j
  exact abs_le.mpr j

end Higher

end Trace

end
end RKPilot.Physical.Finite
