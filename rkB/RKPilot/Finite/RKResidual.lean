module
public import RKPilot.Finite.RKTestErrors

/-! A signed residual test for the true implicit step, without dividing by k. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

namespace Zone
variable {w : Wing} {T : Method} {η k : ℝ} (r : Zone w T η k)

def before := r.z-target η k r.U
def after := r.Znext-target η k (startU w r.Dnext)

theorem displacement : startU w r.Dnext-r.U = -w.sign*(η*k*r.Fi) := by
  unfold Dnext U startU
  ring

theorem sign_abs (w : Wing) : |w.sign| = 1 := by cases w <;> norm_num [Wing.sign]

namespace OnTest
variable {r}

theorem residual (h : r.OnTest) :
    |r.after - η*k*(r.B*r.main)| ≤ η*k*(20/10^6) := by
  have he := r.slow.1
  have hk := r.step.1
  have hz : 45/1000 ≤ r.z := lt_of_lt_of_le (by norm_num [box]) h.z_box.1 |>.le
  have bound : |startU w r.Dnext-r.U| ≤ η*k*(15/100) := by
    rw [r.displacement,abs_mul,abs_neg,sign_abs,one_mul,abs_mul,abs_of_nonneg (mul_nonneg he.le hk)]
    exact mul_le_mul_of_nonneg_left h.Fi_abs (mul_nonneg he.le hk)
  have d := target_linear h.close.U_near (h.close.next_U hz) r.slow r.step
    (bound.trans (by linarith [mul_le_mul_of_nonneg_left r.step.2 he.le]))
  have id : r.after-η*k*(r.B*r.main) =
      k*(r.value - η*(r.B*r.main-w.sign*r.Fi*leadingD r.U)) -
      (target η k (startU w r.Dnext)-target η k r.U-leadingD r.U*(startU w r.Dnext-r.U)) := by
    rw [r.displacement,after,Znext,h.eq]
    ring
  rw [id]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_nonneg hk]
  have a := mul_le_mul_of_nonneg_left h.expression_err hk
  have b := mul_le_mul_of_nonneg_left bound (show 0 ≤ 7*η by positivity)
  have c := mul_le_mul_of_nonneg_left r.slow.2.le (mul_nonneg he.le hk)
  linarith only [a,d,b,c,mul_nonneg he.le hk]

theorem residual_abs (h : r.OnTest) : |r.after| ≤ η*k*(6/10000) := by
  have b := h.close.B_box
  have j := sign_mem w
  have p := r.p_mem
  have q := h.close.P_box
  have f := h.close.f_box
  have a : r.B*r.main ∈ box (-5/10000) (5/10000) := by
    unfold main pCenter; flow_bound
  have e := mul_nonneg r.slow.1.le r.step.1
  have m : |r.B*r.main| ≤ 5/10000 := by
    rw [abs_le]
    norm_num [box,IntervalRat.mem_def] at a ⊢
    exact a
  have v := abs_sub_abs_le_abs_sub r.after (η*k*(r.B*r.main))
  rw [abs_mul (η*k),abs_of_nonneg e] at v
  linarith only [h.residual,v,e,mul_le_mul_of_nonneg_left m e]

theorem signed (h : r.OnTest) {σ : ℝ} (hs : |σ| = 1)
    (hside : 1/2000 ≤ σ*(w.sign*(r.p-pCenter))) :
    η*k*(7/10^5) ≤ σ*r.after := by
  have b := h.close.B_box
  have q := h.close.P_box
  have f := h.close.f_box
  have m : r.B*r.P*r.f ∈ box (20/100) 1 := by flow_bound
  norm_num [box,IntervalRat.mem_def] at m
  have v : 1/10000 ≤ σ*(r.B*r.main) := by
    unfold main
    linarith only [mul_le_mul hside m.1 (by norm_num) (le_trans (by norm_num) hside)]
  have g : |σ*(r.after-η*k*(r.B*r.main))| ≤ η*k*(20/10^6) := by
    rw [abs_mul,hs,one_mul]; exact h.residual
  have e := mul_nonneg r.slow.1.le r.step.1
  linarith only [e,(abs_le.mp g).1,mul_le_mul_of_nonneg_left v e]

end OnTest

end Zone

end RK
end
end RKPilot.Physical.Finite
