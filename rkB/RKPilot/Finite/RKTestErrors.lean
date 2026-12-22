module
public import RKPilot.Finite.RKTestBounds

/-! Explicit comparison of the selected stage remainders to the first-order model, at every physical trial point. -/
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

namespace OnTest
variable {r}

theorem g_err (h : r.OnTest) (i : Index) :
    r.g i-r.refg i ∈ box (-45/10^8) (45/10^8) := by
  have a := r.tab.row_box h.H_box i
  have y := r.η_mem
  rw [r.g_eq,refg,mul_comm (absc w T i),add_sub_cancel_left]
  flow_bound

theorem q0_box (h : r.OnTest) (i : Index) : r.refQ i ∈ box (-25/100) (25/100) := by
  have a := r.tab.node_mem i
  have b := h.close.l_box
  have u := h.close.U_box
  have j := sign_mem w
  have t := r.k_mem
  unfold refQ refd Physical.b; flow_bound

theorem Q_err (h : r.OnTest) (i : Index) :
    r.Q i-r.refQ i ∈ box (-7/10^6) (7/10^6) := by
  have a := h.q0_box i
  have b := h.d_err i
  have d := h.d_box i
  have u := h.close.U_box
  have v := h.close.Ui_box i
  have j := sign_mem w
  have t := r.k_mem
  have y := r.η_mem
  have eq : r.Q i-r.refQ i =
      -w.sign*k*Physical.b*(r.d i-r.refd i)/((Physical.b+r.Ui i)*(Physical.b+r.U)) +
      r.refQ i*w.sign*η*k*r.d i/(Physical.b+r.Ui i) := by
    have g : 0 < Physical.b+r.Ui i := add_pos (by norm_num [Physical.b])
      (lt_of_lt_of_le (by norm_num [box]) v.1)
    have m := r.denom
    unfold Q refQ
    field_simp
    unfold Ui
    ring
  rw [eq]; unfold Physical.b; flow_bound

theorem Z_err (h : r.OnTest) (i : Index) :
    r.Zi i-r.h ∈ box (-4/10^6) (4/10^6) := by
  have a := h.d_err i
  have g := h.g_err i
  have b := h.d_box i
  have z := h.z_err
  have t := r.k_mem
  have y := r.η_mem
  have d := h.close.D_box
  have eq : r.Zi i-r.h = (r.z-r.h) + k*(r.g i-r.refg i)
      - 2*r.D*k*(r.d i-r.refd i) + η*k*k*r.d i*r.d i := by
    unfold Zi refg refd; ring
  rw [eq]; flow_bound

theorem H_err (h : r.OnTest) (i : Index) :
    r.H i-r.refH i ∈ box (-(5/10^6)) (5/10^6) := by
  have a := h.Q_err i
  have b := h.g_err i
  have v := h.close.f_box
  have c := h.Q_box i
  have u := h.close.Pi_box i
  have l := h.close.P_box
  have d := h.z_err
  have z := h.z_box
  have g := h.g_box i
  have t := r.k_mem
  have y := r.η_mem
  have p := r.p_mem
  have j := sign_mem w
  have eq : r.H i-r.refH i = w.sign*(
      (27/20*(r.Q i-r.refQ i)+r.p*η*r.Q i)*r.f +
      η*(27/20*r.Q i+r.p*r.Pi i)*(r.z+k*r.g i) +
      (27/20*r.P-m)*((r.z-r.h)+k*(r.g i-r.refg i))) := by
    rw [r.refH_eq,H,tilt0,Zone.a,chartAttack]
    linear_combination w.sign*(r.p*r.f+27/20*(r.z+k*r.g i))*r.Q_eq i
  rw [eq]; unfold m; flow_bound

theorem R_err (h : r.OnTest) (i : Index) :
    r.R i-r.refR i ∈ box (-20/10^6) (20/10^6) := by
  have a := h.Q_err i
  have b := h.q0_box i
  have z := h.Zi_box i
  have e := h.Z_err i
  have d := h.d_box i
  have v := h.d_err i
  have f := h.close.l_box
  have l := r.tab.node_mem i
  have t := r.k_mem
  have p := h.close.P_box
  have g := r.tab.row_box (x := fun j => r.H j-r.refH j) h.H_err i
  rw [row_sub] at g
  have m : r.refd i ∈ box (-148/1000) (148/1000) := by unfold refd; flow_bound
  have eq : r.R i-r.refR i = (r.Q i-r.refQ i)*r.Zi i + r.refQ i*(r.Zi i-r.h) +
      r.P*(k*(row w T r.H i-row w T r.refH i)+k*k*(r.d i+r.refd i)*(r.d i-r.refd i)) := by
    unfold R refR; ring
  rw [eq]; flow_bound

theorem remF_err (h : r.OnTest) (i : Index) :
    r.remF i-r.refF i ∈ box (-(44/10^6)) (44/10^6) := by
  let E := fun i => r.remF i-r.refF i
  have m (j) : |E j + r.s * row w T E j| ≤ 22/10^6 := by
    have a := h.R_err j
    have c : absc w T j*absc w T j-2*row w T (absc w T) j-1/24 ∈ box
        (-1/10^5) (1/10^5) := by
      have e := abs_le.mp (r.tab.stage_moment j)
      norm_num [box,IntervalRat.mem_def] at e ⊢
      exact e
    have t := r.k_mem
    have p := h.close.P_box
    have l := h.close.l_box
    have eq : E j + r.s*row w T E j = (r.R j-r.refR j) +
        k*k*r.P*r.l*r.l*(absc w T j*absc w T j-2*row w T (absc w T) j-1/24) := by
      unfold E
      rw [row_sub]
      linear_combination r.remF_eq j + r.refF_eq j
    have b : E j + r.s*row w T E j ∈ box (-22/10^6) (22/10^6) := by rw [eq]; flow_bound
    norm_num [box,IntervalRat.mem_def] at b ⊢
    exact abs_le.mpr b
  have u := r.tab.inverse_est r.s_mem (by norm_num) m
  have f := abs_le.mp ((vec_abs E i).trans u)
  unfold E at f
  norm_num [box,IntervalRat.mem_def] at f ⊢
  exact f

theorem expression (h : r.OnTest) :
    r.value = η * (r.B*r.main - w.sign*r.l*leadingD r.U +
      (avg T (fun i => r.H i-r.refH i) - 2*r.D*avg T (fun i => r.remF i-r.refF i) +
       k*(r.Fi+r.l)*(r.Fi-r.l))) := by
  have e : r.z-r.h = η*RK.coef k r.U := by rw [h.eq,target,Zone.h,add_sub_cancel_left]
  rw [r.value_eq,e,remZ,avg_sub,avg_sub]
  linear_combination η*r.cancellation

theorem Fi_abs (h : r.OnTest) : |r.Fi| ≤ 15/100 := by
  have a := h.Fi_err
  have b := h.close.l_box
  have m : r.Fi ∈ box (-15/100) (15/100) := by
    rw [← sub_add_cancel r.Fi r.l]; flow_bound
  norm_num [box,IntervalRat.mem_def] at m ⊢
  exact abs_le.mpr m

theorem expression_err (h : r.OnTest) :
    |r.value - η*(r.B*r.main-w.sign*r.Fi*leadingD r.U)| ≤ η*(16/10^6) := by
  let e := avg T (fun i => r.H i-r.refH i) - 2*r.D*avg T (fun i => r.remF i-r.refF i) +
       k*(r.Fi+r.l)*(r.Fi-r.l) + w.sign*(r.Fi-r.l)*leadingD r.U
  have eq : r.value-η*(r.B*r.main-w.sign*r.Fi*leadingD r.U) = η*e := by
    rw [h.expression]; unfold e; ring
  have a := r.tab.avg_box (x := fun i => r.H i-r.refH i) h.H_err
  have b := r.tab.avg_box (x := fun i => r.remF i-r.refF i) h.remF_err
  have t := r.k_mem
  have j := sign_mem w
  have d := h.close.D_box
  have f := h.Fi_err
  have i : r.Fi ∈ box (-15/100) (15/100) := by
    have m := abs_le.mp h.Fi_abs
    norm_num [box,IntervalRat.mem_def] at m ⊢; exact m
  have l := h.close.l_box
  have g := near_leadD h.close.U_near
  have u : e ∈ box (-16/10^6) (16/10^6) := by unfold e; flow_bound
  rw [eq,abs_mul,abs_of_pos r.slow.1]
  apply mul_le_mul_of_nonneg_left _ r.slow.1.le
  norm_num [box,IntervalRat.mem_def] at u ⊢; exact abs_le.mpr u

end OnTest

end Zone

end RK
end
end RKPilot.Physical.Finite
