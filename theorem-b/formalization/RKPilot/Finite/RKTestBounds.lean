module
public import RKPilot.Finite.RKModel

/-! Sharper bounds on the final arc and on the trial curve. -/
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

variable {r}

theorem Close.U_near (h : r.Close) : r.U ∈ nearU :=
  start_near w ⟨le_trans (by norm_num) r.loc.1,h⟩
theorem Close.D_box (h : r.Close) : r.D ∈ box 0 (1/20) := by
  norm_num [box,IntervalRat.mem_def]; exact ⟨r.loc.1,h⟩
theorem Close.U_box (h : r.Close) : r.U ∈ box (35/100) (45/100) := near_rat h.U_near
theorem Close.f_box (h : r.Close) : r.f ∈ box (357/1000) (36/100) := near_prey h.U_near
theorem Close.P_box (h : r.Close) : r.P ∈ box (636/1000) (693/1000) := near_P h.U_near
theorem Close.l_box (h : r.Close) : r.l ∈ box (123/1000) (147/1000) := near_shape h.U_near
theorem Close.h_box (h : r.Close) : r.h ∈ box (178/1000) (232/1000) := near_lead h.U_near
theorem Close.coef_box (h : r.Close) : RK.coef k r.U ∈ box (-6/1000) (67/100) :=
  near_coef h.U_near r.step
theorem Close.target_box (h : r.Close) : target η k r.U ∈ box (17/100) (24/100) :=
  near_target h.U_near r.slow r.step

theorem Close.Ui_box (h : r.Close) (i : Index) : r.Ui i ∈ box (349/1000) (451/1000) := by
  have u := h.U_box
  have d := r.d_mem i
  have j := sign_mem w
  have y := r.η_mem
  have t := r.k_mem
  unfold Ui; flow_bound
theorem Close.Pi_box (h : r.Close) (i : Index) : r.Pi i ∈ box (635/1000) (694/1000) := by
  have u := h.Ui_box i
  unfold Pi
  rw [response_eq (lt_of_lt_of_le (by norm_num [box]) u.1)]
  unfold b; flow_bound

theorem Close.B_box (h : r.Close) : r.B ∈ box (9/10) 1 := by
  have d := h.D_box
  have p := h.P_box
  have t := r.k_mem
  have a : r.s ∈ box 0 (174/1000) := by unfold s; flow_bound
  have g := r.tab.beta_mem r.s_mem
  norm_num [box,IntervalRat.mem_def] at a ⊢
  exact ⟨by unfold B; linarith [g.1,a.2],g.2⟩

theorem Close.next_U (h : r.Close) (hz : 45/1000 ≤ r.z) : startU w r.Dnext ∈ nearU := by
  have f := r.Fi_mem
  have k' := r.k_mem
  have e := r.η_mem
  have u : η*k*r.Fi ∈ box (-1/10^7) (3/10^6) := by flow_bound
  norm_num [box,IntervalRat.mem_def] at u
  have v := r.Fi_pos hz
  have d := mul_nonneg (mul_nonneg r.slow.1.le r.step.1)
    (show 0 ≤ r.Fi by linarith only [v])
  apply start_near
  unfold Dnext
  exact ⟨by linarith [r.loc.1,u.2],(sub_le_self _ d).trans h⟩

namespace OnTest

theorem z_box (h : r.OnTest) : r.z ∈ box (17/100) (24/100) :=
  h.eq.symm ▸ h.close.target_box
theorem z_err (h : r.OnTest) : r.z-r.h ∈ box (-14/10^7) (14/10^7) := by
  have a := h.close.coef_box
  have e := r.η_mem
  rw [h.eq,target,Zone.h,add_sub_cancel_left]
  flow_bound

theorem g_box (h : r.OnTest) (i : Index) : r.g i ∈ box (-15/1000) (15/1000) := by
  have d := h.close.D_box
  have l := h.close.l_box
  have c := r.tab.node_mem i
  have a := r.tab.row_box r.H_mem i
  have e := r.η_mem
  rw [r.g_eq]; flow_bound

theorem F0_err (h : r.OnTest) (i : Index) :
    r.F0 i-r.l ∈ box (-(11/10^7)) (11/10^7) := by
  have e := h.z_err
  have c := r.C_mem i
  have p := h.close.P_box
  rw [F0,add_sub_cancel_left,← r.hP,← mul_sub]
  flow_bound

theorem F_sub (r : Zone w T η k) (i : Index) :
    r.F i-r.l = r.F0 i-r.l+η*r.remF i := by
  rw [remF,mul_div_cancel₀ _ r.slow.1.ne']; ring

theorem d_sub (r : Zone w T η k) (i : Index) :
    r.d i-r.refd i = row w T (fun j => r.F j-r.l) i := by
  have g : row w T (fun _ => r.l) i = absc w T i*r.l := by
    simp only [row,sumRow,absc,Pi.one_apply,mul_one,Finset.sum_mul]
  rw [row_sub,g]; rfl

theorem d_box (h : r.OnTest) (i : Index) : r.d i ∈ box (-148/1000) (148/1000) := by
  have e (j) : r.F j-r.l ∈ box (-(22/10^6)) (22/10^6) := by
    have a := h.F0_err j
    have b := r.remF_mem j
    have y := r.η_mem
    rw [F_sub]; flow_bound
  have d := r.tab.row_box (x := fun j => r.F j-r.l) e i
  rw [← d_sub] at d
  have n := r.tab.node_mem i
  have l := h.close.l_box
  have f : r.refd i ∈ box (-1472/10000) (1472/10000) := by unfold refd; flow_bound
  rw [← sub_add_cancel (r.d i) (r.refd i)]
  flow_bound

theorem Q_box (h : r.OnTest) (i : Index) : r.Q i ∈ box (-25/100) (25/100) := by
  have d := h.d_box i
  have u := h.close.U_box
  have v := h.close.Ui_box i
  have j := sign_mem w
  have t := r.k_mem
  unfold Q b; flow_bound

theorem Zi_box (h : r.OnTest) (i : Index) : r.Zi i ∈ box (-32/100) (32/100) := by
  have d := h.d_box i
  have g := h.g_box i
  have z := h.z_box
  have a := h.close.D_box
  have e := r.η_mem
  have t := r.k_mem
  unfold Zi; flow_bound

theorem H_box (h : r.OnTest) (i : Index) : r.H i ∈ box (-(22/100)) (22/100) := by
  have d := h.Q_box i
  have g := h.g_box i
  have z := h.z_box
  have t := r.k_mem
  have j := sign_mem w
  have p := r.p_mem
  have a := r.a_mem
  have u := h.close.Pi_box i
  have v := h.close.f_box
  unfold H m; flow_bound

theorem R_box (h : r.OnTest) (i : Index) : r.R i ∈ box (-57/100) (57/100) := by
  have d := h.Q_box i
  have g := r.tab.row_box h.H_box i
  have z := h.Zi_box i
  have t := r.k_mem
  have u := h.close.P_box
  have a := h.d_box i
  unfold R; flow_bound

theorem remF_box (h : r.OnTest) (i : Index) : r.remF i ∈ box (-115/100) (115/100) := by
  have a := r.tab.inverse_est (x := r.remF) (M := 57/100) r.s_mem (by norm_num)
    (fun j => by
      rw [r.remF_eq,abs_le]
      have g := h.R_box j
      norm_num [box,IntervalRat.mem_def] at g; exact g)
  norm_num [box,IntervalRat.mem_def]
  exact abs_le.mp ((vec_abs r.remF i).trans (a.trans (by norm_num)))

theorem F_err (h : r.OnTest) (i : Index) :
    r.F i - r.l ∈ box (-(35/10^7)) (35/10^7) := by
  have a := h.F0_err i
  have b := h.remF_box i
  have e := r.η_mem
  rw [F_sub]; flow_bound

theorem d_err (h : r.OnTest) (i : Index) :
    r.d i - r.refd i ∈ box (-36/10^7) (36/10^7) := by
  have a := r.tab.row_box (x := fun j => r.F j-r.l) h.F_err i
  rw [d_sub]; flow_bound

theorem Fi_err (h : r.OnTest) : r.Fi-r.l ∈ box (-(35/10^7)) (35/10^7) := by
  have a := r.tab.avg_box (x := fun j => r.F j-r.l) h.F_err
  rw [avg_sub,r.tab.avg_const] at a; exact a

end OnTest

end Zone

end RK
end
end RKPilot.Physical.Finite
