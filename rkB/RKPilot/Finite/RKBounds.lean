module
public import RKPilot.Finite.RKLeading

/-! Uniform nonlinear remainders, obtained by two passes through the centered stage equations. -/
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

theorem g_mem (i : Index) : r.g i ∈ box (-101/1000) (101/1000) := by
  have e : ‖product ((orient T w).1 i) r.X‖ ≤ 3003/1000 :=
    r.dom.row r.dom.norm_solved.le i
  rw [r.prod,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at e
  norm_num [box,IntervalRat.mem_def]
  constructor <;> linarith [(abs_le.mp e.2).1,(abs_le.mp e.2).2]

theorem F0_mem (i : Index) : r.F0 i ∈ box (-1/100) (435/1000) := by
  have a := r.C_mem i
  have b := r.l_mem
  have p := r.P_mem
  have z := r.z_mem
  have c : r.P*r.z ∈ box 0 (411/1000) := by flow_bound
  norm_num [box,IntervalRat.mem_def,F0] at a b c ⊢
  rcases le_total (r.P*r.z) r.l with d|d
  · constructor
    · linarith only [mul_le_mul_of_nonpos_left a.2 (sub_nonpos.mpr d),b.2,c.1]
    · linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr d)
        (show 0 ≤ r.C i by linarith [a.1]),b.2]
  · constructor
    · linarith only [mul_nonneg (sub_nonneg.mpr d) (show 0 ≤ r.C i by linarith [a.1]),b.1]
    · linarith only [mul_le_mul_of_nonneg_left a.2 (sub_nonneg.mpr d),b.1,c.2]

private theorem coarse_d (i : Index) : r.d i ∈ box (-3003/1000) (3003/1000) :=
  (dot_mem (r.dom.row r.dom.norm_solved.le i)).1

private theorem coarse_Q (i : Index) : r.Q i ∈ box (-10) 10 := by
  have a := r.coarse_d i
  have b := r.U_mem
  have c := r.Ui_mem i
  have e := r.k_mem
  have h := sign_mem w
  unfold Q Physical.b
  flow_bound

private theorem coarse_H (i : Index) : r.H i ∈ box (-(525/100)) (525/100) := by
  have a := r.coarse_Q i
  have b := r.Pi_mem i
  have c := r.a_mem
  have d := r.p_mem
  have e := r.z_mem
  have l := r.f_mem
  have g := r.g_mem i
  have j := sign_mem w
  have t := r.k_mem
  unfold H m
  flow_bound

private theorem coarse_R (i : Index) : r.R i ∈ box (-100) 100 := by
  have a := r.coarse_Q i
  have c := r.coarse_d i
  have e := r.z_mem
  have g := r.g_mem i
  have t := r.k_mem
  have y := r.η_mem
  have p := r.P_mem
  have m := r.D_mem
  have b := r.tab.row_box r.coarse_H i
  unfold R Zi
  flow_bound

private theorem coarse_rem (i : Index) : r.remF i ∈ box (-200) 200 := by
  have e := r.tab.inverse_est (x := r.remF) (M := 100) r.s_mem (by norm_num)
    (fun j => by
      rw [r.remF_eq,abs_le]
      have g := r.coarse_R j
      norm_num [box,IntervalRat.mem_def] at g; exact g)
  norm_num [box,IntervalRat.mem_def]
  exact abs_le.mp ((vec_abs r.remF i).trans (e.trans (by norm_num)))

theorem F_mem (i : Index) : r.F i ∈ box (-11/1000) (44/100) := by
  have a := r.coarse_rem i
  have b := r.F0_mem i
  have c := r.η_mem
  have e : r.F i = r.F0 i + η*r.remF i := by
    rw [remF,mul_div_cancel₀ _ r.slow.1.ne']; ring
  rw [e]; flow_bound

theorem d_mem (i : Index) : r.d i ∈ box (-441/1000) (441/1000) := by
  have f (j) : r.F j ∈ box (-(44/100)) (44/100) := by
    have e := r.F_mem j; flow_bound
  have g := r.tab.row_box f i
  unfold d
  flow_bound

theorem Zi_mem (i : Index) : r.Zi i ∈ box (-13/10) (13/10) := by
  have a := r.z_mem
  have b := r.g_mem i
  have c := r.d_mem i
  have e := r.η_mem
  have t := r.k_mem
  have m := r.D_mem
  unfold Zi
  flow_bound

theorem Q_mem (i : Index) : r.Q i ∈ box (-15/10) (15/10) := by
  have a := r.d_mem i
  have b := r.U_mem
  have c := r.Ui_mem i
  have e := r.k_mem
  have h := sign_mem w
  unfold Q Physical.b
  flow_bound

theorem H_mem (i : Index) : r.H i ∈ box (-(11/10)) (11/10) := by
  have a := r.Q_mem i
  have b := r.Pi_mem i
  have c := r.a_mem
  have d := r.p_mem
  have e := r.z_mem
  have l := r.f_mem
  have g := r.g_mem i
  have j := sign_mem w
  have t := r.k_mem
  unfold H m
  flow_bound

theorem R_mem (i : Index) : r.R i ∈ box (-5) 5 := by
  have a := r.Q_mem i
  have c := r.d_mem i
  have t := r.k_mem
  have p := r.P_mem
  have z := r.Zi_mem i
  have b := r.tab.row_box r.H_mem i
  unfold R
  flow_bound

theorem remF_mem (i : Index) : r.remF i ∈ box (-10) 10 := by
  have e := r.tab.inverse_est (x := r.remF) (M := 5) r.s_mem (by norm_num)
    (fun j => by
      rw [r.remF_eq,abs_le]
      have g := r.R_mem j
      norm_num [box,IntervalRat.mem_def] at g; exact g)
  norm_num [box,IntervalRat.mem_def]
  exact abs_le.mp ((vec_abs r.remF i).trans (e.trans (by norm_num)))

theorem Fi_mem : r.Fi ∈ box (-11/1000) (44/100) := r.tab.avg_box r.F_mem

theorem remZ_mem : r.remZ ∈ box (-6) 6 := by
  have a := r.tab.avg_box r.H_mem
  have b := r.tab.avg_box r.remF_mem
  have c := r.Fi_mem
  have d := r.D_mem
  have t := r.k_mem
  unfold remZ
  flow_bound

theorem Fi_pos (h : 45/1000 ≤ r.z) : 2/100 ≤ r.Fi := by
  have g := r.tab.avg_box r.remF_mem
  have e := r.η_mem
  have l := r.l_mem
  have p := r.P_mem
  have b := r.B_mem
  have a : η*avg T r.remF ∈ box (-2/10^5) (2/10^5) := by flow_bound
  norm_num [box,IntervalRat.mem_def] at a l p b
  rw [r.Fi_eq]
  have u : 22/1000 ≤ r.P*r.z := le_trans (by norm_num)
    (mul_le_mul p.1 h (by norm_num) (by linarith [p.1]))
  rcases le_total (r.P*r.z) r.l with hm|hm
  · linarith only [u,a.1,mul_le_mul_of_nonpos_left b.2 (sub_nonpos.mpr hm)]
  · linarith only [l.1,a.1,mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ r.B by linarith [b.1])]

theorem progress (hk : 0 < k) (hz : 45/1000 ≤ r.z) :
    r.Dnext ≤ r.D - η*k*(2/100) ∧ r.Dnext < r.D ∧ r.D-3/10^6 ≤ r.Dnext := by
  have e := mul_pos r.slow.1 hk
  have a := r.Fi_pos hz
  have m := r.Fi_mem
  have b := r.η_mem
  have c := r.k_mem
  have j : η*k*r.Fi ∈ box (-1/10^6) (3/10^6) := by flow_bound
  norm_num [box,IntervalRat.mem_def] at j
  unfold Dnext
  exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left a e.le) _,
    sub_lt_self _ (mul_pos e (by linarith)),by linarith only [j.2]⟩

end Zone

end RK
end
end RKPilot.Physical.Finite
