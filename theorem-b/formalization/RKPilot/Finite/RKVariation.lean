module
public import RKPilot.Finite.RKChordBounds

/-! Horizontal and vertical secants of the selected output, with an explicit one-sided bound down to the section. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

namespace Chord
variable {w : Wing} {T : Method} {η k : ℝ} (c : Chord w T η k)

def residualF (i : Index) := (c.F i - (c.r.P*c.z)*c.r.C i)/η

theorem residual_eq (h : c.D = 0) (i : Index) :
    c.residualF i + c.r.s*row w T c.residualF i = c.R i := by
  have e : row w T (fun j => c.r.P*c.z*c.r.C j) i = c.r.P*c.z*row w T c.r.C i := by
    simpa only [zero_mul,add_zero] using row_linear w T (c.r.P*c.z) 0 c.r.C 0 i
  have eq := c.F_center i
  rw [h,mul_zero,add_zero] at eq
  unfold residualF
  rw [row_div,row_sub,e,c.r.C_eq i]
  have he := c.r.slow.1.ne'
  field_simp
  unfold d at eq
  linear_combination eq

theorem Fi_center : c.Fi = c.r.P*c.z*c.r.B + η*avg T c.residualF := by
  have e : avg T (fun j => c.r.P*c.z*c.r.C j) = c.r.P*c.z*c.r.B := by
    simpa only [zero_mul,add_zero] using! avg_linear T (c.r.P*c.z) 0 c.r.C 0
  unfold residualF
  rw [avg_div,avg_sub,e,mul_div_cancel₀ _ c.r.slow.1.ne']
  unfold Fi; ring

theorem V_center (h : c.D = 0) :
    c.V = -2*c.r.D*c.r.P*c.r.B*c.z +
      η*(avg T c.H - 2*c.r.D*avg T c.residualF + k*(c.t.Fi+c.r.Fi)*c.Fi) := by
  rw [c.V_eq,c.Gi_split,h]
  linear_combination -2*c.r.D * c.Fi_center

variable {c}
theorem Small.Fi_bound (h : c.Small) : c.Fi ∈ box (-12) 12 := by
  have a := c.r.tab.avg_abs (x := c.F)
    (fun i => (vec_abs c.F i).trans h.limited.sharpen.1)
  norm_num [box,IntervalRat.mem_def]
  exact abs_le.mp a

theorem Small.Gi_bound (h : c.Small) : c.Gi ∈ box (-1) 1 := by
  have a := c.r.tab.avg_abs (x := c.G)
    (fun i => (vec_abs c.G i).trans h.limited.sharpen.2)
  norm_num [box,IntervalRat.mem_def]
  exact abs_le.mp a

theorem Small.V_bound (h : c.Small) : c.V ∈ box (-7) 7 := by
  have f := h.Fi_bound
  have g := h.Gi_bound
  have hd := h.hor
  have a := c.t.Fi_mem
  have b := c.r.Fi_mem
  have d := c.r.D_mem
  have e := c.r.η_mem
  have hk := c.r.k_mem
  rw [c.V_eq]
  flow_bound

theorem Small.residual_bound (h : c.Small) (d : c.D = 0) (i : Index) :
    c.residualF i ∈ box (-600) 600 := by
  have a := c.r.tab.inverse_est (x := c.residualF) (M := 300) c.r.s_mem (by norm_num)
    (fun j => by
      rw [c.residual_eq d,abs_le]
      have m := h.limited.R_mem j
      norm_num [box,IntervalRat.mem_def] at m; exact m)
  norm_num [box,IntervalRat.mem_def]
  exact abs_le.mp ((vec_abs c.residualF i).trans (a.trans (by norm_num)))

theorem Small.Fi_vertical (h : c.Small) (d : c.D = 0) :
    c.Fi ∈ box (-76/100) (76/100) := by
  have a := c.r.tab.avg_box (h.residual_bound d)
  have b := c.r.B_mem
  have p := c.r.P_mem
  have z := h.ver
  have e := c.r.η_mem
  rw [c.Fi_center]
  flow_bound

theorem Small.V_vertical (h : c.Small) (d : c.D = 0) (z : c.z = 1) :
    c.V + 2*c.r.D*c.r.P*c.r.B ∈ box (-57/10^5) (57/10^5) := by
  have a := c.r.tab.avg_box (h.residual_bound d)
  have b := c.r.tab.avg_box h.limited.H_mem
  have p := c.r.D_mem
  have f := h.Fi_vertical d
  have t := c.t.Fi_mem
  have r := c.r.Fi_mem
  have e := c.r.η_mem
  have l := c.r.k_mem
  rw [c.V_center d,z,mul_one,neg_mul,neg_mul,neg_mul,add_right_comm,neg_add_cancel,zero_add]
  flow_bound

theorem Small.vertical (h : c.Small) (d : c.D = 0) (z : c.z = 1) :
    -(32/100) ≤ c.V ∧ c.V ≤ 57/10^5 - 53/100*c.r.D ∧
      (36/1000 ≤ c.r.D → c.V ≤ -(29/1000)) := by
  have a := h.V_vertical d z
  have p := c.r.P_mem
  have b := c.r.B_mem
  have s : 2*c.r.P*c.r.B ∈ box (53/100) (151/100) := by flow_bound
  norm_num [box,IntervalRat.mem_def] at s a
  have m := mul_le_mul_of_nonneg_right s.1 c.r.loc.1
  have v := mul_le_mul s.2 c.r.loc.2 c.r.loc.1 (by norm_num)
  refine ⟨by linarith [a.1],by linarith [a.2],?_⟩
  intro hd
  rcases le_total (6/100) c.r.D with ha|ha
  · linarith [a.2]
  · have low := (c.r.tab.beta_mem c.r.s_mem).1
    have gs : c.r.D ∈ box 0 (6/100) := by
      norm_num [box,IntervalRat.mem_def]; exact ⟨c.r.loc.1,by linarith⟩
    have k' := c.r.k_mem
    have up : c.r.s ∈ box 0 (226/1000) := by unfold Zone.s; flow_bound
    norm_num [box,IntervalRat.mem_def] at up p
    have m₀ := mul_le_mul p.1 (show 87/100 ≤ c.r.B from
      le_trans (by linarith [up.2]) low) (by norm_num) (by linarith [p.1])
    have m₁ := mul_le_mul m₀ hd (by norm_num) (by linarith)
    linarith only [a.2,m₁]

end Chord

end RK
end
end RKPilot.Physical.Finite
