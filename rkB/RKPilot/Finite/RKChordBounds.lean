module
public import RKPilot.Finite.RKChord

/-! A priori estimates for simultaneous secants. A change of scale absorbs the unknown stage increments. -/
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

structure Small : Prop where
  hor : c.D ∈ box (-1) 1
  ver : c.z ∈ box (-1) 1
  param : c.p ∈ box (-1) 1

structure Limited : Prop extends Small c where
  fast : ∀ i, c.F i ∈ box (-20) 20
  slow : ∀ i, c.G i ∈ box (-2) 2

theorem rho_mem (i : Index) : c.rho i ∈ box 0 (13/10) := by
  have t := c.t.Ui_mem i
  have r := c.r.Ui_mem i
  unfold rho b
  flow_bound

theorem K_mem (i : Index) : c.K i ∈ box (-(75/100)) (75/100) := by
  have a := c.r.a_mem
  have j := sign_mem w
  have y := c.t.Yi_mem i
  have h := c.rho_mem i
  have p := c.r.Pi_mem i
  have d := c.r.D_mem
  have e := c.t.D_mem
  unfold K m
  flow_bound

theorem W_mem (i : Index) : c.W i ∈ box (-5) 5 := by
  have a := c.r.tab.row_box c.K_mem i
  have j := sign_mem w
  have p := c.r.P_mem
  have z := c.t.Zi_mem i
  have h := c.rho_mem i
  have d := c.t.d_mem i
  have t := c.r.k_mem
  unfold W A
  flow_bound

variable {c}

theorem Limited.H_mem (h : Limited c) (i : Index) : c.H i ∈ box (-35) 35 := by
  have hd := c.r.tab.row_box h.fast i
  have hg := c.r.tab.row_box h.slow i
  have hv := h.ver
  have hp := h.param
  have a := c.r.a_mem
  have j := sign_mem w
  have y := c.t.Yi_mem i
  have b := c.rho_mem i
  have q := c.t.Pi_mem i
  have p := c.r.Pi_mem i
  have t := c.r.k_mem
  unfold H d g m
  flow_bound

theorem Limited.R_mem (h : Limited c) (i : Index) : c.R i ∈ box (-300) 300 := by
  have hd := c.r.tab.row_box h.fast i
  have hg := c.r.tab.row_box h.slow i
  have hv := h.ver
  have hu := h.hor
  have hj := sign_mem w
  have hp := c.r.P_mem
  have hr := c.rho_mem i
  have hk := c.r.k_mem
  have hi := c.r.Pi_mem i
  have hq := c.r.Q_mem i
  have he := c.r.D_mem
  have hb := c.r.d_mem i
  have ha := c.t.d_mem i
  have ht := c.t.Zi_mem i
  have hm := c.r.tab.row_box h.H_mem i
  unfold R L d g
  flow_bound

theorem Limited.sharpen (h : Limited c) : ‖c.F‖ ≤ 12 ∧ ‖c.G‖ ≤ 1 := by
  constructor
  · have hx (i) : |c.F i + c.r.s * row w T c.F i| ≤ 6 := by
      have a := c.W_mem i
      have b := h.R_mem i
      have p := c.r.P_mem
      have z := h.ver
      have d := h.hor
      have e := c.r.η_mem
      have m : c.F i+c.r.s*c.d i ∈ box (-6) 6 := by rw [c.F_center]; flow_bound
      norm_num [box,IntervalRat.mem_def] at m
      exact abs_le.mpr m
    exact (c.r.tab.inverse_est c.r.s_mem (by norm_num) hx).trans (by norm_num)
  · apply vec_le (by norm_num)
    intro i
    have d := h.hor
    have a := c.K_mem i
    have b := h.H_mem i
    have e := c.r.η_mem
    have m : c.G i ∈ box (-1) 1 := by rw [c.G_eq]; flow_bound
    norm_num [box,IntervalRat.mem_def] at m
    exact abs_le.mpr m

theorem Small.limited (h : Small c) : Limited c := by
  let M := max 1 (max (‖c.F‖/20) (‖c.G‖/2))
  have hM : 1 ≤ M := le_max_left ..
  have pm : 0 < M := by linarith
  let v := { c with q := c.q*M, ne := mul_ne_zero c.ne pm.ne' }
  have unit {x : ℝ} (hx : x ∈ box (-1) 1) : x/M ∈ box (-1) 1 := by
    norm_num [box,IntervalRat.mem_def,le_div_iff₀ pm,div_le_iff₀ pm] at hx ⊢
    constructor <;> linarith [hx.1,hx.2]
  have qf (i) : v.F i = c.F i/M := (div_div _ _ _).symm
  have qg (i) : v.G i = c.G i/M := (div_div _ _ _).symm
  have lf : ‖c.F‖/20 ≤ M := (le_max_left ..).trans (le_max_right ..)
  have lg : ‖c.G‖/2 ≤ M := (le_max_right ..).trans (le_max_right ..)
  have lh : Limited v := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · simpa only [v,D,div_div] using unit h.hor
    · simpa only [v,z,div_div] using unit h.ver
    · simpa only [v,p,div_div] using unit h.param
    · intro i
      rw [qf]
      norm_num [box,IntervalRat.mem_def]
      rw [← abs_le,abs_div,abs_of_pos pm,div_le_iff₀ pm]
      linarith only [lf,vec_abs c.F i]
    · intro i
      rw [qg]
      norm_num [box,IntervalRat.mem_def]
      rw [← abs_le,abs_div,abs_of_pos pm,div_le_iff₀ pm]
      linarith only [lg,vec_abs c.G i]
  have ef : ‖c.F‖ ≤ 12*M := by
    apply vec_le (by positivity)
    intro i
    have n := (vec_abs v.F i).trans lh.sharpen.1
    rw [qf,abs_div,abs_of_pos pm,div_le_iff₀ pm] at n
    exact n
  have eg : ‖c.G‖ ≤ 1*M := by
    apply vec_le (by positivity)
    intro i
    have n := (vec_abs v.G i).trans lh.sharpen.2
    rw [qg,abs_div,abs_of_pos pm,div_le_iff₀ pm] at n
    exact n
  have em : M ≤ 1 := by
    by_contra! big
    have a : max 1 (max (‖c.F‖/20) (‖c.G‖/2)) < M :=
      max_lt big (max_lt (by linarith) (by linarith))
    exact lt_irrefl M a
  refine ⟨h,fun i => ?_,fun i => ?_⟩
  · norm_num [box,IntervalRat.mem_def,← abs_le]
    linarith only [vec_abs c.F i,ef,em]
  · norm_num [box,IntervalRat.mem_def,← abs_le]
    linarith only [vec_abs c.G i,eg,em]

end Chord

end RK
end
end RKPilot.Physical.Finite
