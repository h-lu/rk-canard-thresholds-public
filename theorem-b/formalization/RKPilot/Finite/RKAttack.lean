module
public import RKPilot.Finite.RKVariation

/-! Secants at fixed phase and height in the physical attack direction. The leading coefficient is the same positive averaged relaxation as for height. -/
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

structure Attack : Prop where
  hor : c.D = 0
  ver : c.z = 0
  param : c.p = 1

def coeff := w.sign*c.r.P*c.r.f
def errH (i : Index) := c.H i - c.coeff
def errF (i : Index) := c.residualF i - k*c.r.P*c.coeff*row w T c.r.C i

variable {c}

theorem Attack.small (h : c.Attack) : c.Small := by
  constructor <;> norm_num [box,IntervalRat.mem_def,h.hor,h.ver,h.param]

theorem Attack.F_eq (h : c.Attack) (i : Index) : c.F i = η*c.residualF i := by
  unfold residualF
  rw [h.ver,mul_zero,zero_mul,sub_zero,mul_div_cancel₀ _ c.r.slow.1.ne']

theorem Attack.d_mem (h : c.Attack) (i : Index) :
    c.d i ∈ box (-121/10^5) (121/10^5) := by
  have a (j) : c.F j ∈ box (-(12/10000)) (12/10000) := by
    have f := h.small.residual_bound h.hor j
    have b := c.r.η_mem
    rw [h.F_eq]
    flow_bound
  have m := c.r.tab.row_box a i
  unfold d; flow_bound

theorem Attack.g_mem (h : c.Attack) (i : Index) :
    c.g i ∈ box (-71/10^6) (71/10^6) := by
  have a := c.r.tab.row_box h.small.limited.H_mem i
  have b := c.r.η_mem
  rw [c.g_split,h.hor,zero_mul,zero_add]
  flow_bound

theorem Attack.same_D (h : c.Attack) : c.t.D = c.r.D := by
  have e := h.hor
  rw [D,div_eq_zero_iff] at e
  exact sub_eq_zero.mp (e.resolve_right c.ne)

theorem Attack.errH_eq (h : c.Attack) (i : Index) :
    c.errH i = -c.r.a*c.rho i*k*c.d i*c.t.Yi i +
      w.sign*η*(c.t.Q i*c.t.Yi i + c.t.P*(c.t.z+k*c.t.g i)) +
      w.sign*(c.r.a*c.r.Pi i-m)*(k*c.g i) := by
  have a : c.t.P = c.r.P := by rw [Zone.P,Zone.U,h.same_D]; rfl
  have b : c.t.Yi i = c.r.f+η*(c.t.z+k*c.t.g i) := by
    unfold Zone.Yi Zone.f Zone.U
    rw [h.same_D]
  rw [errH,H,coeff,h.ver,h.param]
  linear_combination (w.sign*c.t.Yi i) * c.t.Q_eq i + (w.sign*c.t.P) * b +
    (w.sign*c.r.f) * a

theorem Attack.errH_mem (h : c.Attack) (i : Index) :
    c.errH i ∈ box (-(21/10000)) (21/10000) := by
  have a := h.d_mem i
  have b := h.g_mem i
  have d := c.r.a_mem
  have g := c.rho_mem i
  have j := sign_mem w
  have t := c.r.k_mem
  have e := c.r.η_mem
  have y := c.t.Yi_mem i
  have q := c.t.Q_mem i
  have p := c.t.P_mem
  have u := c.t.z_mem
  have f := c.t.g_mem i
  have l := c.r.Pi_mem i
  rw [h.errH_eq]; unfold m; flow_bound

theorem Attack.L_mem (h : c.Attack) (i : Index) : c.L i ∈ box (-13/1000) (13/1000) := by
  have a := h.d_mem i
  have b := h.g_mem i
  have g := c.rho_mem i
  have j := sign_mem w
  have t := c.r.k_mem
  have z := c.t.Zi_mem i
  have q := c.r.Q_mem i
  have d := c.r.D_mem
  have f := c.t.d_mem i
  have l := c.r.d_mem i
  have p := c.r.Pi_mem i
  rw [L,h.hor,h.ver]
  flow_bound

theorem Attack.errF_eq (h : c.Attack) (i : Index) :
    c.errF i + c.r.s*row w T c.errF i = c.L i + k*c.r.P*row w T c.errH i := by
  have e : row w T c.errF i = row w T c.residualF i -
      k*c.r.P*c.coeff * row w T (row w T c.r.C) i := by
    simpa only [one_mul,neg_mul,← sub_eq_add_neg] using!
      row_linear w T 1 (-(k*c.r.P*c.coeff)) c.residualF (row w T c.r.C) i
  have b : row w T c.errH i = row w T c.H i - c.coeff * absc w T i := by
    simpa only [Pi.one_apply,mul_one,one_mul,neg_mul,← sub_eq_add_neg] using!
      row_linear w T 1 (-c.coeff) c.H 1 i
  have a : row w T c.r.C i = absc w T i - c.r.s*row w T (row w T c.r.C) i := by
    have y : c.r.C = fun j => 1*(1:Vec) j + (-c.r.s)*row w T c.r.C j := by
      funext j; simpa [sub_eq_add_neg] using c.r.C_eq j
    conv_lhs => rw [y,row_linear]
    rw [absc,one_mul,neg_mul,sub_eq_add_neg]
  have m := c.residual_eq h.hor i
  rw [R] at m
  rw [e,b,errF]
  linear_combination m - (k*c.r.P*c.coeff)*a

theorem Attack.errF_mem (h : c.Attack) (i : Index) :
    c.errF i ∈ box (-34/1000) (34/1000) := by
  have a := c.r.tab.inverse_est (x := c.errF) (M := 17/1000) c.r.s_mem (by norm_num)
    (fun j => by
      have u := h.L_mem j
      have v := c.r.tab.row_box h.errH_mem j
      have p := c.r.P_mem
      have t := c.r.k_mem
      have a : c.L j + k*c.r.P*row w T c.errH j ∈ box (-17/1000) (17/1000) := by flow_bound
      rw [h.errF_eq,abs_le]
      norm_num [box,IntervalRat.mem_def] at a; exact a)
  norm_num [box,IntervalRat.mem_def]
  exact abs_le.mp ((vec_abs c.errF i).trans (a.trans (by norm_num)))

theorem Attack.residual_mem (h : c.Attack) (i : Index) : c.residualF i ∈ box (-1) 1 := by
  have e := h.errF_mem i
  have t := c.r.k_mem
  have p := c.r.P_mem
  have j := sign_mem w
  have f := c.r.f_mem
  have a (l) : c.r.C l ∈ box (-(105/100)) (105/100) := by
    have b := c.r.C_mem l; flow_bound
  have b := c.r.tab.row_box a i
  rw [← sub_add_cancel (c.residualF i) (k*c.r.P*c.coeff*row w T c.r.C i)]
  change c.errF i + k*c.r.P*c.coeff*row w T c.r.C i ∈ _
  unfold coeff
  flow_bound

theorem Attack.Fi_mem (h : c.Attack) : |c.Fi| ≤ η := by
  rw [c.Fi_center,h.ver,mul_zero,zero_mul,zero_add,abs_mul,abs_of_pos c.r.slow.1]
  have a := c.r.tab.avg_box h.residual_mem
  norm_num [box,IntervalRat.mem_def] at a
  exact mul_le_of_le_one_right c.r.slow.1.le (abs_le.mpr a)

theorem Attack.V_eq (h : c.Attack) :
    c.V = η*(c.coeff*c.r.B + (avg T c.errH - 2*c.r.D*avg T c.errF +
      k*(c.t.Fi+c.r.Fi)*c.Fi)) := by
  have a : avg T c.errH = avg T c.H - c.coeff := by
    unfold errH; rw [avg_sub,c.r.tab.avg_const]
  have b : avg T c.errF = avg T c.residualF -
      k*c.r.P*c.coeff*avg T (row w T c.r.C) := by
    simpa only [one_mul,neg_mul,← sub_eq_add_neg] using!
      avg_linear T 1 (-(k*c.r.P*c.coeff)) c.residualF (row w T c.r.C)
  have g : c.r.B = 1-c.r.s*avg T (row w T c.r.C) :=
    c.r.tab.beta_eq c.r.s_mem
  rw [c.V_center h.hor,h.ver,a,b,g,Zone.s]
  ring

theorem Attack.V_mem (h : c.Attack) :
    η*(6/100) ≤ w.sign*c.V ∧ w.sign*c.V ≤ η*(31/100) := by
  let err := avg T c.errH - 2*c.r.D*avg T c.errF + k*(c.t.Fi+c.r.Fi)*c.Fi
  have a := c.r.tab.avg_box h.errH_mem
  have b := c.r.tab.avg_box h.errF_mem
  have d := c.r.D_mem
  have j := sign_mem w
  have t := c.r.k_mem
  have f := c.t.Fi_mem
  have g := c.r.Fi_mem
  have p := c.r.P_mem
  have m := c.r.B_mem
  have x := c.r.f_mem
  have y : c.Fi ∈ box (-1/500000) (1/500000) := by
    norm_num [box,IntervalRat.mem_def]; exact abs_le.mp (h.Fi_mem.trans c.r.slow.2.le)
  have v : c.r.P*c.r.f*c.r.B + w.sign*err ∈ box (6/100) (31/100) := by
    unfold err; flow_bound
  norm_num [box,IntervalRat.mem_def] at v
  have u : w.sign*c.V = η * (c.r.P*c.r.f*c.r.B+w.sign*err) := by
    rw [h.V_eq,coeff]
    unfold err
    linear_combination η*c.r.P*c.r.f*c.r.B * sign_sq w
  rw [u]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith [v.1]) c.r.slow.1.le,
    mul_le_mul_of_nonneg_left v.2 c.r.slow.1.le⟩

end Chord

end RK
end
end RKPilot.Physical.Finite
