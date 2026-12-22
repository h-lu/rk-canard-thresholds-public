module
public import RKPilot.Finite.RKResidual

/-! Sharp vertical difference estimates through the final chart, including the vanishing-damping face. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

namespace Chord
variable {w : Wing} {T : Method} {η k : ℝ} {c : Chord w T η k}

theorem Small.stage_z (h : c.Small) (d : c.D = 0) (i : Index) :
    c.F i ∈ box (-(794/1000)) (794/1000) := by
  have a := h.residual_bound d i
  have e := c.r.η_mem
  have p := c.r.P_mem
  have b := c.r.C_mem i
  have z := h.ver
  have eq : c.F i = (c.r.P*c.z)*c.r.C i + η*c.residualF i := by
    rw [residualF,mul_div_cancel₀ _ c.r.slow.1.ne']; ring
  rw [eq]; flow_bound

theorem Small.H_z (h : c.Small) (d : c.D = 0) (i : Index) : c.H i ∈ box (-2) 2 := by
  have a := c.r.tab.row_box (h.stage_z d) i
  have b := c.r.tab.row_box h.limited.H_mem i
  have f := c.r.a_mem
  have g := c.rho_mem i
  have w := sign_mem w
  have t := c.r.k_mem
  have e := c.r.η_mem
  have y := c.t.Yi_mem i
  have p := c.t.Pi_mem i
  have q := c.r.Pi_mem i
  have j := h.param
  have z := h.ver
  rw [H,c.g_split,d,zero_mul,zero_add]
  unfold Chord.d m
  flow_bound

theorem Small.close_z (h : c.Small) (d : c.D = 0) (z : c.z = 1) (u : c.r.Close) :
    -(32/100) ≤ c.V ∧ c.V ≤ 4*η-11/10*c.r.D := by
  have a := c.r.tab.avg_box (h.H_z d)
  have b := c.r.tab.avg_box (h.residual_bound d)
  have f := h.Fi_vertical d
  have t := c.t.Fi_mem
  have r := c.r.Fi_mem
  have k' := c.r.k_mem
  have g := u.P_box
  have j := u.B_box
  have e := c.r.η_mem
  have m : 2*c.r.P*c.r.B + 2*η*avg T c.residualF ∈ box (11/10) 2 := by flow_bound
  have i : avg T c.H + k*(c.t.Fi+c.r.Fi)*c.Fi ∈ box (-4) 4 := by flow_bound
  norm_num [box,IntervalRat.mem_def] at i m
  refine ⟨(h.vertical d z).1,?_⟩
  rw [c.V_center d,z]
  linarith only [mul_le_mul_of_nonneg_left i.2 c.r.slow.1.le,
    mul_le_mul_of_nonneg_left m.1 c.r.loc.1]

end Chord

namespace Zone
variable {w : Wing} {T : Method} {η k : ℝ} (r : Zone w T η k)

theorem same {v : Zone w T η k} (p : r.p = v.p) (d : r.D = v.D) (z : r.z = v.z) : r = v := by
  cases r; cases v
  dsimp only at p d z
  subst_vars
  rfl

def tested (h : r.Close) : Zone w T η k := by
  have a := h.target_box
  norm_num [box,IntervalRat.mem_def] at a
  exact { r with z := target η k r.U, high := by constructor <;> linarith [a.1,a.2] }

theorem tested_ok (h : r.Close) : (r.tested h).OnTest := ⟨h,rfl⟩

theorem z_weight (h : r.Close) (hz : 45/1000 ≤ r.z) :
    ∃ s ∈ Icc 0 (1+k*(6*η-11/10*r.D)), r.after = (r.tested h).after+s*r.before := by
  let a := r.tested h
  have u : 0 ≤ 1+k*(6*η-11/10*r.D) := by
    have d := h.D_box
    have y := r.η_mem
    have t := r.k_mem
    have v : 1+k*(6*η-11/10*r.D) ∈ box 0 2 := by flow_bound
    exact le_trans (by norm_num [box]) v.1
  by_cases e : r.z = a.z
  · have m : r = a := r.same rfl rfl e
    exact ⟨0,⟨le_rfl,u⟩,by rw [zero_mul,add_zero]; exact congrArg after m⟩
  let c : Chord w T η k := ⟨a,r,r.z-a.z,sub_ne_zero.mpr e⟩
  have d : c.D = 0 := by change (r.D-r.D)/_ = _; simp
  have z : c.z = 1 := div_self (sub_ne_zero.mpr e)
  have p : c.p = 0 := by change (r.p-r.p)/_ = _; simp
  have sm : c.Small := by constructor <;> norm_num [d,z,p,box,IntervalRat.mem_def]
  have y : 45/1000 ≤ a.z :=
    le_trans (by norm_num [box]) (r.tested_ok h).z_box.1
  let δ := (target η k (startU w r.Dnext)-target η k (startU w a.Dnext))/c.q
  have δb : |δ| ≤ η*k := by
    have l := target_lip ((r.tested_ok h).close.next_U y) (h.next_U hz) r.slow r.step
    change |target η k (startU w r.Dnext)-target η k (startU w a.Dnext)| ≤
      |startU w r.Dnext-startU w a.Dnext| at l
    have du : startU w r.Dnext-startU w a.Dnext = -w.sign*(η*k*(r.Fi-a.Fi)) := by
      unfold startU Dnext
      change Physical.u+w.sign*(r.D-η*k*r.Fi) - (Physical.u+w.sign*(r.D-η*k*a.Fi)) = _
      ring
    have m := sm.Fi_vertical d
    norm_num [box,IntervalRat.mem_def] at m
    have g : |c.Fi| ≤ 1 := by rw [abs_le]; constructor <;> linarith [m.1,m.2]
    rw [c.Fi_eq] at g
    have pos := mul_nonneg r.slow.1.le r.step.1
    unfold δ
    rw [abs_div]
    refine (div_le_div_of_nonneg_right l (abs_nonneg _)).trans ?_
    rw [du,abs_mul,abs_neg,sign_abs,one_mul,abs_mul (η*k),abs_of_nonneg pos,mul_div_assoc,
      ← abs_div]
    exact mul_le_of_le_one_right pos g
  have vs := sm.close_z d z (show c.r.Close from h)
  have hb : 0 ≤ 1+k*c.V-δ := by
    have l := mul_le_mul_of_nonneg_left vs.1 r.step.1
    have m := mul_le_mul r.slow.2.le r.step.2 r.step.1 (by norm_num)
    linarith only [l,m,r.step.2,(abs_le.mp δb).2]
  have up : 1+k*c.V-δ ≤ 1+k*(6*η-11/10*r.D) := by
    have t : c.V ≤ 4*η-11/10*r.D := vs.2
    linarith only [(abs_le.mp δb).1,mul_le_mul_of_nonneg_left t r.step.1,
      mul_nonneg r.slow.1.le r.step.1]
  refine ⟨_,⟨hb,up⟩,?_⟩
  have eq : (r.Znext-a.Znext)/c.q = 1+k*c.V := by rw [← z]; exact c.next_eq
  change r.Znext-target η k (startU w r.Dnext) =
    a.Znext-target η k (startU w a.Dnext)+(1+k*c.V-δ)*c.q
  unfold δ
  rw [← eq,sub_mul,div_mul_cancel₀ _ c.ne,div_mul_cancel₀ _ c.ne]; ring

end Zone

end RK
end
end RKPilot.Physical.Finite
