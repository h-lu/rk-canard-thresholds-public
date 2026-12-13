module
public import RKPilot.Finite.RKCone

/-! Lateral variation of a raw step in the invariant neighborhood. Centering the slow variation at 2ℓ removes the constant term at the fold. -/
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

def shiftK (i : Index) :=
  27/20*c.t.f*c.rho i*(b+c.t.Ui i)/((b+c.t.U)*(b+c.t.U))
def leftK (i : Index) := w.sign*(-c.shiftK i-(c.r.a*c.r.Pi i-m))
def rightK (i : Index) := w.sign*(c.shiftK i-(c.r.a*c.r.Pi i-m)-
    9/20*(1-c.t.U)/(b+c.t.U))
def smallK (i : Index) := c.r.p*c.rho i*c.t.f +
    c.r.a*c.rho i*(c.t.z+k*c.t.g i) + w.sign*k*(
      27/20*c.t.f*c.rho i*c.t.d i/(b+c.t.U)+c.shiftK i*c.r.d i)

theorem K_split (i : Index) :
    c.K i - 2*c.t.l = c.leftK i*c.r.D+c.rightK i*c.t.D + η*c.smallK i := by
  have q : c.rho i * ((b+c.t.Ui i)*(b+c.r.Ui i)) = b := by
    have x : 0 < b+c.r.Ui i := add_pos (by norm_num [b])
      (lt_of_lt_of_le (by norm_num [box]) (c.r.Ui_mem i).1)
    have y : 0 < b+c.t.Ui i := add_pos (by norm_num [b])
      (lt_of_lt_of_le (by norm_num [box]) (c.t.Ui_mem i).1)
    rw [rho,div_mul_cancel₀ _ (mul_pos y x).ne']
  have s : c.rho i-b/((b+c.t.U)*(b+c.t.U)) =
      c.rho i*(w.sign*η*k*c.t.d i/(b+c.t.U) +
        (b+c.t.Ui i)*w.sign*(c.t.D-c.r.D+η*k*c.r.d i)/((b+c.t.U)*(b+c.t.U))) := by
    have t := c.t.denom
    have e : c.t.U = c.r.U + w.sign*(c.t.D-c.r.D) := by
      unfold Zone.U startU; ring
    field_simp
    unfold Zone.Ui at q ⊢
    rw [e] at q ⊢
    linear_combination q
  have m : 27/20*(b/((b+c.t.U)*(b+c.t.U)))*c.t.f-2*c.t.l =
      -w.sign*(9/20*(1-c.t.U)/(b+c.t.U))*c.t.D := by
    have t := c.t.denom
    have e : w.sign*c.t.D = c.t.U-u := by rw [Zone.U,startU,add_sub_cancel_left]
    unfold Zone.f prey Zone.l
    field_simp
    unfold b u at *
    linear_combination ((1-c.t.U)*9*40)*e
  unfold K leftK rightK smallK shiftK Zone.Yi
  have e : c.r.a - 27/20 = η*c.r.p := by rw [Zone.a,chartAttack];ring
  linear_combination m + (c.rho i*c.t.f)*e + (27/20*c.t.f)*s

variable {c}

theorem K_bound (hr : c.r.Close) (ht : c.t.Close) (le : c.t.D ≤ c.r.D) (i : Index) :
    |c.K i-2*c.t.l| ≤ 2*c.r.D + 4*η := by
  have a := c.r.a_mem
  have p := c.r.p_mem
  have q := hr.Pi_box i
  have f := ht.f_box
  have u := ht.U_box
  have v := ht.Ui_box i
  have x := hr.Ui_box i
  have z := c.t.z_mem
  have j := sign_mem w
  have g := c.t.g_mem i
  have d := c.r.d_mem i
  have l := c.t.d_mem i
  have k' := c.r.k_mem
  have e : c.rho i ∈ box 0 (67/100) := by unfold rho b; flow_bound
  have m : c.shiftK i ∈ box 0 (71/100) := by unfold shiftK b; flow_bound
  have t : c.leftK i ∈ box (-1) 1 := by unfold leftK Physical.m; flow_bound
  have s : c.rightK i ∈ box (-1) 1 := by unfold rightK Physical.m b; flow_bound
  have w : c.smallK i ∈ box (-4) 4 := by unfold smallK b; flow_bound
  norm_num [box,IntervalRat.mem_def] at t s w
  rw [c.K_split]
  refine (abs_add_le ..).trans (le_trans (add_le_add (abs_add_le ..) le_rfl) ?_)
  rw [abs_mul (c.leftK i),abs_mul (c.rightK i),abs_mul η,abs_of_pos c.r.slow.1,
    abs_of_nonneg c.t.loc.1,abs_of_nonneg c.r.loc.1]
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mpr t) c.r.loc.1,
    mul_le_mul_of_nonneg_right (abs_le.mpr s) c.t.loc.1,
    mul_le_mul_of_nonneg_left (abs_le.mpr w) c.r.slow.1.le,le]

theorem slow_center (hr : c.r.Close) (ht : c.t.Safe) (le : c.t.D ≤ c.r.D) :
    |avg T c.K-2*c.t.l| ≤ 2*c.r.D + 4*η := by
  have a := c.r.tab.avg_abs (x := fun i => c.K i-2*c.t.l) (K_bound hr ht.close le)
  rw [avg_sub,c.r.tab.avg_const] at a; exact a

theorem fast_center (ht : c.t.Safe) (le : c.t.D ≤ c.r.D) :
    |c.t.Fi-c.t.l| ≤ 7/10*radiusUpper c.r.D + 11*η := by
  have q := ht.close.P_box
  have b := ht.close.B_box
  have f := c.t.tab.avg_box c.t.remF_mem
  have a := ht.close.coef_box
  have v : c.t.P*c.t.B ∈ box (-7/10) (7/10) := by flow_bound
  have g : c.t.P*c.t.B*RK.coef k c.t.U + avg T c.t.remF ∈ box (-11) 11 := by flow_bound
  norm_num [box,IntervalRat.mem_def] at v g
  rw [show c.t.Fi-c.t.l = c.t.P*c.t.B*c.t.before +
    η*(c.t.P*c.t.B*RK.coef k c.t.U + avg T c.t.remF) by
      rw [c.t.Fi_eq,Zone.before,target,← c.t.hP,Zone.h]; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul (c.t.P*c.t.B),abs_mul η,abs_of_pos c.t.slow.1]
  exact add_le_add (mul_le_mul (abs_le.mpr v) (ht.gap.trans (radius_le c.t.loc.1 le))
      (abs_nonneg _) (by norm_num))
    ((mul_le_mul_of_nonneg_left (abs_le.mpr g) c.t.slow.1.le).trans_eq (mul_comm ..))

theorem lateral_bound (h : c.Small) (hd : c.D = 1)
    (hr : c.r.Close) (ht : c.t.Safe) (le : c.t.D ≤ c.r.D) :
    |c.V| ≤ lateral η c.r.D := by
  have a := c.r.tab.avg_box h.limited.H_mem
  have b := h.Fi_bound
  have f := c.t.Fi_mem
  have g := c.r.Fi_mem
  have t := c.r.k_mem
  have m : avg T c.H + k*(c.t.Fi+c.r.Fi)*c.Fi ∈ box (-62) 62 := by flow_bound
  norm_num [box,IntervalRat.mem_def] at b m
  have e := slow_center hr ht le
  have u := fast_center ht le
  have eq : c.V = (avg T c.K-2*c.t.l) - 2*(c.t.Fi-c.t.l) - 2*c.r.D*c.Fi +
      η*(avg T c.H+k*(c.t.Fi+c.r.Fi)*c.Fi) := by rw [c.V_eq,c.Gi_split,hd]; ring
  rw [eq]
  refine (abs_add_le ..).trans ?_
  refine le_trans (add_le_add (abs_sub ..) le_rfl) ?_
  refine le_trans (add_le_add (add_le_add (abs_sub ..) le_rfl) le_rfl) ?_
  rw [abs_mul 2,abs_mul (2*c.r.D),abs_mul η,abs_of_pos c.r.slow.1,
    abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) c.r.loc.1),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have p : 0 ≤ radiusUpper c.r.D := by
    have l := c.r.loc.1
    unfold radiusUpper pad; positivity
  unfold lateral
  linarith only [e,u,mul_le_mul_of_nonneg_left (abs_le.mpr m) c.r.slow.1.le,
    mul_le_mul_of_nonneg_left (abs_le.mpr b) c.r.loc.1,p,c.r.loc.1,c.r.slow.1]

end Chord

end RK
end
end RKPilot.Physical.Finite
