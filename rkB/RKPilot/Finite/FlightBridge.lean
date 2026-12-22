module
public import RKPilot.Finite.FlightPhysical

/-! The complex step and graph in the paper's distance and scaled height, with exact real readback. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner.Flight
open Series

open scoped Matrix.Norms.Elementwise
open Focus (rho spec)
attribute [local irreducible] Data.trial

def scheme (q d t k : ℂ) := spec q d t (u*k)
def slow (y : ℂ) := (rho:ℂ)*y
def ladder (q d t y k : ℂ) := Focus.candidate q d t y (u*k)
def graph (w : Wing) (q d t y k D : ℂ) :=
  81/200*sheet (scheme q d t k) (slow y) (axis w D)
def leave (w : Wing) (P : Pair) : Pair := (-(3/5)*(w.sign:ℂ)*P.1,81/200*P.2)
def run (w : Wing) (q d t y k p D z : ℂ) :=
  leave w (step (inward w (scheme q d t k)) (slow y) (price (slow y) p) (chart w D z))
def actual (w : Wing) (q d t y k p D z : ℝ) : Plane :=
  (RK.nextD w (lift q d t) (eta y) p k D z,
   RK.nextZ w (lift q d t) (eta y) p k D z)

theorem axis_leave (w : Wing) (P : Pair) : axis w (leave w P).1 = P.1 := by
  cases w <;> norm_num [axis,leave,Wing.sign] <;> ring

theorem leave_chart (w : Wing) (D z : ℂ) : leave w (chart w D z) = (D,z) := by
  cases w <;> ext <;> norm_num [chart,axis,leave,Wing.sign] <;> ring

theorem slow_eq_real (y : ℝ) : slow y = 9/8*(eta y:ℂ) := by
  have j := congrArg Complex.ofReal (Focus.rho_eq y)
  push_cast at j
  exact j

theorem ladder_real (q d t y k : ℝ) :
    ladder q d t y k = (Focus.offer q d t y k:ℂ) := by
  rw [Focus.offer,Focus.P_complex,Complex.ofReal_mul]; rfl

theorem graph_real (w : Wing) (q d t y k D : ℝ) :
    graph w q d t y k D = (Focus.surface w q d t y k D:ℂ) := by
  have j := (Focus.realData q d t (u*k)).map_height Complex.ofRealHom
    (-(5/3)*w.sign*D) (rho*y)
  simp only [Complex.ofRealHom_eq_coe,Focus.original] at j
  unfold Focus.surface graph sheet scheme slow axis
  push_cast at j ⊢
  rw [j]

theorem cost_le {s p : ℂ} (h : ‖s‖ ≤ 23/10^7) (j : ‖p‖ ≤ 1) :
    ‖price s p‖ ≤ 2/100 := by
  rw [price,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  norm_num [cp,u]
  linarith only [mul_le_mul h j (norm_nonneg _) (by norm_num)]

theorem room {s p D z : ℂ} (w : Wing) (h : ‖s‖ ≤ 23/10^7) (j : ‖p‖ ≤ 1)
    (v : ‖D‖ ≤ 3/100) (k : ‖z‖ ≤ 7/10) :
    Room s (price s p) (chart w D z) ∧ ‖(chart w D z).2‖ ≤ 2 := by
  have l : ‖(chart w D z).2‖ ≤ 2 := by
    simp only [chart,norm_mul,norm_div,Complex.norm_ofNat]
    linarith
  exact ⟨⟨h,cost_le h j,(axis_le w v).trans (by norm_num),l.trans (by norm_num)⟩,l⟩

theorem run_real {w : Wing} {q d t y k p D z : ℝ}
    (dom : RK.Domain w (lift q d t) (eta y) p k D z) (c : |D| ≤ 3/100)
    (b : Params (inward w (scheme q d t k))) :
    run w q d t y k p D z =
      (((actual w q d t y k p D z).1:ℂ),((actual w q d t y k p D z).2:ℂ)) := by
  have i : ‖slow y‖ ≤ 23/10^7 := by
    rw [slow_eq_real,norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos dom.slow.1]
    linarith only [dom.slow.2]
  have a := (room (s := slow y) (p := p) (D := D) (z := z) w i
    (by rw [Complex.norm_real,Real.norm_eq_abs,abs_le]; constructor <;> linarith [dom.param.1,dom.param.2])
    (by simpa using c) (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith [dom.high])).1
  have j : frame w (lift q d t) k = inward w (scheme q d t k) := by
    rw [frame_lift,Complex.ofReal_mul]; rfl
  rw [← j] at b
  rw [run,← j,step]
  have l := act_original dom
  rw [← slow_eq_real] at l
  rw [a.unique b (encode_bound w dom.norm_solved.le) l,slow_eq_real,output_original,leave_chart]
  rfl
end Inner.Flight


end
end RKPilot.Physical.Finite
