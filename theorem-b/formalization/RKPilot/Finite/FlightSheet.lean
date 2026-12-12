module
public import RKPilot.Finite.FlightHol

/-! Complex height bounds, including a Lipschitz estimate in the projected fast coordinate. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner.Flight
open Series

variable {a : Data ℂ} {x y s B C : ℂ} {p q v w : Pair} {X Y : Rates}

def sheet (a : Data ℂ) (s x : ℂ) := a.height x s

theorem sheet_diff (a : Data ℂ) (s x : ℂ) :
    DifferentiableAt ℂ (sheet a s) x :=
  (Data.values (hol x) (fun _ => a) (fun z => z) (fun _ => s)
    (differentiableAt_const _) (differentiableAt_const _)
    (fun _ _ => differentiableAt_const _) differentiableAt_id (differentiableAt_const _)).1

theorem sheet_center (h : Params a) (l : ‖s‖ ≤ 23/10^7) (v : ‖x‖ ≤ 1/10) :
    ‖sheet a s x-1/2‖ ≤ 13/100 := by
  have u : ‖a.graph x s‖ ≤ 55/1000 :=
    (Disk.eval_le (d := disk) _ v (l.trans (by norm_num [disk]))).trans (budget.trial h).v
  have j : a.c = 1/4 := by linear_combination (1/4:ℂ) * h.unit
  rw [sheet,Data.height,j,show (1/4:ℂ)+1/4+(1/4+1/4+1/4)*x+a.graph x s-1/2 =
    3/4*x+a.graph x s by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_ofNat]
  linarith

theorem sheet_le (h : Params a) (l : ‖s‖ ≤ 23/10^7) (v : ‖x‖ ≤ 1/10) :
    ‖sheet a s x‖ ≤ 63/100 := by
  have t := norm_sub_norm_le (sheet a s x) (1/2)
  rw [norm_div,norm_one,Complex.norm_ofNat] at t
  linarith only [t,sheet_center h l v]

theorem sheet_slope (h : Params a) (l : ‖s‖ ≤ 23/10^7) (v : ‖x‖ ≤ 6/100) :
    ‖deriv (sheet a s) x‖ ≤ 4 := by
  let f := fun z => sheet a s (x+z)-1/2
  have b : Cauchy.Hol f (1/25) := by
    intro z _
    exact (((sheet_diff a s (x+z)).comp z
      (differentiableAt_const _ |>.add differentiableAt_id)).sub
        (differentiableAt_const _)).differentiableWithinAt
  have e : ∀ z, ‖z‖ ≤ 1/25 → ‖f z‖ ≤ 13/100 :=
    fun z hz => sheet_center h l ((norm_add_le ..).trans (by linarith))
  have g : HasDerivAt (fun z => x+z) 1 0 := (hasDerivAt_id' _).const_add x
  have j : HasDerivAt f (deriv (sheet a s) x) 0 := by
    have k := ((sheet_diff a s (x+0)).hasDerivAt.comp 0 g).sub_const (1/2)
    simpa [f,Function.comp_def] using k
  rw [← j.deriv]
  exact (b.first (by norm_num) e).trans (by norm_num)

theorem sheet_lip (h : Params a) (l : ‖s‖ ≤ 23/10^7)
    (v : ‖x‖ ≤ 6/100) (w : ‖y‖ ≤ 6/100) :
    ‖sheet a s x-sheet a s y‖ ≤ 4*‖x-y‖ :=
  (convex_closedBall (0:ℂ) (6/100)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (sheet_diff a s z).hasDerivAt.hasDerivWithinAt)
    (fun _ k => sheet_slope h l (Cauchy.disk.mp k)) (Cauchy.disk.mpr w) (Cauchy.disk.mpr v)

theorem sheet_room (h : Params a) (l : Window x s) :
    Room s (a.column s) (x,sheet a s x) := by
  refine ⟨l.slow,?_,l.space,(sheet_le h l.slow (l.space.trans (by norm_num))).trans (by norm_num)⟩
  rw [a.column_eq x]
  exact (l.point _).trans ((budget.trial h).attack.trans (by norm_num))
end Inner.Flight


end
end RKPilot.Physical.Finite
