module
public import RKPilot.Finite.RayLane

/-! Complex control lines and a common analytic bound for the physical attack. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

namespace Focus
open Pack (Book Key)
open Pack.Certificate

open Motion Scan
open scoped Matrix.Norms.Elementwise
namespace Ray
open Line (Q D Y Z)
variable {x v : Point} {t : ℝ} {w : Wing} (l : Ray t x v)

def K (x v : Point) (r : ℂ) := (e:ℂ)*Z x v r/Y x v r
def ask (t : ℝ) (x v : Point) (r : ℂ) :=
  Flight.ladder (Q x v r) (D x v r) t (Y x v r) (K x v r)
def surf (t : ℝ) (x v : Point) (w : Wing) (r b : ℂ) :=
  Flight.graph w (Q x v r) (D x v r) t (Y x v r) (K x v r) b

@[simp] theorem Q_real (x v : Point) (r : ℝ) :
    Q x v r = ((point x v r).1.1:ℂ) := by simp [Line.Q,point,along]
@[simp] theorem D_real (x v : Point) (r : ℝ) :
    D x v r = ((point x v r).2.1:ℂ) := by simp [Line.D,point,along]
@[simp] theorem Y_real (x v : Point) (r : ℝ) :
    Y x v r = ((point x v r).1.2:ℂ) := by simp [Line.Y,point,along]
@[simp] theorem Z_real (x v : Point) (r : ℝ) :
    Z x v r = ((point x v r).2.2:ℂ) := by simp [Line.Z,point,along]
@[simp] theorem K_real (x v : Point) (r : ℝ) :
    K x v r = (duration x v r:ℂ) := by simp [K,duration,step,kStep]

@[simp] theorem ask_real (t : ℝ) (x v : Point) (r : ℝ) :
    ask t x v r = (P t x v r:ℂ) := by
  simp only [ask,Q_real,D_real,Y_real,K_real,Flight.ladder_real,P]

@[simp] theorem surf_real (t : ℝ) (x v : Point) (w : Wing) (r b : ℝ) :
    surf t x v w r b = (S t x v w (r,b):ℂ) := by
  simp only [surf,Q_real,D_real,Y_real,K_real,Flight.graph_real,S]

theorem line_diff (a b : ℝ) (r : ℂ) : DifferentiableAt ℂ (along a b) r := by
  unfold along; fun_prop

variable {r : ℂ}
include l

theorem K_diff (h : ‖r‖ ≤ 1/25) : DifferentiableAt ℂ (K x v) r :=
  ((line_diff _ _ _).const_mul _).div (line_diff _ _ _) (l.panel h).nz

theorem K_bound (h : ‖r‖ ≤ 1/25) : ‖K x v r‖ ≤ 5/2 := by
  rw [K,norm_div,norm_mul,div_le_iff₀ (norm_pos_iff.mpr (l.panel h).nz)]
  norm_num [e]
  linarith only [(l.panel h).lower,(l.toLine.step h).2]

theorem ask_diff (h : ‖r‖ ≤ 1/25) : DifferentiableAt ℂ (ask t x v) r :=
  Flight.ladder_diff _ (line_diff _ _ _) (line_diff _ _ _) (line_diff _ _ _) (l.K_diff h)
    (l.panel h).nz

theorem ask_cost (h : ‖r‖ ≤ 1/25) : ‖ask t x v r-pCenter‖ ≤ 1/10^5 :=
  (l.panel h).attack (show ‖(u:ℂ)*K x v r‖ ≤ 1 by
    rw [norm_mul]; norm_num [u]; linarith only [l.K_bound h])

theorem ask_cap (h : ‖r‖ ≤ 1/25) : ‖ask t x v r‖ ≤ 3/10 := by
  have i := norm_sub_norm_le (ask t x v r) (pCenter:ℂ)
  norm_num [pCenter] at i
  have j := l.ask_cost h
  norm_num [pCenter] at j
  linarith only [i,j]

theorem ask_estimate : Cauchy.Estimate (fun z => ask t x v z-pCenter) (1/25) (1/10^5) :=
  ⟨by norm_num,fun _ h => ((l.ask_diff (Cauchy.disk.mp h)).sub
    (differentiableAt_const _)).differentiableWithinAt,fun _ => l.ask_cost⟩
end Ray


end Focus

end Inner

end
end RKPilot.Physical.Finite
