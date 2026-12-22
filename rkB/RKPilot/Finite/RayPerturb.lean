module
public import RKPilot.Finite.RayProfile

/-! Analytic tests at a vertically displaced graph, with independent affine height and attack perturbations. -/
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

open Line (Q D Y)
open Motion.Road
variable {x v : Point} {t : ℝ} {w : Wing} {j : Plane} {b a c d f : ℝ} {r : ℂ}

def bid (t : ℝ) (x v : Point) (j : Plane) (a c : ℝ) (r : ℂ) :=
  ask t x v (tau j r) + ((a:ℂ)+tau j r*c)
def incident (t : ℝ) (x v : Point) (w : Wing) (b : ℝ) (j : Plane) (d f : ℝ) (r : ℂ) :=
  graphLine t x v w b j r + ((d:ℂ)+r*f)
def check (t : ℝ) (x v : Point) (w : Wing) (b : ℝ) (j : Plane) (a c d f : ℝ) (r : ℂ) :=
  Flight.residual w (Q x v (tau j r)) (D x v (tau j r)) t (Y x v (tau j r)) (K x v (tau j r))
    (bid t x v j a c r) (position b j r) (incident t x v w b j d f r)

structure Probe (t : ℝ) (x v : Point) (w : Wing) (b : ℝ) (j : Plane) (a c d f : ℝ) : Prop where
  ray : Ray t x v
  short : Short j
  loc : b ∈ Carry.central
  attack : |a| ≤ Lane.move
  change : |c| ≤ 2/10^110
  height : S t x v w (Motion.base b)+d ∈ Finite.inside
  slope : |f| ≤ 20000

namespace Probe
variable (u : Probe t x v w b j a c d f)
include u

theorem distance : |d| ≤ 4/10 := by
  have i := surface_in w u.ray.valid u.ray.legal (extended_sub u.loc)
  have h := u.height
  rw [S_zero] at h
  rw [abs_le]
  constructor <;> linarith only [i.1,i.2,h.1,h.2]

theorem safe (h : ‖r‖ ≤ 1/10^7) : Flight.Ready (Q x v (tau j r)) (D x v (tau j r)) t
    (Y x v (tau j r)) (K x v (tau j r)) (bid t x v j a c r) (position b j r)
    (incident t x v w b j d f r) := by
  have i := (tau_bound u.short r).trans (h.trans (by norm_num : (1/10^7:ℝ) ≤ 1/25))
  have g := u.ray.panel i
  have k := u.ray.K_bound i
  have z : ‖position b j r‖ ≤ 3/100 := (position_bound u.loc u.short r).trans (by linarith)
  refine ⟨g,k,?_,z,?_⟩
  · refine (norm_add_le ..).trans ((add_le_add (u.ray.ask_cap i) (norm_add_le ..)).trans ?_)
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have m := u.attack
    unfold Lane.move at m
    linarith only [m,mul_le_mul i u.change (abs_nonneg _) (by norm_num)]
  have m := Flight.graph_cap w g k (z.trans (by norm_num))
  refine (norm_add_le ..).trans ((add_le_add m (norm_add_le ..)).trans ?_)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  linarith only [u.distance,mul_le_mul h u.slope (abs_nonneg _) (by norm_num)]

theorem test_diff (h : ‖r‖ ≤ 1/10^8) :
    DifferentiableAt ℂ (check t x v w b j a c d f) r := by
  apply Flight.residual_diff (q := Q x v ∘ tau j) (d := D x v ∘ tau j)
    (y := Y x v ∘ tau j) (k := K x v ∘ tau j) (p := bid t x v j a c)
    (D := position b j) (z := incident t x v w b j d f)
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖r‖ < 1/10^7 by linarith))] with i hi
  have m : ‖i‖ < 1/10^7 := hi
  have n := (tau_bound u.short i).trans (m.le.trans (by norm_num : (1/10^7:ℝ) ≤ 1/25))
  have e : DifferentiableAt ℂ (tau j) i := by unfold tau; fun_prop
  refine ⟨u.safe m.le,(line_diff _ _ _).comp i e,(line_diff _ _ _).comp i e,
    (line_diff _ _ _).comp i e,(u.ray.K_diff n).comp i e,?_,?_,?_⟩
  · exact ((u.ray.ask_diff n).comp i e).add (differentiableAt_const _ |>.add (e.mul_const _))
  · unfold position; fun_prop
  exact (u.ray.graph_diff w b n).add (by fun_prop)

theorem estimate (q : size Motion.scale j ≤ 1) : Cauchy.Estimate (check t x v w b j a c d f) (1/10^8)
    (2*(|d|+1/10^8*|f|)+1/2*(|a|+1/10^28*|c|+1/10^254)) := by
  refine ⟨by norm_num,fun _ h => (u.test_diff (Cauchy.disk.mp h)).differentiableWithinAt,?_⟩
  intro z hz
  have s := u.safe (hz.trans (by norm_num))
  have v' : ‖K x v (tau j z)‖ ≤ 1/2 := by
    rw [K,norm_div,norm_mul,div_le_iff₀ (norm_pos_iff.mpr s.panel.nz)]
    norm_num [e]
    linarith only [s.panel.lower,(u.ray.toLine.step ((tau_bound u.short z).trans
      (hz.trans (by norm_num)))).2]
  refine (Flight.defect w s.panel s.duration s.attack s.position s.height).trans ?_
  have e : incident t x v w b j d f z - graphLine t x v w b j z = (d:ℂ)+z*f :=
    add_sub_cancel_left .. 
  have i : bid t x v j a c z - ask t x v (tau j z) = (a:ℂ)+tau j z*c := add_sub_cancel_left ..
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul v' (add_le_add ?_ le_rfl) (by positivity) (by norm_num))
  · change ‖incident t x v w b j d f z-graphLine t x v w b j z‖ ≤ _
    rw [e]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hz (abs_nonneg _))
  change ‖bid t x v j a c z-ask t x v (tau j z)‖ ≤ _
  rw [i]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have m := (first_le Motion.scale j).trans q
  unfold Motion.scale at m
  have k : ‖tau j z‖ ≤ 1/10^28 := by
    rw [tau,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    linarith only [mul_le_mul_of_nonneg_right hz (abs_nonneg j.1),m]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right k (abs_nonneg _))

end Probe
end Ray


end Focus

end Inner

end
end RKPilot.Physical.Finite
