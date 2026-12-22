module
public import RKPilot.Finite.MotionTilt

/-! Physical test curves for the fixed-target transport. All small quantities below are in scaled height, before division by the attack divisor. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
open Circle
open Carry (tip central extended collar sharp)
variable {w : Wing} {x y z : ℝ} {r : Road w} {S : Surface}

theorem first_add {Z : Surface} {b c : ℝ} (i : ContDiffAt ℝ 2 Z (base x))
    (j : ContDiffAt ℝ 2 S (base x)) (p : First Z x scale b) (q : First S x scale c) :
    First (error Z S) x scale (b+c) := by
  intro u
  rw [(tst_error i j u).1,add_mul]
  exact (abs_sub ..).trans (add_le_add (p u) (q u))

theorem second_add {Z : Surface} {b c : ℝ} (i : ContDiffAt ℝ 2 Z (base x))
    (j : ContDiffAt ℝ 2 S (base x)) (p : Second Z x scale b) (q : Second S x scale c) :
    Second (error Z S) x scale (b+c) := by
  intro u
  rw [(tst_error i j u).2,add_mul]
  exact (abs_sub ..).trans (add_le_add (p u) (q u))

theorem weight_ratio {η k : ℝ} (a : Carry.Link η k x y) :
    sharp η y ≤ 2*sharp η x := by
  have e : 9/4*y^2/η-3000*y ≤ Real.log 2+(9/4*x^2/η-3000*x) := by
    have j := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ a.finish a.fall.le 2) (by norm_num : (0:ℝ) ≤ 9/4)) a.ep.le
    linarith only [j,a.travel,Real.log_two_gt_d9]
  have m := Real.exp_le_exp.mpr e
  rwa [Real.exp_add,Real.exp_log (by norm_num)] at m

theorem Road.Mild.landing_curve (h : r.Mild) (hx : x ∈ run)
    (s : Second S x scale (10^20)) (u : Plane) :
    |(quad r.raw (lift r.inner x) (along r.inner x u)).1 +
      quad S (base x) u * (lin r.raw (lift r.inner x) up).1| ≤ 10^28*r.start.k*size scale u^2 := by
  have v := r.inner_height (run_sub hx)
  have c := r.raw_smooth (run_sub hx) v
  have g (q : Domain) (a : |q.1.1| ≤ 1) (d : |q.1.2| ≤ 1) (j : |q.2| ≤ 10000) :
      ‖quad r.raw (lift r.inner x) q‖ ≤ 10^25 := by
    unfold lift
    rw [← (Jet.along c q).second.deriv]
    exact (h.raw_line (run_sub hx) v a d j).second
  have a := curve_charge g u _ (axis_size (h.cost.fixed hx) (r.fine_side hx) u)
  have e := (r.raw_up (run_sub hx) v).1
  have i : |(lin r.raw (lift r.inner x) up).1| ≤ 1 := e.trans
    (by linarith only [mul_le_mul r.start.slow.2 r.start.step.2 r.start.kpos.le (by norm_num)])
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  exact (add_le_add (show |(quad r.raw (lift r.inner x) (along r.inner x u)).1| ≤
    10^25*size scale u^2 from (le_max_left ..).trans a)
    (mul_le_mul (s u) i (abs_nonneg _) (by positivity))).trans (by
      rw [mul_one,← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [h.lower]) (sq_nonneg _))

namespace Road
abbrev weight (r : Road w) (x : ℝ) := sharp r.start.η x
def centralPath (S : Surface) (x : ℝ) := S (base x)

abbrev valueTol : ℝ := 1/10^170
abbrev fineTol : ℝ := 1/10^138
abbrev coarseTol : ℝ := 1/10^121
abbrev bendTol : ℝ := 1/10^84

structure Profile (r : Road w) (S : Surface) : Prop where
  mild : r.Mild
  smooth : ∀ x ∈ central, ContDiffAt ℝ 2 S (base x)
  maps : MapsTo (centralPath S) central inside
  slope : ∀ x ∈ Carry.extended, ∀ y ∈ Carry.extended, |centralPath S x - centralPath S y| ≤ 5*|x-y|
  lateral : ∀ x ∈ central, |side S x| ≤ 5
  first : ∀ x ∈ central, First S x scale (10^4)
  second : ∀ x ∈ central, Second S x scale (10^20)
  defect : ∀ x ∈ central,
    |residual r.raw S ((base x),centralPath S x)| ≤ 1/10^175*r.start.k*r.weight x

def Near (r : Road w) (S : Surface) (x d : ℝ) :=
  |d| ≤ r.weight x*valueTol ∧ centralPath S x+d ∈ inside

def Tangent (r : Road w) (S : Surface) (b : ℝ) :=
  ∀ x ∈ central, ∀ d, Near r S x d → ∀ u,
    |deriv (test r.raw S x u d 0) 0| ≤ (1/10^5*r.start.k*r.weight x*b)*size scale u

def Curvature (r : Road w) (S : Surface) :=
  ∀ x ∈ central, ∀ d, Near r S x d → ∀ u p,
    |p| ≤ r.weight x*coarseTol*size scale u → |p| ≤ 20000*size scale u →
    |deriv (deriv (test r.raw S x u d p)) 0| ≤
      (1/10^90*r.start.k*r.weight x)*size scale u^2

theorem inside_diameter {x y : ℝ} (a : x ∈ inside) (b : y ∈ inside) : |x-y| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem Profile.comparison (a : r.Profile S) :
    Carry.Comparison r.start (r.p 0) (centralPath S) valueTol := by
  refine ⟨r.valid 0,by norm_num [valueTol],a.maps,a.slope,?_,?_⟩
  · intro t ht
    have m := Carry.collar_sub ht
    exact (inside_diameter (r.inner_height (Carry.central_sub m)) (a.maps m)).trans
      (by norm_num [valueTol])
  intro t ht
  change |residual r.raw S (base t,centralPath S t)| ≤ _
  have p : 0 < r.weight t := Real.exp_pos _
  refine (a.defect t ht).trans ?_
  unfold valueTol weight at *
  linarith only [mul_le_mul_of_nonneg_right r.start.slow.1 (mul_pos r.start.kpos p).le,
    mul_pos r.start.kpos p]

theorem Profile.near (a : r.Profile S) (h : x ∈ central) :
    r.Near S x (error r.inner S (base x)) := by
  obtain ⟨_,e⟩ := r.start.covered (r.valid 0)
  refine ⟨a.comparison.estimate (e x (Carry.central_sub h)) h.2,?_⟩
  rw [centralPath,error,add_sub_cancel]
  exact r.inner_height (Carry.central_sub h)

end Road

end Motion

end
end RKPilot.Physical.Finite
