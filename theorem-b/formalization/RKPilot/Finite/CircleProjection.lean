module
public import RKPilot.Finite.CircleLift
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! Projection on an arbitrary graph in the invariant Lipschitz class. The estimates are in phase units. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

def slope (g : ℝ → ℝ) := ∀ x y, |g x-g y| ≤ 1300*|x-y|
structure Admissible (g : ℝ → ℝ) : Prop where
  per : Function.Periodic g 2
  strip : ∀ x, g x ∈ inside
  cone : slope g

theorem slope.lip {g : ℝ → ℝ} (h : slope g) : LipschitzWith 1300 g :=
  LipschitzWith.of_dist_le_mul (fun x y => h x y)

namespace Setup
variable (r : Setup) {p q x y z v : ℝ} {g : ℝ → ℝ}

def proj (p : ℝ) (g : ℝ → ℝ) (x : ℝ) := (r.advance p (x,g x)).1
def out (p : ℝ) (g : ℝ → ℝ) (x : ℝ) := (r.advance p (x,g x)).2
def shrink := 1-19/1000*r.k

theorem shrink_pos : 0 < r.shrink := by unfold shrink; linarith [r.step.2]
theorem shrink_lt : r.shrink < 1 := by unfold shrink; linarith [r.kpos]

theorem along_graph (hp : p ∈ pBox) (hg : Admissible g) (x y : ℝ) :
    |(r.proj p g x-x) - (r.proj p g y-y)| ≤ 65/10000*r.k*|x-y| ∧
    |r.out p g x-r.out p g y| ≤ 1300*|r.proj p g x-r.proj p g y| := by
  have h := r.estimate hp hp (X := (x,g x)) (Y := (y,g y))
    (inside_tube (hg.strip x)) (inside_tube (hg.strip y))
  obtain ⟨a,b⟩ := h
  simp only [sub_self,abs_zero,mul_zero,add_zero,inc] at a b
  have e := hg.cone x y
  have u := mul_nonneg r.kpos.le (abs_nonneg (x-y))
  have hi : |(r.proj p g x-x)-(r.proj p g y-y)| ≤ 65/10000*r.k*|x-y| := by
    unfold proj; linarith only [a,u,mul_le_mul_of_nonneg_left e r.kpos.le]
  have v := mul_le_mul_of_nonneg_left e (show 0 ≤ 1-25/1000*r.k by linarith [r.step.2])
  have he : |x-y| ≤ |r.proj p g x-r.proj p g y| + |(r.proj p g x-x)-(r.proj p g y-y)| := by
    have s := abs_sub (r.proj p g x-r.proj p g y) ((r.proj p g x-x)-(r.proj p g y-y))
    convert s using 2; ring
  unfold proj at he hi
  exact ⟨hi,by unfold out proj; linarith only [b,u,hi,he,v]⟩

theorem proj_bound (hp : p ∈ pBox) (hg : Admissible g) (hxy : x ≤ y) :
    (1-65/10000*r.k)*(y-x) ≤ r.proj p g y-r.proj p g x ∧
    r.proj p g y-r.proj p g x ≤ (1+65/10000*r.k)*(y-x) := by
  have a := (r.along_graph hp hg y x).1
  rw [abs_of_nonneg (sub_nonneg.mpr hxy),abs_le] at a
  constructor <;> linarith [a.1,a.2]

theorem proj_mono (hp : p ∈ pBox) (hg : Admissible g) : StrictMono (r.proj p g) := by
  intro x y h
  have pos : 0 < 1-65/10000*r.k := by linarith [r.step.2]
  exact sub_pos.mp ((mul_pos pos (sub_pos.mpr h)).trans_le (r.proj_bound hp hg h.le).1)

theorem proj_bijective (hp : p ∈ pBox) (hg : Admissible g) : Function.Bijective (r.proj p g) := by
  refine ⟨(r.proj_mono hp hg).injective,fun t => ?_⟩
  let F := fun x => t-(r.proj p g x-x)
  have c : ContractingWith (1/50 : ℝ≥0) F := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Real.dist_eq,Real.dist_eq]
    unfold F
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact (r.along_graph hp hg x y).1.trans (mul_le_mul_of_nonneg_right
      (by norm_num; linarith [r.step.2]) (abs_nonneg _))
  let x := c.fixedPoint F
  have eq : t-(r.proj p g x-x) = x := c.fixedPoint_isFixedPt
  exact ⟨x,by linarith⟩

theorem proj_period (p : ℝ) (hg : Admissible g) (x : ℝ) :
    r.proj p g (x+2) = r.proj p g x+2 ∧ r.out p g (x+2) = r.out p g x := by
  have h : r.advance p (x+2,g (x+2)) = (r.proj p g x+2,r.out p g x) := by
    rw [hg.per x]; exact r.advance_period p (x,g x)
  have e := congrArg Prod.snd h
  exact ⟨congrArg Prod.fst h,e⟩

theorem transverse (hp : p ∈ pBox) (hq : q ∈ pBox) (x : ℝ)
    (hz : z ∈ tube) (hv : v ∈ tube) :
    1300*|(r.advance p (x,z)).1-(r.advance q (x,v)).1| +
      |(r.advance p (x,z)).2-(r.advance q (x,v)).2| ≤
        r.shrink*|z-v| + 32/100*r.k*r.η*|p-q| := by
  obtain ⟨a,b⟩ := r.estimate hp hq (X := (x,z)) (Y := (x,v)) hz hv
  simp only [inc,sub_sub_sub_cancel_right,sub_self,abs_zero,mul_zero,zero_add] at a b
  unfold shrink
  linarith only [a,b,mul_nonneg r.kpos.le (abs_nonneg (z-v)),
    mul_nonneg (mul_nonneg r.kpos.le r.epos.le) (abs_nonneg (p-q))]

end Setup

end Circle

end
end RKPilot.Physical.Finite
