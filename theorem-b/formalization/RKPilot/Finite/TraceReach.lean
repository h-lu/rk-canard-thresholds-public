module
public import RKPilot.Finite.TraceInlet

/-! A one-step bound for tracking a trial graph by genuine incoming RK iterates. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

open Circle RKPilot.Enclosure LeanCert.Core

theorem raw_vertical (r : Circle.Setup) {p x z v : ℝ} (hp : p ∈ pBox)
    (hx : x ∈ rawArc) (hz : z ∈ tube) (hv : v ∈ tube) :
    |(r.discrete p (x,z)).1 - (r.discrete p (x,v)).1| ≤ r.k*|z-v| ∧
    |(r.discrete p (x,z)).2 - (r.discrete p (x,v)).2| ≤ (1+7*r.k)*|z-v| := by
  by_cases a : z = v
  · simp [a]
  have h := sub_ne_zero.mpr a
  let c : RK.Chord r.w r.T r.η r.k := ⟨r.data hp hx hv,r.data hp hx hz,z-v,h⟩
  have d : c.D = 0 := by change (distU x-distU x)/_ = _; simp
  have z₀ : c.z = 1 := div_self h
  have p₀ : c.p = 0 := by change (p-p)/_ = _; simp
  have small : c.Small := by constructor <;> norm_num [d,z₀,p₀,box,IntervalRat.mem_def]
  have f := small.Fi_bound
  have e := c.r.η_mem
  have b : r.η/width*c.Fi ∈ box (-1) 1 := by unfold width; flow_bound
  have g := small.V_bound
  norm_num [box,IntervalRat.mem_def] at b g
  have k := r.kpos
  constructor
  · have eq : (r.discrete p (x,z)).1 - (r.discrete p (x,v)).1 = r.k*(r.η/width*c.Fi)*(z-v) := by
      rw [← sub_sub_sub_cancel_right _ _ x]
      change inc (x,z) (r.discrete p (x,z)) - inc (x,v) (r.discrete p (x,v)) = _
      rw [r.discrete_fst hp hx hz,r.discrete_fst hp hx hv,c.Fi_eq]
      change r.k*(r.η*c.t.Fi/width) - r.k*(r.η*c.r.Fi/width) =
        r.k*(r.η/width*((c.t.Fi-c.r.Fi)/(z-v)))*(z-v)
      unfold width
      field_simp
    rw [eq,abs_mul,abs_mul r.k,abs_of_pos k]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact mul_le_of_le_one_right k.le (abs_le.mpr b)
  have eq : (r.discrete p (x,z)).2 - (r.discrete p (x,v)).2 = (1 + r.k*c.V)*(z-v) := by
    rw [(r.data_next hp hx hz).1,(r.data_next hp hx hv).1,← z₀,← c.next_eq]
    exact (div_mul_cancel₀ _ h).symm
  rw [eq,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith only [k,mul_le_mul_of_nonneg_left g.1 k.le,mul_le_mul_of_nonneg_left g.2 k.le]

theorem jump (r : Circle.Setup) (p D z : ℝ) :
    r.discrete p (angle D,z) = (angle (r.travel p D z),r.rise p D z) := by
  simp only [Setup.discrete,Setup.motion,Setup.travel,Setup.rise,RK.nextD,dist_angle]
  congr 1
  unfold angle width; ring

abbrev tailArc := Icc (-14/100:ℝ) 0

theorem angle_tail {D : ℝ} (h : D ∈ corridor) : angle D ∈ tailArc := by
  unfold angle width
  constructor <;> linarith only [h.1,h.2]

theorem raw_tail : tailArc ⊆ rawArc := Icc_subset_Icc_left (by norm_num)

def Tracks (r : Circle.Setup) (p : ℝ) (g : ℝ → ℝ) (L ε : ℝ) : Prop :=
  ∀ x ∈ tailArc, ∀ z ∈ inside, (r.discrete p (x,z)).1 ∈ tailArc →
    |(r.discrete p (x,z)).2 - g (r.discrete p (x,z)).1| ≤
      (1+(7+L)*r.k)*|z-g x| + ε*r.k^3

theorem track_trial (r : Circle.Setup) {p L ε b : ℝ} {g : ℝ → ℝ} (hp : p ∈ pBox)
    (h : ∀ x ∈ tailArc, g x ∈ tube ∧ (r.discrete p (x,g x)).1 ∈ Icc (-14/100) b ∧
      |(r.discrete p (x,g x)).2-g (r.discrete p (x,g x)).1| ≤ ε*r.k^3)
    (hb : 0 < b) (hL : 0 ≤ L)
    (lip : ∀ x ∈ Icc (-14/100) b, ∀ y ∈ Icc (-14/100) b, |g x-g y| ≤ L*|x-y|) :
    Tracks r p g L ε := by
  intro x hx z hz u
  obtain ⟨a,i,e⟩ := h x hx
  obtain ⟨t,v⟩ := raw_vertical r hp (raw_tail hx) (inside_tube hz) a
  have q := lip _ (Icc_subset_Icc_right hb.le u) _ i
  have j := q.trans (mul_le_mul_of_nonneg_left t hL)
  rw [abs_sub_comm (g (r.discrete p (x,z)).1)] at j
  have b₁ := abs_sub_le (r.discrete p (x,z)).2 (r.discrete p (x,g x)).2 (g (r.discrete p (x,g x)).1)
  have b₂ := abs_sub_le (r.discrete p (x,z)).2 (g (r.discrete p (x,g x)).1) (g (r.discrete p (x,z)).1)
  linarith only [b₁,b₂,v,j,e]

end Trace

end
end RKPilot.Physical.Finite
