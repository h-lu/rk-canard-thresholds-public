module
public import RKPilot.Finite.ScanFamily

/-! Localization and transversality at the unique core contact. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Scan
open scoped Matrix.Norms.Elementwise
variable {q d t y k z : ℝ}

def transverse (t : ℝ) (x : Point) :=
  (gain t x).2 - (chain t x).2 * (gain t x).1 / (chain t x).1

/-- The three numerical tests needed at a stationary point. -/
structure Margins (t : ℝ) (x : Point) : Prop where
  slow_bound : x.1.2*(slow t x).1 ∈ Ioo (-(3/10000)) (-(5/10^6))
  slope_bound : transverse t x ∈ Ioo (399/100) (401/100)
  gain_bound : 5 < (gain t x).1

structure Region (t : ℝ) : Prop where
  moment : t ∈ tRange
  data : ∀ q ∈ qRange, ∀ y ∈ yRange, Family q t y
  margins : ∀ x ∈ box, x.2.2 ∈ central → system t x = 0 → Margins t x
  mark : ∀ d ∈ dRange, |d-4/3| < 3/1000 → 0 < deriv (normalized qTop d t yMin) 2

namespace Critical

variable (a : Critical q t y d z)
include a

theorem data : Bands q d t y := a.family.bands d a.hd

theorem gain_distance : |z-2*q| < 61/200000 := by
  have b := a.data.location z a.hz
  unfold discrepancy at b
  rw [a.max.2.1.deriv,abs_lt] at b
  rw [abs_lt]
  constructor <;> linarith

theorem chain_distance : |3*d-4*q^2| < 4001/10^6 := by
  have b := a.data.height z a.hz
  unfold error at b
  rw [((a.max.2.2.2 z).mpr rfl).2,abs_lt] at b
  have l := abs_lt.mp a.gain_distance
  have m := mul_pos (sub_pos.mpr l.2) (sub_pos.mpr l.1)
  rw [abs_lt]
  constructor <;> linarith only [b.1,b.2,m,sq_nonneg (z-2*q)]

theorem chain_margin : |(chain t (pt q d y z)).1 + 3| < 55/10^6 := a.data.chain_bound z a.hz

theorem chain_negative : (chain t (pt q d y z)).1 < 0 := by
  linarith only [(abs_lt.mp a.chain_margin).2]

theorem curve_margin : |(slope t (pt q d y z)).2 + 2| < 3/100 := a.data.curve z a.max.1

theorem curve_negative : (slope t (pt q d y z)).2 < 0 := a.max.2.2.1

theorem regular_zero :
    Planar.det (chain t (pt q d y z)) (slope t (pt q d y z)) ≠ 0 := by
  unfold Planar.det
  rw [at_peak a.zero,zero_mul,sub_zero]
  exact (mul_pos_of_neg_of_neg a.chain_negative a.curve_negative).ne'

theorem tests (h : Region t) : Margins t (pt q d y z) := h.margins _ a.mem a.max.1 a.zero

theorem controls (h : Region t) :
    Planar.det (chain t (pt q d y z)) (gain t (pt q d y z)) ≠ 0 := by
  have b : (chain t (pt q d y z)).1 ≠ 0 := a.chain_negative.ne
  have c : 0 < transverse t (pt q d y z) :=
    lt_trans (by norm_num) (a.tests h).slope_bound.1
  have e : Planar.det (chain t (pt q d y z)) (gain t (pt q d y z)) =
      (chain t (pt q d y z)).1 * transverse t (pt q d y z) := by
    unfold Planar.det transverse
    field_simp
  rw [e]
  exact mul_ne_zero b c.ne'

theorem signed_at (h : Region t) : signed q d t y (kStep y z) := by
  refine signed_contact h.moment a.mem a.zero a.curve_negative ?_ (a.controls h)
  have m : y*(slow t (pt q d y z)).1 < -(5/10^6) := (a.tests h).slow_bound.2
  exact neg_of_mul_neg_right (m.trans (by norm_num)) (argument_pos a.family.arg).le

end Critical

theorem y_min : yMin ∈ yRange := by constructor <;> norm_num [yMin,yMax]
theorem y_max : yMax ∈ yRange := by constructor <;> norm_num [yMin,yMax]
theorem q_min : qBot ∈ qRange := by constructor <;> norm_num [qBot]
theorem q_max : qTop ∈ qRange := by constructor <;> norm_num [qTop]

theorem Region.low_gain (r : Region t) : location qBot t yMin < 38/25 := by
  have b := (abs_lt.mp (r.data qBot q_min yMin y_min).chosen.gain_distance).2
  unfold qBot at *
  linarith only [b]

theorem Region.high_gain (r : Region t) : 2 < location qTop t yMin := by
  have a := (r.data qTop q_max yMin y_min).chosen
  have h : |level qTop t yMin-4/3| < 3/1000 := by
    have b := abs_lt.mp a.chain_distance
    rw [abs_lt]
    unfold qTop at *
    constructor <;> linarith only [b.1,b.2]
  have u := r.mark _ a.hd h
  have dec : StrictAntiOn (deriv (normalized qTop (level qTop t yMin) t yMin)) core :=
    strictAntiOn_of_deriv_neg (convex_Icc ..) a.data.signs.slopeContinuous
      (by rw [interior_Icc]; exact a.data.signs.curvature)
  exact dec.lt_iff_gt a.hz (by constructor <;> norm_num) |>.mp (by rw [a.max.2.1.deriv]; exact u)

end Scan

end
end RKPilot.Physical.Finite
