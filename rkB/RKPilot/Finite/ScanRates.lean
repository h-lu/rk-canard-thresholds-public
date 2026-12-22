module
public import RKPilot.Finite.ScanImplicit

/-! Derivatives of the stationary chain and step positions, including their one-sided endpoint values. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Scan
open scoped Matrix.Norms.Elementwise
variable {q d t y k z : ℝ}

theorem linear_first {x : Point} {v b : Plane} (z0 : system t x = 0)
    (eq : b + v.1 • chain t x + v.2 • slope t x = 0) :
    v.1 * (-(chain t x).1) = b.1 := by
  have a := congrArg Prod.fst eq
  simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,at_peak z0,mul_zero,add_zero,
    Prod.fst_zero] at a
  linarith only [a]

theorem linear_second {x : Point} {v : Plane} (z0 : system t x = 0)
    (c : (chain t x).1 ≠ 0)
    (eq : gain t x + v.1 • chain t x + v.2 • slope t x = 0) :
    v.2 * (-(slope t x).2) = transverse t x := by
  have a := congrArg Prod.snd eq
  simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,Prod.snd_zero] at a
  unfold transverse
  rw [← linear_first z0 eq]
  field_simp
  linarith only [congrArg (· * (chain t x).1) a,a]

namespace Region
variable (r : Region t) (hq : q ∈ qRange) (hy : y ∈ yRange)
include r hq hy

theorem gain_rates :
    ∃ v : Plane, HasDerivWithinAt (fun u => selected u t y) v qRange q ∧
      0 < v.1 ∧ v.2 ∈ Ioo (19/10) (21/10) := by
  obtain ⟨_,_,a⟩ := r.branch hq hy
  obtain ⟨v,d,e⟩ := a.gain_rate
  have b := (r.data q hq y hy).chosen
  have m : Margins t (meeting q t y) := b.tests r
  have nc : (chain t (meeting q t y)).1 < 0 := b.chain_negative
  have ns : (slope t (meeting q t y)).2 < 0 := b.curve_negative
  have h : |(slope t (meeting q t y)).2 + 2| < 3/100 := b.curve_margin
  have l := linear_first (x := meeting q t y) b.zero e
  have k := linear_second b.zero nc.ne e
  have c := abs_lt.mp h
  refine ⟨v,d,?_,?_⟩
  · apply (mul_lt_mul_iff_left₀ (neg_pos.mpr nc)).mp
    rw [zero_mul,l]
    exact lt_trans (by norm_num) m.gain_bound
  change v.2 * (-(slope t (meeting q t y)).2) = transverse t (meeting q t y) at k
  constructor <;> apply (mul_lt_mul_iff_left₀ (neg_pos.mpr ns)).mp <;>
    linarith only [k,m.slope_bound.1,m.slope_bound.2,c.1,c.2]

theorem slow_rates :
    ∃ v : Plane, HasDerivWithinAt (fun u => selected q t u) v yRange y ∧
      y * v.1 ∈ Ioo (-1/9000) (-(1/10^6)) := by
  obtain ⟨_,_,a⟩ := r.branch hq hy
  obtain ⟨v,d,e⟩ := a.slow_rate
  have b := (r.data q hq y hy).chosen
  have m : y*(slow t (meeting q t y)).1 ∈ Ioo (-(3/10000)) (-(5/10^6)) :=
    (b.tests r).slow_bound
  have nc : (chain t (meeting q t y)).1 < 0 := b.chain_negative
  have h : |(chain t (meeting q t y)).1 + 3| < 55/10^6 := b.chain_margin
  have l : v.1 * (-(chain t (meeting q t y)).1) = (slow t (meeting q t y)).1 :=
    linear_first b.zero e
  have c := abs_lt.mp h
  refine ⟨v,d,?_⟩
  constructor <;> apply (mul_lt_mul_iff_left₀ (neg_pos.mpr nc)).mp <;>
    linarith only [congrArg (y * ·) l,m.1,m.2,c.1,c.2]

theorem step_derivative :
    derivWithin (fun q' => location q' t y) qRange q ∈ Ioo (19/10) (21/10) := by
  obtain ⟨_,d,_,b⟩ := r.gain_rates hq hy
  unfold location
  rwa [(second_within d).derivWithin (unique_gain hq)]

theorem slow_derivative :
    y * derivWithin (level q t) yRange y ∈ Ioo (-1/9000) (-(1/10^6)) := by
  obtain ⟨_,d,b⟩ := r.slow_rates hq hy
  unfold level
  rwa [(first_within d).derivWithin (unique_y hy)]

end Region

end Scan

end
end RKPilot.Physical.Finite
