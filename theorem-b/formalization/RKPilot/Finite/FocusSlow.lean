module
public import RKPilot.Finite.FocusSigns

/-! Combine the leading terms of the logarithmic slow derivative before enclosing them at a stationary zero. -/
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

open RKPilot.Enclosure LeanCert.Core
variable {q d t y z : ℝ}

structure Nearby (q d t y z : ℝ) : Prop extends Scan.Slice q d t y where
  band : z ∈ box (1499/1000) (2001/1000)
  small_q : q-z/2 ∈ box (-1/5000) (1/5000)
  small_d : d-z^2/3 ∈ box (-3/1000) (3/1000)

theorem nearby (s : Scan.Slice q d t y) (a : |z-2*q| < 61/200000)
    (b : |4*q*z-3*d-z^2| < 4/1000) : Nearby q d t y z := by
  have i := s.gain_mem
  norm_num [qRange] at i
  rw [abs_lt] at a b
  have m : z ∈ Icc (1499/1000) (2001/1000) := by constructor <;> linarith
  have c := mul_le_mul_of_nonneg_left a.1.le (show 0 ≤ z by linarith [m.1])
  have e := mul_le_mul_of_nonneg_left a.2.le (show 0 ≤ z by linarith [m.1])
  refine ⟨s,?_,?_,?_⟩ <;> norm_num [box,IntervalRat.mem_def] <;>
    constructor <;> linarith only [a.1,a.2,m.1,m.2,b.1,b.2,c,e]

theorem combine_terms (q d t y z : ℝ) :
    log_y q d t y z =
    y*z*(z*(14067/117440512/2-9135/134217728-6075/134217728/3)+5177/470312500*t) -
    2*(32768/11337890625*t-z/1651200)*z^3/y^2 +
    14067/117440512*(q-z/2)*y*z - 6075/134217728*(d-z^2/3)*y +
    tail_y q d t y z := by
  unfold log_y
  ring

set_option maxHeartbeats 900000 in
theorem slow_test (s : Nearby q d t y z) :
    log_y q d t y z ∈ box (-29/10^5) (-1/10^5) := by
  obtain ⟨_,_,_,_⟩ := rationals s.toSlice
  have j := s.band
  have i := s.small_q
  have l := s.small_d
  rw [combine_terms]
  simp only [tail_y,pow_succ,pow_zero] at l ⊢
  flow_bound

end Focus

end Inner

end
end RKPilot.Physical.Finite
