module
public import RKPilot.Finite.FocusSlow

/-! Endpoint estimates. At the large-step end the quartic term is removed exactly before interval evaluation. -/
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

set_option maxHeartbeats 1000000

theorem near_test (s : Scan.Slice q d t y) (h : z ∈ Ioc 0 (80*y))
    (k : kStep y z ≤ 1/4) :
    expansion q d t y z ∈ box (-8/100) (8/100) := by
  obtain ⟨_,_,_,_⟩ := rationals s
  have hy := argument_pos s.arg
  have a : z ≤ 8*y := by
    rw [kStep,div_le_iff₀ hy] at k
    unfold e at k; linarith
  have b : z ∈ box 0 9 := by
    norm_num [box,IntervalRat.mem_def]
    exact ⟨h.1.le,by linarith only [a,show y ≤ 10201/10000 from s.arg.2]⟩
  have r : kStep y z ∈ box 0 (1/4) := by
    norm_num [box,IntervalRat.mem_def]
    exact ⟨(Scan.k_valid s.arg h).1.le,k⟩
  have m (x : ℝ) : x*z^3/y^2 = x*z*(32*kStep y z)^2 := by
    unfold kStep e; ring
  rw [expansion,m]
  simp only [pow_succ,pow_zero]
  flow_bound

theorem far_divide (q d t y z : ℝ) (hz : 0 < z) (hy : 0 < y) :
    expansion q d t y z / z^2 + 2/3225 * kStep y z ^ 2 =
    (14067/117440512*q+5177/470312500*t-9135/134217728*z)*y/z -
    6075/134217728*d*y/z^2 + 32768/11337890625*t*z/y^2 +
    (17214849/4503599627370496*q+2333853/3607101440000000*t-
      1320745581/387309567953862656*z)*y^2/z -
    8620425/9007199254740992*d*y^2/z^2 +
    (t/258000000000-339/73873437491200*z)*z/y - tiny y*d*t/z := by
  unfold expansion kStep e tiny
  field_simp
  ring

theorem far_test (s : Scan.Slice q d t y) (h : z ∈ Ioc 0 (80*y))
    (k : 1/4 ≤ kStep y z) :
    expansion q d t y z / z^2 + 2/3225 * kStep y z ^ 2 ∈ box (-1/100) (1/100) := by
  obtain ⟨_,_,_,_⟩ := rationals s
  have hy := argument_pos s.arg
  have b : z ∈ box 4 82 := by
    norm_num [box,IntervalRat.mem_def]
    rw [kStep,le_div_iff₀ hy] at k
    unfold e at k
    constructor <;> linarith only [h.2,k,show y ≤ 10201/10000 from s.arg.2,show 1/2 ≤ y from s.arg.1]
  rw [far_divide _ _ _ _ _ h.1 hy]
  simp only [tiny,sq]
  flow_bound

end Focus

end Inner

end
end RKPilot.Physical.Finite
