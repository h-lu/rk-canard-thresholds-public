module
public import RKPilot.Finite.FocusEnds

/-! Tolerances in the normalized physical reading that suffice on each one-dimensional scan. -/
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

open Scan
variable {q d t y k z : ℝ}

structure Close (t : ℝ) (x : Point) : Prop where
  step : |(slope t x).1 - (4*x.1.1-2*x.2.2+dz x.1.1 x.2.1 t x.1.2 x.2.2)| ≤ 2/10^6
  curve : |(slope t x).2 - (-2+dzz t x.1.2 x.2.2)| ≤ 1/10^4
  chain : |(Scan.chain t x).1 - (-3+dd t x.1.2 x.2.2)| ≤ 2/10^6
  gain : |(Scan.gain t x).1 - (4*x.2.2+dq x.1.2 x.2.2)| ≤ 2/10^6
  slow : |x.1.2*(Scan.slow t x).1 - log_y x.1.1 x.2.1 t x.1.2 x.2.2| ≤ 2/10^6
  mixed_d : |(Scan.chain t x).2 - dzd t x.1.2| ≤ 1/10^4
  mixed_q : |(Scan.gain t x).2 - (4+dzq x.1.2)| ≤ 1/10^4

structure Accuracy (t : ℝ) : Prop where
  moment : t ∈ tRange
  value : ∀ q d y, Slice q d t y → ∀ z ∈ Ioc 0 (80*y),
    |normalized q d t y z - principal q d t y z| ≤ 3/10^5
  columns : ∀ q d y, Slice q d t y → ∀ z ∈ Icc (1/4) 4, Close t (pt q d y z)

namespace Accuracy
open RKPilot.Enclosure LeanCert.Core
variable (m : Accuracy t) (s : Slice q d t y)
include m s

theorem value_eq (h : z ∈ Ioc 0 (80*y)) :
    |error q d t y z - expansion q d t y z| ≤ 3/10^5 := by
  rw [error,sub_sub]
  exact m.value _ _ _ s z h

theorem slope_eq (h : z ∈ Icc (1/4) 4) :
    |discrepancy q d t y z - dz q d t y z| ≤ 2/10^6 := by
  rw [discrepancy,sub_sub]
  exact (m.columns _ _ _ s z h).step

theorem bands : Bands q d t y := by
  refine ⟨s,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z h k
    have c := near_test s h k
    norm_num [RKPilot.Enclosure.box,IntervalRat.mem_def] at c
    have a := abs_le.mp (m.value_eq s h)
    rw [abs_lt]; constructor <;> linarith
  · intro z h k
    have a := abs_le.mp (m.value_eq s h)
    have c := far_test s h k
    norm_num [RKPilot.Enclosure.box,IntervalRat.mem_def] at c
    have g : 4 ≤ z := by
      rw [kStep,le_div_iff₀ (argument_pos s.arg)] at k
      unfold e at k
      linarith only [k,show 1/2 ≤ y from s.arg.1]
    have b : 16 ≤ z^2 := by nlinarith
    have u : |(error q d t y z - expansion q d t y z)/z^2| ≤ 1/100 := by
      rw [abs_div,abs_of_nonneg (sq_nonneg z),div_le_iff₀ (sq_pos_of_pos h.1)]
      linarith only [b,m.value_eq s h]
    rw [sub_div,abs_le] at u
    rw [abs_lt]; constructor <;> linarith
  · intro z h
    have c := flank_slope s h
    norm_num [RKPilot.Enclosure.box,IntervalRat.mem_def] at c
    have a := abs_le.mp (m.slope_eq s h)
    rw [abs_mul,abs_of_nonneg (by linarith only [h.1] : 0 ≤ z)]
    exact lt_of_le_of_lt (mul_le_mul h.2 (show |discrepancy q d t y z| ≤ 2/100 by
      rw [abs_le]; constructor <;> linarith) (abs_nonneg _) (by norm_num)) (by norm_num)
  · intro z h
    have c := core_error s h
    norm_num [RKPilot.Enclosure.box,IntervalRat.mem_def] at c
    have a := abs_le.mp (m.value_eq s (Ioo_subset_Ioc_self (s.box_mem (core_band h)).2.2.2))
    simp only [pt] at a
    rw [abs_lt]; constructor <;> linarith
  · intro z h
    have c := core_slope s h
    norm_num [RKPilot.Enclosure.box,IntervalRat.mem_def] at c
    have a := abs_le.mp (m.slope_eq s (core_band h))
    rw [abs_lt]; constructor <;> linarith
  · intro z h
    have u := Ioo_subset_Icc_self h
    have c := curve_bound s u
    norm_num [RKPilot.Enclosure.box,IntervalRat.mem_def] at c
    have a := abs_le.mp (m.columns _ _ _ s z (core_band u)).curve
    simp only [pt] at a ⊢
    rw [abs_lt]; constructor <;> linarith
  intro z h
  have c := chain_bound s h
  norm_num [RKPilot.Enclosure.box,IntervalRat.mem_def] at c
  have a := abs_le.mp (m.columns _ _ _ s z (core_band h)).chain
  simp only [pt] at a ⊢
  rw [abs_lt]; constructor <;> linarith

end Accuracy

end Focus

end Inner

end
end RKPilot.Physical.Finite
