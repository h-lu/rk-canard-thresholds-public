module
public import RKPilot.Finite.RootTypes

/-! Arithmetic of the normalized bands of the positive-step count. Every numerical inequality here concerns the true normalized roots. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Scan
open scoped Matrix.Norms.Elementwise
variable {q d t y k z l r : ℝ}

abbrev core := Icc (1:ℝ) (5/2)
abbrev central := Ioo (1:ℝ) (5/2)
abbrev qTop : ℝ := 1+1/75000
abbrev qBot : ℝ := 3/4
abbrev dOpen := Ioo (1/2:ℝ) (3/2)

def error (q d t y z : ℝ) := normalized q d t y z - (4*q*z-3*d-z^2)
def discrepancy (q d t y z : ℝ) := deriv (normalized q d t y) z - (4*q-2*z)

structure Slice (q d t y : ℝ) : Prop where
  gain_mem : q ∈ qRange
  chain_mem : d ∈ dRange
  moment_mem : t ∈ tRange
  arg : y ∈ yRange

/-- Value and derivative enclosures used on a single slice. Their domains
end at the original physical step cutoff. -/
structure Bands (q d t y : ℝ) : Prop extends Slice q d t y where
  near : ∀ z ∈ Ioc 0 (80*y), kStep y z ≤ 1/4 → |error q d t y z| < 1/10
  far : ∀ z ∈ Ioc 0 (80*y), 1/4 ≤ kStep y z →
    |error q d t y z / z^2 + 2/3225 * kStep y z ^ 2| < 1/20
  flanks : ∀ z ∈ Icc (1/4) 4, |z*discrepancy q d t y z| < 1/5
  height : ∀ z ∈ core, |error q d t y z| < 4/1000
  location : ∀ z ∈ core, |discrepancy q d t y z| < 61/100000
  curve : ∀ z ∈ central, |(slope t (pt q d y z)).2+2| < 3/100
  chain_bound : ∀ z ∈ core, |(chain t (pt q d y z)).1+3| < 55/10^6

theorem small_step (hy : y ∈ yRange) (h : z ≤ 4) : kStep y z ≤ 1/4 := by
  rw [kStep,div_le_iff₀ (argument_pos hy)]
  have b : 1/2 ≤ y := hy.1
  unfold e; linarith

namespace Slice
variable (s : Slice q d t y)
include s

theorem box_mem (h : z ∈ Icc (1/4) 4) : pt q d y z ∈ box :=
  in_box s.gain_mem s.chain_mem s.arg h

theorem regular (h : z ∈ Icc (1/4) 4) : ContDiffAt ℝ 2 (normalized q d t y) z :=
  smooth_z s.moment_mem (s.box_mem h)

end Slice

namespace Bands
variable (s : Bands q d t y)
include s

theorem left (h : z ∈ Ioc 0 (1/4)) : normalized q d t y z < 0 := by
  have a := s.near z ⟨h.1,h.2.trans (le_trans (by norm_num) (inner_top s.arg).le)⟩
    (small_step s.arg (by linarith [h.2]))
  have b := mul_le_mul_of_nonneg_right (show q ≤ 1+1/75000 from s.gain_mem.2) h.1.le
  have c : 1/2 ≤ d := s.chain_mem.1
  unfold error at a
  linarith only [(abs_lt.mp a).2,b,c,sq_nonneg z,h.2]

theorem right (h : z ∈ Icc 4 (80*y)) : normalized q d t y z < 0 := by
  have m : 0 < z := lt_of_lt_of_le (by norm_num) h.1
  have b := mul_le_mul_of_nonneg_right (show q ≤ 1+1/75000 from s.gain_mem.2) m.le
  have c : 1/2 ≤ d := s.chain_mem.1
  have j : 8*z-16 ≤ z^2 := by linarith [sq_nonneg (z-4)]
  rcases le_total (kStep y z) (1/4) with u|u
  · have a := (abs_lt.mp (s.near z ⟨m,h.2⟩ u)).2
    unfold error at a
    linarith only [a,b,c,j,h.1]
  have a := (abs_lt.mp (s.far z ⟨m,h.2⟩ u)).2
  have v : error q d t y z / z^2 < 1/20 := by linarith only [a,sq_nonneg (kStep y z)]
  have p := (div_lt_iff₀ (sq_pos_of_pos m)).mp v
  unfold error at p
  linarith only [p,b,c,j,h.1]

theorem rise (h : z ∈ Icc (1/4) 1) : 0 < deriv (normalized q d t y) z := by
  have m : 0 < z := lt_of_lt_of_le (by norm_num) h.1
  have a := (abs_lt.mp (s.flanks z ⟨h.1,h.2.trans (by norm_num)⟩)).1
  have b : (3/4:ℝ) ≤ q := s.gain_mem.1
  have c : 1 ≤ 4*q-2*z := by linarith only [b,h.2]
  apply (mul_pos_iff_of_pos_left m).mp
  unfold discrepancy at a
  linarith only [a,mul_le_mul_of_nonneg_left c m.le,h.1]

theorem fall (h : z ∈ Icc (5/2) 4) : deriv (normalized q d t y) z < 0 := by
  have m : 0 < z := lt_of_lt_of_le (by norm_num) h.1
  have a := (abs_lt.mp (s.flanks z ⟨le_trans (by norm_num) h.1,h.2⟩)).2
  have b : q ≤ 1+1/75000 := s.gain_mem.2
  have c : 4*q-2*z ≤ -(1/2) := by linarith only [b,h.1]
  apply (mul_lt_mul_iff_right₀ m).mp
  unfold discrepancy at a
  linarith only [a,mul_le_mul_of_nonneg_left c m.le,h.1]

theorem concave (h : z ∈ central) : deriv (deriv (normalized q d t y)) z < 0 := by
  have a : deriv (deriv (normalized q d t y)) z + 2 < 3/100 :=
    (abs_lt.mp (s.curve z h)).2
  linarith only [a]

theorem signs : StepSigns (normalized q d t y) (80*y) where
  four_le := (inner_top s.arg).le
  continuous := fun _ h => (s.regular h).continuousAt.continuousWithinAt
  differentiableCore := fun _ h =>
    (s.regular (core_band (Ioo_subset_Icc_self h))).differentiableAt (by decide)
  slopeContinuous := fun _ h =>
    ((s.regular (core_band h)).derivWithin (m := 1) (by decide)).continuousAt.continuousWithinAt
  leftTail := fun _ => s.left
  rightTail := fun _ => s.right
  leftSlope := fun _ => s.rise
  rightSlope := fun _ => s.fall
  curvature := fun _ => s.concave

theorem locate (h : k ∈ stepZeros (lift q d t) y (5/2)) :
    zStep y k ∈ Ioo (1/4) 4 := by
  obtain ⟨b,e⟩ := (zero_iff q d t s.arg).mp h
  exact ⟨lt_of_not_ge fun u => (s.left ⟨b.1,u⟩).ne e,lt_of_not_ge fun u => (s.right ⟨u,b.2⟩).ne e⟩

end Bands

end Scan

end
end RKPilot.Physical.Finite
