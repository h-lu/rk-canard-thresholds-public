module
public import RKPilot.Finite.FlightInverse

/-! Absolute row sums of the complementary tableau throughout the complex control cover. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner.Flight
open Series

theorem correction {a : Knobs} (u : a.TableBounds) (i j : Stage) :
    ‖a.scheme.A i j-(raw i j:ℂ)/48‖ ≤ 1/10^5 := by
  have e (j : Stage) : ‖(skew j : ℂ)‖ ≤ 1 := by
    fin_cases j <;> norm_num [skew,Matrix.cons_val]
  have f (j : Stage) : ‖(second j : ℂ)‖ ≤ 2 := by
    fin_cases j <;> norm_num [second,Matrix.cons_val]
  have g : ‖(Physical.middle i : ℂ)‖ ≤ 1 := by
    fin_cases i <;> norm_num [Physical.middle,Matrix.cons_val]
  have v := u.gain
  have w := u.moment
  have k := u.middle
  have t := u.chain
  simp only [Knobs.scheme,add_assoc,add_sub_cancel_left]
  refine (norm_add_le ..).trans ?_
  simp only [norm_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right (norm_sub_le ..) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right ((norm_add_le ..).trans
      (add_le_add (norm_sub_le ..) le_rfl)) (norm_nonneg _))).trans ?_
  simp only [norm_mul,norm_pow,Complex.norm_ofNat]
  calc
    _ ≤ ((6:ℝ)/10^18+2/10^9*1)*1+
        (43*(2/10^11)*1+6321*(2/10^11)^2*1+3/10^9)*2 := by gcongr <;> first | apply e | apply f
    _ ≤ _ := by norm_num

theorem reverse_entry {a : Knobs} (u : a.TableBounds) (i j : Stage) :
    ‖(inverse a.scheme).A i j‖ ≤ |weights j-raw i j/48|+1/1000 := by
  have k := norm_sub_le ((weights j:ℂ)-raw i j/48) (a.scheme.A i j-raw i j/48)
  rw [sub_sub_sub_cancel_right] at k
  refine k.trans (add_le_add ?_ ((correction u i j).trans (by norm_num)))
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  exact le_rfl

theorem valid {q d t y h : ℂ} (a : Focus.Panel q d t y) (b : ‖h‖ ≤ 1) :
    Valid (Focus.spec q d t h) := by
  have u := (a.box.allowed b).table
  refine ⟨a.params b,⟨(a.params b).unit,(a.params b).quarter,?_,fun i =>
    (Finset.sum_le_sum (fun j _ => reverse_entry u i j)).trans ?_⟩,b⟩
  · simp only [inverse,norm_neg]; exact (a.params b).step
  fin_cases i <;> norm_num [Fin.sum_univ_three,weights,raw,Matrix.cons_val]
end Inner.Flight


end
end RKPilot.Physical.Finite
