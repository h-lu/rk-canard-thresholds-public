module
public import RKPilot.Finite.FlightSheet

/-! Comparing projected heights at unequal landing points. The bound retains a factor of the step. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner.Flight
open Series

variable {a : Data ℂ} {x y s B C : ℂ} {p q v w : Pair} {X Y : Rates}

def gap (a : Data ℂ) (s : ℂ) (p : Pair) := p.2-sheet a s p.1

theorem mean_le (a : Data ℂ) (X : Rates) : ‖total a X‖ ≤ ‖a.h‖*‖X‖ := by
  rw [total,combine,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le ..).trans (le_trans
    (Finset.sum_le_sum fun j _ => (norm_smul_le ..).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm X j) (norm_nonneg _))) ?_)
  rw [← Finset.sum_mul]
  norm_num [Fin.sum_univ_three,weights,Matrix.cons_val]

theorem gap_move (b : Params a) (h : Room s B p) (j : Room s C q) (e : p.1 = q.1)
    (l : ‖X‖ ≤ 12) (r : ‖Y‖ ≤ 12) :
    ‖gap a s (output a s p X)-gap a s (output a s q Y)-(p.2-q.2)‖ ≤
      1/4*(‖a.h‖*‖X-Y‖) := by
  have i := total_cap b l
  have k := total_cap b r
  have d : ‖total a X-total a Y‖ ≤ ‖a.h‖*‖X-Y‖ := by
    rw [total,total,combine_sub]; exact mean_le a _
  have u : (output a s p X).1-(output a s q Y).1 = s*((total a X).1-(total a Y).1) := by
    simp [output,advance,e,mul_sub]
  have m := sheet_lip b h.slow ((h.shift i).x.trans (by norm_num)) ((j.shift k).x.trans (by norm_num))
  change ‖sheet a s (output a s p X).1-sheet a s (output a s q Y).1‖ ≤
      4*‖(output a s p X).1-(output a s q Y).1‖ at m
  rw [u,norm_mul] at m
  have n : gap a s (output a s p X)-gap a s (output a s q Y)-(p.2-q.2) =
      (rise p.1 s (total a X)-rise p.1 s (total a Y)) -
      (sheet a s (output a s p X).1-sheet a s (output a s q Y).1) := by
    simp only [gap,output,advance,e]
    ring
  rw [n]
  refine (norm_sub_le ..).trans ?_
  have f : ‖(total a X).1-(total a Y).1‖ ≤ ‖total a X-total a Y‖ := fst (total a X-total a Y)
  linarith only [d,m,mul_le_mul h.slow f (norm_nonneg _) (by norm_num),rise_delta h.x h.slow i k,
    norm_nonneg (total a X-total a Y)]

theorem shift_le (l : ‖s‖ ≤ 23/10^7) (h : ‖v‖ ≤ 13) (p : Pair) :
    ‖(advance s p v).1‖ ≤ ‖p.1‖+1/1000 := by
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  rw [norm_mul]
  exact (mul_le_mul l ((fst v).trans h) (norm_nonneg _) (by norm_num)).trans (by norm_num)
end Inner.Flight


end
end RKPilot.Physical.Finite
