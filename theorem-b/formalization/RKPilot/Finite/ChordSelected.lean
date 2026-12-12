module
public import RKPilot.Finite.ChordBounds

/-! Second difference of the actual matching price on the full closed slow interval. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Chord

open Trace
variable {r y z : ℝ}

def atRoot (h : y ∈ yRange) : Site := ⟨eta y,selected y,slow_mem h,interior_subset (selected_valid h)⟩

@[simp] theorem gap_root (h : y ∈ yRange) : Gap (atRoot h) = 0 := sub_eq_zero.mpr (selected_eq h)

theorem slow_span (hr : 0 < r) (h : |z-y| ≤ 2*r) :
    |eta z-eta y| ≤ 2*(1/500000*r) := by
  rw [eta,eta,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2^19)]
  linarith only [hr,h]

theorem movement (i : y ∈ yRange) (j : z ∈ yRange) (hr : 0 < r) (h : |z-y| ≤ 2*r) :
    Span (10^24*r) (atRoot i) (atRoot j) ∧ ∀ w, Close w (2*(10^24*r)) (atRoot i) (atRoot j) := by
  let m : Site := ⟨eta z,selected y,slow_mem j,(atRoot i).price⟩
  have a : Span r (atRoot i) m := ⟨hr.le,slow_span hr h,by
    change |selected y-selected y| ≤ _
    rw [sub_self,abs_zero]; positivity⟩
  have b := a.gap hr
  rw [gap_root,sub_zero] at b
  have c : |selected z-selected y| ≤ 2*10^21*r := by
    have d := inverse (slow_mem j) (atRoot i).price (atRoot j).price
    change |selected z-selected y| ≤ 10^7*|Gap (atRoot j)-Gap m| at d
    rw [gap_root,zero_sub,abs_neg] at d
    linarith only [d,b]
  constructor
  · exact ⟨by positivity, a.slow.trans (by linarith only [hr]), c.trans (by linarith only [hr])⟩
  intro w
  refine (a.close w hr).join (by_price w (slow_mem j) (atRoot i).price (atRoot j).price) ?_
  change 96*|selected z-selected y| + _ ≤ _
  linarith only [c,hr]

theorem selected_bend (i : y ∈ yRange) (j : z ∈ yRange) (hr : 0 < r) (h : |z-y| ≤ 2*r) :
    |selected y+selected z-2*selected (avg y z)| ≤ 10^71*r^2 := by
  obtain ⟨a,b⟩ := movement i j hr h
  have e := a.curvature (by positivity) b
  let u := (atRoot i).mid (atRoot j)
  have p : u.η = eta (avg y z) := by
    change avg (eta y) (eta z) = _
    unfold avg eta
    ring
  have k : avg y z ∈ yRange := avg_mem i j
  have v := inverse (slow_mem k) (atRoot k).price u.price
  change |avg (selected y) (selected z)-selected (avg y z)| ≤
    10^7*|sectionDiff (eta (avg y z)) u.p-Gap (atRoot k)| at v
  rw [gap_root,sub_zero,← p] at v
  change _ ≤ 10^7*|Gap u| at v
  rw [gap_root,gap_root,zero_add,zero_sub,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at e
  change 2*|Gap u| ≤ _ at e
  rw [avg_eq,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [v,e]

end Chord


end
end RKPilot.Physical.Finite
