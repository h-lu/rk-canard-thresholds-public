module
public import RKPilot.Finite.ChordRate

/-! Identification of the common rational expression with each physical spatial equation. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Chord

open RKPilot.Enclosure LeanCert.Core
variable {s t : Site} {r x l u : ℝ}

def formula (K F D T S U : ℝ) (L : ℝ → ℝ) :=
  rate (K*T*F+U*((15/100)*(27/20)/2)) (-(K*2*D)-U/2)
    (K*S*F+U*(15/100/2)) (K*T) (K*S) L

private theorem tab {K F D T S U : ℝ} (hK : K ∈ box 0 1) (hF : F ∈ box 0 1)
    (hD : D ∈ box 0 1) (hT : T ∈ box 0 1) (hS : S ∈ box (-1) 1) (hU : U ∈ box 0 1)
    (h : Span r s t) (hl : l ∈ band) (hu : u ∈ band) (hz : |u-l| ≤ 2*r)
    {L : ℝ → ℝ} (hL : ∀ x ∈ band, L x ∈ Icc (1/20) 2)
    (hM : L l+L u = 2*L (avg l u)) (hD' : |L u-L l| ≤ 3*|u-l|) :
    Estimate r (formula K F D T S U L s l) (formula K F D T S U L (s.mid t) (avg l u))
      (formula K F D T S U L t u) := by
  have bound {v : ℝ} (hv : v ∈ box (-10) 10) : |v| ≤ 10 := by
    norm_num [box,IntervalRat.mem_def,abs_le] at hv ⊢; exact hv
  exact rate_samples h hl hu hz (bound (by flow_bound)) (bound (by flow_bound))
    (bound (by flow_bound)) (bound (by flow_bound)) (bound (by flow_bound)) hL hM hD'

def slope (w : Wing) (x : ℝ) := 9/20 * distU x / sourceU w x

theorem turn_id (w : Wing) (s : Site) (x z : ℝ) :
    turnRate w s.η s.p x z = formula (active w x) (prey (sourceU w (localX x))) (distU (localX x))
      (slope w (localX x)) w.sign (unused x) (base w x) s z := by
  rw [turnRate,vertical_eq,formula,rate,top]
  unfold active rawNumer chartAttack tilt slope
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem last_id (w : Wing) (s : Site) (x z : ℝ) :
    rawRate w s.η s.p x z = formula width (prey (sourceU w x)) (distU x)
      (slope w x) w.sign 0 id s z := by
  rw [rawRate,formula,rate,top]
  unfold rawNumer tilt slope
  simp only [div_eq_mul_inv,mul_inv,id]
  ring

theorem turn_samples (w : Wing) (x : ℝ) (h : Span r s t) (hl : l ∈ band) (hu : u ∈ band)
    (hz : |u-l| ≤ 2*r) :
    Estimate r (turnRate w s.η s.p x l) (turnRate w (s.mid t).η (s.mid t).p x (avg l u))
      (turnRate w t.η t.p x u) := by
  have i := localX_mem x
  have a := source_box w i
  have d := distance_box i
  have b := prey_box w i
  have c := response_box w i
  have e : weight x ∈ box 0 1 := by
    norm_num [box,IntervalRat.mem_def]; exact weight_mem x
  have f : active w x ∈ box 0 1 := by unfold active; flow_bound
  rw [turn_id w s,turn_id w (s.mid t),turn_id w t]
  apply tab f (by flow_bound) (by flow_bound) (by unfold slope; flow_bound)
    (sign_mem w) (by unfold unused; flow_bound) h hl hu hz
  · intro z h'
    exact ⟨(base_mem w x h').1,(base_mem w x h').2.trans (by norm_num)⟩
  · unfold base avg; ring
  · have i' : active w x / width ∈ box (-3) 3 := by unfold width; flow_bound
    norm_num [box,IntervalRat.mem_def] at i'
    rw [show base w x u - base w x l = active w x / width * (u-l) by unfold base; ring,abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr i') (abs_nonneg _)

theorem last_samples (w : Wing) (i : x ∈ lastArc) (h : Span r s t) (hl : l ∈ band)
    (hu : u ∈ band) (hz : |u-l| ≤ 2*r) :
    Estimate r (rawRate w s.η s.p x l) (rawRate w (s.mid t).η (s.mid t).p x (avg l u))
      (rawRate w t.η t.p x u) := by
  have a := last_source w i
  have d := last_distance i
  have b := last_prey w i
  rw [last_id w s,last_id w (s.mid t),last_id w t]
  apply tab (by norm_num [width,box,IntervalRat.mem_def]) (by flow_bound) (by flow_bound)
    (by unfold slope; flow_bound) (sign_mem w) (by norm_num [box,IntervalRat.mem_def]) h hl hu hz
  · exact fun z h' => ⟨h'.1,h'.2.trans (by norm_num)⟩
  · exact avg_eq ..
  · simp only [id]; linarith only [abs_nonneg (u-l)]

end Chord


end
end RKPilot.Physical.Finite
