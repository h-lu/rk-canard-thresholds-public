module
public import RKPilot.Finite.ScanMotion

/-! A prescribed lower-face mark singles out the controls by strict monotonicity of the contact position. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Scan
open scoped Matrix.Norms.Elementwise
variable {q d t y k z : ℝ}

namespace Region
variable (r : Region t)
include r

theorem mark_gain (h : k ∈ Icc (19/200) (1/8)) :
    ∃ q ∈ interior qRange, location q t yMin = zStep yMin k := by
  have e : zStep yMin k = 16*k := by unfold zStep yMin e; ring
  have a : zStep yMin k ∈ Ioo (location qBot t yMin) (location qTop t yMin) := by
    rw [e]
    exact ⟨r.low_gain.trans_le (by linarith only [h.1]),
      lt_of_le_of_lt (by linarith only [h.2]) r.high_gain⟩
  rw [qRange,interior_Icc]
  exact intermediate_value_Ioo (show qBot ≤ qTop from q_min.2) (r.gain_continuous y_min).2 a

theorem mark_unique (hq : q ∈ qRange) (e : location q t yMin = zStep yMin k)
    (p : Plane) (b : p ∈ dRange ×ˢ qRange) (s : stationary (lift p.2 p.1 t) yMin k) :
    p = (level q t yMin,q) := by
  have a := (r.data p.2 b.2 yMin y_min).chosen
  obtain ⟨hd,eq⟩ := a.identifies b.1 s
  have hq' := (r.gain_monotone y_min).2.injOn b.2 hq (eq.symm.trans e.symm)
  exact Prod.ext (hd.trans (by rw [hq'])) hq'

theorem marked (h : k ∈ Icc (19/200) (1/8)) :
    ∃ p : ℝ × ℝ, p ∈ dRange ×ˢ qRange ∧ signed p.2 p.1 t yMin k ∧
      bothOrientations p.2 p.1 t yMin k ∧ retunes p.2 p.1 t yMin k ∧
      ∀ p' ∈ dRange ×ˢ qRange, stationary (lift p'.2 p'.1 t) yMin k → p' = p := by
  obtain ⟨q,i,e⟩ := r.mark_gain h
  have b := interior_subset i
  have a := (r.data q b yMin y_min).chosen
  have s := a.signed_at r
  rw [e,inverse_step (argument_pos y_min)] at s
  have v : level q t yMin ∈ interior dRange := by
    rw [dRange,interior_Icc]; exact a.chain_mem
  exact ⟨(level q t yMin,q),⟨a.hd,b⟩,s,orientations_of_signed i v r.moment y_min s,
    retune_of_signed b a.hd r.moment y_min s,r.mark_unique b e⟩

theorem count (hq : q ∈ qRange) (hy : y ∈ yRange) :
    let gc := level q t y
    let zc := location q t y
    let kc := kStep y zc
    gc ∈ dRange ∧ stationary (lift q gc t) y kc ∧ stepCurvature (lift q gc t) y kc < 0 ∧
    stepZeros (lift q gc t) y (5/2) = {kc} ∧
    (∀ d ∈ dRange, (d < gc → pair (lift q d t) y) ∧
      (gc < d → stepZeros (lift q d t) y (5/2) = ∅) ∧
      (∀ k, stationary (lift q d t) y k → d = gc ∧ zStep y k = zc) ∧
      ∀ k ∈ stepZeros (lift q d t) y (5/2), zStep y k ∈ Ioo (1/4) 4) ∧
    y*derivWithin (level q t) yRange y ∈ Ioo (-1/9000) (-(1/10^6)) ∧
    derivWithin (fun q' => location q' t y) qRange q ∈ Ioo (19/10) (21/10) ∧
    (q ∈ interior qRange → ∀ᶠ q' in 𝓝 q,
      (q' < q → stepZeros (lift q' gc t) y (5/2) = ∅) ∧ (q < q' → pair (lift q' gc t) y)) := by
  have a := (r.data q hq y hy).chosen
  exact ⟨a.hd,a.stationary_at,a.negative,a.unique,
    fun d hd => ⟨a.below d hd,a.above d hd,fun _ => a.identifies hd,
      fun _ => (a.family.bands d hd).locate⟩,
    r.slow_derivative hq hy,r.step_derivative hq hy,r.through_gain hy⟩

end Region

end Scan

end
end RKPilot.Physical.Finite
