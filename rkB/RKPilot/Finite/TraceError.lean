module
public import RKPilot.Finite.TraceLaurent

/-! Global and terminal remainder bounds. All arithmetic is on closed intervals with rational endpoints. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Higher
open RKPilot.Enclosure LeanCert.Core
variable {U η p z x : ℝ} {w : Wing}

theorem global_terms (w : Wing) (he : η ∈ slowBox) (hx : x ∈ across) :
    let U := sourceU w x
    centerZ η U ∈ box (11/100) (46/100) ∧ centerD η U ∈ box (-21/10) 0 ∧
    error η U ∈ box (-50000) 50000 := by
  have a := U_range w hx
  have b := D_range hx
  have d := sign_mem w
  have i := slow_rat he
  obtain ⟨f,g,r,s,t,v,k,l⟩ := global_boxes w hx
  have r₀ : t₀ (sourceU w x) ∈ box (-3) 1 := by
    have m : sourceU w x-u ∈ box (-22/100) (22/100) := by
      rw [source_eq,add_sub_cancel_left]; flow_bound
    unfold t₀
    flow_bound
  have r₁ : t₁ (sourceU w x) ∈ box (-20) 1 := by unfold t₁ pCenter; flow_bound
  have r₂ : t₂ (sourceU w x) ∈ box (-450) 2 := by unfold t₂ p₁; flow_bound
  have r₃ : t₃ (sourceU w x) ∈ box (-15000) 14 := by unfold t₃ p₂; flow_bound
  have o : terms η (sourceU w x) ∈ box (-4) 2 := by unfold terms; flow_bound
  dsimp only
  unfold centerZ centerD error
  exact ⟨by flow_bound,by flow_bound,by flow_bound⟩

theorem linear_mem (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hx : x ∈ across) :
    linear w η p x ∈ box (-4) 4 := by
  have a := U_range w hx
  have b := D_range hx
  have d := sign_mem w
  have i := slow_rat he
  have q := p_rat hp
  have k := (global_terms w he hx).2.1
  unfold linear tilt
  flow_bound

theorem mass_mem (w : Wing) (he : η ∈ slowBox) (hx : x ∈ across) :
    prey (sourceU w x)+η*approx w η x ∈ box (3/10) (4/10) := by
  have a := f_range w hx
  have i := slow_rat he
  have k := (global_terms w he hx).1
  unfold approx
  flow_bound

theorem local_error (w : Wing) (he : η ∈ slowBox) (hx : x ∈ lastArc) :
    error η (sourceU w x) ∈ box (-500) 500 := by
  have a := last_source w hx
  have b := last_leading w hx
  have i := slow_rat he
  obtain ⟨g,r,s⟩ := trial_boxes w hx
  obtain ⟨t,v,k,l⟩ := local_boxes w hx
  have r₀ : t₀ (sourceU w x) ∈ box (-2) 1 := by unfold t₀ u; flow_bound
  have r₁ : t₁ (sourceU w x) ∈ box (-6) 1 := by unfold t₁ pCenter; flow_bound
  have r₂ : t₂ (sourceU w x) ∈ box (-26) 2 := by unfold t₂ p₁; flow_bound
  have r₃ : t₃ (sourceU w x) ∈ box (-400) 14 := by unfold t₃ p₂; flow_bound
  have o : terms η (sourceU w x) ∈ box (-3) 2 := by unfold terms; flow_bound
  unfold error
  flow_bound

theorem global_error (w : Wing) (he : η ∈ slowBox) (hx : x ∈ across) :
    |error η (sourceU w x)| ≤ 50000 := by
  have a := (global_terms w he hx).2.2
  norm_num [box,IntervalRat.mem_def] at a
  exact abs_le.mpr a

theorem last_sub : lastArc ⊆ across := Icc_subset_Icc_left across_handoff.1

theorem key_sign (w : Wing) (he : η ∈ slowBox) {s : ℝ} (hs : |s| = 1)
    (h : 10000*η^3 ≤ s*w.sign*(p-centerP η)) (hx : x ∈ lastArc) :
    η^3 < s * residue w η p x := by
  have b := mass_mem w he (last_sub hx)
  have k := local_error w he hx
  norm_num [box,IntervalRat.mem_def] at b k
  have i := pow_pos (slow_pos he) 3
  have u := mul_le_mul h b.1 (by norm_num) ((by positivity : 0 ≤ 10000*η^3).trans h)
  have e : |s*w.sign*error η (sourceU w x)| ≤ 500 := by
    rw [abs_mul,abs_mul,hs,show |w.sign| = 1 by cases w <;> norm_num [Wing.sign],one_mul,one_mul]
    exact abs_le.mpr k
  unfold approx at u
  unfold residue offset
  linarith only [i,u,mul_le_mul_of_nonneg_left (abs_le.mp e).1 i.le]

theorem error_estimate (w : Wing) (he : η ∈ slowBox) (h : |p-centerP η| ≤ 10000*η^3)
    {C : ℝ} (b : |error η (sourceU w x)| ≤ C) (hx : x ∈ across) :
    |residue w η p x| ≤ (4000+C)*η^3 := by
  have i := mass_mem w he hx
  norm_num [box,IntervalRat.mem_def] at i
  have m : |prey (sourceU w x)+η*approx w η x| ≤ 4/10 := by
    rw [abs_le]
    constructor <;> linarith only [i.1,i.2]
  have n := pow_pos (slow_pos he) 3
  rw [residue,abs_mul,show |w.sign| = 1 by cases w <;> norm_num [Wing.sign],one_mul]
  unfold offset
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos n]
  unfold approx at m
  linarith only [mul_le_mul h m (abs_nonneg _) (by positivity),mul_le_mul_of_nonneg_left b n.le]

end Higher

end Trace

end
end RKPilot.Physical.Finite
