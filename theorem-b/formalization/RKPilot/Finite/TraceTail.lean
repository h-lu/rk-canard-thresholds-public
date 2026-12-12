module
public import RKPilot.Finite.TraceGrowth

/-! Uniform propagation through the terminal part of the original method, allowing a trial step to cross the section. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

open Circle

def JetOn (f : ℝ → ℝ) (a : Set ℝ) := ∀ x ∈ a, ∃ d : ℝ, HasStrictDerivAt f d x

theorem extend_lip {f : ℝ → ℝ} (m : JetOn f tailArc) :
    ∃ b > 0, ∃ K, LipschitzOnWith K f (Icc (-14/100:ℝ) b) := by
  obtain ⟨_,z⟩ := m 0 (by constructor <;> norm_num)
  obtain ⟨L,s,h,d⟩ := z.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨b,hb,a⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨b/2,by positivity,LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc ?_⟩
  intro x hx
  rcases le_or_gt x 0 with v|v
  · obtain ⟨_,j⟩ := m x ⟨hx.1,v⟩
    obtain ⟨K,t,ht,e⟩ := j.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,e⟩
  have i : x ∈ ball (0:ℝ) b := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos v]; linarith [hx.2]
  exact ⟨L,s,mem_nhdsWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds i) a),d⟩

variable {Z W : ℝ → ℝ} {r : Frame} {p c k x ε : ℝ}

theorem trial_lip (hZ : JetOn Z tailArc) (hW : JetOn W tailArc) :
    ∃ b > 0, ∃ L ≥ 0, ∀ k ∈ Ioc (0:ℝ) 1, ∀ x ∈ Icc (-14/100:ℝ) b, ∀ y ∈ Icc (-14/100:ℝ) b,
      |trial Z W k x-trial Z W k y| ≤ L*|x-y| := by
  obtain ⟨b,hb,B,h⟩ := extend_lip hZ
  obtain ⟨d,hd,D,i⟩ := extend_lip hW
  refine ⟨min b d,lt_min hb hd,B+D,by positivity,?_⟩
  intro k hk x hx y hy
  have f := lipschitzOnWith_iff_dist_le_mul.mp (h.mono (Icc_subset_Icc_right (min_le_left b d))) x hx y hy
  have g := lipschitzOnWith_iff_dist_le_mul.mp (i.mono (Icc_subset_Icc_right (min_le_right b d))) x hx y hy
  simp only [Real.dist_eq] at f g
  rw [trial,trial,add_sub_add_comm,← mul_sub,add_mul]
  refine (abs_add_le _ _).trans (add_le_add f ?_)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hk.1.le hk.2)).trans g

structure RawTrial (r : Frame) (p c : ℝ) (Z W : ℝ → ℝ) : Prop where
  law : ∀ x ∈ tailArc, Consistent r.step p c Z W x
  base : JetOn Z tailArc
  corr : JetOn W tailArc

namespace RawTrial
variable (h : RawTrial r p c Z W)
include h

theorem land {b : ℝ} (hb : 0 < b) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ x ∈ tailArc, (advance r.step p c Z W (k,x)).1 ≤ b := by
  refine compact_right (B := fun v => (advance r.step p c Z W v).1 ≤ b) isCompact_Icc ?_
  intro t ht
  have m := h.law t ht
  have j : ContinuousAt (feed p c Z W) (0,t) := by
    have a := m.base
    have i := m.correction
    unfold feed shiftP src trial
    fun_prop
  have u : Tendsto (feed p c Z W) (near (𝓝 t)) (𝓝 (src p Z t)) := by
    simpa [feed,shiftP,src,trial] using j.tendsto.comp tends_input
  have d := m.smooth.continuousAt.fst.tendsto.comp ((tends_zero (𝓝 t)).prodMk_nhds u)
  rw [r.step_zero] at d
  exact d.eventually (ge_mem_nhds (ht.2.trans_lt hb))

theorem tracks : ∃ L ≥ 0, ∀ ε > 0, ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ hk : k ∈ stepRange,
    Tracks (r.setup hk) (shiftP p c k) (trial Z W k) L ε := by
  obtain ⟨b,hb,L,hL,lip⟩ := trial_lip h.base h.corr
  refine ⟨L,hL,fun ε he => ?_⟩
  filter_upwards [h.land hb,ready_arc he isCompact_Icc h.law,
    shift_in (h.law 0 (by constructor <;> norm_num)).valid.1 c,
    Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with k a u d t
  intro hk
  refine track_trial _ (interior_subset d) ?_ hb hL (lip k t)
  intro x hx
  let s := r.setup hk
  let g := trial Z W k
  let P := shiftP p c k
  change P ∈ interior pBox at d
  have i : g x ∈ tube := interior_subset (u x hx).1.2
  have j := s.discrete_fst (interior_subset d) (raw_tail hx) i
  have q := (s.data (interior_subset d) (raw_tail hx) i).Fi_pos
    (by change 45/1000 ≤ g x; linarith [i.1])
  have v : x ≤ (s.discrete P (x,g x)).1 := by
    apply sub_nonneg.mp
    change 0 ≤ inc (x,g x) (s.discrete P (x,g x))
    rw [j]
    exact mul_nonneg s.kpos.le (div_nonneg (mul_nonneg s.epos.le (by linarith only [q]))
      (by norm_num [width]))
  have e : advance r.step p c Z W (k,x) = s.discrete P (x,g x) := r.step_eq hk P (x,g x)
  have l := a x hx
  have n := (u x hx).2.2
  unfold gap at n
  rw [e] at n l
  exact ⟨i,⟨hx.1.trans v,l⟩,n⟩

end RawTrial

end Trace

end
end RKPilot.Physical.Finite
