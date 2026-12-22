module
public import RKPilot.Finite.ChordSelected

/-! A one-sided dyadic argument. Only chords inside the physical interval are used, with their direction chosen separately at each point. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Chord

variable {f : ℝ → ℝ} {y h : ℝ}

private theorem halve (hy : y ∈ yRange)
    (c : ∀ t, y+t ∈ yRange → 0 < |t| → |t| ≤ 1/100 →
      |f y+f (y+t)-2*f (y+t/2)| ≤ 10^72*|t|^2)
    (hi : y+h ∈ yRange) (hp : 0 < |h|) (hl : |h| ≤ 1/100)
    (a : |f (y+h)-f y| ≤ |h|/10^52-2*10^72*|h|^2) :
    y+h/2 ∈ yRange ∧ 0 < |h/2| ∧ |h/2| ≤ 1/100 ∧
      |f (y+h/2)-f y| ≤ |h/2|/10^52-2*10^72*|h/2|^2 := by
  have b := c h hi hp hl
  rw [abs_le] at a b
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨by rw [show y+h/2 = avg y (y+h) by unfold avg; ring]; exact avg_mem hy hi,
    by positivity,by linarith only [hl],?_⟩
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem dyadic (hy : y ∈ yRange)
    (c : ∀ t, y+t ∈ yRange → 0 < |t| → |t| ≤ 1/100 →
      |f y+f (y+t)-2*f (y+t/2)| ≤ 10^72*|t|^2)
    (small : ∀ z ∈ yRange, |f z| ≤ 3/10^189) (df : DifferentiableAt ℝ f y) :
    |deriv f y| ≤ 1/10^52 := by
  obtain ⟨h,i,e⟩ : ∃ h : ℝ, y+h ∈ yRange ∧ |h| = 1/10^130 := by
    rcases le_total y (3/4) with g|g
    · refine ⟨1/10^130,?_,by norm_num⟩
      norm_num [yRange,yMin,yMax] at hy ⊢
      constructor <;> linarith
    refine ⟨-(1/10^130),?_,by norm_num⟩
    norm_num [yRange,yMin,yMax] at hy ⊢
    constructor <;> linarith
  let u := fun n : ℕ => (1/2:ℝ)^n*h
  have step (n : ℕ) : y+u n ∈ yRange ∧ 0 < |u n| ∧ |u n| ≤ 1/100 ∧
      |f (y+u n)-f y| ≤ |u n|/10^52-2*10^72*|u n|^2 := by
    induction n with
    | zero =>
      rw [show u 0 = h by simp [u],e]
      exact ⟨i,by norm_num,by norm_num, (abs_sub ..).trans
        ((add_le_add (small _ i) (small _ hy)).trans (by norm_num))⟩
    | succ n ih =>
      rw [show u (n+1) = u n/2 by unfold u; rw [pow_succ]; ring]
      exact halve hy c ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
  have l : Tendsto u atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n =>
      mem_compl_singleton_iff.mpr (abs_pos.mp (step n).2.1)⟩
    have p : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_mul] using p.mul_const h
  apply le_of_tendsto (((hasDerivAt_iff_tendsto_slope_zero.mp df.hasDerivAt).comp l).abs)
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply,smul_eq_mul,abs_mul,abs_inv]
  rw [inv_mul_le_iff₀ (step n).2.1]
  linarith only [(step n).2.2.2,sq_nonneg |u n|]

end Chord


end
end RKPilot.Physical.Finite
