module
public import RKPilot.Finite.CarryCollar

/-! Effect of a uniform local residual on the normalized physical reading, including arbitrarily small positive steps. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Carry
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff
variable {w : Wing} {T : Method} {η k D d f p z : ℝ}

open Trace Trace.Higher Circle
variable {q t y c δ : ℝ} {g : Wing → ℝ → ℝ}

theorem selected_window (hy : y ∈ yRange) :
    |selected y-pCenter| ≤ 1/10^5 := by
  have a := at_selected hy
  have e := slow_rat a.slow
  have f : centerP (eta y)-pCenter ∈ box 0 (1/10^5-1/10^10) := by
    rw [centerP,add_sub_cancel_left]
    unfold p₁ p₂
    flow_bound
  norm_num [box,IntervalRat.mem_def] at f
  have j := pow_le_pow_left₀ (slow_pos a.slow).le a.slow.2 3
  have m := abs_le.mp a.pin
  rw [abs_le]
  constructor <;> linarith only [f.1,f.2,j,m.1,m.2]

theorem selected_shift (hy : y ∈ yRange) (hc : |c| ≤ 1/1000) : selected y+c ∈ pBox := by
  have a := abs_le.mp (selected_window hy)
  unfold pCenter at a
  rw [abs_le] at hc
  constructor <;> linarith only [a.1,a.2,hc.1,hc.2]

theorem scale_lower (hy : y ∈ yRange) (k : ℝ) :
    1/10^26*k^2 ≤ cp*normalizedFactor y k := by
  have h := mul_le_mul_of_nonneg_right (show 1/2 ≤ y from hy.1) (sq_nonneg k)
  unfold normalizedFactor cp u e
  linarith only [h,sq_nonneg k]

theorem scale_reading (hy : y ∈ yRange) (hk : 0 < k)
    (a : |cp*Lh (lift q d t) y k - (selected y+c)| ≤ 3*10^7*(1/10^50*k^2)) :
    |normalized q d t y (zStep y k) - c/(cp*normalizedFactor y k)| ≤ 1/10^16 := by
  have h := scale_lower hy k
  have v : 0 < cp*normalizedFactor y k := by exact lt_of_lt_of_le (by positivity) h
  have e : kStep y (zStep y k) = k := by
    have n : 0 < y := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hy.1
    unfold kStep zStep
    field_simp [Physical.e]
  rw [normalized,e,show (Lh (lift q d t) y k-Lf y)/normalizedFactor y k =
    cp*(Lh (lift q d t) y k-Lf y)/(cp*normalizedFactor y k) from
      (mul_div_mul_left _ _ scale_pos.ne').symm,← sub_div,abs_div,abs_of_pos v,div_le_iff₀ v]
  rw [show cp*(Lh (lift q d t) y k-Lf y)-c=cp*Lh (lift q d t) y k-(selected y+c) by
    unfold selected; ring]
  linarith only [h,a,sq_nonneg k]

structure Corrected (m : Model (lift q d t) y k) (c : ℝ) (g : Wing → ℝ → ℝ) : Prop where
  shift : |c| ≤ 1/1000
  quadratic : |c| ≤ k^2
  same : g .repelling 0 = g .attracting 0
  close : ∀ w, ∀ x ∈ central, |g w x-origin w (eta y) (selected y) x| ≤ min (1/25) (k^2)
  slope : ∀ w, ∀ x ∈ extended, ∀ y ∈ extended, |g w x-g w y| ≤ 5*|x-y|
  residual : ∀ w, ∀ x ∈ central,
    let r := m.setup w
    let p := selected y + c
    |r.rise p x (g w x)-g w (r.travel p x (g w x))| ≤ 1/10^55*k^3*sharp (eta y) x

namespace Corrected
variable {m : Model (lift q d t) y k} (a : Corrected m c g)
include a

theorem comparison (w : Wing) :
    Comparison (m.setup w) (selected y+c) (g w) (1/10^50*k^2) := by
  have b := at_selected m.arg
  have e := selected_shift m.arg a.shift
  refine ⟨e,by positivity,?_,a.slope w,?_,?_⟩
  · intro x hx
    have h := abs_le.mp ((a.close w x hx).trans (min_le_left ..))
    have q := z_bound w b (arc_angle (central_sub hx))
    norm_num [box,IntervalRat.mem_def] at q
    unfold origin at h
    constructor <;> linarith only [h.1,h.2,q.1,q.2]
  · intro x hx
    have h : |selected y+c-selected y| ≤ k^2 := by simpa using a.quadratic
    have l := collar_bound (lifted_two m w) b e h hx
    refine (abs_sub_le _ (origin w (eta y) (selected y) x) _).trans ?_
    rw [abs_sub_comm (origin _ _ _ _)]
    change |(m.setup w).sheet _ x - origin w (eta y) (selected y) x| ≤ 10^20*k^2 at l
    linarith only [l,(a.close w x (collar_sub hx)).trans (min_le_right ..),sq_nonneg k]
  intro x hx
  have b := mul_le_mul_of_nonneg_right (slow_mem m.arg).1
    (mul_pos (pow_pos m.step.1 3) (show 0 < sharp (eta y) x from Real.exp_pos _)).le
  change _ ≤ 40*eta y*k*sharp (eta y) x*(1/10^50*k^2)
  linarith only [a.residual w x hx,b,mul_pos (pow_pos m.step.1 3)
    (show 0 < sharp (eta y) x from Real.exp_pos _)]

theorem reading :
    |normalized q d t y (zStep y k) - c/(cp*normalizedFactor y k)| ≤ 1/10^16 :=
  scale_reading m.arg m.step.1 (root_bound m a.comparison a.same)

end Corrected

end Carry

end
end RKPilot.Physical.Finite
