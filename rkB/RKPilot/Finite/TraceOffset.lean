module
public import RKPilot.Finite.TraceBush

/-! Separation of the two switch contributions after returning to the unscaled physical attack. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Transfer
open Higher
variable {w : Wing} {η p x a b : ℝ}

theorem upstream_small (he : η ∈ slowBox) :
    upstream η*10^20 ≤ boost η*η/10^18 := by
  have b : 0 < boost η := Real.exp_pos _
  have t := (small_large he).trans (mul_le_mul_of_nonneg_right tiny b.le)
  have r := mul_le_mul_of_nonneg_left he.1 b.le
  rw [mul_comm _ (boost η)] at t
  have c : (1:ℝ)/10^140 ≤ 1/10^60 := by norm_num
  linarith only [t.trans (mul_le_mul_of_nonneg_left c b.le),r,b]

theorem offset_eq {y : ℝ} (hy : y ∈ yRange) (S : Family (eta y) (selected y)) :
    S.offset = liftedB (S.bush .repelling) 0 - liftedB (S.bush .attracting) 0 := by
  rw [liftedB,liftedB,K_zero,K_zero,ramp_one front_last,same_acc hy,Family.offset]
  ring

theorem offset_bounds {y : ℝ} (hy : y ∈ yRange) (S : Family (eta y) (selected y)) :
    boost (eta y)*eta y/10^15 < S.offset ∧ S.offset ≤ 3*major (eta y) := by
  have m := at_selected hy
  have a := bush_upper m (S.bush .attracting) (fun _ h => K_att m h)
  have b := bush_upper m (S.bush .repelling) (fun _ h => K_rep m h)
  have i := bush_lower m (S.bush .repelling)
  have t := front.trans front_last
  have j := bush_inc m (S.bush .attracting) (left_mem_Icc.mpr t) (right_mem_Icc.mpr t) t
  have r := (abs_le.mp (bush_start m (S.bush .attracting))).1.trans j
  have l := upstream_small m.slow
  have e : 0 < eta y := slow_pos m.slow
  have h : eta y ≤ 1 := m.slow.2.trans (by norm_num)
  have v := mul_pos (show 0 < boost (eta y) from Real.exp_pos _) e
  have u := mul_le_mul_of_nonneg_left h (show 0 ≤ upstream (eta y) from (Real.exp_pos _).le)
  rw [offset_eq hy]
  constructor
  · linarith only [i,a,u,v,l,show 0 < upstream (eta y) from Real.exp_pos _]
  have c := mul_le_mul_of_nonneg_left h (show 0 ≤ major (eta y) from (Real.exp_pos _).le)
  have d := mul_le_mul_of_nonneg_right (boost_le m.slow) e.le
  linarith only [b,r,c,d,l,v]

theorem B_bounds {y : ℝ} (hy : y ∈ yRange) (S : Family (eta y) (selected y)) :
    (2:ℝ)^(-(66:ℤ))*(eta y)^2*Real.exp (-(133/1000)/eta y) < S.B ∧
      S.B < 2^128*Real.exp (-(131/1000)/eta y) := by
  have m := at_selected hy
  have a := S.denom_pos m.slow m.param
  have z := S.denominator m.slow m.param
  have e := slow_pos m.slow
  obtain ⟨l,r⟩ := offset_bounds hy S
  rw [Family.B,lt_div_iff₀ a,div_lt_iff₀ a]
  constructor
  · have u := mul_le_mul_of_nonneg_right (last_le m.slow) a.le
    have h := mul_le_mul_of_nonneg_left z.2 (show 0 ≤ boost (eta y) from (Real.exp_pos _).le)
    have g := mul_le_mul_of_nonneg_left (u.trans h) (sq_nonneg (eta y))
    have j := mul_pos (sq_pos_of_pos e) (show 0 < boost (eta y) from Real.exp_pos _)
    have n := mul_lt_mul_of_pos_left l e
    norm_num
    ring_nf at g j n ⊢
    linarith only [g,j,n]
  have h : 0 < major (eta y) := Real.exp_pos _
  have k := mul_le_mul_of_nonneg_left z.1 h.le
  have v := mul_le_mul_of_nonneg_right m.slow.2 h.le
  have f := mul_le_mul_of_nonneg_left r e.le
  change _ < 2^128 * major (eta y) * S.denom
  ring_nf at k v f ⊢
  linarith only [k,v,f,h]

end Transfer

end Trace

end
end RKPilot.Physical.Finite
