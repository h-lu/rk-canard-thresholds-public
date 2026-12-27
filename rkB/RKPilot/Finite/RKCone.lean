module
public import RKPilot.Finite.RKTrack

/-! A variable slope bound on the raw continuation. The sole polynomial positivity test is checked by algebra on 0 ≤ x ≤ 400. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

def cap (D : ℝ) := 55 + 15/(1+8000*D) + 2000000*D^2
def gain (D : ℝ) := 120000/(1+8000*D)^2
def compression (η k D : ℝ) := 1-η*k*(12+76/100*cap D)
def lateral (η D : ℝ) := 27*D+15/10*radiusUpper D+100*η

variable {D d k f η : ℝ}

theorem cap_lower (hd : 0 ≤ D) : 55 + 2000000*D^2 ≤ cap D := by
  unfold cap
  linarith only [show 0 < 15/(1+8000*D) by positivity]

theorem cap_pos (hd : 0 ≤ D) : 0 < cap D := lt_of_lt_of_le (by positivity) (cap_lower hd)

theorem cap_upper (hd : D ∈ Icc 0 (1/20)) : cap D ≤ 5070 := by
  have h := hd.1
  have a : 15/(1+8000*D) ≤ 15 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold cap
  linarith only [a,pow_le_pow_left₀ h hd.2 2]

theorem cap_entry (hd : 418/10000 ≤ D) : 1300 ≤ cap D*width := by
  have h := cap_lower (show 0 ≤ D by linarith)
  unfold width
  linarith only [h,pow_le_pow_left₀ (by norm_num) hd 2]

theorem compression_mem (hd : D ∈ Icc 0 (1/20)) (he : η ∈ Ioo 0 (1/500000))
    (hk : k ∈ stepRange) : compression η k D ∈ Icc (98/100) 1 := by
  have b : cap D ∈ box 0 5070 := by
    norm_num [box,IntervalRat.mem_def]; exact ⟨(cap_pos hd.1).le,cap_upper hd⟩
  have a : η ∈ box 0 (1/500000) := by
    norm_num [box,IntervalRat.mem_def]; exact ⟨he.1.le,he.2.le⟩
  have c : k ∈ box 0 (5/2) := by
    norm_num [box,IntervalRat.mem_def]; exact ⟨hk.1.le,hk.2⟩
  have m : compression η k D ∈ box (98/100) 1 := by unfold compression; flow_bound
  norm_num [box,IntervalRat.mem_def] at m ⊢; exact m

private def poly (x : ℝ) :=
  -3*x^8/10485760000 - 3*x^7/5242880000 - 7782403*x^6/10485760000 +
  27481*x^5/12800 + 28801*x^4/25600 + 59803*x^3/32 +
  1658709*x^2/1280 - 5547*x + 6256

private theorem poly_nonneg {x : ℝ} (h : x ∈ Icc 0 400) : 0 ≤ poly x := by
  have hx := h.1
  have h8 := mul_le_mul_of_nonneg_right h.2 (show 0 ≤ x^7 by positivity)
  have h7 := mul_le_mul_of_nonneg_right h.2 (show 0 ≤ x^6 by positivity)
  have h6 := mul_le_mul_of_nonneg_right h.2 (show 0 ≤ x^5 by positivity)
  unfold poly
  linarith only [h8,h7,h6,sq_nonneg (x-43/20),sq_nonneg x,show 0 ≤ x^3 by positivity,
    show 0 ≤ x^4 by positivity,show 0 ≤ x^5 by positivity]

private def budget (D : ℝ) :=
  (11/10*cap D*D - 27*D - 15/10*(5*D^2+pad D))*500000 -
    16*cap D-76/100*cap D^2-300-44/100*4000000*D+95/1000*gain D

private theorem budget_nonneg (hd : D ∈ Icc 0 (1/20)) : 0 ≤ budget D := by
  have d := hd.1
  have eq : budget D * (1+8000*D)^2 = poly (8000*D) := by
    have h : 0 < 1+8000*D := by positivity
    unfold budget cap pad gain poly
    field_simp
    ring
  exact nonneg_of_mul_nonneg_left (eq ▸ poly_nonneg
    (show 8000*D ∈ Icc 0 400 by constructor <;> linarith [hd.2]))
    (show 0 < (1+8000*D)^2 by positivity)

private theorem cap_slope (hd : 0 ≤ d) (h : d ≤ D) :
    cap D + (D-d)*(gain D-4000000*D) ≤ cap d := by
  have a := hd.trans h
  have eq : cap d-(cap D+(D-d)*(gain D-4000000*D)) =
      (D-d)^2*(2000000 + 960000000/((1+8000*d)*(1+8000*D)^2)) := by
    have m : 0 < 1+8000*D := by positivity
    have n : 0 < 1+8000*d := by positivity
    unfold cap gain
    field_simp
    ring
  rw [← sub_nonneg,eq]
  positivity

private theorem scaled_budget (hd : D ∈ Icc 0 (1/20)) (he : η ∈ slowBox) :
    (4*η-11/10*D)*cap D + lateral η D + η*(12+76/100*cap D)*cap D ≤
       η*(95/1000*gain D - 150 - 44/100*4000000*D) := by
  have a := hd.1
  have e := slow_pos he
  have b := mul_nonneg e.le (budget_nonneg hd)
  have v : 0 ≤ 11/10*cap D*D - 27*D - 15/10*(5*D^2+pad D) := by
    have q := pow_le_pow_left₀ a hd.2 3
    have c := mul_le_mul_of_nonneg_right q (show 0 ≤ D^3 by positivity)
    unfold pad
    linarith only [mul_le_mul_of_nonneg_right (cap_lower a) a,c,
      mul_le_mul_of_nonneg_left hd.2 a,a,show 0 ≤ D^3 by positivity]
  have f := mul_le_mul_of_nonneg_right he.2 v
  unfold budget at b
  unfold lateral radiusUpper
  linarith only [he.1,f,b]

theorem cone_step (hd : D ∈ Icc 0 (1/20)) (he : η ∈ slowBox)
    (he' : η < 1/500000) (hk : k ∈ stepRange)
    (hf : f ∈ Icc 0 (44/100)) (hl : D ≤ 1/1000 → 1/10 ≤ f)
    (eq : d = D-η*k*f) (h : 0 ≤ d) :
    (1+k*(4*η-11/10*D))*cap D + k*lateral η D ≤ compression η k D*cap d := by
  have pos := slow_pos he
  have e := mul_nonneg pos.le hk.1.le
  have a := compression_mem hd ⟨pos,he'⟩ hk
  have c : 0 ≤ compression η k D := by linarith [a.1]
  have v : 0 ≤ gain D := by unfold gain; positivity
  have m := mul_le_mul a.2 hf.2 hf.1 zero_le_one
  have t : 95/1000*gain D-150 ≤ compression η k D*f*gain D := by
    rcases le_total D (1/1000) with l|l
    · have b := mul_le_mul a.1 (hl l) (by norm_num) c
      linarith only [mul_le_mul_of_nonneg_right b v,v]
    · have g : gain D ≤ 1500 := by
        have x : 9 ≤ 1+8000*D := by linarith
        unfold gain
        rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
        linarith only [mul_self_le_mul_self (by norm_num) x]
      linarith only [g,mul_nonneg (mul_nonneg c hf.1) v]
  have b := cap_slope h (eq.trans_le (sub_le_self _ (mul_nonneg e hf.1)))
  rw [show D-d = η*k*f by linarith only [eq]] at b
  have u := mul_le_mul_of_nonneg_left b c
  have b' := mul_le_mul_of_nonneg_left (scaled_budget hd he) hk.1.le
  have g := mul_le_mul_of_nonneg_left t e
  have q := mul_le_mul_of_nonneg_left m (mul_nonneg e hd.1)
  have z : compression η k D*cap D = cap D-η*k*(12+76/100*cap D)*cap D := by
    unfold compression; ring
  linarith only [u,b',g,q,z]

end RK
end
end RKPilot.Physical.Finite
