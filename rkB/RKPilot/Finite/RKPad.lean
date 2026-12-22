module
public import RKPilot.Finite.RKVertical

/-! Polynomial barriers for the final continuation. The sixth power absorbs the entry error and vanishes exactly on the section. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

def pad (D : ℝ) := 10^8*D^6
def padD (D : ℝ) := 6*10^8*D^5
def core (D : ℝ) := 3/10^5-15/1000*D+5*D^2
def radiusD (D : ℝ) := core D + pad D
def radiusUpper (D : ℝ) := 3/10^5 + 5*D^2 + pad D

variable {D d η k f : ℝ}

theorem core_pos (D : ℝ) : 18/10^6 ≤ core D := by
  unfold core
  nlinarith only [sq_nonneg (D-15/10000)]

theorem radius_ge (D : ℝ) : pad D ≤ radiusD D :=
  le_add_of_nonneg_left (le_trans (by norm_num) (core_pos _))

theorem radius_le (hd : 0 ≤ d) (hle : d ≤ D) : radiusD d ≤ radiusUpper D := by
  have a : pad d ≤ pad D := by unfold pad; gcongr
  have b := pow_le_pow_left₀ hd hle 2
  unfold radiusD radiusUpper core
  linarith only [hd,a,b]

theorem pad_init (h : 418/10000 ≤ D) : 1/2 < pad D := by
  have e := pow_le_pow_left₀ (show 0 ≤ (418:ℝ)/10000 by norm_num) h 6
  unfold pad
  linarith only [e]

theorem near_radius (hd : 0 ≤ D) (h : D ≤ 1/1000) : radiusD D ≤ 36/10^6 := by
  exact (radius_le hd h).trans (by norm_num [radiusUpper,pad])

theorem pad_convex (hd : 0 ≤ d) (hle : d ≤ D) :
    pad D - pad d ≤ (D-d)*padD D := by
  have h := hd.trans hle
  have g := mul_nonneg (sq_nonneg (D-d))
    (show 0 ≤ 10^8*(5*D^4+4*D^3*d+3*D^2*d^2+2*D*d^3+d^4) by positivity)
  unfold pad padD
  linarith only [g]

theorem core_convex (d D : ℝ) : core D-core d ≤ (D-d)*(10*D-15/1000) := by
  unfold core; nlinarith only [sq_nonneg (D-d)]

theorem pad_error (hd : D ∈ Icc 0 (1/20)) (he : η ∈ Ioo 0 (1/500000))
    (hf : f ≤ 44/100) :
    (6*η-11/10*D)*pad D + η*f*padD D < η*(7/10^5) := by
  have pos := he.1
  have D0 := hd.1
  have pp : 0 ≤ pad D := by unfold pad; positivity
  have pd : 0 ≤ padD D := by unfold padD; positivity
  rcases le_total D (24/10000) with h|h
  · have a : pad D ≤ pad (24/10000) := by unfold pad; gcongr
    have b : padD D ≤ padD (24/10000) := by unfold padD; gcongr
    have u := mul_le_mul hf b pd (by norm_num)
    have v : 6*pad D+f*padD D < 7/10^5 := by
      unfold pad padD at *
      linarith only [u,a]
    linarith only [mul_lt_mul_of_pos_left v pos,mul_nonneg D0 pp]
  · have a : η*(6*D+6*f) ≤ 11/10*D*D := by
      have g := mul_le_mul_of_nonneg_left
        (show 6*D+6*f ≤ 294/100 by linarith [hd.2]) pos.le
      have v := mul_self_le_mul_self (by norm_num) h
      linarith only [g,v,he.2]
    have v := mul_le_mul_of_nonneg_right a (show 0 ≤ 10^8*D^5 by positivity)
    unfold pad padD
    linarith only [v,pos]

theorem core_error (hd : 0 ≤ D) (he : η ∈ Ioo 0 (1/500000))
    (hf : f ∈ Icc 0 (44/100)) (hl : D ≤ 1/1000 → 1/10 ≤ f) :
    (6*η-11/10*D)*core D + η*f*(10*D-15/1000) + η*(67/10^5) ≤ 0 := by
  have e := he.1
  have u := mul_le_mul_of_nonneg_right he.2.le hd
  have m := mul_le_mul_of_nonneg_left (core_pos D) hd
  rcases le_total D (1/1000) with h|h
  · have a : core D ≤ 3/10^5 := by
      unfold core
      linarith only [mul_le_mul_of_nonneg_left h hd,hd]
    have b := mul_le_mul_of_nonpos_right (hl h) (show 10*D-15/1000 ≤ 0 by linarith)
    linarith only [e,hd,u,m,mul_le_mul_of_nonneg_left a e.le,mul_le_mul_of_nonneg_left b e.le]
  · have a : 6*η-11/10*D ≤ -D := by linarith [he.2]
    have b := mul_le_mul_of_nonneg_right a (show 0 ≤ core D by linarith [core_pos D])
    have g := hf.1
    have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf.2 hd) e.le
    linarith only [b,m,c,u,mul_nonneg e.le g,h,he.2]

theorem pad_step (hd : D ∈ Icc 0 (1/20)) (he : η ∈ Ioo 0 (1/500000)) (hk : 0 < k)
    (hf : f ∈ Icc 0 (44/100)) (eq : d = D-η*k*f) (h : 0 ≤ d) :
    (1+k*(6*η-11/10*D))*pad D < pad d+η*k*(7/10^5) := by
  have le : d ≤ D := eq.trans_le (sub_le_self _ (mul_nonneg (mul_nonneg he.1.le hk.le) hf.1))
  have c := pad_convex h le
  rw [show D-d = η*k*f by linarith only [eq]] at c
  linarith only [c,mul_lt_mul_of_pos_left (pad_error hd he hf.2) hk]

theorem radius_step (hd : D ∈ Icc 0 (1/20)) (he : η ∈ Ioo 0 (1/500000)) (hk : 0 < k)
    (hf : f ∈ Icc 0 (44/100)) (hl : D ≤ 1/1000 → 1/10 ≤ f)
    (eq : d = D-η*k*f) (h : 0 ≤ d) :
    (1+k*(6*η-11/10*D))*radiusD D + η*k*(6/10000) ≤ radiusD d := by
  have p := pad_step hd he hk hf eq h
  have c := core_convex d D
  rw [show D-d = η*k*f by linarith only [eq]] at c
  unfold radiusD
  linarith only [c,p,mul_le_mul_of_nonneg_left (core_error hd.1 he hf hl) hk.le]

end RK
end
end RKPilot.Physical.Finite
