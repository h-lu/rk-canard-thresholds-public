module
public import RKPilot.Finite.MapProjection

/-! A one-sided comparison in attack at fixed target. It includes the error of moving the last preimage. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

def floorSlope (D : ℝ) := 5/100-500*D

/-- a transports the old height difference. The terms involving |x|
include the horizontal error in matching the target distance. -/
structure Transfer (k D δ x y : ℝ) : Prop where
  bounds : ∃ a ∈ Icc (1-k*(32/100)) (1+k*(1/1000-11/10*D)),
    a*x + k*(47/1000*δ-1/100*|x|) ≤ y ∧
    y ≤ a*x + k*(33/100*δ+1/100*|x|)

namespace Transfer
variable {k D d δ x y : ℝ}

theorem lower (h : Transfer k D δ x y) (hk : k ∈ stepRange) (hd : 0 ≤ D)
    (he : D-d ≤ k*(1/10^6)) (hp : 0 ≤ δ) (hx : floorSlope D*δ ≤ x) :
    floorSlope d*δ ≤ y := by
  obtain ⟨a,ha,l,_⟩ := h.bounds
  have m : floorSlope d*δ ≤ floorSlope D*δ+k*(2/1000)*δ := by
    unfold floorSlope
    linarith only [mul_le_mul_of_nonneg_right he hp,mul_nonneg hk.1.le hp]
  refine le_trans ?_ l
  have u : 0 ≤ a-k*(1/100) := by linarith [ha.1,hk.2]
  have v : 0 ≤ a+k*(1/100) := by linarith [ha.1,hk.1,hk.2]
  rcases le_total 0 x with b|b
  · rw [abs_of_nonneg b]
    have g : floorSlope D ≤ 5/100 := by unfold floorSlope; linarith
    have t : floorSlope D-(a-k*(1/100))*floorSlope D ≤ k*(17/1000) := by
      rcases le_total 0 (floorSlope D) with e|e
      · have q := mul_le_mul (show 1-(a-k*(1/100)) ≤ k*(33/100) by linarith [ha.1])
          g e (by have := hk.1; positivity)
        linarith only [q,hk.1]
      · have q : a-k*(1/100) ≤ 1 := by
          linarith only [ha.2,mul_nonneg hk.1.le hd,hk.1]
        linarith only [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr q) e,hk.1]
    linarith only [mul_le_mul_of_nonneg_left hx u,mul_le_mul_of_nonneg_right t hp,m,
      mul_nonneg hk.1.le hp]
  · rw [abs_of_nonpos b]
    have t : floorSlope D*δ-(a+k*(1/100))*(floorSlope D*δ) ≤ k*(2/100)*δ := by
      have q := mul_le_mul_of_nonpos_right ha.2 (hx.trans b)
      have g : -(11/1000-11/10*D)*floorSlope D ≤ 2/100 := by
        unfold floorSlope
        linarith only [sq_nonneg (D-101/20000)]
      linarith only [q,mul_le_mul_of_nonneg_left g (mul_nonneg hk.1.le hp)]
    linarith only [mul_le_mul_of_nonneg_left hx v,t,m,mul_nonneg hk.1.le hp]

theorem upper_abs (h : Transfer k D δ x y) (hk : k ∈ stepRange) (hd : 0 ≤ D)
    (hp : 0 ≤ δ) : |y| ≤ 2*|x| + δ := by
  obtain ⟨a,ha,l,u⟩ := h.bounds
  have b : |a*x| ≤ 11/10*|x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr
      ⟨by linarith [ha.1,hk.2],by linarith [ha.2,hk.2,mul_nonneg hk.1.le hd]⟩) (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith only [l,u,(abs_le.mp b).1,(abs_le.mp b).2,hp,abs_nonneg x,
    mul_nonneg hk.1.le hp,mul_le_mul_of_nonneg_right hk.2 hp,
    mul_le_mul_of_nonneg_right hk.2 (abs_nonneg x)]

end Transfer

namespace Setup
variable (r : Setup) {p q D d : ℝ}

def changeAt (p q D : ℝ) := r.w.sign*(r.sheet q D-r.sheet p D)
theorem change_abs (p q D : ℝ) :
    |r.changeAt p q D| = |r.sheet q D-r.sheet p D| := by
  rw [changeAt,abs_mul,RK.Zone.sign_abs,one_mul]

theorem transfer (hp : p ∈ pBox) (hq : q ∈ pBox) (lt : p < q)
    (hd : D ∈ corridor) (g : d ∈ Icc 0 (48/1000)) (e : r.landing p D = d) :
    Transfer r.k D (r.η*(q-p)) (r.changeAt p q D) (r.changeAt p q d) := by
  obtain ⟨f,a,ha,l,u⟩ := r.two_parameters hp hq lt hd
  have t := r.projection_error hq hd g
  have s : r.sheet p d = r.output p D := by
    rw [← e]; exact r.sheet_step hp hd (e.symm ▸ g.1)
  rw [e,abs_sub_comm] at f
  have er : |r.w.sign*(r.sheet q d-r.output q D)| ≤
      r.k*(1/100*|r.changeAt p q D|+12/1000*(r.η*(q-p))) := by
    rw [abs_mul,RK.Zone.sign_abs,one_mul,r.change_abs]
    refine t.trans ((mul_le_mul_of_nonneg_left f (by norm_num : (0:ℝ) ≤ 6000)).trans ?_)
    have b := mul_le_mul_of_nonneg_right r.slow.2 (mul_nonneg r.kpos.le
      (abs_nonneg (r.sheet q D-r.sheet p D)))
    have c := mul_le_mul_of_nonneg_right r.slow.2 (mul_nonneg r.kpos.le
      (mul_nonneg r.epos.le (sub_nonneg.mpr lt.le)))
    linarith only [b,c,mul_nonneg r.kpos.le (abs_nonneg (r.sheet q D-r.sheet p D))]
  refine ⟨a,⟨ha.1,?_⟩,?_⟩
  · linarith only [ha.2,mul_le_mul_of_nonneg_left r.slow.2 r.kpos.le,r.kpos]
  rw [abs_le] at er
  unfold changeAt at er ⊢
  rw [s]
  constructor <;> linarith only [l,u,er.1,er.2,mul_nonneg r.kpos.le
    (mul_nonneg r.epos.le (sub_nonneg.mpr lt.le))]

end Setup

end Circle

end
end RKPilot.Physical.Finite
