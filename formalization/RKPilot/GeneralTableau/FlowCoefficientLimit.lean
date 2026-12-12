module
public import RKPilot.GeneralTableau.FlowCoreJets

/-! Identify the two coefficients of the exact normalized variation,
including the direct detuning derivative of the fast denominator. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open scoped Topology ContDiff
noncomputable section

def modelForcing {ρ : Radii} (J : Data ρ) (w : Wing) (z : ℝ) :=
  -outward w*(2+4*J.1 3*z^2)

def responseCoreBudget (M t : ℝ) :=
  (8*M+64*M*(1+M+t)+160*M*t)+
    (24*M+64*M*(M*t+M+t)+160*M*M*t^2)+1

theorem responseCoreBudget_pos {M t : ℝ} (mp : 0 ≤ M) (tp : 0 ≤ t) :
    0 < responseCoreBudget M t := by unfold responseCoreBudget; positivity

/-- All signs and factors in the normalized rate and forcing follow
from the actual quotient, with the positive-divisor margin retained. -/
theorem normalized_response_algebra {r z t M A u fy gy fl gl D σ : ℝ}
    (rp : 0 < r) (r1 : r ≤ 1) (mp : 0 ≤ M) (zt : z ∈ Icc 0 t)
    (sg : |σ| = 1) (ss : σ^2 = 1) (dD : |D| ≤ M)
    (speed : A ∈ Icc (1/8:ℝ) 3)
    (fast : |A-1/2| ≤ M*r) (slow : |u-σ*z| ≤ M*r)
    (fastY : |fy+1| ≤ M*r) (slowY : |gy| ≤ M)
    (fastL : |fl-D*σ*z| ≤ M*r) (slowL : |gl+1| ≤ M*r) :
    |σ*(r*gy/A-u*fy/A^2)-4*z| ≤ responseCoreBudget M t*r ∧
    |σ*(gl/A-u*fl/A^2)-(-σ*(2+4*D*z^2))| ≤ responseCoreBudget M t*r := by
  have tp := zt.1.trans zt.2
  have ap : 0 < A := (by norm_num : (0:ℝ) < 1/8).trans_le speed.1
  let q := 1/A
  have qp : 0 < q := one_div_pos.mpr ap
  have q8 : q ≤ 8 := (div_le_iff₀ ap).mpr (by linarith only [speed.1])
  have q64 : |q^2| ≤ 64 := by
    rw [abs_of_nonneg (sq_nonneg q)]
    nlinarith only [mul_le_mul q8 q8 qp.le (by norm_num : 0 ≤ (8:ℝ))]
  have errq : |q-2| ≤ 16*M*r := by
    rw [show q-2 = (-2*(A-1/2))/A by unfold q; field_simp [ap.ne']; ring,
      abs_div,abs_of_pos ap,abs_mul,show |(-2:ℝ)| = 2 by norm_num,div_le_iff₀ ap]
    have lo := mul_le_mul_of_nonneg_left speed.1 (show 0 ≤ 16*M*r by positivity)
    nlinarith only [lo,fast]
  have errq2 : |q^2-4| ≤ 160*M*r := by
    rw [show q^2-4 = (q-2)*(q+2) by ring,abs_mul,abs_of_nonneg (by linarith : 0 ≤ q+2)]
    have b := mul_le_mul errq (show q+2 ≤ 10 by linarith only [q8]) (by linarith) (by positivity)
    nlinarith only [b]
  have fyB : |fy| ≤ 1+M := by
    have b := abs_sub_le fy (-1) 0
    rw [sub_zero,sub_zero,show |(-1:ℝ)| = 1 by norm_num,sub_neg_eq_add] at b
    linarith only [b,fastY,mul_le_of_le_one_right mp r1]
  have sz : |σ*z| = z := by rw [abs_mul,sg,one_mul,abs_of_nonneg zt.1]
  have fL0 : |D*σ*z| ≤ M*t := by
    rw [mul_assoc,abs_mul,sz]
    exact mul_le_mul dD zt.2 zt.1 mp
  have flB : |fl| ≤ M*t+M := by
    have b := abs_sub_le fl (D*σ*z) 0
    rw [sub_zero,sub_zero] at b
    linarith only [b,fastL,fL0,mul_le_of_le_one_right mp r1]
  have rgy : |r*gy*q| ≤ 8*M*r := by
    rw [abs_mul,abs_mul,abs_of_pos rp,abs_of_pos qp]
    have b := mul_le_mul (mul_le_mul_of_nonneg_left slowY rp.le) q8 qp.le (mul_nonneg rp.le mp)
    nlinarith only [b]
  have errFY : |u*fy-(-σ*z)| ≤ M*(1+M+t)*r := by
    have b := product_difference_bound (a := u) (b := fy) (c := σ*z) (d := -1) slow
      (by simpa only [sub_neg_eq_add] using fastY) (by rw [sz]; exact zt.2 : |σ*z| ≤ t) fyB
    simpa only [mul_neg, mul_one,neg_mul] using b.trans_eq (by ring : M*r*(1+M)+t*(M*r) = M*(1+M+t)*r)
  have errFYq : |u*fy*q^2-(-σ*z)*4| ≤ (64*M*(1+M+t)+160*M*t)*r := by
    have b := product_difference_bound errFY errq2 (C := t)
      (by rw [neg_mul,abs_neg,sz]; exact zt.2) q64
    exact b.trans_eq (by ring)
  have errFL : |u*fl-D*z^2| ≤ M*(M*t+M+t)*r := by
    have b := product_difference_bound (a := u) (b := fl) (c := σ*z) (d := D*σ*z)
      slow fastL (by rw [sz]; exact zt.2 : |σ*z| ≤ t) flB
    have eq : (σ*z)*(D*σ*z) = D*z^2 := by nlinarith only [congrArg (· * (D*z^2)) ss]
    rw [eq] at b
    exact b.trans_eq (by ring)
  have Dz : |D*z^2| ≤ M*t^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg z)]
    exact mul_le_mul dD (by nlinarith only [mul_le_mul zt.2 zt.2 zt.1 tp]) (sq_nonneg z) mp
  have errFLq : |u*fl*q^2-D*z^2*4| ≤ (64*M*(M*t+M+t)+160*M*M*t^2)*r :=
    (product_difference_bound errFL errq2 Dz q64).trans_eq (by ring)
  have errGL : |gl*q-(-1)*2| ≤ 24*M*r := by
    have b := product_difference_bound (a := gl) (b := q) (c := -1) (d := 2)
      (by simpa only [sub_neg_eq_add] using slowL) errq (by norm_num : |(-1:ℝ)| ≤ 1)
      (by rwa [abs_of_pos qp] : |q| ≤ 8)
    exact b.trans_eq (by ring)
  let Aerr := 8*M+64*M*(1+M+t)+160*M*t
  let Berr := 24*M+64*M*(M*t+M+t)+160*M*M*t^2
  have an : 0 ≤ Aerr := by dsimp [Aerr]; positivity
  have bn : 0 ≤ Berr := by dsimp [Berr]; positivity
  have aEq : σ*(r*gy/A-u*fy/A^2)-4*z = σ*(r*gy*q-(u*fy*q^2-(-σ*z)*4)) := by
    calc
      _ = σ*(r*gy*q-u*fy*q^2)-4*z := by unfold q; field_simp [ap.ne']
      _ = _ := by nlinarith only [congrArg (· * z) ss]
  have bEq : σ*(gl/A-u*fl/A^2)-(-σ*(2+4*D*z^2)) =
      σ*((gl*q-(-1)*2)-(u*fl*q^2-D*z^2*4)) := by
    unfold q
    field_simp [ap.ne']
    ring
  constructor
  · rw [aEq,abs_mul,sg,one_mul]
    have e := (abs_sub ..).trans (add_le_add rgy errFYq)
    exact e.trans (by
      change _ ≤ (Aerr+Berr+1)*r
      dsimp only [Aerr]
      nlinarith only [mul_nonneg bn rp.le,rp])
  · rw [bEq,abs_mul,sg,one_mul]
    have e := (abs_sub ..).trans (add_le_add errGL errFLq)
    exact e.trans (by
      change _ ≤ (Aerr+Berr+1)*r
      dsimp only [Berr]
      nlinarith only [mul_nonneg an rp.le,rp])

theorem actual_response_coefficient_errors {ρ : Radii} {J : Data ρ} {w : Wing} {r M t : ℝ}
    {Y : Plane → ℝ} {p : Plane} (rp : 0 < r) (r1 : r ≤ 1) (mp : 0 ≤ M)
    (zt : p.1 ∈ Icc 0 t) (dD : |J.1 3| ≤ M) (jet : CoreJets J w r Y p M) :
    |responseRate J w r Y p-4*p.1| ≤ responseCoreBudget M t*r ∧
    |responseForcing J w r Y p-modelForcing J w p.1| ≤ responseCoreBudget M t*r :=
  normalized_response_algebra rp r1 mp zt (outward_abs w) (outward_sq w) dD
    jet.speed jet.fast jet.slow jet.fastY jet.slowY jet.fastL jet.slowL

end
end RKPilot.SmallStep.CompactFold.FlowLimit
