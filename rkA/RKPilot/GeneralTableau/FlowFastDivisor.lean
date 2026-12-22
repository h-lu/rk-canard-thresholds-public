module
public import RKPilot.GeneralTableau.FlowWeightedField
public import Mathlib.Analysis.Calculus.MeanValue

/-! A scalar estimate extracting the fast divisor from the divided
height secants and exact flow graph equation. In particular it does
not divide a critical slope by z at the central section. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Metric
noncomputable section

/-- A product error with separate absolute bounds on the two factors
used in its expansion. -/
theorem product_difference_bound {a b c d A B C D : ℝ}
    (ha : |a-c| ≤ A) (hb : |b-d| ≤ B) (hc : |c| ≤ C) (hd : |b| ≤ D) :
    |a*b-c*d| ≤ A*D+C*B := by
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha hd (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hc hb (abs_nonneg _) ((abs_nonneg _).trans hc))

/-- With a positive fast divisor, an almost constant divided excess
and the actual tangency equation, reading the height over [0,1]
determines the leading value of that divisor. The estimate holds on
the entire compact inner window, including z=0. -/
theorem divisor_from_actual_tangency {t e : ℝ} {y A v g : ℝ → ℝ}
    (t1 : 1 ≤ t) (ep : 0 ≤ e)
    (speed : ∀ z ∈ Icc 0 t, A z ∈ Icc (1/8:ℝ) 3)
    (value : ∀ z ∈ Icc 0 t, |y z-z^2-v z| ≤ e)
    (fast : ∀ z ∈ Icc 0 t, |A z+v z| ≤ 2*e)
    (sec : ∀ z ∈ Icc 0 t, |v z-v 0| ≤ e)
    (slow : ∀ z ∈ Icc 0 t, |g z-z| ≤ e)
    (tangent : ∀ z ∈ Icc 0 t, HasDerivWithinAt y (g z/A z) (Icc 0 t) z) :
    ∀ z ∈ Icc 0 t, |A z-1/2| ≤ 100*e ∧ |y z-(z^2-1/2)| ≤ 103*e := by
  have zero : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,by linarith⟩
  have one : (1:ℝ) ∈ Icc 0 t := ⟨zero_le_one,t1⟩
  have variation (z : ℝ) (hz : z ∈ Icc 0 t) : |A z-A 0| ≤ 5*e := by
    rw [show A z-A 0 = (A z+v z)-(A 0+v 0)-(v z-v 0) by ring]
    exact (abs_sub ..).trans (by linarith only [(abs_sub (A z+v z) (A 0+v 0)),fast z hz,fast 0 zero,sec z hz])
  have hchange : |y 1-y 0-1| ≤ 3*e := by
    have b := value 1 one
    have c := value 0 zero
    norm_num at b c
    rw [show y 1-y 0-1 = (y 1-1-v 1)-(y 0-v 0)+(v 1-v 0) by ring]
    exact (abs_add_le ..).trans (by linarith only [abs_sub (y 1-1-v 1) (y 0-v 0),b,c,sec 1 one])
  let F := fun z : ℝ => A 0*(y z-y 0)-z^2/2
  let small := Icc (0:ℝ) 1
  have incl : small ⊆ Icc 0 t := fun z hz => ⟨hz.1,hz.2.trans t1⟩
  have d (z : ℝ) (hz : z ∈ small) :
      HasDerivWithinAt F (A 0*(g z/A z)-z) small z := by
    have q := (((tangent z (incl hz)).mono incl).sub_const (y 0)).const_mul (A 0)
    convert q.fun_sub ((((hasDerivAt_id' z).pow 2).div_const (2:ℝ)).hasDerivWithinAt) using 1
    ring
  have ap (z) (hz : z ∈ Icc 0 t) : 0 < A z := (by norm_num : (0:ℝ) < 1/8).trans_le (speed z hz).1
  have bound (z : ℝ) (hz : z ∈ small) : |A 0*(g z/A z)-z| ≤ 64*e := by
    have e1 : |A 0*(g z-z)| ≤ 3*e := by
      rw [abs_mul,abs_of_pos (ap 0 zero)]
      exact mul_le_mul (speed 0 zero).2 (slow z (incl hz)) (abs_nonneg _) (by norm_num)
    have e2 : |(A 0-A z)*z| ≤ 5*e := by
      rw [abs_mul,abs_of_nonneg hz.1,abs_sub_comm (A 0)]
      exact (mul_le_mul_of_nonneg_right (variation z (incl hz)) hz.1).trans
        (mul_le_of_le_one_right (by positivity) hz.2)
    have eq : A 0*(g z/A z)-z = (A 0*(g z-z)+(A 0-A z)*z)/A z := by
      field_simp [(ap z (incl hz)).ne']; ring
    rw [eq,abs_div,abs_of_pos (ap z (incl hz)),div_le_iff₀ (ap z (incl hz))]
    have lo := mul_le_mul_of_nonneg_left (speed z (incl hz)).1 (show 0 ≤ 64*e by positivity)
    exact (abs_add_le ..).trans (by nlinarith only [e1,e2,lo])
  have b := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (d z hz).hasFDerivWithinAt)
    (fun z hz => by simpa only [Real.norm_eq_abs,ContinuousLinearMap.norm_toSpanSingleton] using bound z hz)
    (x := 0) (y := 1) (by constructor <;> norm_num) (by constructor <;> norm_num)
  have atOne : |A 0*(y 1-y 0)-1/2| ≤ 64*e := by
    simpa [F,Real.norm_eq_abs] using b
  have a0 : |A 0-1/2| ≤ 73*e := by
    have err : |A 0*(y 1-y 0-1)| ≤ 9*e := by
      rw [abs_mul,abs_of_pos (ap 0 zero)]
      exact (mul_le_mul (speed 0 zero).2 hchange (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    rw [show A 0-1/2 = (A 0*(y 1-y 0)-1/2)-A 0*(y 1-y 0-1) by ring]
    exact (abs_sub ..).trans (by linarith only [atOne,err])
  intro z hz
  have band : |A z-1/2| ≤ 100*e :=
    (abs_sub_le (A z) (A 0) (1/2)).trans (by linarith only [variation z hz,a0,ep])
  refine ⟨band,?_⟩
  rw [show y z-(z^2-1/2) = (y z-z^2-v z)+(A z+v z)-(A z-1/2) by ring]
  exact (abs_sub ..).trans (by linarith only [abs_add_le (y z-z^2-v z) (A z+v z),value z hz,fast z hz,band])

end
end RKPilot.SmallStep.CompactFold.FlowLimit
