module
public import RKPilot.GeneralTableau.NumericActualCell

/-! An endpoint-aligned discrete normal equation. This is an alternative
to forming a second RK preimage of the flow comparator: the actual
numerical cell and the actual flow chord use exactly the same two
spatial endpoints. The residual retains both RK component defects,
the flow quadrature defect, and the cross term from the change of
the fast divisor. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot
open Set
noncomputable section

def chordResidualBudget (B U D : ℝ) : ℝ :=
  2*((1+U)*trapezoidBudget B U D+54*chordTaylorBudget U D+
    (3/4)*(U^2+D*U^2)*chordSlopeBudget U)

theorem chordResidualBudget_nonneg {B U D : ℝ}
    (B0 : 0 ≤ B) (U0 : 0 ≤ U) (D0 : 0 ≤ D) : 0 ≤ chordResidualBudget B U D := by
  unfold chordResidualBudget trapezoidBudget chordTaylorBudget chordSlopeBudget
  positivity

def alignedFactor (H a₀ a₁ : ℝ) : ℝ := (1-H*a₁/2)/(1+H*a₀/2)

def alignedDefect (H a₀ A₀ A₁ p₀ p₁ Ex Ey Ef : ℝ) : ℝ :=
  (Ef-Ey+(p₀+p₁)/2*Ex-H/4*(A₁-A₀)*(p₁-p₀))/(1+H*a₀/2)

/-- Exact recurrence for real height differences at the numerical
source and target. No equality of the RK and continuous time of
flight is used. Inward transport is obtained by solving the
outward cell identity for the height at the inner endpoint. -/
theorem aligned_cell {t s H m₀ m₁ f₀ f₁ A₀ A₁ b₀ b₁ p₀ p₁ a₀ a₁ : ℝ}
    (normal₀ : b₀-p₀*A₀ = a₀*(m₀-f₀))
    (normal₁ : b₁-p₁*A₁ = a₁*(m₁-f₁))
    (den : 1+H*a₀/2 ≠ 0) :
    let Ex := s-t-H/2*(A₀+A₁)
    let Ey := m₁-m₀-H/2*(b₀+b₁)
    let Ef := f₁-f₀-(s-t)/2*(p₀+p₁)
    m₀-f₀ = alignedFactor H a₀ a₁*(m₁-f₁)+alignedDefect H a₀ A₀ A₁ p₀ p₁ Ex Ey Ef := by
  dsimp only
  unfold alignedFactor alignedDefect
  rw [div_mul_eq_mul_div,← add_div]
  apply (eq_div_iff den).mpr
  linear_combination -H/2*normal₀-H/2*normal₁

/-- Uniform control of that signed residual. The scale is cubic in
the inner step, not a bound that deteriorates when h/r is large. -/
theorem aligned_defect_bound {H B U D t s a₀ A₀ A₁ p₀ p₁ Ex Ey Ef : ℝ}
    (Hp : 0 ≤ H) (B0 : 0 ≤ B) (U0 : 0 ≤ U) (D0 : 0 ≤ D)
    (den : 1/2 ≤ 1+H*a₀/2)
    (mesh : s-t ∈ Icc 0 (3*H))
    (xerr : |Ex| ≤ trapezoidBudget B U D*H^3)
    (yerr : |Ey| ≤ trapezoidBudget B U D*H^3)
    (ferr : |Ef| ≤ 2*chordTaylorBudget U D*(s-t)^3)
    (speed : |A₁-A₀| ≤ (U^2+D*U^2)*H)
    (slopes : |p₀| ≤ U ∧ |p₁| ≤ U)
    (slopeDiff : |p₁-p₀| ≤ chordSlopeBudget U*(s-t)) :
    |alignedDefect H a₀ A₀ A₁ p₀ p₁ Ex Ey Ef| ≤ chordResidualBudget B U D*H^3 := by
  let T := trapezoidBudget B U D
  let E := chordTaylorBudget U D
  let Q := U^2+D*U^2
  let C := chordSlopeBudget U
  have C0 : 0 ≤ C := by dsimp [C,chordSlopeBudget]; positivity
  have E0 : 0 ≤ E := by dsimp [E,chordTaylorBudget,chordSlopeBudget]; positivity
  have avg : |(p₀+p₁)/2| ≤ U := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((abs_add_le ..).trans (by linarith only [slopes.1,slopes.2]))
  have f := ferr.trans (show 2*E*(s-t)^3 ≤ 54*E*H^3 by
    have p := pow_le_pow_left₀ mesh.1 mesh.2 3
    nlinarith only [mul_le_mul_of_nonneg_left p (show 0 ≤ 2*E by positivity)])
  have p := mul_le_mul avg xerr (abs_nonneg _) U0
  have xy : |(p₀+p₁)/2*Ex| ≤ U*(T*H^3) := by rw [abs_mul]; exact p
  have prod : |H/4*(A₁-A₀)*(p₁-p₀)| ≤ (3/4)*Q*C*H^3 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ H/4)]
    have v := mul_le_mul_of_nonneg_left speed (show 0 ≤ H/4 by positivity)
    have b := slopeDiff.trans (mul_le_mul_of_nonneg_left mesh.2 C0)
    exact (mul_le_mul v b (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have n := (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add f yerr)) xy)) prod)
  unfold alignedDefect
  have denp : 0 < 1+H*a₀/2 := by linarith only [den]
  rw [abs_div,abs_of_pos denp,div_le_iff₀ denp]
  have e := mul_le_mul_of_nonneg_left den (mul_nonneg (chordResidualBudget_nonneg B0 U0 D0) (pow_nonneg Hp 3))
  change |Ef-Ey+(p₀+p₁)/2*Ex-H/4*(A₁-A₀)*(p₁-p₀)| ≤ _
  unfold chordResidualBudget at *
  dsimp [T,E,Q,C] at n
  nlinarith only [n,e]

/-- A nonnegative lower normal rate at large z, allowing a small loss
near zero, gives positive inward factors and a logarithmic damping
bound. Both denominator and numerator are formed from real endpoint
secants, not from a postulated Gaussian model. -/
theorem aligned_factor_damping {H r z a₀ a₁ k E : ℝ}
    (Hp : 0 < H) (rp : 0 < r) (r1 : r ≤ 1) (E0 : 0 ≤ E)
    (small₀ : |H*a₀/2| ≤ 1/2) (small₁ : |H*a₁/2| ≤ 1/2)
    (low₀ : -E*r ≤ a₀) (low₁ : k*z-E*r ≤ a₁) :
    1/2 ≤ 1+H*a₀/2 ∧ 0 < alignedFactor H a₀ a₁ ∧
      Real.log (alignedFactor H a₀ a₁) ≤ -(k/2)*H*z+(3*E/2)*H := by
  let p := 1-H*a₁/2
  let q := 1+H*a₀/2
  have pl : 1/2 ≤ p := by dsimp [p]; linarith only [(abs_le.mp small₁).2]
  have ql : 1/2 ≤ q := by dsimp [q]; linarith only [(abs_le.mp small₀).1]
  have pp : 0 < p := by linarith only [pl]
  have qp : 0 < q := by linarith only [ql]
  have qr : 1/q ≤ 1+H*E*r := by
    apply (div_le_iff₀ qp).mpr
    have e := mul_le_mul_of_nonneg_right low₀ (show 0 ≤ H/2 by positivity)
    have qbound : -(H*E*r/2) ≤ q-1 := by dsimp [q]; nlinarith only [e]
    have b := mul_le_mul_of_nonneg_left ql (show 0 ≤ H*E*r by positivity)
    nlinarith only [qbound,b]
  change 1/2 ≤ q ∧ 0 < p/q ∧ _
  refine ⟨ql,div_pos pp qp,?_⟩
  change Real.log (p/q) ≤ _
  rw [div_eq_mul_inv,Real.log_mul pp.ne' (inv_ne_zero qp.ne')]
  have lp := Real.log_le_sub_one_of_pos pp
  have lq := Real.log_le_sub_one_of_pos (inv_pos.mpr qp)
  have a := mul_le_mul_of_nonneg_right low₁ (show 0 ≤ H/2 by positivity)
  have b := mul_le_mul_of_nonneg_left r1 (show 0 ≤ H*E by positivity)
  have ep : Real.log p ≤ -H*a₁/2 := lp.trans_eq (by dsimp [p]; ring)
  rw [← one_div] at lq
  rw [← one_div]
  nlinarith only [ep,lq,qr,a,b]

/-- Same-height secants are legitimate also at coincident heights:
there one may use the limiting canonical column, since its product
with the height difference vanishes. -/
theorem same_abscissa_normal {r z K E v m Af Am bf bm p : ℝ}
    (rp : 0 < r) (_r1 : r ≤ 1) (z0 : 0 ≤ z) (K0 : 0 ≤ K) (E0 : 0 ≤ E)
    (fast : |Am-Af+(m-v)| ≤ (1/128:ℝ)*|m-v|)
    (slow : |bm-bf| ≤ r*K*|m-v|)
    (tangent : bf = p*Af)
    (low : z/1152-2*(3*E+K)*r ≤ p) :
    ∃ a, bm-p*Am = a*(m-v) ∧ z/2304-(12*E+5*K)*r ≤ a ∧ |a| ≤ r*K+2*|p| := by
  let d := m-v
  by_cases dz : d = 0
  · have aa : Am = Af := by
      change |Am-Af+d| ≤ _*|d| at fast
      rw [dz,abs_zero,mul_zero,add_zero] at fast
      linarith only [(abs_le.mp fast).1,(abs_le.mp fast).2]
    have bb : bm = bf := by
      change |bm-bf| ≤ r*K*|d| at slow
      rw [dz,abs_zero,mul_zero] at slow
      linarith only [(abs_le.mp slow).1,(abs_le.mp slow).2]
    refine ⟨p,?_,?_,?_⟩
    · rw [bb,aa,tangent,show m-v = 0 from dz,mul_zero,sub_self]
    · nlinarith only [low,mul_nonneg (add_nonneg E0 K0) rp.le,mul_nonneg E0 rp.le,mul_nonneg K0 rp.le,z0]
    · nlinarith only [mul_nonneg rp.le K0,abs_nonneg p]
  · let af := -(Am-Af)/d
    let ab := (bm-bf)/d
    have av : Am-Af = -af*d := by dsimp [af]; field_simp [dz]
    have bv : bm-bf = ab*d := by dsimp [ab]; field_simp [dz]
    have fv : af ∈ Icc (1/2:ℝ) 2 := by
      change |Am-Af+d| ≤ (1/128:ℝ)*|d| at fast
      rw [av,show -af*d+d = (1-af)*d by ring,abs_mul] at fast
      have e := le_of_mul_le_mul_right fast (abs_pos.mpr dz)
      exact ⟨by linarith only [(abs_le.mp e).2],by linarith only [(abs_le.mp e).1]⟩
    have gb : |ab| ≤ r*K := by
      change |bm-bf| ≤ r*K*|d| at slow
      rw [bv,abs_mul] at slow
      exact le_of_mul_le_mul_right slow (abs_pos.mpr dz)
    let a := ab+p*af
    have af0 : 0 ≤ af := by linarith only [fv.1]
    refine ⟨a,?_,?_,?_⟩
    · change bm-p*Am = (ab+p*af)*d
      linarith only [bv,congrArg (fun x : ℝ => p*x) av,tangent]
    · have e := mul_le_mul_of_nonneg_right low af0
      have b := mul_le_mul_of_nonneg_left fv.1 (show 0 ≤ z/1152 by positivity)
      have c := mul_le_mul_of_nonneg_left fv.2 (show 0 ≤ 2*(3*E+K)*r by positivity)
      dsimp [a]
      nlinarith only [e,b,c,(abs_le.mp gb).1]
    · unfold a
      refine (abs_add_le ..).trans (add_le_add gb ?_)
      rw [abs_mul,abs_of_nonneg af0]
      exact (mul_le_mul_of_nonneg_left fv.2 (abs_nonneg p)).trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.NumericRoot
