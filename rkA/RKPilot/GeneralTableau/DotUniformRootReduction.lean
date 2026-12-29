module
public import RKPilot.StatementA
import Mathlib.Tactic
@[expose] public section
namespace RKPilot.SmallStep.DotUniformRoot
/-- A physical signed secant and a splitting at the flow root give a matched
root estimate without imposing a lower relation between the step and radius. -/
theorem signed_secant_to_normalized_root
    {r h A a a₀ e E B B₀ K T x : ℝ}
    (hr : 0 < r) (hh : 0 < h) (ha : 0 < a)
    (hA : a ≤ |A|) (ha₀ : |a₀| ≤ B₀)
    (he : |e| ≤ K*r) (hsmall : K*r ≤ 1/2)
    (hE : |E| ≤ B*(h^2*r^5)*(r+h*r+T))
    (hs : - A*a₀*h^2*r^5 + E + r*A*(1+e)*x = 0) :
    |x / (h^2*r^4)-a₀| ≤ 2*B₀*K*r + (2*B/a)*(r+h*r+T) := by
  have hAn : A ≠ 0 := by
    intro h
    rw [h, abs_zero] at hA
    linarith
  have hp : 0 < h^2*r^5 := by positivity
  have hscale : 0 < a*(h^2*r^5) := mul_pos ha hp
  have hepos : (1:ℝ)/2 ≤ 1+e := by
    have he' := neg_abs_le e
    linarith
  let q := x/(h^2*r^4)
  let u := E/(A*(h^2*r^5))
  have hq : (1+e)*q = a₀-u := by
    dsimp [q,u]
    field_simp [hr.ne',hh.ne',hAn]; nlinarith [hs]
  have hKr : 0 ≤ K*r := (abs_nonneg _).trans he
  have hu : |u| ≤ B/a*(r+h*r+T) := by
    dsimp [u]
    rw [abs_div,abs_mul,abs_of_pos hp]
    calc
      |E| / (|A| *(h^2*r^5)) ≤ |E|/(a*(h^2*r^5)) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hscale (mul_le_mul_of_nonneg_right hA hp.le)
      _ ≤ B/a*(r+h*r+T) := by
        apply (div_le_iff₀ hscale).2
        convert hE using 1
        field_simp [ha.ne']
  have habs : (1+e)*|q-a₀| = |u+e*a₀| := by
    have hfactor : (1+e)*(q-a₀) = -(u+e*a₀) := by
      rw [mul_sub,hq]
      ring_nf
    calc
      _ = |(1+e)*(q-a₀)| := by rw [abs_mul,abs_of_pos (by linarith : 0 < 1+e)]
      _ = _ := by rw [hfactor, abs_neg]
  have hs' : (1/2:ℝ)*|q-a₀| ≤ B/a*(r+h*r+T)+B₀*(K*r) := calc
    _ ≤ (1+e)*|q-a₀| := mul_le_mul_of_nonneg_right hepos (abs_nonneg _)
    _ = |u+e*a₀| := habs
    _ ≤ |u| + |e*a₀| := abs_add_le ..
    _ ≤ B/a*(r+h*r+T)+B₀*(K*r) := by
      rw [abs_mul]
      exact add_le_add hu ((mul_le_mul he ha₀ (abs_nonneg _) hKr).trans_eq (mul_comm _ _))
  change |q-a₀| ≤ _
  calc
    |q-a₀| = 2*((1/2:ℝ)*|q-a₀|) := by ring
    _ ≤ 2*(B/a*(r+h*r+T)+B₀*(K*r)) := mul_le_mul_of_nonneg_left hs' (by norm_num)
    _ = _ := by ring
/-- The exact frozen Gaussian tail is controlled by an arbitrary integral
power, with an explicit constant. This does not introduce an h² factor. -/
theorem gaussian_tail_le_power {M k : ℤ} {c r : ℝ} {n : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hr1 : r ≤ 1) (hn : M+k ≤ 2*(n : ℤ)) :
    tail M c r ≤ ((n.factorial : ℝ)/c^n)*r^k := by
  have hpow : 0 < c^n := pow_pos hc _
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let y := c/r^2
  have hy : 0 < y := by dsimp [y]; positivity
  have he := Real.pow_div_factorial_le_exp y hy.le n
  have hmul := mul_le_mul_of_nonneg_right he (Real.exp_nonneg (-y))
  rw [div_mul_eq_mul_div, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have hex : Real.exp (-y) ≤ (n.factorial : ℝ) / y^n := by
    apply (le_div_iff₀ (pow_pos hy n)).2
    have hh := (div_le_iff₀ hf).1 hmul
    rw [mul_comm]; simpa only [one_mul] using hh
  have hcancel : ((n.factorial : ℝ) / y^n) =
      ((n.factorial : ℝ)/c^n)*r^(2*n) := by
    dsimp [y]
    rw [div_pow, pow_mul]
    field_simp [hpow.ne', hr.ne']
  have hcoef : 0 ≤ (n.factorial : ℝ)/c^n := div_nonneg hf.le hpow.le
  have hz : r^((2*(n : ℤ))-M) ≤ r^k :=
    zpow_le_zpow_right_of_le_one₀ hr hr1 (by omega)
  unfold tail
  rw [neg_div]
  change r^(-M)*Real.exp (-y) ≤ _
  calc
    _ ≤ r^(-M)*((n.factorial : ℝ)/y^n) :=
      mul_le_mul_of_nonneg_left hex (zpow_nonneg hr.le _)
    _ = ((n.factorial : ℝ)/c^n)*r^((2*(n : ℤ))-M) := by
      rw [hcancel, ← zpow_natCast r (2*n), Int.natCast_mul,
        sub_eq_add_neg, zpow_add₀ hr.ne']
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left hz hcoef

/-- The normalized epsilon clause follows on the entire independent step
rectangle once the required matched root estimate is known. -/
theorem normalized_epsilon_of_matched_estimate {ι : Type*}
    {R H C c : ℝ} {M : ℤ} {diff : ι → ℝ → ℝ → ℝ} {coeff : ι → ℝ}
    (hH : 0 < H) (hC : 0 < C) (hc : 0 < c)
    (hbound : ∀ i r h, rect R H r h →
      |diff i r h-coeff i*(h^2*r^4)| ≤ C*(h^2*r^4)*(r+h*r+tail M c r)) :
    ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ i r h, rect R H r h → r < δ →
      |diff i r h / (h^2*r^4)-coeff i| < ε := by
  have hn : ∃ n : ℕ, M+1 ≤ 2*(n : ℤ) := ⟨(M+1).toNat, by omega⟩
  obtain ⟨n, hn⟩ := hn
  let D : ℝ := (n.factorial : ℝ)/c^n
  have hDn : 0 ≤ D := by dsimp [D]; positivity
  let S : ℝ := C*(1+H+D)
  have hS : 0 < S := mul_pos hC (by linarith)
  intro ε hε
  refine ⟨min 1 (ε/S), lt_min (by norm_num) (div_pos hε hS), ?_⟩
  intro i r h hrect hrd
  obtain ⟨⟨hr, hrR⟩, ⟨hh, hhH⟩⟩ := hrect
  have hr1 := (lt_of_lt_of_le hrd (min_le_left _ _)).le
  have ht := gaussian_tail_le_power hc hr hr1 hn
  rw [zpow_one] at ht
  have hhr := mul_le_mul_of_nonneg_right hhH hr.le
  have hp : 0 < h^2*r^4 := by positivity
  calc
    |diff i r h / (h^2*r^4)-coeff i|
        = |diff i r h-coeff i*(h^2*r^4)| / (h^2*r^4) := by
          have hid : (diff i r h-coeff i*(h^2*r^4)) / (h^2*r^4) =
              diff i r h / (h^2*r^4)-coeff i := by
            rw [sub_div, mul_div_cancel_right₀ _ hp.ne']
          rw [← hid, abs_div, abs_of_pos hp]
    _ ≤ C*(r+h*r+tail M c r) := by
      apply (div_le_iff₀ hp).2
      calc
        _ ≤ _ := hbound i r h ⟨⟨hr, hrR⟩, ⟨hh,hhH⟩⟩
        _ = _ := by ring
    _ ≤ S*r := by
      dsimp [S]
      calc
        _ ≤ C*(r+H*r+D*r) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl r) hhr) ht) hC.le
        _ = _ := by ring
    _ < ε := by
      rw [mul_comm]
      exact (lt_div_iff₀ hS).1 (lt_of_lt_of_le hrd (min_le_right _ _))

end RKPilot.SmallStep.DotUniformRoot
