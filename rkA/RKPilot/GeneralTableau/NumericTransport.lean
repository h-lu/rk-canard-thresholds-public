module
public import RKPilot.GeneralTableau.NumericActualRecurrence
public import RKPilot.ParallelWeightedTransport

/-! Gaussian summation of the actual signed endpoint-aligned defects.
The terminal discrepancy stays separate from the O(H²) bulk bound. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot
open Set Finset ParallelWeightedTransport
noncomputable section

theorem cell_budget_power {B U D t : ℝ} (B0 : 0 ≤ B) (U0 : 0 ≤ U)
    (D0 : 0 ≤ D) (t1 : 1 ≤ t) :
    chordResidualBudget B (U*t) D ≤ chordResidualBudget B U D*t^5 := by
  have tp := zero_lt_one.trans_le t1
  have u : 1+U*t ≤ (1+U)*t := by linarith only [t1]
  have T : trapezoidBudget B (U*t) D ≤ trapezoidBudget B U D*t^3 := by
    unfold trapezoidBudget
    calc
      _ = (B+1)*(U*B*(U^2+D*U^2)*t^3+D*U^2*t^2) := by ring
      _ ≤ (B+1)*(U*B*(U^2+D*U^2)*t^3+D*U^2*t^3) := by gcongr; norm_num
      _ = _ := by ring
  have S : chordSlopeBudget (U*t) ≤ chordSlopeBudget U*t^3 := by
    unfold chordSlopeBudget
    calc
      _ ≤ 8*((1+U)*t)*(U*t)^2 := by gcongr
      _ = _ := by ring
  have S0 : 0 ≤ chordSlopeBudget U := by unfold chordSlopeBudget; positivity
  have St0 : 0 ≤ chordSlopeBudget (U*t) := by unfold chordSlopeBudget; positivity
  have T0 : 0 ≤ trapezoidBudget B U D := trapezoidBudget_nonneg B0 U0 D0
  have Tt0 : 0 ≤ trapezoidBudget B (U*t) D := trapezoidBudget_nonneg B0 (mul_nonneg U0 tp.le) D0
  have Et0 : 0 ≤ chordTaylorBudget (U*t) D := by unfold chordTaylorBudget chordSlopeBudget; positivity
  have E : chordTaylorBudget (U*t) D ≤ chordTaylorBudget U D*t^5 := by
    unfold chordTaylorBudget
    calc
      _ ≤ 8*(((1+U)*t)*(D*(U*t)^2+U*t*(chordSlopeBudget U*t^3))+
          (U*t)^2*(chordSlopeBudget U*t^3)) := by
        have := tp.le
        gcongr
      _ = 8*((1+U)*(D*U^2*t^3+U*chordSlopeBudget U*t^5)+U^2*chordSlopeBudget U*t^5) := by ring
      _ ≤ 8*((1+U)*(D*U^2*t^5+U*chordSlopeBudget U*t^5)+U^2*chordSlopeBudget U*t^5) := by
        gcongr
        norm_num
      _ = _ := by ring
  unfold chordResidualBudget
  calc
    _ ≤ 2*(((1+U)*t)*(trapezoidBudget B U D*t^3)+54*(chordTaylorBudget U D*t^5)+
        (3/4)*((U*t)^2+D*(U*t)^2)*(chordSlopeBudget U*t^3)) := by
      have := tp.le
      gcongr
    _ = 2*((1+U)*trapezoidBudget B U D*t^4+54*chordTaylorBudget U D*t^5+
        (3/4)*(U^2+D*U^2)*chordSlopeBudget U*t^5) := by ring
    _ ≤ 2*((1+U)*trapezoidBudget B U D*t^5+54*chordTaylorBudget U D*t^5+
        (3/4)*(U^2+D*U^2)*chordSlopeBudget U*t^5) := by
      gcongr
      norm_num
    _ = _ := by ring

def gaussianPowerBudget (a : ℝ) : ℝ := 128*(1+24/a^4)

/-- A polynomial-Gaussian majorant by a summable reciprocal square.
The constant is explicit; in particular it does not depend on the
mesh size or stopping count. -/
theorem gaussian_power_bound {a z : ℝ} (ap : 0 < a) (z0 : 0 ≤ z) :
    Real.exp (-a*z^2)*(1+z)^5 ≤ gaussianPowerBudget a/(1+z)^2 := by
  have pos : 0 < 1+z := by linarith
  have a4 := pow_pos ap 4
  have B : Real.exp (-a*z^2)*(1+z)^7 ≤ gaussianPowerBudget a := by
    by_cases z1 : z ≤ 1
    · have e : Real.exp (-a*z^2) ≤ 1 := by rw [← Real.exp_zero]; gcongr; nlinarith only [mul_nonneg ap.le (sq_nonneg z)]
      have p : (1+z)^7 ≤ (2:ℝ)^7 := pow_le_pow_left₀ pos.le (by linarith) 7
      unfold gaussianPowerBudget
      refine (mul_le_mul e p (pow_nonneg pos.le _) zero_le_one).trans ?_
      norm_num
      have h : 0 ≤ 24/a^4 := by positivity
      linarith
    · have z1 : 1 ≤ z := le_of_lt (lt_of_not_ge z1)
      have p := pow_le_pow_left₀ pos.le (show 1+z ≤ 2*z by linarith) 7
      have zz : z^7 ≤ z^8 := pow_le_pow_right₀ z1 (by decide)
      have e := Real.pow_div_factorial_le_exp (a*z^2) (by positivity) 4
      norm_num at e
      have den : 0 < Real.exp (a*z^2) := Real.exp_pos _
      rw [show -a*z^2 = -(a*z^2) by ring,Real.exp_neg]
      have c : (1+z)^7 ≤ 128*(24/a^4)*Real.exp (a*z^2) := by
        have h := mul_le_mul_of_nonneg_left e (show 0 ≤ 128*(24/a^4) by positivity)
        have eq : 128*(24/a^4)*((a*z^2)^4/24) = 128*z^8 := by field_simp [ap.ne']
        rw [eq] at h
        nlinarith only [p,zz,h]
      rw [inv_mul_eq_div,div_le_iff₀ den]
      refine c.trans ?_
      unfold gaussianPowerBudget
      nlinarith only [den]
  apply (le_div_iff₀ (sq_pos_of_pos pos)).mpr
  convert B using 1; ring

/-- Mesh counting by the exact telescoping primitive of (1+z)⁻².
It also works on very short cells when the step tends to zero. -/
theorem reciprocal_mesh_sum {H : ℝ} {z : ℕ → ℝ} {N : ℕ}
    (Hp : 0 < H) (H1 : H ≤ 1) (zero : z 0 = 0)
    (nodes : ∀ j ≤ N, 0 ≤ z j)
    (mesh : ∀ j < N, z (j+1)-z j ∈ Icc (H/8) (3*H)) :
    H*∑ j ∈ range N, 1/(1+z j)^2 ≤ 32 := by
  have cell (j : ℕ) (hj : j < N) :
      H*(1/(1+z j)^2) ≤ 32*(1/(1+z j)-1/(1+z (j+1))) := by
    let a := 1+z j
    let b := 1+z (j+1)
    have a1 : 1 ≤ a := by dsimp [a]; linarith only [nodes j hj.le]
    have ap : 0 < a := zero_lt_one.trans_le a1
    have bp : 0 < b := by dsimp [b]; linarith only [nodes (j+1) (by omega)]
    have lo : H/8 ≤ b-a := by dsimp [a,b]; linarith only [(mesh j hj).1]
    have hi : b ≤ 4*a := by dsimp [a,b] at *; linarith only [(mesh j hj).2,H1,a1]
    change H*(1/a^2) ≤ 32*(1/a-1/b)
    have eq : 32*(1/a-1/b) = (32*(b-a))/(a*b) := by field_simp [ap.ne',bp.ne']
    rw [eq,← mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ (sq_pos_of_pos ap) (mul_pos ap bp)).mpr
    have p := mul_le_mul_of_nonneg_right hi Hp.le
    have q := mul_le_mul_of_nonneg_right lo (sq_nonneg a)
    nlinarith only [mul_le_mul_of_nonneg_left p ap.le,q]
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ range N, 32*(1/(1+z j)-1/(1+z (j+1))) :=
      sum_le_sum fun j hj => cell j (mem_range.mp hj)
    _ = 32*(1/(1+z 0)-1/(1+z N)) := by
      rw [← Finset.mul_sum,sum_range_sub']
    _ ≤ 32 := by
      rw [zero]
      have h : 0 ≤ 1/(1+z N) := by have := nodes N le_rfl; positivity
      linarith only [h]

def transportRates (U : Uniform) (Kf K : ℝ) (Kf0 : 0 ≤ Kf) (K0 : 0 ≤ K) : Rates where
  lower := 1/8
  upper := 3
  decay := 1/4608
  loss := 3*normalLoss U Kf K/2
  lower_pos := by norm_num
  upper_pos := by norm_num
  decay_pos := by norm_num
  loss_nonneg := by
    unfold normalLoss FlowLimit.responseLoss FlowLimit.slowErrorBudget FlowLimit.tubeBudget FlowLimit.detuningWidth
    positivity

def transportAmplitude (b : Rates) : ℝ :=
  Real.exp ((b.loss/b.lower)^2/(4*b.exponent))

def bulkFactor (b : Rates) : ℝ :=
  32*4^5*transportAmplitude b*gaussianPowerBudget b.exponent

/-- Discrete Green identity for this different exact recurrence, with
the entire signed defect kept at its actual inner target. -/
theorem endpoint_green {N : ℕ} {m rho d : ℕ → ℝ}
    (cell : ∀ j < N, d j = m j*d (j+1)+rho j) :
    d 0 = (∏ j ∈ range N,m j)*d N+
      ∑ j ∈ range N, (∏ k ∈ range j,m k)*rho j := by
  let P := fun j => ∏ k ∈ range j,m k
  have s : ∑ j ∈ range N, P j*rho j = P 0*d 0-P N*d N := by
    calc
      _ = ∑ j ∈ range N, (P j*d j-P (j+1)*d (j+1)) := by
        apply sum_congr rfl
        intro j hj
        rw [cell j (mem_range.mp hj),show P (j+1) = P j*m j from prod_range_succ ..]
        ring
      _ = _ := sum_range_sub' (fun j => P j*d j) N
  rw [show P 0 = 1 from prod_empty,one_mul] at s
  change d 0 = P N*d N+∑ j ∈ range N,P j*rho j
  linarith only [s]

theorem actual_weighted_transport {H C T : ℝ} {N : ℕ} {z m rho d : ℕ → ℝ}
    (b : Rates) (blo : b.lower = 1/8) (bhi : b.upper = 3)
    (Hp : 0 < H) (H1 : H ≤ 1) (C0 : 0 ≤ C) (_T0 : 0 ≤ T) (zero : z 0 = 0)
    (nodes : ∀ j ≤ N, 0 ≤ z j)
    (mesh : ∀ j < N, z (j+1)-z j ∈ Icc (H/8) (3*H))
    (cell : ∀ j < N, d j = m j*d (j+1)+rho j)
    (factor : ∀ j < N, 0 < m j ∧ Real.log (m j) ≤ -b.decay*H*z (j+1)+b.loss*H)
    (res : ∀ j < N, |rho j| ≤ C*(1+z (j+1))^5*H^3)
    (terminal : |d N| ≤ T) :
    (∀ j ≤ N, 0 < ∏ k ∈ range j,m k ∧
      (∏ k ∈ range j,m k) ≤ transportAmplitude b*Real.exp (-b.exponent*(z j)^2)) ∧
    |(∏ j ∈ range N,m j)*d N| ≤ T*transportAmplitude b*Real.exp (-b.exponent*(z N)^2) ∧
    (∑ j ∈ range N, |(∏ k ∈ range j,m k)*rho j|) ≤ C*bulkFactor b*H^2 ∧
    |d 0| ≤ C*bulkFactor b*H^2+T*transportAmplitude b*Real.exp (-b.exponent*(z N)^2) := by
  let P := fun j => ∏ k ∈ range j,m k
  let A := transportAmplitude b
  let g := gaussianPowerBudget b.exponent
  have bp : 0 < b.exponent := div_pos b.decay_pos (mul_pos (by norm_num) b.upper_pos)
  have A0 : 0 ≤ A := (Real.exp_pos _).le
  have g0 : 0 ≤ g := by unfold g gaussianPowerBudget; positivity
  have pre (j : ℕ) (hj : j ≤ N) : 0 < P j ∧ P j ≤ A*Real.exp (-b.exponent*(z j)^2) := by
    have e := gaussian_segment b Hp (z := z) (M := m) (Nat.zero_le j)
      (by rw [zero]) (fun k hk => by
        have v := mesh k ((mem_Ico.mp hk).2.trans_le hj)
        rw [blo,bhi]; exact ⟨by linarith only [v.1],v.2⟩)
      (fun k hk => factor k ((mem_Ico.mp hk).2.trans_le hj))
    rw [Nat.Ico_zero_eq_range,zero] at e
    unfold Rates.envelope at e
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,sub_eq_add_neg,Real.exp_add] at e
    exact ⟨e.1,by simpa only [A,transportAmplitude,neg_mul] using e.2⟩
  have term : |P N*d N| ≤ T*A*Real.exp (-b.exponent*(z N)^2) := by
    rw [abs_mul,abs_of_pos (pre N le_rfl).1]
    exact (mul_le_mul (pre N le_rfl).2 terminal (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have cellBound (j : ℕ) (hj : j < N) :
      |P j*rho j| ≤ C*A*4^5*g*H^3*(1/(1+z j)^2) := by
    have zj := nodes j hj.le
    have zn := nodes (j+1) (by omega)
    have v : 1+z (j+1) ≤ 4*(1+z j) := by
      linarith only [(mesh j hj).2,H1,zj]
    have p := pow_le_pow_left₀ (show 0 ≤ 1+z (j+1) by linarith) v 5
    have r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p C0) (pow_nonneg Hp.le 3)
    rw [abs_mul,abs_of_pos (pre j hj.le).1]
    calc
      _ ≤ (A*Real.exp (-b.exponent*(z j)^2))*(C*(1+z (j+1))^5*H^3) :=
        mul_le_mul (pre j hj.le).2 (res j hj) (abs_nonneg _) (by positivity)
      _ ≤ (A*Real.exp (-b.exponent*(z j)^2))*(C*(4*(1+z j))^5*H^3) :=
        mul_le_mul_of_nonneg_left r (by positivity)
      _ = C*A*4^5*H^3*(Real.exp (-b.exponent*(z j)^2)*(1+z j)^5) := by ring
      _ ≤ C*A*4^5*H^3*(g/(1+z j)^2) := mul_le_mul_of_nonneg_left (gaussian_power_bound bp zj) (by positivity)
      _ = _ := by ring
  have sum := sum_le_sum fun j (hj : j ∈ range N) => cellBound j (mem_range.mp hj)
  rw [← Finset.mul_sum] at sum
  have count := reciprocal_mesh_sum Hp H1 zero nodes mesh
  have total : ∑ j ∈ range N, |P j*rho j| ≤ C*bulkFactor b*H^2 := by
    refine sum.trans ?_
    have e := mul_le_mul_of_nonneg_left count (show 0 ≤ C*A*4^5*g*H^2 by positivity)
    unfold bulkFactor
    nlinarith only [e]
  refine ⟨pre,term,total,?_⟩
  rw [endpoint_green cell]
  exact (abs_add_le ..).trans ((add_le_add term ((abs_sum_le_sum_abs ..).trans total)).trans_eq (by ring))

end
end RKPilot.SmallStep.CompactFold.NumericRoot
