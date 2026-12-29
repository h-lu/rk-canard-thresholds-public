module
public import RKPilot.CommonTargetBridge
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Value transport on one oriented fold wing. Nodes are numbered outward, while
the RK step goes from node `k+1` to node `k`. All hypotheses concern a supplied
finite prefix. The comparison preimage is chosen afresh for each common target. -/
@[expose] public section
namespace RKPilot.SmallStep.ParallelWeightedTransport
open CommonTarget Finset
noncomputable section

/-- Fix the parameters, wing, one-step map and two graphs. In the fold chart
`H = h*r`, `w` is the numerical graph and `e = Y_f + qθ*H^2` in inner height.
Only the nodes through the scheduled length are used, and `ξ 0` is unused. -/
structure Schedule where
  H : ℝ
  rate : Plane → ℝ
  height : Plane → ℝ
  w : ℝ → ℝ
  e : ℝ → ℝ
  z : ℕ → ℝ
  ξ : ℕ → ℝ

namespace Schedule
variable (s : Schedule)

def numericalInput (j : ℕ) : Plane := source (s.z j) (s.w (s.z j))
def comparisonInput (j : ℕ) : Plane := source (s.ξ j) (s.e (s.ξ j))
def gap (j : ℕ) : ℝ := s.w (s.z j) - s.e (s.z j)
def defect (k : ℕ) : ℝ := residual s.height s.e (s.ξ (k+1)) (s.z k)

/-- A02 multiplier with A03's averages on the physical chord in `(z,Y)`. -/
def factor (k : ℕ) : ℝ :=
  let x := s.comparisonInput (k+1)
  let y := s.numericalInput (k+1)
  multiplier s.H (partialAverage s.rate x y (1,0)) (partialAverage s.rate x y (0,1))
    (partialAverage s.height x y (1,0)) (partialAverage s.height x y (0,1))
    (graphAverage s.e (s.ξ (k+1)) (s.z (k+1)))

def weight (j : ℕ) : ℝ := ∏ k ∈ range j, s.factor k

/-- Two identified preimages at the prescribed target, the numerical endpoint,
and the exact one-cell law returned by A02/A03 or by a concrete step proof. -/
structure Cell (k : ℕ) : Prop where
  numerical : targetMap s.H s.rate s.height (s.numericalInput (k+1)) = s.numericalInput k
  comparison : (targetMap s.H s.rate s.height (s.comparisonInput (k+1))).1 = s.z k
  transport : s.gap k = s.factor k * s.gap (k+1) + s.defect k

/-- Adapter for a contained C¹ chord. The product margin allows the physical
graph slope to grow on the outer cells. The output witnesses are independent
of the derivative estimates. -/
theorem cell_of_c1 {k : ℕ} {D : Set Plane} {I : Set ℝ}
    (h : C1Cell s.rate s.height s.e D I)
    (hξ : s.ξ (k+1) ∈ I) (hz : s.z (k+1) ∈ I)
    (hx : s.comparisonInput (k+1) ∈ D) (hy : s.numericalInput (k+1) ∈ D)
    (numerical : targetMap s.H s.rate s.height (s.numericalInput (k+1)) = s.numericalInput k)
    (comparison : (targetMap s.H s.rate s.height (s.comparisonInput (k+1))).1 = s.z k)
    (pz : |s.H * partialAverage s.rate (s.comparisonInput (k+1)) (s.numericalInput (k+1))
      (1,0)| ≤ 1/4)
    (pes : |s.H * partialAverage s.rate (s.comparisonInput (k+1)) (s.numericalInput (k+1))
      (0,1) * graphAverage s.e (s.ξ (k+1)) (s.z (k+1))| ≤ 1/4) :
    s.Cell k := by
  have sec := secantData_of_c1 (w := s.w) h hξ hz hx hy
  obtain ⟨hd₁, hd₂⟩ := denominator_margins pz pes
  exact ⟨numerical, comparison, common_target_cell sec ⟨congrArg Prod.fst numerical, comparison⟩
    (congrArg Prod.snd numerical).symm
    (ne_of_gt (lt_of_lt_of_le (by norm_num) hd₁)) (ne_of_gt (lt_of_lt_of_le (by norm_num) hd₂))⟩

/-- Equation (3.38). The defect on cell `k` has crossed precisely the cells
with indices strictly below `k`. The terminal height crosses all `N` cells. -/
theorem finite_green {N : ℕ} (cells : ∀ k < N, s.Cell k) :
    s.gap 0 = s.weight N * s.gap N + ∑ k ∈ range N, s.weight k * s.defect k := by
  have hsum : ∑ k ∈ range N, s.weight k * s.defect k =
      s.weight 0 * s.gap 0 - s.weight N * s.gap N := by
    calc
      _ = ∑ k ∈ range N, (s.weight k * s.gap k - s.weight (k+1) * s.gap (k+1)) := by
        apply sum_congr rfl
        intro k hk
        rw [(cells k (mem_range.mp hk)).transport,
          show s.weight (k+1) = s.weight k * s.factor k from prod_range_succ ..]
        ring
      _ = _ := sum_range_sub' (fun j => s.weight j * s.gap j) N
  rw [show s.weight 0 = 1 from prod_empty, one_mul] at hsum
  linarith only [hsum]

end Schedule

/-- Constants in the one-step speed bounds and log multiplier estimate. -/
structure Rates where
  lower : ℝ
  upper : ℝ
  decay : ℝ
  loss : ℝ
  lower_pos : 0 < lower
  upper_pos : 0 < upper
  decay_pos : 0 < decay
  loss_nonneg : 0 ≤ loss

def Rates.exponent (b : Rates) : ℝ := b.decay / (4*b.upper)

/-- Uniform segment bound from `s` inward to `t` in (S2.22). -/
def Rates.envelope (b : Rates) (t s : ℝ) : ℝ :=
  Real.exp ((b.loss / b.lower)^2 / (4*b.exponent) - b.exponent * (s^2-t^2))

/-- The coarse Gaussian product on any subchain. Both estimates use the
numerical source `z (k+1)`; the logarithmic loss is allowed even near zero. -/
theorem gaussian_segment (b : Rates) {H : ℝ} (hH : 0 < H) {z M : ℕ → ℝ}
    {i j : ℕ} (hij : i ≤ j) (hi : 0 ≤ z i)
    (mesh : ∀ k ∈ Ico i j, b.lower*H ≤ z (k+1) - z k ∧ z (k+1) - z k ≤ b.upper*H)
    (damping : ∀ k ∈ Ico i j, 0 < M k ∧ Real.log (M k) ≤ -b.decay*H*z (k+1) + b.loss*H) :
    0 < ∏ k ∈ Ico i j, M k ∧ (∏ k ∈ Ico i j, M k) ≤ b.envelope (z i) (z j) := by
  let a := b.exponent
  let v := b.loss / b.lower
  let F := fun x : ℝ => -2*a*x^2 + v*x
  have ha : 0 < a := div_pos b.decay_pos (mul_pos (by norm_num) b.upper_pos)
  have hv : 0 ≤ v := div_nonneg b.loss_nonneg b.lower_pos.le
  have hdecay : 4*a*b.upper = b.decay := by
    dsimp [a, Rates.exponent]
    field_simp [b.upper_pos.ne']
  have hloss : v*b.lower = b.loss := div_mul_cancel₀ _ b.lower_pos.ne'
  have increasing {l : ℕ} (hil : i ≤ l) (hlj : l ≤ j) : z i ≤ z l := by
    apply sub_nonneg.mp
    rw [← sum_Ico_sub z hil]
    apply sum_nonneg
    intro k hk
    exact (mul_pos b.lower_pos hH).le.trans
      (mesh k (mem_Ico.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.trans_le hlj⟩)).1
  have cell_log (k : ℕ) (hk : k ∈ Ico i j) : Real.log (M k) ≤ F (z (k+1)) - F (z k) := by
    obtain ⟨lo, up⟩ := mesh k hk
    obtain ⟨hik, hkj⟩ := mem_Ico.mp hk
    have hx : 0 ≤ z (k+1) := hi.trans (increasing (hik.trans (Nat.le_succ k)) hkj)
    have hsq : z (k+1)^2 - z k^2 ≤ 2*(b.upper*H)*z (k+1) := by
      nlinarith only [sq_nonneg (z (k+1) - z k), mul_le_mul_of_nonneg_right up hx]
    have loss := mul_le_mul_of_nonneg_left lo hv
    have decay := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2*a)
    apply (damping k hk).2.trans
    dsimp only [F]
    rw [← hdecay, ← hloss]
    linarith only [loss, decay]
  refine ⟨prod_pos (fun k hk => (damping k hk).1), ?_⟩
  calc
    _ ≤ ∏ k ∈ Ico i j, Real.exp (F (z (k+1)) - F (z k)) := prod_le_prod₀
      (fun k hk => (damping k hk).1.le)
      (fun k hk => (Real.log_le_iff_le_exp (damping k hk).1).mp (cell_log k hk))
    _ = Real.exp (F (z j) - F (z i)) := by
      rw [← Real.exp_sum, sum_Ico_sub (fun k => F (z k)) hij]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      change F (z j) - F (z i) ≤ v^2/(4*a) - a*(z j^2-z i^2)
      have hz := increasing hij le_rfl
      have hsq : (z j - z i)^2 ≤ z j^2-z i^2 := by
        nlinarith only [mul_nonneg hi (sub_nonneg.mpr hz)]
      have hy : v*(z j-z i) ≤ a*(z j-z i)^2 + v^2/(4*a) := by
        rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0 < 4*a)]
        nlinarith only [sq_nonneg (2*a*(z j-z i)-v)]
      dsimp only [F]
      linarith only [hy, mul_le_mul_of_nonneg_left hsq ha.le]

namespace Schedule
variable (s : Schedule)

/-- The inputs for the Gaussian estimate refer to the rate on the numerical
graph and the common-target multiplier on this very cell. -/
structure StepBounds (b : Rates) (k : ℕ) : Prop where
  speed : b.lower ≤ s.rate (s.numericalInput (k+1)) ∧ s.rate (s.numericalInput (k+1)) ≤ b.upper
  positive : 0 < s.factor k
  damping : Real.log (s.factor k) ≤ -b.decay*s.H*s.z (k+1) + b.loss*s.H

theorem weight_le {b : Rates} {N : ℕ} (hH : 0 < s.H) (hz : s.z 0 = 0)
    (cells : ∀ k < N, s.Cell k) (bounds : ∀ k < N, s.StepBounds b k) {j : ℕ} (hj : j ≤ N) :
    0 < s.weight j ∧ s.weight j ≤ b.envelope 0 (s.z j) := by
  have mesh (k : ℕ) (hk : k ∈ Ico 0 j) :
      b.lower*s.H ≤ s.z (k+1) - s.z k ∧ s.z (k+1) - s.z k ≤ b.upper*s.H := by
    have kn := (mem_Ico.mp hk).2.trans_le hj
    have target := congrArg Prod.fst (cells k kn).numerical
    change s.z (k+1) - s.H*s.rate (s.numericalInput (k+1)) = s.z k at target
    rw [show s.z (k+1) - s.z k = s.rate (s.numericalInput (k+1))*s.H by linarith only [target]]
    exact ⟨mul_le_mul_of_nonneg_right (bounds k kn).speed.1 hH.le,
      mul_le_mul_of_nonneg_right (bounds k kn).speed.2 hH.le⟩
  have product := gaussian_segment b hH (M := s.factor) (Nat.zero_le j) (le_of_eq hz.symm)
    mesh (fun k hk => by
      have bound := bounds k ((mem_Ico.mp hk).2.trans_le hj)
      exact ⟨bound.positive, bound.damping⟩)
  simpa only [weight, Nat.Ico_zero_eq_range, hz] using product

/-- Value transport for a matched terminal height. On side `side = ς`, the
signed cubic defect is `-ς H^3 Q(ξ_{k+1})`. Each cell may have its own error
in that quotient. Division by the terminal scale `H^2` leaves one mesh factor
`H` in the finite source sum (S4.20–S4.25). -/
theorem matched_section_error {b : Rates} {N : ℕ} (hH : 0 < s.H) (hz : s.z 0 = 0)
    (cells : ∀ k < N, s.Cell k) (bounds : ∀ k < N, s.StepBounds b k)
    (side : ℝ) (Q : ℝ → ℝ) (E : ℕ → ℝ) (T : ℝ)
    (terminal : |s.gap N| ≤ s.H^2 * T)
    (localError : ∀ k < N,
      |s.defect k + side*s.H^3*Q (s.ξ (k+1))| ≤ s.H^3 * E k) :
    |(s.w 0 - s.e 0)/s.H^2 + side*s.H * ∑ k ∈ range N, s.weight k * Q (s.ξ (k+1))| ≤
      b.envelope 0 (s.z N) * T + s.H * ∑ k ∈ range N, b.envelope 0 (s.z k) * E k := by
  let R := fun k => (s.defect k + side*s.H^3*Q (s.ξ (k+1)))/s.H^2
  have hH₂ := sq_pos_of_pos hH
  have term : |s.gap N / s.H^2| ≤ T := by
    rw [abs_div, abs_of_pos hH₂, div_le_iff₀ hH₂, mul_comm]
    exact terminal
  have localBound (k : ℕ) (hk : k < N) : |R k| ≤ s.H * E k := by
    dsimp only [R]
    rw [abs_div, abs_of_pos hH₂, div_le_iff₀ hH₂]
    exact (localError k hk).trans_eq (by ring)
  have split (k : ℕ) : s.weight k * R k =
      s.weight k * s.defect k / s.H^2 + side*s.H * (s.weight k * Q (s.ξ (k+1))) := by
    dsimp only [R]
    field_simp [hH.ne']
  have aligned : (s.w 0 - s.e 0)/s.H^2 + side*s.H * ∑ k ∈ range N, s.weight k * Q (s.ξ (k+1)) =
      s.weight N * (s.gap N / s.H^2) + ∑ k ∈ range N, s.weight k * R k := by
    rw [show s.w 0 - s.e 0 = s.gap 0 by simp [gap, hz], s.finite_green cells,
      add_div, Finset.sum_div, mul_sum]
    simp_rw [split, sum_add_distrib]
    ring
  have weighted {j : ℕ} (hj : j ≤ N) {x A : ℝ} (hx : |x| ≤ A) :
      |s.weight j * x| ≤ b.envelope 0 (s.z j) * A := by
    obtain ⟨pos, bound⟩ := s.weight_le hH hz cells bounds hj
    rw [abs_mul, abs_of_pos pos]
    exact mul_le_mul bound hx (abs_nonneg x) (Real.exp_pos _).le
  rw [aligned]
  calc
    _ ≤ |s.weight N * (s.gap N / s.H^2)| + ∑ k ∈ range N, |s.weight k * R k| :=
      (abs_add_le ..).trans (add_le_add le_rfl (abs_sum_le_sum_abs ..))
    _ ≤ b.envelope 0 (s.z N) * T + ∑ k ∈ range N, b.envelope 0 (s.z k) * (s.H * E k) :=
      add_le_add (weighted le_rfl term) (sum_le_sum fun k hk =>
        weighted (mem_range.mp hk).le (localBound k (mem_range.mp hk)))
    _ = _ := by
      rw [mul_sum]
      congr 1
      apply sum_congr rfl
      intro k _
      ring

end Schedule
end
end RKPilot.SmallStep.ParallelWeightedTransport
