module
public import RKPilot.GeneralTableau.DotUniformRootReduction
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusAnchorBounds
import Mathlib.Tactic

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Physical ParallelWeightedTransport NumericRoot

/-- The actual finite terminal weight in the retained Hermite envelope can
be absorbed into both small-radius orders there, with one explicit
constant before choosing the radius. -/
theorem retained_center_shield_absorption (U : Uniform) (b : Rates) (hδ : 0 < U.δ) :
    ∃ Q > (0:ℝ), ∀ r, 0 < r → r ≤ 1 →
      retainedCenterShield U b r ≤ Q*r^2 ∧ retainedCenterShield U b r / r^3 ≤ Q*r := by
  let c := b.exponent*(3*U.δ/4)^2
  have hc : 0 < c := by dsimp [c, Rates.exponent]; positivity [b.decay_pos, b.upper_pos]
  have hap : 0 < transportAmplitude b := by unfold transportAmplitude; positivity
  let Q := transportAmplitude b*(2/c^2)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨Q, hQ, ?_⟩
  intro r hr hr1
  have ht := DotUniformRoot.gaussian_tail_le_power (M:=0) (k:=4) (n:=2)
    hc hr hr1 (by norm_num)
  have htab : Real.exp (-c/r^2) ≤ (2/c^2)*r^4 := by
    norm_num [tail] at ht ⊢
    exact ht
  have hab : retainedCenterShield U b r ≤ Q*r^4 := by
    unfold retainedCenterShield
    have he : -b.exponent*(3*U.δ/(4*r))^2 = -c/r^2 := by
      dsimp [c]
      field_simp [hr.ne']
    rw [he]
    exact (mul_le_mul_of_nonneg_left htab hap.le).trans_eq (by dsimp [Q]; ring)
  have hr2 : r^2 ≤ 1 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have hr42 : r^4 ≤ r^2 := by
    calc
      r^4 = r^2*r^2 := by ring
      _ ≤ 1*r^2 := mul_le_mul_of_nonneg_right hr2 (sq_nonneg _)
      _ = _ := one_mul _
  refine ⟨hab.trans (mul_le_mul_of_nonneg_left hr42 hQ.le), ?_⟩
  apply (div_le_iff₀ (pow_pos hr _)).2
  exact hab.trans_eq (by ring)

end RKPilot.SmallStep.CompactFold.CommonCompletion
