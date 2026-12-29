module
public import RKPilot.Physical
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The exact common-output comparison for one contained cell.

The source points are the two actual preimages. The five secant coefficients
are the segment averages of the partial derivatives of `P`, `V`, and `e`.
Their analytic discharge, monotonicity, and cell containment are hypotheses at
this interface. The exact algebra and the two denominator margins are proved.
-/
@[expose] public section
namespace RKPilot.SmallStep.CommonTarget
noncomputable section

abbrev Plane := RKPilot.Plane

def source (x v : ℝ) : Plane := (x, v)

def targetMap (H : ℝ) (P V : Plane → ℝ) (x : Plane) : Plane :=
  (x.1 - H * P x, V x)

def residual (V : Plane → ℝ) (e : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  V (source ξ (e ξ)) - e t

def multiplier (H pz pv vz vv es : ℝ) : ℝ :=
  (vv + H * (pv / (1 - H * pz)) * vz) /
    (1 - H * (pv / (1 - H * pz)) * es)

/-- Secant laws on the segment joining the two actual preimages. The five
coefficients are intended to be the segment averages of the partial
derivatives of `P`, `V`, and `e`; their analytic discharge is a separate
hypothesis from the exact algebra below. -/
structure SecantData (P V : Plane → ℝ) (w e : ℝ → ℝ) (ξ ζ : ℝ)
    (pz pv vz vv es : ℝ) : Prop where
  horizontal :
    P (source ζ (w ζ)) - P (source ξ (e ξ)) =
      (ζ - ξ) * pz + (w ζ - e ξ) * pv
  graph : w ζ - e ξ = (w ζ - e ζ) + es * (ζ - ξ)
  vertical :
    V (source ζ (w ζ)) - V (source ξ (e ξ)) =
      (ζ - ξ) * vz + (w ζ - e ξ) * vv

/-- Exact common-target recurrence for one contained cell. `ζ` and `ξ` are
the two actual preimage abscissae, and `t` is their common output abscissa.
Monotonicity, containment, and the secant laws are hypotheses at this
interface. -/
theorem common_target_cell
    {H : ℝ} {P V : Plane → ℝ} {w e : ℝ → ℝ} {ξ ζ t : ℝ}
    {pz pv vz vv es : ℝ}
    (hs : SecantData P V w e ξ ζ pz pv vz vv es)
    (target : (targetMap H P V (source ζ (w ζ))).1 = t ∧
      (targetMap H P V (source ξ (e ξ))).1 = t)
    (invariant : w t = V (source ζ (w ζ)))
    (hden₁ : 1 - H * pz ≠ 0)
    (hden₂ : 1 - H * (pv / (1 - H * pz)) * es ≠ 0) :
    w t - e t = multiplier H pz pv vz vv es * (w ζ - e ζ) +
      residual V e ξ t := by
  have htarget : ζ - H * P (source ζ (w ζ)) =
      ξ - H * P (source ξ (e ξ)) := by
    simpa [targetMap, source] using target.1.trans target.2.symm
  have hP : (ζ - ξ) = H * ((ζ - ξ) * pz + (w ζ - e ξ) * pv) := by
    have hdiff : ζ - ξ = H * (P (source ζ (w ζ)) - P (source ξ (e ξ))) := by
      linarith [htarget]
    rw [hs.horizontal] at hdiff
    exact hdiff
  have hfirst : (1 - H * pz) * (ζ - ξ) = H * pv * (w ζ - e ξ) := by
    nlinarith [hP]
  have ha : ζ - ξ = H * (pv / (1 - H * pz)) * (w ζ - e ξ) := by
    field_simp [hden₁]
    nlinarith [hfirst]
  have hsecond : (1 - H * (pv / (1 - H * pz)) * es) *
      (w ζ - e ξ) = w ζ - e ζ := by
    calc
      (1 - H * (pv / (1 - H * pz)) * es) * (w ζ - e ξ) =
          (w ζ - e ξ) - H * (pv / (1 - H * pz)) * es * (w ζ - e ξ) := by ring
      _ = (w ζ - e ζ) + es * (ζ - ξ) -
          H * (pv / (1 - H * pz)) * es * (w ζ - e ξ) := by rw [hs.graph]
      _ = w ζ - e ζ := by rw [ha]; ring
  have hV : V (source ζ (w ζ)) - V (source ξ (e ξ)) =
      (ζ - ξ) * vz + (w ζ - e ξ) * vv := hs.vertical
  have hout : w t - e t =
      (vv + H * (pv / (1 - H * pz)) * vz) * (w ζ - e ξ) +
        residual V e ξ t := by
    calc
      w t - e t = V (source ζ (w ζ)) - e t := by rw [invariant]
      _ = (V (source ζ (w ζ)) - V (source ξ (e ξ))) +
          (V (source ξ (e ξ)) - e t) := by ring
      _ = ((ζ - ξ) * vz + (w ζ - e ξ) * vv) +
          residual V e ξ t := by rw [hV]; rfl
      _ = (vv + H * (pv / (1 - H * pz)) * vz) * (w ζ - e ξ) +
          residual V e ξ t := by rw [ha]; ring
  rw [hout]
  have hquot : (w ζ - e ξ) =
      (w ζ - e ζ) /
        (1 - H * (pv / (1 - H * pz)) * es) :=
    (eq_div_iff hden₂).2 (by simpa [mul_comm] using hsecond)
  rw [hquot]
  unfold multiplier
  ring

/-- The two manuscript margins discharge the two denominator bounds. -/
theorem denominator_margins
    {H pz pv es : ℝ}
    (hpz : |H * pz| ≤ (1 : ℝ) / 4)
    (hpves : |H * pv * es| ≤ (1 : ℝ) / 4) :
    (3 : ℝ) / 4 ≤ 1 - H * pz ∧
      (2 : ℝ) / 3 ≤ 1 - H * (pv / (1 - H * pz)) * es := by
  have h₁ : (3 : ℝ) / 4 ≤ 1 - H * pz := by
    have hu : H * pz ≤ (1 : ℝ) / 4 := (abs_le.mp hpz).2
    calc
      (3 : ℝ) / 4 = 1 - (1 : ℝ) / 4 := by norm_num
      _ ≤ 1 - H * pz := sub_le_sub_left hu 1
  have hden : 0 < 1 - H * pz := lt_of_lt_of_le (by norm_num) h₁
  have hratio : |H * (pv / (1 - H * pz)) * es| ≤ (1 : ℝ) / 3 := by
    have hnum : |H * pv * es| ≤ (1 : ℝ) / 4 := hpves
    have hdenabs : (3 : ℝ) / 4 ≤ |1 - H * pz| := by
      simpa [abs_of_pos hden] using h₁
    calc
      |H * (pv / (1 - H * pz)) * es| =
          |H * pv * es| / |1 - H * pz| := by
        simp only [abs_mul, abs_div]
        ring
      _ ≤ ((1 : ℝ) / 4) / ((3 : ℝ) / 4) := by
        gcongr
      _ = (1 : ℝ) / 3 := by norm_num
  constructor
  · exact h₁
  · have hup : H * (pv / (1 - H * pz)) * es ≤ (1 : ℝ) / 3 :=
      (abs_le.mp hratio).2
    calc
      (2 : ℝ) / 3 = 1 - (1 : ℝ) / 3 := by norm_num
      _ ≤ 1 - H * (pv / (1 - H * pz)) * es := sub_le_sub_left hup 1

end
end RKPilot.SmallStep.CommonTarget
