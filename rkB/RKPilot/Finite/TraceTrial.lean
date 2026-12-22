module
public import RKPilot.Finite.TraceLimit

/-! A regular cubic comparison in the physical coordinate. The parameter corrections cancel the numerator at the fold before any division by distance. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Higher
open RKPilot.Enclosure LeanCert.Core
variable {U η p z x : ℝ} {w : Wing}

abbrev p₁ : ℝ := 452709/327680
abbrev p₂ : ℝ := 54738423/4194304

def secondZ (U : ℝ) := 729/16384000 * prey U *
  (15525*U^4+6930*U^3+2692*U^2+664*U+64)/U^5

def secondD (U : ℝ) := -(729/81920000) *
  (77625*U^6+29785*U^4+28756*U^3+15084*U^2+3680*U+320)/U^6

def thirdZ (U : ℝ) := 6561/5242880000 * prey U *
  (5214375*U^6+2218050*U^5+869940*U^4+296396*U^3+78344*U^2+12656*U+864)/U^7

def thirdD (U : ℝ) := -(6561/26214400000) *
  (26071875*U^8+9736875*U^6+8431660*U^5+4991412*U^4+2185968*U^3+
    623240*U^2+96672*U+6048)/U^8

def centerP (η : ℝ) := pCenter + η * (p₁ + η*p₂)
def centerZ (η U : ℝ) := leading U + η*(correction U + η*(secondZ U + η*thirdZ U))
def centerD (η U : ℝ) := leadingD U + η*(correctionD U + η*(secondD U + η*thirdD U))

set_option maxHeartbeats 750000 in
theorem second_deriv (h : 0 < U) : HasDerivAt secondZ (secondD U) U := by
  have d := hasDerivAt_id' U
  have m := (((((d.pow 4).const_mul 15525).add ((d.pow 3).const_mul 6930)).add
    ((d.pow 2).const_mul 2692)).add (d.const_mul 664)).add_const 64
  unfold secondZ
  apply ((((prey_deriv U).const_mul (729/16384000)).mul m).fun_div (d.pow 5)
    (pow_ne_zero 5 h.ne')).congr_deriv
  simp only [Pi.pow_apply,Pi.add_apply,Pi.mul_apply,secondD,prey,u,b]
  field_simp
  ring

set_option maxHeartbeats 900000 in
theorem third_deriv (h : 0 < U) : HasDerivAt thirdZ (thirdD U) U := by
  have d := hasDerivAt_id' U
  have m := (((((((d.pow 6).const_mul 5214375).add ((d.pow 5).const_mul 2218050)).add
    ((d.pow 4).const_mul 869940)).add ((d.pow 3).const_mul 296396)).add
    ((d.pow 2).const_mul 78344)).add (d.const_mul 12656)).add_const 864
  unfold thirdZ
  apply ((((prey_deriv U).const_mul (6561/5242880000)).mul m).fun_div (d.pow 7)
    (pow_ne_zero 7 h.ne')).congr_deriv
  simp only [Pi.pow_apply,Pi.add_apply,Pi.mul_apply,thirdD,prey,u,b]
  field_simp
  ring

theorem center_deriv (η : ℝ) (h : 0 < U) : HasDerivAt (centerZ η) (centerD η U) U :=
  (leading_deriv h).add (((correction_deriv h).add (((second_deriv h).add
    ((third_deriv h).const_mul η)).const_mul η)).const_mul η)

def t₀ (U : ℝ) := 9/20 * (U-u) / U + leadingD U
def t₁ (U : ℝ) := pCenter + correctionD U
def t₂ (U : ℝ) := p₁ + secondD U
def t₃ (U : ℝ) := p₂ + thirdD U
def terms (η U : ℝ) := t₀ U + η*(t₁ U + η*(t₂ U + η*t₃ U))

theorem cancel₀ (h : 0 < U) :
    2*(U-u)*correction U = pCenter*prey U + t₀ U*leading U := by
  unfold t₀ correction leading leadingD
  field_simp
  unfold u b
  ring

set_option maxHeartbeats 500000 in
theorem cancel₁ (h : 0 < U) :
    2*(U-u)*secondZ U = p₁*prey U + t₀ U*correction U + t₁ U*leading U := by
  unfold secondZ t₀ t₁ leading correction leadingD correctionD
  field_simp
  unfold u b
  ring

set_option maxHeartbeats 750000 in
theorem cancel₂ (h : 0 < U) :
    2*(U-u)*thirdZ U = p₂*prey U + t₀ U*secondZ U + t₁ U*correction U + t₂ U*leading U := by
  unfold thirdZ secondZ t₀ t₁ t₂ leading correction leadingD correctionD secondD
  field_simp
  unfold u b
  ring

end Higher

end Trace

end
end RKPilot.Physical.Finite
