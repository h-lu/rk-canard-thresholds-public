module
import RKPilot.Finite.PackExact

/-! Regression checks for the concrete certificate. No theorem imports this file. -/

namespace TheoremBRegression
open RKPilot.Physical.Finite.Pack
open RKPilot.Physical.Finite.Pack.Certificate

set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

-- The first word has magnitude one and both degrees zero.
theorem initial_row : bookF0 0 = [2048, 4128] := by decide +kernel

-- Keep the magnitudes and degrees but reverse the sign of this word.
private noncomputable def reversed : Book :=
  fun i => if i == 0 then [3072, 4128] else bookF0 i

private noncomputable def altered : Input := { data with F := { data.F with a := reversed } }

-- This passes the size test but fails the actual stage identity.
theorem flipped_passes_size : Book.approved reversed 20000000000 = true := by decide +kernel
theorem flipped_fails_stage : test (altered.checkF 0).code = false := by decide +kernel

-- Step degree 31 in the constant row violates the support condition.
theorem degree_rejected : Book.valid (fun _ => [2079]) = false := by decide +kernel

#print axioms flipped_fails_stage
#print axioms degree_rejected

end TheoremBRegression
