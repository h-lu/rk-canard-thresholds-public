module
public import RKPilot.Finite.FlightTrial

/-! From high-order residuals to a bound on the projected forward discrepancy, allowing both input perturbations. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner.Flight
open Series

variable {a : Data ℂ} {x y s B C : ℂ} {p q v w : Pair} {X Y : Rates}

set_option exponentiation.threshold 300
attribute [local irreducible] Data.trial

theorem forward (b : Params a) (l : Room s B p) (h : ‖X‖ ≤ 12)
    (e : act a s B p X = X) :
    ‖gap a s (output a s p X)-gap a s p‖ ≤
      ‖a.h‖*(1/2*‖gap a s p‖+6*‖B-a.column s‖+1/10^255) := by
  have w : Window p.1 s := ⟨l.x,l.slow⟩
  let Y := sample a p.1 s (a.trial depth)
  let q := (p.1,sheet a s p.1)
  have r : Room s (a.column s) q := sheet_room b w
  have u : ‖Y‖ ≤ 12 := sample_cap _ _ _ _ (budget.trial b) w
  have j : ‖X-Y‖ ≤ 2*‖gap a s p‖+22*‖B-a.column s‖+2*(1/10^258) := by
    rw [← l.unique b h e]
    exact l.near b r rfl u (sample_error b w)
  have k := gap_move b l r rfl h u
  have m : gap a s (output a s p X)-gap a s p =
      gap a s (output a s p X)-gap a s (output a s q Y)-(p.2-q.2)+
        gap a s (output a s q Y) := by
    change _ - (p.2-q.2) = _
    ring
  rw [m]
  refine (norm_add_le ..).trans ((add_le_add k (sample_gap b w)).trans ?_)
  rw [← mul_assoc,mul_comm (1/4:ℝ),mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  linarith only [j,norm_nonneg (B-a.column s)]

theorem forward_step (b : Params a) (l : Room s B p) :
    ‖gap a s (step a s B p)-gap a s p‖ ≤
      ‖a.h‖*(1/2*‖gap a s p‖+6*‖B-a.column s‖+1/10^255) :=
  forward b l (l.bound b) (l.fixed b)
end Inner.Flight


end
end RKPilot.Physical.Finite
