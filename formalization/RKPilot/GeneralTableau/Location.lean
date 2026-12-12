module
public import RKPilot.GeneralTableau.InvariantGraph

/-! Quantitative comparison data for the missing collar-location step. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Physical
noncomputable section

/- The actual graph is fixed by the same completed chart as its `GraphStep`.
The comparison graph is tested by its genuine one-step residual. -/
theorem GraphStep.uniform_location_from_residual
    {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ}
    {S Q : Plane → ℝ} {e : Plane ≃ₜ Plane}
    {k b m ℓ ε : ℝ}
    (B : GraphBlocks E P k b m)
    (step : GraphStep E P k m ℓ S e)
    (fixed : ∀ z, S (e z) = P z (S z))
    (slope : graphSlope ℓ Q)
    (residual : ∀ z, |P z (Q z)-Q (E (Q z) z)| ≤ ε)
    (kp : 0 ≤ k) (mp : 0 ≤ m) (lp : 0 ≤ ℓ)
    (shrink : m+ℓ*k < 1)
    (bound : ∃ M, 0 ≤ M ∧ ∀ z, |S z-Q z| ≤ M) :
    ∀ y, |S y-Q y| ≤ ε/(1-(m+ℓ*k)) := by
  let N := m+ℓ*k
  have N0 : 0 ≤ N := by
    dsimp [N]
    exact add_nonneg mp (mul_nonneg lp kp)
  have recurrence (z : Plane) :
      |S (e z)-Q (e z)| ≤ N*|S z-Q z|+ε := by
    have ez : e z = E (S z) z := by
      simpa [baseOnGraph] using step.inverse.forward z
    have normal := B.normalHeight z (S z) (Q z)
    have candidate := residual z
    have target := slope (E (Q z) z) (E (S z) z)
    have target' : |Q (E (Q z) z)-Q (e z)| ≤
        ℓ*‖E (Q z) z-E (S z) z‖ := by
      simpa [ez] using target
    have base := B.height z (Q z) (S z)
    rw [fixed z]
    calc
      |P z (S z)-Q (e z)| ≤
          |P z (S z)-P z (Q z)| +
            |P z (Q z)-Q (E (Q z) z)| +
              |Q (E (Q z) z)-Q (e z)| := by
        calc
          |P z (S z)-Q (e z)| ≤
              |P z (S z)-P z (Q z)| +
                |P z (Q z)-Q (e z)| := abs_sub_le _ _ _
          _ ≤ |P z (S z)-P z (Q z)| +
                (|P z (Q z)-Q (E (Q z) z)| +
                  |Q (E (Q z) z)-Q (e z)|) := by
            gcongr
            exact abs_sub_le _ _ _
          _ = _ := by ring
      _ ≤ m*|S z-Q z| + ε + ℓ*‖E (Q z) z-E (S z) z‖ := by
        exact add_le_add (add_le_add normal candidate) target'
      _ ≤ N*|S z-Q z|+ε := by
        have move := mul_le_mul_of_nonneg_left base lp
        have move' : ℓ*‖E (Q z) z-E (S z) z‖ ≤ ℓ*(k*|S z-Q z|) := by
          calc
            ℓ*‖E (Q z) z-E (S z) z‖ ≤ ℓ*(k*|Q z-S z|) := move
            _ = ℓ*(k*|S z-Q z|) := by rw [abs_sub_comm]
        calc
          m*|S z-Q z| + ε + ℓ*‖E (Q z) z-E (S z) z‖ ≤
              m*|S z-Q z| + ε + ℓ*(k*|S z-Q z|) := by
                exact add_le_add (add_le_add le_rfl le_rfl) move'
          _ = N*|S z-Q z|+ε := by
            dsimp [N]
            ring
  obtain ⟨M₀,M₀p,bound₀⟩ := bound
  let M := ⨆ z, |S z-Q z|
  have bdd : BddAbove (Set.range (fun z => |S z-Q z|)) := by
    refine ⟨M₀,?_⟩
    rintro _ ⟨z,rfl⟩
    exact bound₀ z
  have point (z : Plane) : |S z-Q z| ≤ M := le_ciSup bdd z
  have con : M ≤ N*M+ε := by
    apply ciSup_le
    intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    calc
      |S (e z)-Q (e z)| ≤ N*|S z-Q z|+ε := recurrence z
      _ ≤ N*M+ε := by
        exact add_le_add (mul_le_mul_of_nonneg_left (point z) N0) le_rfl
  have gap : 0 < 1-N := sub_pos.mpr shrink
  have sup_bound : M ≤ ε/(1-N) := by
    apply (le_div_iff₀ gap).2
    nlinarith only [con]
  intro y
  exact (point y).trans sup_bound

/- A scalar normal equation gives the first O(h) location once its
   critical-limit residual and uniform coercivity have been proved. -/
theorem reference_root_location_of_coercivity
    {R : Plane → ℝ → ℝ} {Q Γ : Plane → ℝ}
    {a c h : ℝ}
    (root : ∀ z, R z (Q z) = 0)
    (reference_residual : ∀ z, |R z (Γ z)| ≤ a*h)
    (coercive : ∀ z u v, c*|u-v| ≤ |R z u-R z v|)
    (cp : 0 < c) :
    ∀ z, |Q z-Γ z| ≤ (a/c)*h := by
  intro z
  have lower := coercive z (Q z) (Γ z)
  rw [root z, zero_sub, abs_neg] at lower
  have upper := reference_residual z
  have divided : |Q z-Γ z| ≤ (a*h)/c :=
    (le_div_iff₀ cp).2 (by simpa [mul_comm] using lower.trans upper)
  exact divided.trans_eq (by ring)

/- The sharp algebraic decomposition corresponding to (S2.17).  The
   remaining analytic obligations are the root estimate, the true-map
   residual, and the closing gap. -/
theorem collar_location_decomposition
    {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ}
    {S Q Γ : Plane → ℝ} {e : Plane ≃ₜ Plane}
    {k b m ℓ h ν c C₀ C₁ : ℝ}
    (B : GraphBlocks E P k b m)
    (step : GraphStep E P k m ℓ S e)
    (fixed : ∀ z, S (e z) = P z (S z))
    (slope : graphSlope ℓ Q)
    (root_location : ∀ z, |Q z-Γ z| ≤ C₀*h)
    (residual : ∀ z, |P z (Q z)-Q (E (Q z) z)| ≤ C₁*h*ν)
    (kp : 0 ≤ k) (mp : 0 ≤ m) (lp : 0 ≤ ℓ)
    (C₀p : 0 ≤ C₀) (C₁p : 0 ≤ C₁) (hp : 0 < h) (νp : 0 ≤ ν)
    (cp : 0 < c) (gap : c*h ≤ 1-(m+ℓ*k))
    (bound : ∃ M, 0 ≤ M ∧ ∀ z, |S z-Q z| ≤ M) :
    ∀ z, |S z-Γ z| ≤ C₀*h+(C₁/c)*ν ∧
      |S z-Γ z| ≤ (C₀+C₁/c)*(h+ν) := by
  have hgap : 0 < 1-(m+ℓ*k) := by
    have : 0 < c*h := mul_pos cp hp
    exact lt_of_lt_of_le this gap
  have compare := GraphStep.uniform_location_from_residual B step fixed slope residual
    kp mp lp (by linarith) bound
  have comparison (z : Plane) : |S z-Q z| ≤ (C₁/c)*ν := by
    have raw := compare z
    apply (raw.trans ?_)
    apply (div_le_iff₀ hgap).2
    have scaled := mul_le_mul_of_nonneg_right gap
      (mul_nonneg (div_nonneg C₁p cp.le) νp)
    calc
      C₁*h*ν = (C₁/c*ν)*(c*h) := by field_simp
      _ ≤ (C₁/c*ν)*(1-(m+ℓ*k)) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using scaled
  intro z
  have triangle₀ := (abs_sub_le (S z) (Q z) (Γ z)).trans
    (add_le_add (comparison z) (root_location z))
  have triangle : |S z-Γ z| ≤ C₀*h+(C₁/c)*ν :=
    triangle₀.trans_eq (by ring)
  refine ⟨triangle,?_⟩
  have h0 : 0 ≤ h := hp.le
  have v0 : 0 ≤ ν := νp
  have a0 : 0 ≤ C₁/c := div_nonneg C₁p cp.le
  calc
    |S z-Γ z| ≤ C₀*h+(C₁/c)*ν := triangle
    _ ≤ (C₀+C₁/c)*(h+ν) := by nlinarith

end
end RKPilot.SmallStep.CompactFold
