module
public import RKPilot.GeneralTableau.DotMatchedShiftedFamily
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open CommonCompletion MatchedCollar AdmissionJets Filter GraphTangent OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : X → Y} {x : X} {u : ℝ}

/-- Only derivatives of positive order. A global bound on the position
would be false for the inverse base on the whole plane. -/
def positiveFour {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (x : X) (u : ℝ) :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ‖iteratedFDeriv ℝ k f x‖ ≤ u

theorem high_sub_const (reg : ContDiff ℝ 4 f) (b : Y) {k : ℕ} (kp : 1 ≤ k) (k4 : k ≤ 4) :
    iteratedFDeriv ℝ k (fun t => f t-b) x = iteratedFDeriv ℝ k f x := by
  have ord : (↑k : ℕ∞ω) ≤ 4 := by exact_mod_cast k4
  change iteratedFDeriv ℝ k (f - fun _ => b) x = _
  rw [iteratedFDeriv_sub_apply (reg.contDiffAt.of_le ord) contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega : k ≠ 0),Pi.zero_apply,sub_zero]

theorem positiveFour.comp {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {g : Y → Z} {D : ℝ} (reg : ContDiff ℝ 4 f) (outer : ContDiff ℝ 4 g)
    (up : 0 ≤ u) (dp : 1 ≤ D) (b : positiveFour f x D) (q : positiveFour g (f x) u) :
    positiveFour (g ∘ f) x (24*u*D^4) := by
  intro n np n4
  let G := fun y => g y-g (f x)
  have a : ∀ i ≤ n, ‖iteratedFDeriv ℝ i G (f x)‖ ≤ u := by
    intro i hi
    by_cases i0 : i = 0
    · subst i
      rw [norm_iteratedFDeriv_zero]
      simpa only [G,sub_self,norm_zero] using up
    unfold G
    rw [high_sub_const outer _ (by omega) (by omega)]
    exact q i (by omega) (by omega)
  have aux : ∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D^i := by
    intro i ip hi
    exact (b i ip (hi.trans n4)).trans (by simpa using pow_le_pow_right₀ dp ip)
  have est := spatial_composition_jet_bound isOpen_univ isOpen_univ
    (mem_univ x) (mapsTo_univ f _) (outer.sub contDiff_const).contDiffOn reg.contDiffOn
    (by exact_mod_cast n4 : (↑n : ℕ∞ω) ≤ 4) a aux
  rw [← high_sub_const (outer.comp reg) (g (f x)) np n4]
  have fac : (n.factorial : ℝ) ≤ 24 := by
    norm_cast
    exact (Nat.factorial_le n4).trans (by decide)
  exact est.trans (mul_le_mul (mul_le_mul_of_nonneg_right fac up) (pow_le_pow_right₀ dp n4)
    (by positivity) (by positivity))

theorem positiveFour.eval {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a : X → Y →L[ℝ] Z} {D : ℝ} (ra : ContDiff ℝ 4 a) (rf : ContDiff ℝ 4 f)
    (ub : 0 ≤ u) (dp : 0 ≤ D)
    (ba : ∀ i ≤ 4, ‖iteratedFDeriv ℝ i a x‖ ≤ u)
    (bf : ∀ i ≤ 4, ‖iteratedFDeriv ℝ i f x‖ ≤ D) :
    positiveFour (fun y => a y (f y)) x (16*u*D) := by
  intro n _ hn
  apply (norm_iteratedFDeriv_clm_apply ra rf x (by exact_mod_cast hn : (↑n : ℕ∞ω) ≤ 4)).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), ↑(n.choose i)*u*D := by
      apply Finset.sum_le_sum
      intro i hi
      have in' := Finset.mem_range.mp hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (ba i (by omega)) (by positivity))
        (bf _ (by omega)) (norm_nonneg _) (by positivity)
    _ ≤ 16*u*D := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn).trans (by norm_num)) ub) dp

theorem positiveFour.lift {S : Plane → ℝ} {B : ℝ} (z : Plane)
    (b1 : 1 ≤ B) (j : boundedJointJet 4 B S) :
    positiveFour (fun q => (q,S q)) z B := by
  intro k kp k4
  change ‖iteratedFDeriv ℝ k (fun q => (id q,S q)) z‖ ≤ B
  rw [iteratedFDeriv_prodMk (contDiff_id.contDiffAt : ContDiffAt ℝ 4 (id : Plane → Plane) z)
    j.1.contDiffAt (by exact_mod_cast k4),ContinuousMultilinearMap.opNorm_prod]
  refine max_le ?_ (j.2 z k k4)
  by_cases k1 : k=1
  · subst k
    rw [norm_iteratedFDeriv_one,fderiv_id,ContinuousLinearMap.norm_id]
    exact b1
  rw [show (id : Plane → Plane) = ContinuousLinearMap.id ℝ Plane from rfl,
    linear_high_zero _ _ (by omega : 1 < k),norm_zero]
  exact zero_le_one.trans b1

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
