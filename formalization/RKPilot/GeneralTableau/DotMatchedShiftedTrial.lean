module
public import RKPilot.GeneralTableau.DotMatchedStripChord
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open CommonCompletion MatchedCollar AdmissionJets Filter GraphTangent OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 650000 in
/-- Uniform comparison with any trial graph in the strip. The
predecessor derivatives, normal gap and differentiated secant estimates
are consequences of the strip data. -/
theorem strip_trial_uniform {C κ Q B : ℝ} (cp : 0 ≤ C) (kp : 0 < κ)
    (qp : 0 ≤ Q) (b1 : 1 ≤ B) :
    ∃ D > (0:ℝ), ∀ {U E P S W e A ℓ r h},
      StripMap U E P (r^2) h A κ C →
      ClosingGap (C*h*r^2) (C*h) (1-κ*h) ℓ (κ*h) →
      GraphStep E P (C*h*r^2) (1-κ*h) ℓ S e →
      invariantStripGraph E P A S →
      stripHigher (fun s => E s.2 s.1) (fun s => P s.1 s.2) A (r^2) h Q 7 →
      boundedJointJet 4 B S → boundedJointJet 5 B W → (∀ z, |W z| ≤ A) →
      (∀ z, ‖fderiv ℝ W z‖ ≤ ℓ) → 0 < r → r^2 ≤ 1 → 0 < h → h ≤ 1 →
      boundedJointJet 4 (B*h^4*r^2) (trialResidual (stripStep E P) W) →
      boundedJointJet 4 (D*h^3*r^2) (S-W) := by
  have bp := zero_le_one.trans b1
  obtain ⟨M,m2,inv⟩ := inverse_four_uniform
    (by positivity : 0 ≤ 24*(2*C+Q)*B^4) 4 le_rfl
  let N := max B (max M (24*columnCost B C Q*B^4))
  have bn : B ≤ N := le_max_left ..
  have mn : M ≤ N := (le_max_left ..).trans (le_max_right ..)
  have cn : 24*columnCost B C Q*B^4 ≤ N := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨D,dp,err⟩ := trial_error_uniform (half_pos kp) (bp.trans bn)
  refine ⟨D,dp,?_⟩
  intro U E P S W e A ℓ r h c rates step fixed jets s w ww slope rp r1 hp h1 source
  have lp : 0 ≤ ℓ := (norm_nonneg _).trans (slope 0)
  let u := C*h*r^2*(1+ℓ)
  let L := (1-u)⁻¹
  have up : 0 ≤ u := by dsimp [u]; positivity
  have half : u ≤ 1/2 := rates.small
  have den : 0 < 1-u := by linarith only [half]
  have l0 : 0 ≤ L := inv_nonneg.mpr den.le
  have l2 : L ≤ 2 := by
    rw [show L = 1/(1-u) by rw [one_div],div_le_iff₀ den]
    linarith only [half]
  obtain ⟨fwd,back⟩ := c.smooth_base step.inverse up half
    (by decide : (4:ℕ∞ω) ≠ 0) (by decide) s.1
  have ib (y) : ‖fderiv ℝ (e.symm : Plane → Plane) y‖ ≤ L :=
    norm_fderiv_le_of_lip' ℝ l0 (Eventually.of_forall fun z => by
      unfold L
      rw [← div_eq_inv_mul,le_div_iff₀ den,mul_comm]
      exact step.inverse.lower z y)
  have vb : r^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,r1⟩
  have higher := inv e h hp h1 fwd back (fun z => (ib z).trans l2)
    (fun z => (norm_fderiv_le_of_lip' ℝ up (Eventually.of_forall fun t =>
      step.inverse.increment t z)).trans half)
    (c.base_displacement jets cp qp b1 hp vb s fixed.1 step.inverse.forward)
  have tr : TrialStep (κ/2) N h L r (stripStep E P) e.symm S W := by
    refine ⟨l0,l2,back,ib,fun z k k2 k4 => (higher z k k2 k4).trans
      (mul_le_mul_of_nonneg_right mn hp.le),⟨B,s,smaller_joint w (by decide) le_rfl⟩,?_,
      fun z _ _ => (c.trial_derivative w.1 z _).differentiableAt,
      c.sample_regular w.1 s.1,?_,?_,
      smaller_joint source le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right bn (by positivity)) (by positivity))⟩
    · intro z
      change (baseOnGraph E S (e.symm z),P (e.symm z) (S (e.symm z))) = (z,S z)
      rw [← fixed.2.1,← step.inverse.forward,e.apply_symm_apply]
    · intro z t _ k k4
      rw [c.sample_identity w.1]
      apply (mul_le_mul_of_nonneg_right
        (c.normal_gap cp hp vb.1 rates.gap_cap lp slope _) (pow_nonneg l0 k)).trans
      unfold L u
      rw [inv_pow,← div_eq_mul_inv]
      exact (rates.powers k (by omega)).trans_eq (by ring)
    intro z t ht k k1 k4
    exact (c.sample_bound jets cp qp b1 hp h1 vb s w fixed.1 ww z t ht k k1 k4).trans
      (mul_le_mul_of_nonneg_right cn hp.le)
  exact err tr rp hp h1

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
