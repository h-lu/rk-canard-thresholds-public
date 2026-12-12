module
public import RKPilot.GeneralTableau.DotMatchedTrialOutput
import all RKPilot.GeneralTableau.BaseStage
import all RKPilot.GeneralTableau.BaseField
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.AdmissionStageJets
import all RKPilot.GeneralTableau.NormalConsistency
import all RKPilot.GeneralTableau.MatchedCollarCoefficient
import all RKPilot.GeneralTableau.AdmissionDividedJets
import all RKPilot.FoldCubic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical AdmissionJets MatchedCollar EnhancedFlow
open ReferenceJets FlowLimit ActualDetuningReadback
open scoped ContDiff Topology
noncomputable section


theorem CubicContact.flat {f : ℝ → ℝ} (d : CubicContact f (fun _ => 0) 0) (a σ : ℝ)
    (j : ℕ) (hj : j<4) : iteratedDeriv j (fun t => a * f (σ*t)) 0 = 0 := by
  have v := d.velocity
  have b := d.accel
  have c := d.third
  simp at v b c
  let u := fun t : ℝ => σ*t
  have r : ContDiffAt ℝ 3 u 0 := by unfold u; fun_prop
  have z : u 0 = 0 := by simp [u]
  have s : ContDiffAt ℝ 3 f (u 0) := z.symm ▸ d.left
  change iteratedDeriv j (fun t => a*(f ∘ u) t) 0 = _
  rw [iteratedDeriv_const_mul_field]
  apply mul_eq_zero_of_right
  interval_cases j
  · rw [iteratedDeriv_zero,Function.comp_apply,z,d.value]
  · rw [iteratedDeriv_one,deriv_comp 0 (s.differentiableAt (by decide))
      (r.differentiableAt (by decide)),z,v,zero_mul]
  · rw [iteratedDeriv_comp_two (s.of_le (by decide)) (r.of_le (by decide)),z,v,b]
    ring
  · rw [iteratedDeriv_comp_three s r,z,v,b,c]
    ring

theorem trial_error_identity {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ)
    (φ : ℝ → ℝ) (w : Wing) (d r t : ℝ) (S V : Plane → ℝ) (z : Plane) (rp : 0<r) :
    (r^2)⁻¹ • physicalTrialDefect T J φ w d r t (dividedTrial S V r t) z =
      (r^4)⁻¹ * movedGraphError (oriented T w) (vector J (r^2) (r^2*z.2))
        (fun x => φ x+r^2*S (x,z.2)) (fun x => r^4*V (x,z.2)) z.1 d (w.sign*t) := by
  let W := dividedTrial S V r t
  let p := chartInput φ (r^2) (W z) z
  let out := chartOutput (oriented T w) J φ d (r^2) (w.sign*t) (W z) z
  have e : (w.sign*t)^2=t^2 := by cases w <;> simp [Wing.sign]
  have ep : φ z.1+r^2*S (z.1,z.2)+(w.sign*t)^2*(r^4*V (z.1,z.2)) = p.2 := by
    rw [e]
    unfold p chartInput liftHeight W dividedTrial
    ring
  unfold movedGraphError
  dsimp only
  rw [ep]
  change (r^2)⁻¹ • ((out.2-φ out.1)/r^2-W (out.1,z.2)) =
    (r^4)⁻¹*(out.2-(φ out.1+r^2*S (out.1,z.2))-(w.sign*t)^2*(r^4*V (out.1,z.2)))
  rw [e,smul_eq_mul]
  unfold W dividedTrial
  field_simp
  ring

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
