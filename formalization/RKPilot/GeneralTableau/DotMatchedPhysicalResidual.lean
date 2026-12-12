module
public import RKPilot.GeneralTableau.DotMatchedCoreCutoff
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open CommonCompletion MatchedCollar AdmissionJets Filter GraphTangent OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

/-- Divided defect of the actual signed RK step on the trial graph. -/
def physicalTrialDefect {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ)
    (φ : ℝ → ℝ) (w : Wing) (d r h : ℝ) (W : Plane → ℝ) (z : Plane) :=
  let p := chartOutput (oriented T w) J φ d (r^2) (w.sign*h) (W z) z
  dividedHeight φ (r^2) p-W (p.1,z.2)

def blendedTrialDefect {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ)
    (φ : ℝ → ℝ) (w : Wing) (d r h κ : ℝ) (χ W : Plane → ℝ) (z : Plane) :=
  completedGraphResidual T J φ w d (r^2) κ χ W z h

/-- The two one-step estimates concern only the unmodified formula
at W. No numerical invariant graph or comparison to one is an input. -/
structure PhysicalTrial {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ)
    (φ : ℝ → ℝ) (U : Uniform) (w : Wing) (d r h A κ ℓ B : ℝ) (χ W : Plane → ℝ) : Prop where
  size : boundedJointJet 5 B W
  strip : ∀ z, |W z| ≤ A
  slope : ∀ z, ‖fderiv ℝ W z‖ ≤ ℓ
  exterior : ∀ z, z ∉ chartRectangle U → W z = 0
  coarse : boundedJointJet 7 (B*h^2) (blendedTrialDefect T J φ w d r h κ χ W)
  fine : ∀ z ∈ normalBase U w, ∀ k ≤ 4,
    ‖iteratedFDeriv ℝ k (physicalTrialDefect T J φ w d r h W) z‖ ≤ B*h^4*r^2

variable {ν h A κ C ℓ K Q B : ℝ} {U : Uniform}
  {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ}
  {S : Plane → ℝ} {e : Plane ≃ₜ Plane}
variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ}
  {w : Wing} {d M F₀ : ℝ} {a1 : 1 ≤ A} {χ g : Plane → ℝ}
  {D : (Plane × ℝ) ≃ₜ (Plane × ℝ)}
variable {W ζ : Plane → ℝ} {r K₀ : ℝ}

theorem PhysicalTrial.globalize (trial : PhysicalTrial T J φ U w d r h A κ ℓ B χ W)
    (chart : coupledChart T J φ U w d (r^2) h A κ C a1 χ E P D)
    (cut : ChartCutoff U w χ K) (core : CoreCut U w K₀ ζ)
    (k1 : 1 ≤ K₀) (bp : 0 ≤ B) :
    let g := exteriorCorrection ζ (blendedTrialDefect T J φ w d r h κ χ W)
    CollarShift U w (2^7*(K₀+1)*B) h g ∧
    boundedJointJet 4 ((2^4*K₀*B)*h^4*r^2)
      (trialResidual (stripStep E (translatedHeight P g)) W) := by
  let R := blendedTrialDefect T J φ w d r h κ χ W
  have outside (z) (hz : z ∉ chartRectangle U) : R z = 0 := by
    have zz : χ z = 0 := by
      by_contra nz
      obtain ⟨a,b⟩ := cut.support z nz
      exact hz ⟨abs_le.mp a.1,b⟩
    simp [R,blendedTrialDefect,completedGraphResidual,zz,trial.exterior z hz]
  have fine (z) (hz : z ∈ normalBase U w) (k) (k4 : k ≤ 4) :
      ‖iteratedFDeriv ℝ k R z‖ ≤ B*h^4*r^2 := by
    have eq : R =ᶠ[𝓝 z] physicalTrialDefect T J φ w d r h W := by
      filter_upwards [cut.open_base.mem_nhds hz] with y hy
      simp [R,blendedTrialDefect,completedGraphResidual,physicalTrialDefect,cut.plateau y hy]
    rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds]
    exact trial.fine z hz k k4
  obtain ⟨shift,b⟩ := core.localize k1 bp trial.coarse outside fine
  refine ⟨shift,?_⟩
  have same : trialResidual (stripStep E (translatedHeight P (exteriorCorrection ζ R))) W =
      fun z => ζ z*R z := by
    funext z
    change P z (W z)+(ζ z-1)*R z-W (E (W z) z) = _
    have a : P z (W z)-W (E (W z) z)=R z :=
      literal_completed_graph_residual chart z (trial.strip z)
    linarith only [a]
  exact same.symm ▸ b

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
