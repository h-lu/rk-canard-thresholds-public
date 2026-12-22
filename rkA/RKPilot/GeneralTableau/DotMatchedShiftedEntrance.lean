module
public import RKPilot.GeneralTableau.DotMatchedShiftedOverlap
public import RKPilot.GeneralTableau.InnerProjectionBounds
import all RKPilot.GeneralTableau.OverlapOrbit
import all RKPilot.GeneralTableau.ActualTangent

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open MatchedCollar AdmissionJets Filter GraphTangent OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ν h A κ C ℓ K Q B : ℝ} {U : Uniform}
  {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ}
  {S : Plane → ℝ} {e : Plane ≃ₜ Plane}
variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ}
  {w : Wing} {d M F₀ : ℝ} {a1 : 1 ≤ A} {χ g : Plane → ℝ}
  {D : (Plane × ℝ) ≃ₜ (Plane × ℝ)}
variable {S₀ : Plane → ℝ} {e₀ : Plane ≃ₜ Plane} {ℓ₀ : ℝ}

variable {r σ L : ℝ}

open ActualInnerTube InnerProjection ActualTangent

/-- Height at entry for a translated completion. Evaluate the physical raw step
on Γ, whose leading normal imbalance is zero. Contract vertically at that
source and bound the motion to the true base target by the cone. -/
theorem ShiftedGraph.entrance {D₁ A₁ : ℝ}
    (sh : ShiftedGraph U E P g S₀ (r^2) h A κ C ℓ Q M S e)
    (chart : coupledChart T J φ U w d (r^2) h A κ C a1 χ E P D)
    (cut : ChartCutoff U w χ K) (shift : CollarShift U w M h g)
    (valid : U.valid) (hp : 0 < h) (kp : 0 < κ) (lp : 0 ≤ ℓ)
    (raw : RawJets T J φ U w d r h A₁ D₁) (wide : A ≤ A₁)
    (gamma : ∀ z ∈ normalBase U w, |collarGamma J φ z| ≤ A ∧
      criticalNormal J φ w z (collarGamma J φ z) = 0)
    (patch : PhysicalOverlap T J φ U w (r^2) h σ L S e)
    (narrow : σ ≤ U.δ/256) (hl : L ∈ Icc U.Llo U.Lhi) :
    EntranceBounds T J φ U w d (r^2) h σ L D₁ ((D₁+3*ℓ)/κ) S := by
  intro u hu
  let z := base w L u
  let γ := collarGamma J φ z
  have hc : z ∈ collarCore U w := shifted_band_inside valid narrow hl hu
  have hz : z ∈ normalBase U w := core_inside_base valid w hc
  have hx : |z.1| ≤ U.δ := by
    change |outward w*u| ≤ U.δ
    rw [abs_mul,OverlapOrbit.sign_abs,one_mul,abs_of_nonneg
      (by linarith only [hu.1,narrow,valid.1] : 0 ≤ u)]
    exact hu.2
  obtain ⟨b,eq⟩ := gamma z hz
  have zero : imbalance J φ z γ = 0 := by
    change w.sign * imbalance J φ z γ = 0 at eq
    exact (mul_eq_zero.mp eq).resolve_left (by cases w <;> norm_num [Wing.sign])
  obtain ⟨side,box⟩ := cut.support z ((cut.plateau z hz) ▸ one_ne_zero)
  have lim : |γ| ≤ A₁+1 := by change |γ| ≤ A at b; linarith only [b,wide]
  have law := raw.physical z ⟨abs_le.mp side.1,box⟩ γ lim
  let out := rawOutput T J φ w d (r^2) h (z,γ)
  have norm : |dividedHeight φ (r^2) out-γ| ≤ D₁*h*r^2 := by
    simpa only [zero,mul_zero,sub_zero,abs_zero,add_zero] using
      (raw.step z hx hl γ lim).normal
  refine ⟨law,norm,?_⟩
  obtain ⟨p,actual,_,normal⟩ := chart.fixed.agreement z hz γ (by change |γ| ≤ A at b; linarith only [b])
  have same : p = out := (law p).mp ((actual p).mpr rfl)
  rw [same] at normal
  have inv : S (e z) = P z (S z) := by
    rw [sh.step.inverse.forward,sh.fixed.2.1,translatedHeight,shift.physical z hc,add_zero]
  obtain ⟨mesh,step,_⟩ := patch.exact_step u hu
  have travel : ‖z-e z‖ ≤ 3*(h*r^2) := by
    change e z = _ at step
    rw [step,base_dist,abs_of_nonneg (by linarith only [mesh.1,mul_nonneg hp.le (sq_nonneg r)] : 0 ≤ u-inward w e L u)]
    exact mesh.2
  have slide := ((sh.step.slope z (e z))).trans (mul_le_mul_of_nonneg_left travel lp)
  have fixed : imageGraph (translatedHeight P g) S e = S := by
    funext y
    change translatedHeight P g (e.symm y) (S (e.symm y)) = S y
    rw [← sh.fixed.2.1,← sh.step.inverse.forward,e.apply_symm_apply]
  rw [fixed,inv] at slide
  have loss := chart.graphBlocks.normalHeight z (S z) γ
  change |S z-γ| ≤ (D₁+3*ℓ)/κ*r^2
  apply le_of_mul_le_mul_left _ (mul_pos kp hp)
  rw [show κ*h*((D₁+3*ℓ)/κ*r^2)=D₁*h*r^2+3*ℓ*h*r^2 by field_simp]
  rw [← normal] at norm
  linarith only [abs_sub_le (S z) (P z (S z)) γ,
    abs_sub_le (P z (S z)) (P z γ) γ,loss,slide,norm]

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
