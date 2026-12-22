module
public import RKPilot.GeneralTableau.DotMatchedShiftedChart
import all RKPilot.GeneralTableau.GraphTransform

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

/-- The original base on the new graph, with the same normal gap and
a larger but uniform cone. The comparison is against the unshifted
fixed point and allows a physical first response of order h r². -/
structure ShiftedGraph (U : Uniform) (E : ℝ → Plane ≃ₜ Plane) (P : Plane → ℝ → ℝ)
    (g S₀ : Plane → ℝ) (ν h A κ C ℓ Q M : ℝ) (S : Plane → ℝ) (e : Plane ≃ₜ Plane) :
    Prop where
  strip : StripMap U E (translatedHeight P g) ν h A κ (C+1)
  rates : ClosingGap ((C+1)*h*ν) ((C+1)*h) (1-κ*h) ℓ (κ*h)
  step : GraphStep E (translatedHeight P g) ((C+1)*h*ν) (1-κ*h) ℓ S e
  fixed : invariantStripGraph E (translatedHeight P g) A S
  unique : ∀ S', invariantStripGraph E (translatedHeight P g) A S' → S' = S
  joint : boundedJointJet 7 (graphJetBudget A ℓ (C+1) (Q+1) κ 7) S
  comparison : ∀ z, |S z-S₀ z| ≤ (2*M/κ)*h

theorem CollarShift.select {S₀ : Plane → ℝ} (shift : CollarShift U w M h g)
    (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (cut : ChartCutoff U w χ K) (hp : 0 < h) (h1 : h ≤ 1) (vp : 0 < ν) (v1 : ν ≤ 1)
    (cp : 0 ≤ C) (kp : 0 < κ) (mp : 0 ≤ M) (qp : 0 ≤ Q) (lp : 0 < ℓ)
    (small : M*h ≤ 1/2) (slack : 2*(C+1) ≤ κ*ℓ)
    (base : 28*(C+1)*(1+ℓ)*ν ≤ κ) (cap : κ*h ≤ 1/2)
    (jets : stripHigher (fun s => E s.2 s.1) (fun s => P s.1 s.2) A ν h Q 7)
    (ref : invariantStripGraph E P A S₀) (slope : graphSlope ℓ S₀) :
    ∃ S e, ShiftedGraph U E P g S₀ ν h A κ C ℓ Q M S e := by
  obtain ⟨strip,inside⟩ := shift.strip c cut hp vp.le small
  have k0 : 0 ≤ (C+1)*h*ν := by positivity
  have m0 : 0 ≤ 1-κ*h := by linarith only [cap]
  have rates := closing_gap k0 lp.le (mul_nonneg kp.le hp.le) cap
    (by linarith only [mul_le_mul_of_nonneg_right base hp.le])
    (show (C+1)*h ≤ κ*h*ℓ/2 by linarith only [mul_le_mul_of_nonneg_right slack hp.le])
  have steps (S : Plane → ℝ) := strip.blocks.regraph k0 m0 lp.le
    (by linarith only [rates.small] : (C+1)*h*ν*(1+ℓ) < 1) rates.cone (S := S)
  have Ap : 0 ≤ A := zero_le_one.trans a1
  obtain ⟨S,sl,_,fixed,unique⟩ := invariant_of_graph_steps Ap lp.le (half_pos hp).le
    (add_nonneg m0 (mul_nonneg lp.le k0)) (by linarith only [rates.normal,mul_pos kp hp])
    inside steps
  obtain ⟨e,step⟩ := steps S sl
  obtain ⟨reg,first⟩ := strip.smooth_graph (n₀:=7) (by decide) strip.reg (by decide) rates step sl fixed hp kp (by positivity) vp.le lp
  have bounds := strip.uniform_jets (n₀:=7) strip.reg (by decide) rates step fixed reg first (shift.higher c jets hp vp.le small)
    hp h1 kp (by positivity) (by positivity) ⟨vp.le,v1⟩
  refine ⟨S,e,strip,rates,step,fixed,unique,⟨reg,bounds⟩,?_⟩
  have inv (z) : S (e z) = translatedHeight P g z (S z) := by rw [step.inverse.forward,fixed.2.1]
  have err (z) : |translatedHeight P g z (S₀ z)-S₀ (E (S₀ z) z)| ≤ M*h*h := by
    change |P z (S₀ z)+g z-S₀ (baseOnGraph E S₀ z)| ≤ _
    rw [ref.2.1,add_sub_cancel_left,mul_assoc,← sq]
    exact shift.size z
  have bound : ∃ b ≥ (0:ℝ), ∀ z, |S z-S₀ z| ≤ b :=
    ⟨A+A,add_nonneg Ap Ap,fun z => (abs_sub ..).trans (add_le_add (fixed.1 z) (ref.1 z))⟩
  have loc := collar_location_decomposition (Γ:=S₀) (C₀:=0) strip.blocks step inv slope
    (fun z => by simp) err k0 m0 lp.le le_rfl mp hp hp.le (half_pos kp)
    (by linarith only [rates.normal,mul_pos kp hp]) bound
  intro z
  simpa only [zero_mul,zero_add,show M/(κ/2)=2*M/κ by ring] using (loc z).1

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
