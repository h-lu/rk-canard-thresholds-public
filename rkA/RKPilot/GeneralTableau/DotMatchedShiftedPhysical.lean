module
public import RKPilot.GeneralTableau.DotMatchedShiftedBase
import all RKPilot.GeneralTableau.ActualCollar
import all RKPilot.GeneralTableau.Collar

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

/-- The physical forward displacement changes by O(h²ν). On the
repelling wing the comparison is at a common inverse target. -/
theorem ShiftedGraph.speed (sh : ShiftedGraph U E P g S₀ ν h A κ C ℓ Q M S e)
    (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (ref : GraphStep E P (C*h*ν) (1-κ*h) ℓ₀ S₀ e₀)
    (hp : 0 < h) (vp : 0 < ν) (cp : 0 ≤ C) (z : Plane) :
    |((forwardCollarBase w e z).1-z.1)/(h*ν)-((forwardCollarBase w e₀ z).1-z.1)/(h*ν)| ≤
      2*C*(2*M/κ)*h := by
  have k0 := mul_nonneg (mul_nonneg cp hp.le) vp.le
  have bound : ‖forwardCollarBase w e z - forwardCollarBase w e₀ z‖ ≤
      2*(C*h*ν)*((2*M/κ)*h) := by
    cases w with
    | attracting =>
      change ‖e z-e₀ z‖ ≤ _
      rw [sh.step.inverse.forward,ref.inverse.forward]
      have b := (c.base_height z (S z) (S₀ z)).trans
        (mul_le_mul_of_nonneg_left (sh.comparison z) k0)
      change ‖E (S z) z-E (S₀ z) z‖ ≤ _
      linarith only [b,norm_nonneg (E (S z) z-E (S₀ z) z)]
    | repelling =>
      have a := sh.step.inverse.compare ref.inverse c.graphBlocks z
      have b := sh.comparison (e₀.symm z)
      rw [abs_sub_comm] at b
      change ‖e.symm z-e₀.symm z‖ ≤ _
      linarith only [a,mul_le_mul_of_nonneg_left b k0,
        mul_le_mul_of_nonneg_right sh.rates.small (norm_nonneg (e.symm z-e₀.symm z))]
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (mul_pos hp vp),
    div_le_iff₀ (mul_pos hp vp)]
  exact ((norm_fst_le _).trans bound).trans_eq (by ring)

theorem ShiftedGraph.endpoint (sh : ShiftedGraph U E P g S₀ ν h A κ C ℓ Q M S e)
    (valid : U.valid) (shift : CollarShift U w M h g)
    (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (cut : ChartCutoff U w χ K) (raw : consistentCollarStep T J φ U w d ν h A F₀)
    (vp : 0 < ν) (z : Plane) (inCore : z ∈ collarCore U w) :
    collarEndpoint T J φ U w ν h S e z := by
  have hz := core_inside_base valid w inCore
  have hv := sh.fixed.1 z
  obtain ⟨p,actual,base,normal⟩ := c.fixed.agreement z hz (S z) (by linarith)
  have fw : e z = (p.1,z.2) := (sh.step.inverse.forward z).trans base
  have height : S (e z) = dividedHeight φ ν p := by rw [sh.step.inverse.forward,sh.fixed.2.1,translatedHeight,shift.physical z inCore,add_zero,normal]
  have px : (e z).1 = p.1 := by rw [fw]
  have phys : collarGraphPoint φ ν S (e z) = p := by
    refine Prod.ext (by exact px) ?_
    change φ (e z).1+ν*S (e z) = p.2
    change S (e z) = (p.2-φ p.1)/ν at height
    rw [px]
    linarith only [(eq_div_iff vp.ne').mp height]
  obtain ⟨side,L⟩ := cut.support z ((cut.plateau z hz) ▸ one_ne_zero)
  obtain ⟨fwd,back,_,_⟩ := raw z ⟨abs_le.mp side.1,L⟩ (S z) (by linarith)
  have selected := (fwd p).mp ((actual p).mpr rfl)
  refine ⟨by rw [fw],fun b => (actual b).trans (by rw [phys]),?_⟩
  intro b
  rw [phys,selected]
  exact back b

theorem ShiftedGraph.physical (sh : ShiftedGraph U E P g S₀ ν h A κ C ℓ Q M S e)
    (valid : U.valid) (shift : CollarShift U w M h g)
    (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (cut : ChartCutoff U w χ K) (raw : consistentCollarStep T J φ U w d ν h A F₀)
    (vp : 0 < ν) (hp : 0 < h) (fp : 0 ≤ F₀)
    {t : ℝ} (short : F₀*h*ν < t)
    (near : thickening t (collar U.δ w ×ˢ Icc U.Llo U.Lhi) ⊆ collarCore U w)
    {z : Plane} (hz : z ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi) :
    let f := forwardCollarBase w e
    let p := collarGraphPoint φ ν S
    let V := vector J ν (ν*z.2)
    (f z).2 = z.2 ∧ (f.symm z).2 = z.2 ∧
    (∀ b, branch T V U.stageRegion 1 h (p z) b ↔ b = p (f z)) ∧
    (∀ b, branch (inverseTable T) V U.stageRegion (-1) h (p z) b ↔ b = p (f.symm z)) := by
  have inside (x : Plane) : ‖e x-x‖ < t := by
    have b := (c.critical_consistency cut raw fp hp.le vp.le x (S x) (sh.fixed.1 x)).1
    rw [sh.step.inverse.forward]
    exact b.trans_lt short
  have pre := inside (e.symm z)
  rw [e.apply_symm_apply,norm_sub_rev] at pre
  have pbase := near (mem_thickening_iff.mpr ⟨z,hz,by rwa [dist_eq_norm]⟩ :
    e.symm z ∈ thickening t _)
  obtain ⟨det,go,_⟩ := sh.endpoint valid shift c cut raw vp z (collar_inside_core valid w hz)
  obtain ⟨rev,_,back⟩ := sh.endpoint valid shift c cut raw vp (e.symm z) pbase
  rw [e.apply_symm_apply] at rev back
  rw [← rev] at back
  cases w with
  | attracting => exact ⟨det,rev.symm,go,back⟩
  | repelling => exact ⟨rev.symm,det,by simpa [forwardCollarBase,oriented,twice_inverse,Wing.sign] using back,go⟩

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
