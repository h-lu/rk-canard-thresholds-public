module
public import RKPilot.GeneralTableau.SharpSectionBridge

/-! Corrected section splitting and transfer at the *existing* numerical
root. The only extra term in the unconditional coefficient law below
is the exact signed transport of the remaining local analytic errors. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Finset Physical FlowLimit CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open ActualGluedWingReadback
noncomputable section

def sectionProjectionBudget {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n)
    (U : Uniform) (B Kb Db Kf K C a E : ℝ) : ℝ :=
  2*projectionBudget J T (actualMomentBudget U B Kb Db Kf K C a)+E*|coefficient J T|

/-- Repelling minus attracting, with the common qθ H² translation
canceled exactly. This is the frozen corrected splitting, using the
actual flow slope at its root rather than the model slope. -/
theorem actual_corrected_section_reduction {ρ : Radii} {n n₀ : ℕ}
    {T₀ : Table n₀} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
    {d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c V CW lamf h Bt Kb Db L : ℝ}
    {Y : Wing → Plane → ℝ} {M : Selection} {bplus bminus eplus eminus : ℝ}
    (pair : RootedMatchingPair T₀ J φ U d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c V CW Y lamf)
    (valid : U.valid) (rp : 0 < r) (hD : J.1 3+2 ≠ 0)
    (plus : ActualSignedWing J T U .repelling d r h L Bt Kb Db Kf K C a M (Y .repelling) bplus eplus)
    (minus : ActualSignedWing J T U .attracting d r h L Bt Kb Db Kf K C a M (Y .attracting) bminus eminus) :
    |correctedSplit J T Y M r h lamf L-r^2*((bplus-bminus)+(eplus-eminus))| ≤
      sectionProjectionBudget J T U Bt Kb Db Kf K C a E*r^4*(h*r)^2 := by
  let Δ := detuningSplit M r L-detuningSplit (innerFlowReading r Y) r L
  let S := sectionResponseCoefficient J T
  let q := heightShift T
  let H' := h*r
  let A := projectionBudget J T (actualMomentBudget U Bt Kb Db Kf K C a)
  let dplus := (FlowLimit.innerHeight M U .repelling r (0,L)-Y .repelling (0,L))/r^2-q*H'^2
  let dminus := (FlowLimit.innerHeight M U .attracting r (0,L)-Y .attracting (0,L))/r^2-q*H'^2
  have b : Δ = r^2*(dplus-dminus) := by
    unfold Δ dplus dminus
    rw [numeric_detuning_read rp M valid,flow_detuning_read rp Y]
    field_simp [rp.ne']
    ring
  have ep : |dplus+(S/2)*r*H'^2-(eplus+bplus)| ≤ A*r^2*H'^2 := by
    have p := plus.projection
    change |dplus+outward (.repelling:Wing)*(S/2)*r*H'^2-(eplus+bplus)| ≤ _ at p
    simpa only [outward,one_mul] using p
  have em : |dminus-(S/2)*r*H'^2-(eminus+bminus)| ≤ A*r^2*H'^2 := by
    have p := minus.projection
    change |dminus+outward (.attracting:Wing)*(S/2)*r*H'^2-(eminus+bminus)| ≤ _ at p
    have eq : dminus+outward (.attracting:Wing)*(S/2)*r*H'^2 =
        dminus-(S/2)*r*H'^2 := by simp only [outward]; ring
    rwa [eq] at p
  have exactS : |Δ+S*r^3*H'^2-r^2*((bplus-bminus)+(eplus-eminus))| ≤ 2*A*r^4*H'^2 := by
    have eq : Δ+S*r^3*H'^2-r^2*((bplus-bminus)+(eplus-eminus)) =
        r^2*((dplus+(S/2)*r*H'^2-(eplus+bplus))-(dminus-(S/2)*r*H'^2-(eminus+bminus))) := by rw [b]; ring
    rw [eq,abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add ep em)) (sq_nonneg r)).trans_eq (by ring)
  let n := deriv (detuningSplit (innerFlowReading r Y) r) (lamf/r^2)
  have correct := (actual_flow_correction_scale (T := T) (h := h) pair valid rp hD).2.2
  have id : correctedSplit J T Y M r h lamf L-r^2*((bplus-bminus)+(eplus-eminus)) =
      (Δ+S*r^3*H'^2-r^2*((bplus-bminus)+(eplus-eminus)))+(n*coefficient J T*H'^2-S*r^3*H'^2) := by
    unfold correctedSplit Δ H' n S
    ring
  rw [id]
  exact ((abs_add_le ..).trans (add_le_add exactS correct)).trans_eq (by unfold sectionProjectionBudget A H'; ring)

/-- The original-class coefficient bridge, with the actual unclosed
signed bulk error retained. Nothing about the two existing roots is
reproved or replaced. Only the flow slope, not a step power, divides
the independent terminal term. -/
theorem actual_displacement_reduction {ρ : Radii} {n n₀ : ℕ}
    {T₀ : Table n₀} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
    {d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c V CW lamf lamm h Bt Kb Db Bs Ks Ds : ℝ}
    {Y : Wing → Plane → ℝ} {M : Selection} {bplus bminus eplus eminus : ℝ}
    (pair : RootedMatchingPair T₀ J φ U d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c V CW Y lamf)
    (root : ActualNumericRoot J U r h CW c Bll Bt Kb Db Kf Y M lamf lamm)
    (valid : U.valid) (rp : 0 < r) (cp : 0 < c) (hD : J.1 3+2 ≠ 0)
    (plus : ActualSignedWing J T U .repelling d r h (lamm/r^2) Bs Ks Ds Kf K C a M (Y .repelling) bplus eplus)
    (minus : ActualSignedWing J T U .attracting d r h (lamm/r^2) Bs Ks Ds Kf K C a M (Y .attracting) bminus eminus) :
    |lamm-lamf-coefficient J T*h^2*r^4| ≤
      ((2*projectionBudget J T (actualMomentBudget U Bs Ks Ds Kf K C a)+3*E*|coefficient J T|)/c)*h^2*r^5+
      (r/c)*|bplus-bminus|+(2*shiftedShield T U Kf Ks/c)*r*Real.exp (-shieldDecay U/r^2) := by
  let A := sectionProjectionBudget J T U Bs Ks Ds Kf K C a E
  let tail := r^2*(|bplus-bminus|+2*shiftedShield T U Kf Ks*Real.exp (-shieldDecay U/r^2))
  let F := correctedSplit J T Y M r h lamf (lamm/r^2)
  have red := actual_corrected_section_reduction pair valid rp hD plus minus
  have endErr := (abs_sub eplus eminus).trans (add_le_add plus.shielding minus.shielding)
  have target : |F| ≤ A*r^4*(h*r)^2+tail := by
    have s := abs_sub_le F (r^2*((bplus-bminus)+(eplus-eminus))) 0
    rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (sq_nonneg r)] at s
    have e := (abs_add_le (bplus-bminus) (eplus-eminus)).trans (add_le_add (le_refl _) endErr)
    have z := mul_le_mul_of_nonneg_left e (sq_nonneg r)
    dsimp [tail,F,A] at *
    nlinarith only [s,z,red]
  have b := (actual_corrected_root_transfer_at_root (T := T) pair root valid rp cp (P := A)
    (terminal := tail) target).2
  exact b.trans_eq (by unfold A sectionProjectionBudget tail; field_simp [cp.ne',rp.ne']; ring)

/-- A local analytic condition, not a section or root error condition.
It concerns the exact local real-cell residual on the actual stopped
prefix with the specified secants. This is the surviving estimate
needed to close the sharp bulk bound by this route. -/
def localSignedBound {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) (U : Uniform)
    (w : Wing) (d r h L : ℝ) (M : Selection) (Y : Plane → ℝ) (A₀ : ℝ) (p₀ : ℕ) : Prop :=
  ∀ k z N v, PaperStoppedChain T J U w d r h L 0 M k z →
    N ≤ k → 0 < N → U.δ/(4*r) ≤ z N →
    (∀ j < N, z j < U.δ/(4*r)) → (∀ j ≤ N, z j ∈ innerInterval U r) →
    let m := scaledReading r (FlowLimit.innerHeight M U w r) L
    let f := scaledReading r Y L
    let p := spatialSlope J w r L f
    let F := scaledRates J w r L
    (∀ t ∈ innerInterval U r,
      (F (t,m t)).2-p t*(F (t,m t)).1 = v t*(m t-f t) ∧ (m t=f t → v t=flowNormalColumn J w r L f t)) →
    ∀ j < N, |signedLocalRemainder J T w r (h*r) F m f p v (z j) (z (j+1))| ≤
      A₀*(h*r)^3*r^2*(1+z (j+1))^p₀

theorem actual_signed_bulk_from_local {ρ : Radii} {n : ℕ} {J : Data ρ} {T : Table n}
    {U : Uniform} {w : Wing} {d r h L B Kb Db Kf K C a A₀ bulk term : ℝ} {p₀ : ℕ}
    {M : Selection} {Y : Plane → ℝ}
    (wing : ActualSignedWing J T U w d r h L B Kb Db Kf K C a M Y bulk term)
    (A00 : 0 ≤ A₀) (est : localSignedBound J T U w d r h L M Y A₀ p₀) :
    |bulk| ≤ A₀*comparisonAmplitude U Kf Kb*momentBudget comparisonExponent p₀*r^2*(h*r)^2 := by
  obtain ⟨k,z,N,v,chain,Nk,Np,stop,first,nodes,columns,_,_,_,_,_,bound⟩ := wing.reading
  exact bound A₀ A00 p₀ (est k z N v chain Nk Np stop first nodes columns)

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
