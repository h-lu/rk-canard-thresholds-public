module
public import RKPilot.GeneralTableau.CommonGeometryShield

/-! Detuning-interval restriction and cross-geometry root transfer.
Restricting only [U.Llo, U.Lhi] leaves U.δ (hence collar and bridge),
graphBound, driftLo, driftHi, and both physical regions unchanged, so
admittedGraphs and ReferenceSplit restrict identically on the common
detuning subinterval [max U.Llo Uc.Llo, min U.Lhi Uc.Lhi]. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot OverlapOrbit BridgeDetuning
open CoupledTransport.SelectedWing ActualGluedWingReadback IndependentWings
open scoped ContDiff Topology
noncomputable section

def detuningGeometry (U : Uniform) (Llo Lhi : ℝ) : Uniform :=
  { U with Llo := Llo, Lhi := Lhi }

theorem detuningGeometry_valid {U : Uniform} (valid : U.valid) {Llo Lhi : ℝ} (hlt : Llo < Lhi) :
    (detuningGeometry U Llo Lhi).valid :=
  ⟨valid.1, hlt, valid.2.2⟩

/-- Mixed jet bounds on `I ×ˢ Λ` restrict without loss to `I ×ˢ Λ'` whenever
`Λ' ⊆ Λ` and `Λ'` has unique derivatives (`UniqueDiffOn ℝ Λ'`). -/
theorem jetBounds_restrict_detuning {g : Graph} {I Λ Λ' : Set ℝ} {p q : ℕ} {bound : ℕ → ℝ}
    (h : jetBounds g I Λ p q bound) (sub : Λ' ⊆ Λ) (hU : UniqueDiffOn ℝ Λ') :
    jetBounds g I Λ' p q bound := by
  have dL_eq : ∀ j ≤ q, ∀ x ∈ I, ∀ L ∈ Λ',
      ((dL Λ')^[j] g) x L = ((dL Λ)^[j] g) x L := by
    intro j hj
    induction j with
    | zero => intro _ _ _ _; rfl
    | succ j ih =>
      intro x hx L hL
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have df : DifferentiableWithinAt ℝ (((dL Λ)^[j] g) x) Λ L :=
        ((h 0 (Nat.zero_le p) j (Nat.le_of_lt hj)).2 x hx L (sub hL)).2.2 rfl hj
      have hd : HasDerivWithinAt (((dL Λ')^[j] g) x) (derivWithin (((dL Λ)^[j] g) x) Λ L) Λ' L :=
        ((df.hasDerivWithinAt.mono sub).congr (fun y hy => ih (Nat.le_of_lt hj) x hx y hy)
          (ih (Nat.le_of_lt hj) x hx L hL))
      exact hd.derivWithin (hU L hL)
  have mixed_eq : ∀ i ≤ p, ∀ j ≤ q, ∀ x ∈ I, ∀ L ∈ Λ',
      mixed I Λ' i j g x L = mixed I Λ i j g x L := by
    intro i hi j hj
    induction i with
    | zero =>
      intro x hx L hL
      simpa [mixed] using dL_eq j hj x hx L hL
    | succ i ih =>
      intro x hx L hL
      rw [mixed, Function.iterate_succ_apply', mixed, Function.iterate_succ_apply']
      exact derivWithin_congr (fun y hy => ih (Nat.le_of_lt hi) y hy L hL)
        (ih (Nat.le_of_lt hi) x hx L hL)
  intro i hi j hj
  refine ⟨?_, ?_⟩
  · exact ((h i hi j hj).1.mono (prod_mono Subset.rfl sub)).congr
      (fun ⟨x, L⟩ ⟨hx, hL⟩ => mixed_eq i hi j hj x hx L hL)
  · intro x hx L hL
    have base := (h i hi j hj).2 x hx L (sub hL)
    refine ⟨?_, ?_, ?_⟩
    · rw [mixed_eq i hi j hj x hx L hL]
      exact base.1
    · intro hip
      exact (base.2.1 hip).congr (fun y hy => mixed_eq i hi j hj y hy L hL)
        (mixed_eq i hi j hj x hx L hL)
    · intro hi0 hjq
      exact ((base.2.2 hi0 hjq).mono sub).congr (fun y hy => mixed_eq i hi j hj x hx y hy)
        (mixed_eq i hi j hj x hx L hL)

theorem admittedGraphs_restrict_detuning {U : Uniform} {φ : ℝ → ℝ} {r B : ℝ}
    {S : Selection} {p : ℕ} (ad : admittedGraphs U φ r S p B)
    {Llo Lhi : ℝ} (hlt : Llo < Lhi) (sub : Icc Llo Lhi ⊆ Icc U.Llo U.Lhi) :
    admittedGraphs (detuningGeometry U Llo Lhi) φ r S p B := by
  intro w
  obtain ⟨agree, region, collarJets, bridgeJets⟩ := ad w
  refine ⟨fun x hx L hl => agree x hx L (sub hl), fun x hx L hl => region x hx L (sub hl), ?_, ?_⟩
  · exact jetBounds_restrict_detuning collarJets sub (uniqueDiffOn_Icc hlt)
  · exact jetBounds_restrict_detuning bridgeJets sub (uniqueDiffOn_Icc hlt)

theorem referenceSplit_restrict_detuning {Uc : Uniform} (U : Uniform) {r c D : ℝ} {S₀ : Selection}
    (ref : ReferenceSplit Uc r c D S₀) {Llo Lhi : ℝ} (hlt : Llo < Lhi)
    (sub : Icc Llo Lhi ⊆ Icc Uc.Llo Uc.Lhi) :
    ReferenceSplit (detuningGeometry U Llo Lhi) r c D S₀ := by
  let Λ := Icc Uc.Llo Uc.Lhi
  let Λ' := Icc Llo Lhi
  have derEq (L : ℝ) (hl : L ∈ Λ') :
      derivWithin (detuningSplit S₀ r) Λ' L = derivWithin (detuningSplit S₀ r) Λ L :=
    ((ref.jets L (sub hl)).1.mono sub).derivWithin (uniqueDiffOn_Icc hlt L hl)
  refine ⟨fun L hl => ?_, fun L hl μ hm => ?_⟩
  · change HasDerivWithinAt (detuningSplit S₀ r) (derivWithin (detuningSplit S₀ r) Λ' L) Λ' L ∧
      c * r^3 ≤ derivWithin (detuningSplit S₀ r) Λ' L
    rw [derEq L hl]
    exact ⟨(ref.jets L (sub hl)).1.mono sub, (ref.jets L (sub hl)).2⟩
  · change |derivWithin (detuningSplit S₀ r) Λ' L - derivWithin (detuningSplit S₀ r) Λ' μ| ≤ D * |L - μ|
    rw [derEq L hl, derEq μ hm]
    exact ref.lips L (sub hl) μ (sub hm)

/-- Transfer roots from a ReferenceSplit on `Uc` to an admitted graph on `U`,
across the common detuning intersection `[max U.Llo Uc.Llo, min U.Lhi Uc.Lhi]`. -/
theorem root_from_wing_shields_cross {ρ : Radii} {J : Data ρ} {U Uc : Uniform} {φ : ℝ → ℝ}
    {r CW c Bll Q κ lam₀ : ℝ} {S S₀ : Selection}
    (valid : U.valid) (hlt : max U.Llo Uc.Llo < min U.Lhi Uc.Lhi)
    (rp : 0 < r) (CWp : 0 < CW) (cp : 0 < c) (Bll0 : 0 ≤ Bll)
    (win : ∀ L, |L - center J| ≤ (2 * CW) * r → L ∈ Ioo (max U.Llo Uc.Llo) (min U.Lhi Uc.Lhi))
    (ref : ReferenceSplit Uc r c (2 * Bll * r^3) S₀) (root₀ : root J S₀ r CW lam₀)
    (ad : admittedGraphs U φ r S 4 U.graphBound)
    (shield : ∀ L ∈ Icc (max U.Llo Uc.Llo) (min U.Lhi Uc.Lhi),
      ∀ w, |S.u w 0 L - S₀.u w 0 L| ≤ (Q / 2) * Real.exp (-κ / r^2))
    (width : 2 * r^4 ≤ min U.Lhi Uc.Lhi - max U.Llo Uc.Llo)
    (margin : Q * Real.exp (-κ / r^2) < c * CW * r^4)
    (derSmall : 2 * (Q * Real.exp (-κ / r^2)) / r^4 + (2 * U.graphBound + 2 * Bll * r^3) * r^4 ≤ (c / 2) * r^3) :
    ∃ lam, simple J S r (2 * CW) (c / 2) lam ∧ |lam - lam₀| ≤ (Q / c) / r * Real.exp (-κ / r^2) := by
  let Llo := max U.Llo Uc.Llo
  let Lhi := min U.Lhi Uc.Lhi
  let U_det := detuningGeometry U Llo Lhi
  have valid_det : U_det.valid := detuningGeometry_valid valid hlt
  have subU : Icc Llo Lhi ⊆ Icc U.Llo U.Lhi :=
    fun _ hl => ⟨(le_max_left ..).trans hl.1, hl.2.trans (min_le_left ..)⟩
  have subUc : Icc Llo Lhi ⊆ Icc Uc.Llo Uc.Lhi :=
    fun _ hl => ⟨(le_max_right ..).trans hl.1, hl.2.trans (min_le_right ..)⟩
  have ad_det : admittedGraphs U_det φ r S 4 U_det.graphBound :=
    admittedGraphs_restrict_detuning ad hlt subU
  have ref_det : ReferenceSplit U_det r c (2 * Bll * r^3) S₀ :=
    referenceSplit_restrict_detuning U ref hlt subUc
  exact root_from_wing_shields valid_det rp CWp cp Bll0 win ref_det root₀ ad_det shield width margin derSmall

theorem admission_step_rectangle_cross {U Uc : Uniform} {B K Kf H₀ : ℝ}
    (valid : U.valid) (validc : Uc.valid) (B1 : 1 ≤ B) (K1 : 1 ≤ K) (Kf0 : 0 ≤ Kf) (Hp : 0 < H₀) :
    ∃ H ∈ Ioc 0 H₀, ∀ h ∈ Ioc 0 H,
      AdmissionStepSmall U B K h ∧
      h * B * K ≤ commonCutoff U Uc / 4 ∧
      h * mapTransportLossCross U Uc B K Kf ≤ 1 / 2 ∧
      h * commonCutoff U Uc ≤ 1 := by
  obtain ⟨H₁, hH₁, tests₁⟩ := admission_step_rectangle (U := U) (B := B) (K := K) (Kf := Kf) (H₀ := H₀)
    valid B1 K1 Kf0 Hp
  let δ := commonCutoff U Uc
  have δp : 0 < δ := commonCutoff_pos valid validc
  have B0 := zero_le_one.trans B1
  have K0 := zero_le_one.trans K1
  have Bp : 0 < B := zero_lt_one.trans_le B1
  have Kp : 0 < K := zero_lt_one.trans_le K1
  have loss0 := map_loss_cross_nonneg U Uc valid validc B0 K0 Kf0
  let D := mapTransportLossCross U Uc B K Kf
  let H := min H₁ (min (δ / (4 * B * K)) (min (1 / (2 * (D + 1))) (1 / δ)))
  have Hpos : 0 < H := by dsimp [H]; have := hH₁.1; positivity
  refine ⟨H, ⟨Hpos, (min_le_left ..).trans hH₁.2⟩, ?_⟩
  intro h hh
  have hh₁ : h ∈ Ioc 0 H₁ := ⟨hh.1, hh.2.trans (min_le_left ..)⟩
  obtain ⟨small, _, _⟩ := tests₁ h hh₁
  have hTravel : h ≤ δ / (4 * B * K) := hh.2.trans ((min_le_right ..).trans (min_le_left ..))
  have hLoss : h ≤ 1 / (2 * (D + 1)) :=
    hh.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hSpace : h ≤ 1 / δ :=
    hh.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  refine ⟨small, ?_, ?_, ?_⟩
  · have q := (le_div_iff₀ (by positivity : 0 < 4 * B * K)).mp hTravel
    nlinarith only [q]
  · have q := (le_div_iff₀ (by positivity : 0 < 2 * (D + 1))).mp hLoss
    have hd : h * D ≤ h * (D + 1) := mul_le_mul_of_nonneg_left (by linarith) hh.1.le
    nlinarith only [q, hd]
  · exact (le_div_iff₀ δp).mp hSpace

theorem admission_radius_rectangle_cross {U Uc : Uniform} {R₀ Q κ c CW Bll : ℝ}
    (valid : U.valid) (validc : Uc.valid) (hlt : max U.Llo Uc.Llo < min U.Lhi Uc.Lhi)
    (Rp : 0 < R₀) (Q0 : 0 ≤ Q) (kp : 0 < κ) (cp : 0 < c) (CWp : 0 < CW) (Bll0 : 0 ≤ Bll) :
    ∃ R ∈ Ioc 0 (R₀ / 2), ∀ r ∈ Ioc 0 R,
      r ≤ 1 ∧ r ≤ commonCutoff U Uc / 12 ∧ 2 * r^4 ≤ min U.Lhi Uc.Lhi - max U.Llo Uc.Llo ∧
      Q * Real.exp (-κ / r^2) < c * CW * r^4 ∧
      2 * (Q * Real.exp (-κ / r^2)) / r^4 + (2 * U.graphBound + 2 * Bll * r^3) * r^4 ≤ (c / 2) * r^3 := by
  let U_rad : Uniform :=
    { U with δ := commonCutoff U Uc, Llo := max U.Llo Uc.Llo, Lhi := min U.Lhi Uc.Lhi }
  have valid_rad : U_rad.valid :=
    ⟨commonCutoff_pos valid validc, hlt, valid.2.2⟩
  exact admission_radius_rectangle valid_rad Rp Q0 kp cp CWp Bll0

theorem simple_mono_slope {ρ : Radii} {J : Data ρ} {S : Selection} {r CW c c' lam : ℝ}
    (h : simple J S r CW c lam) (rp : 0 < r) (le : c' ≤ c) :
    simple J S r CW c' lam :=
  ⟨h.1, (mul_le_mul_of_nonneg_right le rp.le).trans h.2.1, h.2.2⟩

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
