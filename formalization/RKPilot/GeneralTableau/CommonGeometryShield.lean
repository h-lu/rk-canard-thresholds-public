module
public import RKPilot.GeneralTableau.IndependentWingDisplacement
public import RKPilot.GeneralTableau.AdmissionMapPair

/-! Cross-geometry flow and numerical selection shields. Compare any
literal flowOK or mapOK selection on one admitted geometry U against
an independently constructed reference wing on another geometry Uc, by
restricting the inward transport comparison to the common physical
half-bridge cutoff min U.δ Uc.δ and lifting both stage branches into
the larger concentric stage ball. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot OverlapOrbit BridgeDetuning
open CoupledTransport.SelectedWing ActualGluedWingReadback IndependentWings
open ParallelWeightedTransport Finset
open scoped ContDiff Topology
noncomputable section

def commonCutoff (U Uc : Uniform) : ℝ := min U.δ Uc.δ

theorem commonCutoff_pos {U Uc : Uniform} (valid : U.valid) (validc : Uc.valid) :
    0 < commonCutoff U Uc :=
  lt_min valid.1 validc.1

theorem branch_mono {n : ℕ} {T : Table n} {F : Plane → Plane} {D D' : Set Plane}
    {σ h : ℝ} {p q : Plane} (sub : D ⊆ D') (br : branch T F D σ h p q) :
    branch T F D' σ h p q := by
  rcases br with ⟨s, cont, init, st, out⟩
  exact ⟨s, cont, init, fun τ hτ => ⟨(st τ hτ).1, fun i => sub ((st τ hτ).2.1 i), (st τ hτ).2.2⟩, out⟩

def flowShieldDecayCross (U Uc : Uniform) : ℝ :=
  (commonCutoff U Uc)^2 / (18432 * U.driftHi)

def flowShieldAmplitudeCross (U Uc : Uniform) (d dc K Kf : ℝ) : ℝ :=
  (d + dc / 2) * Real.exp (normalLoss Uc Kf K / U.driftLo * (commonCutoff U Uc / 2))

theorem flowShieldDecayCross_pos {U Uc : Uniform} (valid : U.valid) (validc : Uc.valid) :
    0 < flowShieldDecayCross U Uc := by
  unfold flowShieldDecayCross
  have hδ := commonCutoff_pos valid validc
  have hhi := valid.2.2.2.2.1
  positivity

theorem flowShieldAmplitudeCross_nonneg {U Uc : Uniform} {d dc K Kf : ℝ}
    (d0 : 0 ≤ d) (dc0 : 0 ≤ dc) :
    0 ≤ flowShieldAmplitudeCross U Uc d dc K Kf := by
  unfold flowShieldAmplitudeCross
  have : 0 ≤ d + dc / 2 := by linarith only [d0, dc0]
  exact mul_nonneg this (Real.exp_pos _).le

set_option maxHeartbeats 900000 in
/-- Cross-geometry continuous wing shield on the common inner abscissa
[0, min U.δ Uc.δ / (2r)]. The admitted flow selection uses U (including
its own driftLo, driftHi, and stage ball of radius d), while the
reference slice uses Uc (with stage ball of radius dc). -/
theorem admitted_flow_shield_cross {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {φ : ℝ → ℝ} {U Uc : Uniform} {w : Wing} {b d dc r L K Kf : ℝ}
    {M : Selection} {Y : Plane → ℝ}
    (box : FieldBox Ω ρ G b K (1/128)) (hj : J ∈ G)
    (valid : U.valid) (validc : Uc.valid)
    (region : U.stageRegion = ball 0 d) (da : d ≤ b / 2)
    (rp : 0 < r) (r1 : r ≤ 1) (Kf0 : 0 ≤ Kf) (hl : L ∈ Icc U.Llo U.Lhi)
    (ep : r^2 ≤ b / 2) (lp : |r^2 * L| ≤ b / 2)
    (ad : flowOK U φ J r M) (ref : ReferenceSlice J Uc w b dc r L K Kf Y) :
    |M.u w 0 L - Y (0, L)| ≤
      flowShieldAmplitudeCross U Uc d dc K Kf * Real.exp (-flowShieldDecayCross U Uc / r^2) := by
  let δ := commonCutoff U Uc
  have δp : 0 < δ := commonCutoff_pos valid validc
  have δU : δ ≤ U.δ := min_le_left ..
  have δUc : δ ≤ Uc.δ := min_le_right ..
  let T := δ / (2 * r)
  let I := Icc 0 T
  let I_U := innerInterval U r
  let I_Uc := innerInterval Uc r
  have subU : I ⊆ I_U := Icc_subset_Icc le_rfl (div_le_div_of_nonneg_right δU (by positivity))
  have subUc : I ⊆ I_Uc := Icc_subset_Icc le_rfl (div_le_div_of_nonneg_right δUc (by positivity))
  let m := scaledReading r (innerHeight M U w r) L
  let f := scaledReading r Y L
  let p := spatialSlope J w r L f
  let F := scaledRates J w r L
  let g := m - f
  let a := 1 / (2304 * U.driftHi)
  let l := normalLoss Uc Kf K / U.driftLo * r
  have Tp : 0 < T := div_pos δp (by positivity)
  have K0 := zero_le_one.trans box.bound_one
  have E0 : 0 ≤ responseLoss Uc Kf := by
    unfold responseLoss slowErrorBudget tubeBudget detuningWidth; positivity
  have L0 : 0 ≤ normalLoss Uc Kf K := by unfold normalLoss; positivity
  have mh := admitted_flow_scaled (w := w) ad valid rp hl
  have mb := admitted_scaled_box (w := w) ad.1 valid region da rp hl ep lp
  have cont : ContinuousOn g I :=
    (mh.1.mono subU).sub (fun z hz => (ref.spatial z (subUc hz)).1.continuousWithinAt.mono subUc)
  have diff (z : ℝ) (hz : z ∈ Ioo 0 T) : HasDerivAt g (deriv m z - p z) z := by
    have hi : z ∈ interior I_U := by
      have hzU : z ∈ Ioo 0 (U.δ / (2 * r)) :=
        ⟨hz.1, hz.2.trans_le (div_le_div_of_nonneg_right δU (by positivity))⟩
      simpa only [I_U, innerInterval, interior_Icc] using hzU
    have hzUc : z ∈ Ioo 0 (Uc.δ / (2 * r)) :=
      ⟨hz.1, hz.2.trans_le (div_le_div_of_nonneg_right δUc (by positivity))⟩
    exact (mh.2.2 z hi).1.sub ((ref.spatial z (subUc ⟨hz.1.le, hz.2.le⟩)).1.hasDerivAt
      (Icc_mem_nhds hzUc.1 hzUc.2))
  have growth (z : ℝ) (hz : z ∈ Ioo 0 T) : (a * z - l) * (g z)^2 ≤ g z * deriv g z := by
    have hzI : z ∈ I := ⟨hz.1.le, hz.2.le⟩
    have hzU : z ∈ I_U := subU hzI
    have hzUc : z ∈ I_Uc := subUc hzI
    have hi : z ∈ interior I_U := by
      have hzU' : z ∈ Ioo 0 (U.δ / (2 * r)) :=
        ⟨hz.1, hz.2.trans_le (div_le_div_of_nonneg_right δU (by positivity))⟩
      simpa only [I_U, innerInterval, interior_Icc] using hzU'
    obtain ⟨fast, slow⟩ := actual_vertical_secants box hj rp (mb z hzU) (ref.box z hzUc)
    obtain ⟨v, law, low, _⟩ := same_abscissa_normal rp r1 hzI.1 K0 E0 fast slow
      (ref.spatial z hzUc).2.1 (ref.spatial z hzUc).2.2
    let A := (F (z, m z)).1
    have speed := mh.2.1 z hzU
    change A ∈ Icc U.driftLo U.driftHi at speed
    have Ap := valid.2.2.2.1.trans_le speed.1
    have q : deriv g z * A = v * g z := by
      rw [(diff z hz).deriv]
      have h := (mh.2.2 z hi).2
      change (F (z, m z)).2 = deriv m z * A at h
      change (F (z, m z)).2 - p z * A = v * g z at law
      linarith only [h, law]
    have term : a * z - l ≤ v / A := by
      apply (le_div_iff₀ Ap).mpr
      have up : A / U.driftHi ≤ 1 := (div_le_iff₀ valid.2.2.2.2.1).mpr (by simpa using speed.2)
      have lo : 1 ≤ A / U.driftLo := (le_div_iff₀ valid.2.2.2.1).mpr (by simpa using speed.1)
      have e := mul_le_mul_of_nonneg_left up (show 0 ≤ z / 2304 by have := hzI.1; positivity)
      have f := mul_le_mul_of_nonneg_left lo (mul_nonneg L0 rp.le)
      change z / 2304 - normalLoss Uc Kf K * r ≤ v at low
      have id : (a * z - l) * A = z / 2304 * (A / U.driftHi) - normalLoss Uc Kf K * r * (A / U.driftLo) := by
        dsimp [a, l]; ring
      rw [id]
      linarith only [e, f, low]
    have id : deriv g z = v / A * g z := by
      rw [show v / A * g z = (v * g z) / A by ring]
      exact (eq_div_iff Ap.ne').mpr (by simpa [mul_comm] using q)
    rw [id]
    nlinarith only [mul_le_mul_of_nonneg_right term (sq_nonneg (g z))]
  have bound := inward_square_bound Tp cont
    (fun z hz => (diff z hz).differentiableAt.differentiableWithinAt) growth
  have terminal : r^2 * |g T| ≤ d + dc / 2 := by
    have ht : T ∈ I := ⟨Tp.le, le_rfl⟩
    let x := outward w * (r * T)
    have h₁ := (norm_snd_le ((x, M.paste U.δ w x L) : Plane)).trans
      (admitted_point_room ad.1 valid region w (Or.inr (outward_inner_bridge valid rp w (subU ht))) hl)
    have h₂ := (norm_snd_le (innerPoint w r Y (T, L))).trans (ref.room T (subUc ht))
    change |M.paste U.δ w x L| ≤ d at h₁
    change |Y (T, L)| ≤ dc / 2 at h₂
    have he : r^2 * |g T| = |M.paste U.δ w x L - Y (T, L)| := by
      dsimp [g, m, f, scaledReading, innerHeight, x]
      rw [← sub_div, abs_div, abs_of_nonneg (sq_nonneg r)]
      field_simp [rp.ne']
    rw [he]
    have e := abs_sub (M.paste U.δ w x L) (Y (T, L))
    linarith only [e, h₁, h₂]
  have sec : r^2 * |g 0| = |M.u w 0 L - Y (0, L)| := by
    dsimp [g, m, f, scaledReading, innerHeight]
    rw [mul_zero, mul_zero, paste_on_bridge ad.1 w
      (by simpa only [mul_zero] using outward_bridge w (show (0 : ℝ) ∈ Icc 0 U.δ from ⟨le_rfl, valid.1.le⟩)) hl,
      ← sub_div, abs_div, abs_of_nonneg (sq_nonneg r)]
    field_simp [rp.ne']
  rw [← sec]
  calc
    _ ≤ Real.exp (-a * T^2 / 2 + l * T) * (r^2 * |g T|) :=
      (mul_le_mul_of_nonneg_left bound (sq_nonneg r)).trans_eq (by ring)
    _ ≤ Real.exp (-a * T^2 / 2 + l * T) * (d + dc / 2) :=
      mul_le_mul_of_nonneg_left terminal (Real.exp_pos _).le
    _ = _ := by
      have eq : -a * T^2 / 2 + l * T =
          normalLoss Uc Kf K / U.driftLo * (δ / 2) - flowShieldDecayCross U Uc / r^2 := by
        dsimp [a, T, l, flowShieldDecayCross, δ]
        field_simp [rp.ne']; ring
      rw [eq, sub_eq_add_neg, Real.exp_add]
      unfold flowShieldAmplitudeCross
      rw [← neg_div]; ac_rfl

/-- Restrict `admitted_outward_step` to any smaller sub-cutoff `0 < δ ≤ U.δ`
under the explicit step travel condition `h * B * K ≤ δ / 4`. -/
theorem admitted_outward_step_cut {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {T : Table n} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
    {b K η B d r h L δ u : ℝ} {M : Selection}
    (box : FieldBox Ω ρ G b K η) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (hj : J ∈ G) (η0 : 0 ≤ η) (B0 : 0 ≤ B)
    (valid : U.valid) (region : U.stageRegion = ball 0 d) (da : d ≤ b)
    (rp : 0 < r) (r1 : r ≤ 1) (ep : r^2 ≤ b) (lp : |r^2 * L| ≤ b)
    (small : AdmissionStepSmall U B K h) (row : A06.RowBound T.1 B)
    (inv : A06.RowBound (inverseTable T).1 B) (wt : ∑ i, |T.2.1 i| ≤ B) (ord : orderTwo T)
    (ad : mapOK U φ J T r h M) (_δp : 0 < δ) (δle : δ ≤ U.δ)
    (travelCut : h * B * K ≤ δ / 4)
    (hu : u ∈ Icc 0 (δ / 4)) (hl : L ∈ Icc U.Llo U.Lhi) :
    ∃ v ∈ Icc u (δ / 2),
      branch (inverseTable (oriented T w)) (vector J (r^2) (r^2 * L)) U.stageRegion (outward w) h
        (outward w * u, M.u w (outward w * u) L) (outward w * v, M.u w (outward w * v) L) := by
  have huU : u ∈ Icc 0 (U.δ / 4) := ⟨hu.1, hu.2.trans (by linarith only [δle])⟩
  obtain ⟨v, hvU, br⟩ := admitted_outward_step (w := w) box hΩ hn hj η0 B0 valid region da rp r1 ep lp
    small row inv wt ord ad huU hl
  have K0 := zero_le_one.trans box.bound_one
  have hp := small.positive
  have sig := outward_abs w
  have r2 : r^2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg r, by nlinarith only [mul_le_mul r1 r1 rp.le zero_le_one]⟩
  have slice := field_slice hΩ hn box η0 hj r2 ep lp
  obtain ⟨_, owt⟩ := (outward_table ord row inv wt w).2
  let V := vector J (r^2) (r^2 * L)
  let σ := outward w
  let p : Plane := (σ * u, M.u w (σ * u) L)
  let q : Plane := (σ * v, M.u w (σ * v) L)
  have move : ‖q - p‖ ≤ h * B * K := by
    obtain ⟨s, _, _, st, out⟩ := br
    change ‖(outward w * v, M.u w (outward w * v) L) - (outward w * u, M.u w (outward w * u) L)‖ ≤ h * B * K
    rw [out, stepOutput, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, sig, one_mul, abs_of_pos hp]
    have sumBd : ‖∑ i, (inverseTable (oriented T w)).2.1 i • V (s h i)‖ ≤ B * K := by
      calc
        ‖∑ i, (inverseTable (oriented T w)).2.1 i • V (s h i)‖
          ≤ ∑ i, ‖(inverseTable (oriented T w)).2.1 i • V (s h i)‖ := norm_sum_le ..
        _ ≤ ∑ i, |(inverseTable (oriented T w)).2.1 i| * K := Finset.sum_le_sum fun i _ => by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left
              (slice.bounded _ ((mem_ball_zero_iff.mp (region ▸ (st h ⟨hp.le, le_rfl⟩).2.1 i)).le.trans da))
              (abs_nonneg _)
        _ = (∑ i, |(inverseTable (oriented T w)).2.1 i|) * K := by rw [Finset.sum_mul]
        _ ≤ B * K := mul_le_mul_of_nonneg_right owt K0
    exact (mul_le_mul_of_nonneg_left sumBd hp.le).trans_eq (by ring)
  have moveX := (norm_fst_le _).trans move
  change |σ * v - σ * u| ≤ h * B * K at moveX
  rw [← mul_sub, abs_mul, sig, one_mul] at moveX
  have hvδ : v ≤ δ / 2 := by linarith only [hu.2, (abs_le.mp moveX).2, travelCut]
  exact ⟨v, ⟨hvU.1, hvδ⟩, br⟩

/-- Restrict `admitted_bridge_slice` to `[0, δ / 2]` for any `0 < δ ≤ U.δ`. -/
theorem admitted_cut_slice {U : Uniform} {φ : ℝ → ℝ} {r B δ : ℝ}
    {M : Selection} (ad : admittedGraphs U φ r M 4 B) (valid : U.valid)
    (B0 : 0 ≤ B) (δp : 0 < δ) (δle : δ ≤ U.δ) (w : Wing) {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) :
    let I := Icc 0 (δ / 2)
    let m := fun u => M.u w (outward w * u) L
    (∀ u ∈ I, HasDerivWithinAt m (derivWithin m I u) I u ∧ |derivWithin m I u| ≤ B) ∧
    ∀ u ∈ I, ∀ v ∈ I, |derivWithin m I u - derivWithin m I v| ≤ B * |u - v| := by
  let I := Icc 0 (δ / 2)
  let K := Icc 0 U.δ
  let m := fun u => M.u w (outward w * u) L
  have sub : I ⊆ K := Icc_subset_Icc le_rfl (by linarith only [δle, δp])
  have h := admitted_bridge_slice ad valid B0 w hl
  have der (u : ℝ) (hu : u ∈ I) : derivWithin m I u = derivWithin m K u :=
    ((h.1 u (sub hu)).1.mono sub).derivWithin (uniqueDiffOn_Icc (half_pos δp) u hu)
  refine ⟨fun u hu => ⟨(der u hu).symm ▸ (h.1 u (sub hu)).1.mono sub,
    (der u hu).symm ▸ (h.1 u (sub hu)).2⟩, ?_⟩
  intro u hu v hv
  rw [der u hu, der v hv]
  exact h.2 u (sub hu) v (sub hv)

def mapSlopeLossCross (U Uc : Uniform) (K Kf : ℝ) : ℝ :=
  1 / 1152 + 2 * (3 * responseLoss Uc Kf + K) + 2 * mapTubeBudget U K + U.graphBound

/-- Cross-geometry slope lower bound for any admitted numerical graph on U,
compared against a ReferenceSlice on Uc over [0, min U.δ Uc.δ / 2]. -/
theorem admitted_map_slope_cross {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {T : Table n} {φ : ℝ → ℝ} {U Uc : Uniform} {w : Wing}
    {b K η B d dc r h L Kf : ℝ} {M : Selection} {Y : Plane → ℝ}
    (box : FieldBox Ω ρ G b K η) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (hj : J ∈ G) (η0 : 0 ≤ η) (η1 : η ≤ 1 / 2) (B0 : 0 ≤ B)
    (valid : U.valid) (validc : Uc.valid)
    (region : U.stageRegion = ball 0 d) (da : d ≤ b) (dca : dc ≤ b)
    (rp : 0 < r) (r1 : r ≤ 1) (wide : 2 * r ≤ commonCutoff U Uc / 2) (Kf0 : 0 ≤ Kf)
    (ep : r^2 ≤ b) (lp : |r^2 * L| ≤ b)
    (small : AdmissionStepSmall U B K h) (row : A06.RowBound T.1 B)
    (wt : ∑ i, |T.2.1 i| ≤ B) (ord : orderTwo T)
    (ad : mapOK U φ J T r h M) (hl : L ∈ Icc U.Llo U.Lhi)
    (ref : ReferenceSlice J Uc w b dc r L K Kf Y) :
    let I := Icc 0 (commonCutoff U Uc / 2)
    let m := fun u => M.u w (outward w * u) L
    ∀ u ∈ I, u / 1152 - mapSlopeLossCross U Uc K Kf * r ≤ derivWithin m I u := by
  let δ := commonCutoff U Uc
  have δp : 0 < δ := commonCutoff_pos valid validc
  have δU : δ ≤ U.δ := min_le_left ..
  have δUc : δ ≤ Uc.δ := min_le_right ..
  let I := Icc 0 (δ / 2)
  let m := fun u => M.u w (outward w * u) L
  let f := fun u => Y (u / r, L)
  let y := scaledReading r Y L
  let p := spatialSlope J w r L y
  let x := fun u => outward w * u
  let F := fun u : Plane => (parts J (r^2) (r^2 * L) u).1
  let E := 2 * (3 * responseLoss Uc Kf + K)
  have K0 := zero_le_one.trans box.bound_one
  have E0 : 0 ≤ E := by unfold E responseLoss slowErrorBudget tubeBudget detuningWidth; positivity
  have C0 : 0 ≤ mapTubeBudget U K := by
    unfold mapTubeBudget admittedFastBudget
    have := valid.2.2.2.2.1
    positivity
  have map : MapsTo (fun u => u / r) I (innerInterval Uc r) := fun u hu =>
    ⟨div_nonneg hu.1 rp.le,
      (div_le_div_of_nonneg_right (hu.2.trans (div_le_div_of_nonneg_right δUc (by norm_num))) rp.le).trans_eq
        (by ring)⟩
  have fd (u : ℝ) (hu : u ∈ I) : HasDerivWithinAt f (r * p (u / r)) I u := by
    have l : HasDerivWithinAt (fun v => v / r) (1 / r) I u := ((hasDerivAt_id' u).div_const r).hasDerivWithinAt
    have h := ((ref.spatial _ (map hu)).1.comp u l map).const_mul (r^2)
    convert h using 1
    · funext v
      dsimp [f, y, scaledReading, Function.comp_def]
      field_simp [rp.ne']
    · dsimp [p, y]; field_simp [rp.ne']
  have lower (u : ℝ) (hu : u ∈ I) : (1 / 1152 : ℝ) * u - E * r^2 ≤ r * p (u / r) := by
    have a := mul_le_mul_of_nonneg_left (ref.spatial _ (map hu)).2.2 rp.le
    have id : r * ((u / r) / 1152 - E * r) = (1 / 1152 : ℝ) * u - E * r^2 := by field_simp [rp.ne']
    exact id ▸ a
  have clos (u : ℝ) (hu : u ∈ I) : |m u - f u| ≤ mapTubeBudget U K * r^2 := by
    let q : Plane := (x u, m u)
    let s : Plane := (x u, f u)
    have xb : x u ∈ bridge U.δ w := outward_bridge w ⟨hu.1, hu.2.trans (by linarith only [δU, valid.1])⟩
    have eqm := paste_on_bridge ad.1 w xb hl
    have qr : ‖q‖ ≤ d := by
      have a := admitted_point_room ad.1 valid region w (Or.inr xb) hl
      rwa [eqm] at a
    have ss : s = innerPoint w r Y (u / r, L) := by
      unfold s x f innerPoint
      apply Prod.ext
      · dsimp only; field_simp [rp.ne']
      · rfl
    have sr := ref.room _ (map hu)
    rw [← ss] at sr
    have dc0 : 0 ≤ dc := by linarith only [norm_nonneg s, sr]
    have fastm := (admitted_map_fast box hΩ hn hj η0 B0 valid region da rp r1 ep lp
      small row wt ord ad (Or.inr xb) hl).2
    rw [eqm] at fastm
    have fastf := ref.fast _ (map hu)
    rw [scaledRates, scaledState_apply, rateRead_apply, chart_reading rp, ← ss] at fastf
    change F s / r^2 ∈ Icc (1 / 8 : ℝ) 3 at fastf
    have fs : |F s| ≤ 3 * r^2 := by
      have lo := (le_div_iff₀ (sq_pos_of_pos rp)).mp fastf.1
      rw [abs_of_nonneg (by linarith only [lo, sq_nonneg r] : 0 ≤ F s)]
      exact (div_le_iff₀ (sq_pos_of_pos rp)).mp fastf.2
    have e := (fast_slow_pair_secants box hj η0 ep lp (qr.trans da) (sr.trans (by linarith only [dca, dc0]))).1
    change |F q - F s + (m u - f u)| ≤ K * |x u - x u| + η * |m u - f u| at e
    rw [sub_self, abs_zero, mul_zero, zero_add] at e
    have b := abs_sub_le (m u - f u) (F s - F q) 0
    rw [sub_zero, sub_zero, show m u - f u - (F s - F q) = F q - F s + (m u - f u) by ring] at b
    have tri := abs_sub (F s) (F q)
    change |F q| ≤ _ at fastm
    unfold mapTubeBudget
    nlinarith only [b, e, tri, fs, fastm, mul_le_mul_of_nonneg_right η1 (abs_nonneg (m u - f u))]
  have md := admitted_cut_slice ad.1 valid valid.2.2.1.le δp δU w hl
  dsimp only
  intro u hu
  have e := slope_lower_from_tube rp r1 wide (by norm_num) E0 C0 valid.2.2.1.le
    (fun u hu => (md.1 u hu).1) fd lower md.2 clos u hu
  change u / 1152 - mapSlopeLossCross U Uc K Kf * r ≤ derivWithin m I u
  unfold mapSlopeLossCross
  dsimp [E] at e
  linarith only [e]

/-- Truncate a `PaperStoppedChain` on `Uc` at any smaller positive cutoff `δ ≤ Uc.δ`. -/
theorem actual_inner_prefix_cut {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ}
    {Uc : Uniform} {w : Wing} {M : Selection} {r h dc L δ : ℝ} {k : ℕ} {z : ℕ → ℝ}
    (_validc : Uc.valid) (δp : 0 < δ) (δle : δ ≤ Uc.δ) (rp : 0 < r) (_hp : 0 < h)
    (cap : 3 * (h * r) ≤ δ / (4 * r))
    (c : PaperStoppedChain T J Uc w dc r h L 0 M k z) :
    ∃ N ≤ k, 0 < N ∧ z N ∈ Icc (δ / (4 * r)) (δ / (2 * r)) ∧
      (∀ j < N, z j < δ / (4 * r)) ∧ ∀ j ≤ N, z j ∈ Icc 0 (δ / (2 * r)) := by
  have zp : 0 < δ / (4 * r) := div_pos δp (by positivity)
  have zero : z 0 = 0 := c.node0.trans (zero_div _)
  have reach : ∃ j, j ≤ k ∧ δ / (4 * r) ≤ z j := by
    refine ⟨k, le_rfl, ?_⟩
    have e := c.terminal.1
    apply le_trans _ e
    apply (le_div_iff₀ rp).mpr
    have id : δ / (4 * r) * r = δ / 4 := by field_simp [rp.ne']
    rw [id]; linarith only [δle, δp]
  classical
  let N := Nat.find reach
  have hN : N ≤ k ∧ δ / (4 * r) ≤ z N := Nat.find_spec reach
  have Np : 0 < N := by
    by_contra! h
    have e : N = 0 := Nat.eq_zero_of_le_zero h
    have d := hN.2
    rw [e, zero] at d
    linarith only [d, zp]
  have before (j : ℕ) (hj : j < N) : z j < δ / (4 * r) := by
    by_contra! h
    exact (Nat.find_min reach hj) ⟨hj.le.trans hN.1, h⟩
  have endpt : z N ≤ δ / (2 * r) := by
    obtain ⟨i, eq⟩ := Nat.exists_eq_succ_of_ne_zero Np.ne'
    have e := c.mesh i (by omega : i < k)
    have b := before i (by omega)
    have id : δ / (2 * r) = 2 * (δ / (4 * r)) := by ring
    rw [id, eq]
    linarith only [e.2, b, cap]
  refine ⟨N, hN.1, Np, ⟨hN.2, endpt⟩, before, ?_⟩
  intro j hj
  have lo := (c.nodes j (hj.trans hN.1)).1
  rcases lt_or_eq_of_le hj with lt | eq
  · exact ⟨lo, (before j lt).le.trans (by rw [show δ / (2 * r) = 2 * (δ / (4 * r)) by ring]; linarith only [zp])⟩
  · exact ⟨lo, eq ▸ endpt⟩

def mapTransportLossCross (U Uc : Uniform) (B K Kf : ℝ) : ℝ :=
  2 * B * K + 2 * mapSlopeLossCross U Uc K Kf

theorem map_loss_cross_nonneg (U Uc : Uniform) (valid : U.valid) (validc : Uc.valid)
    {B K Kf : ℝ} (B0 : 0 ≤ B) (K0 : 0 ≤ K) (Kf0 : 0 ≤ Kf) :
    0 ≤ mapTransportLossCross U Uc B K Kf := by
  unfold mapTransportLossCross mapSlopeLossCross mapTubeBudget admittedFastBudget
    responseLoss slowErrorBudget tubeBudget detuningWidth
  have := valid.2.2.1
  have := valid.2.2.2.2.1
  have := validc.2.2.2.2.1
  positivity

def mapShieldRatesCross (U Uc : Uniform) (B K Kf : ℝ) (valid : U.valid) (validc : Uc.valid)
    (B0 : 0 ≤ B) (K0 : 0 ≤ K) (Kf0 : 0 ≤ Kf) : Rates :=
  { lower := 1 / 8
    upper := 3
    decay := 1 / 4608
    loss := 2 * mapTransportLossCross U Uc B K Kf + 1
    lower_pos := by norm_num
    upper_pos := by norm_num
    decay_pos := by norm_num
    loss_nonneg := by have := map_loss_cross_nonneg U Uc valid validc B0 K0 Kf0; positivity }

def shieldDecayCross (U Uc : Uniform) : ℝ :=
  comparisonExponent * (commonCutoff U Uc / 4)^2

theorem shieldDecayCross_pos {U Uc : Uniform} (valid : U.valid) (validc : Uc.valid) :
    0 < shieldDecayCross U Uc := by
  unfold shieldDecayCross comparisonExponent
  have := commonCutoff_pos valid validc
  positivity

def mapShieldAmplitudeCross (U Uc : Uniform) (B K Kf d dc : ℝ) : ℝ :=
  (d + dc / 2) * Real.exp ((8 * (2 * mapTransportLossCross U Uc B K Kf + 1))^2 / (4 * comparisonExponent))

theorem mapShieldAmplitudeCross_nonneg {U Uc : Uniform} {B K Kf d dc : ℝ}
    (d0 : 0 ≤ d) (dc0 : 0 ≤ dc) :
    0 ≤ mapShieldAmplitudeCross U Uc B K Kf d dc := by
  unfold mapShieldAmplitudeCross
  have : 0 ≤ d + dc / 2 := by linarith only [d0, dc0]
  exact mul_nonneg this (Real.exp_pos _).le

set_option maxHeartbeats 1200000 in
/-- Cross-geometry Gaussian shielding for any mapOK selection on U,
compared against a ReferenceSlice and PaperStoppedChain on Uc at the
common section x = 0. Both continued stage branches are lifted into the
larger ball `ball 0 (max d dc)` before invoking `actual_map_vertical_secant`. -/
theorem admitted_map_shield_cross {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {T : Table n} {φ : ℝ → ℝ} {U Uc : Uniform} {w : Wing}
    {b K η B d dc r h L Kf : ℝ} {M M₀ : Selection} {Y : Plane → ℝ}
    (box : FieldBox Ω ρ G b K η) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (hJ : J ∈ G) (η0 : 0 ≤ η) (η1 : η ≤ 1 / 2)
    (B0 : 0 ≤ B) (tiny : B * η ≤ 1 / 128)
    (valid : U.valid) (validc : Uc.valid)
    (region : U.stageRegion = ball 0 d) (regionc : Uc.stageRegion = ball 0 dc)
    (dp : 0 < d) (da : d ≤ b) (dca : dc ≤ b)
    (rp : 0 < r) (r1 : r ≤ 1) (wide : 2 * r ≤ commonCutoff U Uc / 2) (Kf0 : 0 ≤ Kf)
    (ep : r^2 ≤ b) (lp : |r^2 * L| ≤ b)
    (small : AdmissionStepSmall U B K h) (row : A06.RowBound T.1 B)
    (inv : A06.RowBound (inverseTable T).1 B) (wt : ∑ i, |T.2.1 i| ≤ B) (ord : orderTwo T)
    (travelCut : h * B * K ≤ commonCutoff U Uc / 4)
    (loss : h * mapTransportLossCross U Uc B K Kf ≤ 1 / 2)
    (space : h * commonCutoff U Uc ≤ 1)
    (cap : 3 * (h * r) ≤ commonCutoff U Uc / (4 * r))
    (ad : mapOK U φ J T r h M) (hl : L ∈ Icc U.Llo U.Lhi)
    (ref : ReferenceSlice J Uc w b dc r L K Kf Y)
    (chain : ∃ k z, PaperStoppedChain T J Uc w dc r h L 0 M₀ k z) :
    |M.u w 0 L - M₀.u w 0 L| ≤
      mapShieldAmplitudeCross U Uc B K Kf d dc * Real.exp (-shieldDecayCross U Uc / r^2) := by
  let δ := commonCutoff U Uc
  have δp : 0 < δ := commonCutoff_pos valid validc
  have δU : δ ≤ U.δ := min_le_left ..
  have δUc : δ ≤ Uc.δ := min_le_right ..
  let H := h * r
  let D := mapTransportLossCross U Uc B K Kf
  let C := mapSlopeLossCross U Uc K Kf
  let σ := outward w
  let I := Icc 0 (δ / 2)
  let m := fun u => M.u w (σ * u) L
  let y := fun t => M₀.paste Uc.δ w (σ * (r * t)) L
  let e := fun t => m (r * t) - y t
  let A := mapShieldRatesCross U Uc B K Kf valid validc B0 (zero_le_one.trans box.bound_one) Kf0
  have hp := small.positive
  have Hp : 0 < H := mul_pos hp rp
  have H1 : H ≤ 1 := (mul_le_of_le_one_right hp.le r1).trans small.upper
  have K0 := zero_le_one.trans box.bound_one
  have C0 : 0 ≤ C := by
    unfold C mapSlopeLossCross mapTubeBudget admittedFastBudget responseLoss slowErrorBudget tubeBudget detuningWidth
    have := valid.2.2.1
    have := valid.2.2.2.2.1
    have := validc.2.2.2.2.1
    positivity
  have D0 := map_loss_cross_nonneg U Uc valid validc B0 K0 Kf0
  have DH : D * H ≤ 1 / 2 := by
    have q := mul_le_of_le_one_right (mul_nonneg hp.le D0) r1
    change h * D * r ≤ h * D at q
    dsimp [H]; linarith only [q, loss]
  have σsq : σ^2 = 1 := by cases w <;> norm_num [σ, outward]
  have slopes := admitted_map_slope_cross (w := w) box hΩ hn hJ η0 η1 B0 valid validc
    region da dca rp r1 wide Kf0 ep lp small row wt ord ad hl ref
  have md := admitted_cut_slice ad.1 valid valid.2.2.1.le δp δU w hl
  obtain ⟨k, z, chain⟩ := chain
  obtain ⟨N, Nk, Np, stop, first, nodes⟩ := actual_inner_prefix_cut validc δp δUc rp hp cap chain
  have zero : z 0 = 0 := chain.node0.trans (zero_div _)
  let q := fun j => 1 + H * z j / 2304 - D * H
  let W := fun j => (q j)⁻¹
  have phys (j : ℕ) (hj : j ≤ N) : r * z j ∈ I :=
    ⟨mul_nonneg rp.le (nodes j hj).1, by
      have b := (le_div_iff₀ (by positivity : 0 < 2 * r)).mp (nodes j hj).2
      linarith only [b]⟩
  have cell (j : ℕ) (hj : j < N) : q j * |e (z j)| ≤ |e (z (j + 1))| := by
    let t := z j
    let s := z (j + 1)
    let u := r * t
    let v₀ := r * s
    have ut : u ∈ Icc 0 (δ / 4) := ⟨(phys j hj.le).1, by
      have a := (lt_div_iff₀ (by positivity : 0 < 4 * r)).mp (first j hj)
      dsimp [u, t]; linarith only [a]⟩
    have v₀t : v₀ ∈ I := phys (j + 1) (by omega)
    have mesh := chain.mesh j (hj.trans_le Nk)
    have uv : u ≤ v₀ := by
      dsimp [u, v₀, t, s]
      nlinarith only [mul_le_mul_of_nonneg_left mesh.1 rp.le, mul_nonneg rp.le (by positivity : 0 ≤ H / 8)]
    obtain ⟨v, hv, br₁⟩ := admitted_outward_step_cut (w := w) box hΩ hn hJ η0 B0 valid region da rp r1 ep lp
      small row inv wt ord ad δp δU travelCut ut hl
    have hvI : v ∈ I := ⟨ut.1.trans hv.1, hv.2⟩
    have br₀ := (chain.return_branch j (hj.trans_le Nk) _).mpr rfl
    have bdir : -w.sign = σ := by cases w <;> norm_num [σ, outward, Wing.sign]
    rw [bdir] at br₀
    change branch (inverseTable (oriented T w)) (vector J (r^2) (r^2 * L)) Uc.stageRegion σ h
      (σ * u, y t) (σ * v₀, y s) at br₀
    let d_max := max d dc
    have d_max_le : d_max ≤ b := max_le da dca
    have br₁' : branch (inverseTable (oriented T w)) (vector J (r^2) (r^2 * L)) (ball 0 d_max) σ h
        (σ * u, m u) (σ * v, m v) :=
      branch_mono (ball_subset_ball (le_max_left d dc)) (region ▸ br₁)
    have br₀' : branch (inverseTable (oriented T w)) (vector J (r^2) (r^2 * L)) (ball 0 d_max) σ h
        (σ * u, y t) (σ * v₀, y s) :=
      branch_mono (ball_subset_ball (le_max_right d dc)) (regionc ▸ br₀)
    obtain ⟨ord', row', wt'⟩ := outward_table ord row inv wt w
    obtain ⟨hor, ver⟩ := actual_map_vertical_secant box hΩ hn hJ η0 B0 tiny d_max_le rp r1 ep lp
      (outward_abs w) small row' wt' ord'.2.1 br₁' br₀'
    change |σ * (σ * v - σ * v₀) + h * e t| ≤ h / 2 * |e t| at hor
    rw [show σ * (σ * v - σ * v₀) = σ^2 * (v - v₀) by ring, σsq, one_mul] at hor
    change |m v - y s - e t| ≤ 2 * B * K * h * r^2 * |e t| at ver
    obtain ⟨ξ, hξ, gap⟩ := closed_interval_secant (fun x hx => (md.1 x hx).1) v₀t hvI
    have ξI := (convex_Icc ..).ordConnected.uIcc_subset v₀t hvI hξ
    have uξ : u ≤ ξ := by
      rcases le_total v₀ v with h | h
      · rw [uIcc_of_le h] at hξ; exact uv.trans hξ.1
      · rw [uIcc_of_ge h] at hξ; exact hv.1.trans hξ.1
    have low : u / 1152 - C * r ≤ derivWithin m I ξ := by
      have a := slopes ξ ξI
      change ξ / 1152 - C * r ≤ _ at a
      linarith only [uξ, a]
    have b := common_output_gap_lower rp r1 hp ut.1 B0 K0 C0 hor ver low
    have ident : m v - y s - derivWithin m I ξ * (v - v₀) = e s := by
      change m v - m v₀ = derivWithin m I ξ * (v - v₀) at gap
      dsimp [e, v₀, s]; dsimp [s, v₀] at gap; linarith only [gap]
    rw [ident] at b
    change q j * |e t| ≤ |e s|
    dsimp [q, H, u, t, D, mapTransportLossCross, C] at b ⊢
    exact le_trans (le_of_eq (by ring)) b
  have damp (j : ℕ) (hj : j < N) : 0 < W j ∧ Real.log (W j) ≤ -A.decay * H * z (j + 1) + A.loss * H := by
    have space' : H * z j ≤ 1 := by
      have b := mul_le_mul_of_nonneg_left (phys j hj.le).2 hp.le
      dsimp [H]; nlinarith only [b, space]
    have d := reciprocal_factor_damping Hp H1 (nodes j hj.le).1 D0 DH space' (chain.mesh j (hj.trans_le Nk)).2
    exact ⟨d.2.1, d.2.2⟩
  have recurrence (j : ℕ) (hj : j < N) : |e (z j)| ≤ W j * |e (z (j + 1))| := by
    have qp : 0 < q j := by dsimp [q]; nlinarith only [DH, mul_nonneg Hp.le (nodes j hj.le).1]
    have b := (le_div_iff₀ qp).mpr (by linarith only [cell j hj] : |e (z j)| * q j ≤ |e (z (j + 1))|)
    exact b.trans_eq (by dsimp [W]; ring)
  have acc (j : ℕ) (hj : j ≤ N) : |e (z 0)| ≤ (∏ i ∈ Finset.range j, W i) * |e (z j)| := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ, mul_assoc]
      exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left (recurrence j (by omega))
        (Finset.prod_nonneg fun i hi => (damp i (by have := Finset.mem_range.mp hi; omega)).1.le))
  have terminal : |e (z N)| ≤ d + dc / 2 := by
    have hh := phys N le_rfl
    have xb : σ * (r * z N) ∈ bridge U.δ w := outward_bridge w ⟨hh.1, hh.2.trans (by linarith only [δU, valid.1])⟩
    have mroom := admitted_point_room ad.1 valid region w (Or.inr xb) hl
    rw [paste_on_bridge ad.1 w xb hl] at mroom
    have mv := (norm_snd_le ((σ * (r * z N), m (r * z N)) : Plane)).trans mroom
    have yv := (norm_snd_le (chainPoint M₀ Uc w r L (z N))).trans (chain.room N Nk)
    change |m (r * z N)| ≤ d at mv
    change |y (z N)| ≤ dc / 2 at yv
    exact (abs_sub ..).trans (by linarith only [mv, yv])
  have weights := gaussian_segment A (i := 0) (j := N) Hp (Nat.zero_le _) (nodes 0 (Nat.zero_le _)).1
    (z := z) (M := W) (fun j hj => by
      have m := chain.mesh j ((Finset.mem_Ico.mp hj).2.trans_le Nk)
      refine ⟨?_, m.2⟩
      change (1 / 8 : ℝ) * H ≤ _
      exact (show (1 / 8 : ℝ) * H = H / 8 by ring).symm ▸ m.1)
    (fun j hj => damp j (Finset.mem_Ico.mp hj).2)
  have prod : (∏ j ∈ Finset.range N, W j) ≤
      Real.exp ((8 * (2 * D + 1))^2 / (4 * comparisonExponent) - comparisonExponent * (z N)^2) := by
    have b := weights.2
    rw [zero] at b
    have ex : A.exponent = comparisonExponent := by
      norm_num [A, mapShieldRatesCross, Rates.exponent, comparisonExponent]
    unfold Rates.envelope at b
    rw [ex] at b
    have lift : A.loss / A.lower = 8 * (2 * D + 1) := by dsimp [A, mapShieldRatesCross, D]; ring
    rw [lift, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, Nat.Ico_zero_eq_range] at b
    exact b
  have stop' : shieldDecayCross U Uc / r^2 ≤ comparisonExponent * (z N)^2 := by
    have lo := nodes N le_rfl
    have δp' : 0 < δ / (4 * r) := div_pos δp (by positivity)
    have b := mul_le_mul stop.1 stop.1 δp'.le lo.1
    calc
      _ = comparisonExponent * (δ / (4 * r))^2 := by unfold shieldDecayCross δ; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [b]) (by norm_num [comparisonExponent])
  have at0 : e (z 0) = M.u w 0 L - M₀.u w 0 L := by
    rw [zero]
    dsimp [e, m, y]
    rw [mul_zero, mul_zero]
    unfold Selection.paste
    have not : (0 : ℝ) ∉ collar Uc.δ w := by
      intro h
      cases w
      · have a : (0 : ℝ) ≤ -Uc.δ / 2 := h.2
        linarith only [a, validc.1]
      · have a : Uc.δ / 2 ≤ (0 : ℝ) := h.1
        linarith only [a, validc.1]
    rw [ite_eq_right not]
  rw [← at0]
  calc
    _ ≤ (∏ j ∈ Finset.range N, W j) * |e (z N)| := acc N le_rfl
    _ ≤ Real.exp ((8 * (2 * D + 1))^2 / (4 * comparisonExponent) - comparisonExponent * (z N)^2) * (d + dc / 2) :=
      mul_le_mul prod terminal (abs_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp ((8 * (2 * D + 1))^2 / (4 * comparisonExponent) - shieldDecayCross U Uc / r^2) * (d + dc / 2) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [stop']))
        (by linarith only [dp, (norm_nonneg (chainPoint M₀ Uc w r L (z N))).trans (chain.room N Nk)])
    _ = _ := by
      unfold mapShieldAmplitudeCross; dsimp [D]; rw [sub_eq_add_neg, Real.exp_add]; rw [← neg_div]; ring

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
