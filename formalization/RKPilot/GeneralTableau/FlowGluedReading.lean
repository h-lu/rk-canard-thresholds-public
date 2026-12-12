module
public import ActualGluedWingReadback
public import RKPilot.GeneralTableau.FlowStepLimit

/-! The quantities used for the zero-step limit are evaluations and
within-domain derivatives of the actual pasted selections. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open ActualGluedWingReadback
open scoped Topology ContDiff
noncomputable section

def innerDomain (U : Uniform) (r : ℝ) : Set Plane :=
  Icc 0 (U.δ/(2*r)) ×ˢ Icc U.Llo U.Lhi

def innerHeight (M : Selection) (U : Uniform) (w : Wing) (r : ℝ) (p : Plane) : ℝ :=
  M.paste U.δ w (outward w*(r*p.1)) p.2

def innerPoint (w : Wing) (r : ℝ) (Y : Plane → ℝ) (p : Plane) : Plane :=
  (outward w*(r*p.1),Y p)

def centeredHeight {ρ : Radii} (J : Data ρ) (φ : ℝ → ℝ) (w : Wing) (r : ℝ)
    (Y : Plane → ℝ) (p : Plane) : ℝ :=
  let x := outward w*(r*p.1)
  (Y p-φ x)/r^2-continuedReference J φ x p.2

theorem innerDomain_convex (U : Uniform) (r : ℝ) : Convex ℝ (innerDomain U r) :=
  (convex_Icc ..).prod (convex_Icc ..)

theorem innerDomain_unique {U : Uniform} (valid : U.valid) {r : ℝ} (rp : 0 < r) :
    UniqueDiffOn ℝ (innerDomain U r) :=
  (uniqueDiffOn_Icc (div_pos valid.1 (by positivity))).prod (uniqueDiffOn_Icc valid.2.1)

theorem innerDomain_compact (U : Uniform) (r : ℝ) : IsCompact (innerDomain U r) :=
  isCompact_Icc.prod isCompact_Icc

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
  {d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ : ℝ} {S : Wing → Plane → ℝ} {e : Wing → Plane ≃ₜ Plane}
  {a : Wing → ℝ → ℝ} {N : Wing → ℝ → ℕ} {y : Wing → ℝ → ℝ}

theorem innerHeight_glued (w : Wing) :
    innerHeight (gluedSelection T J φ U d r h S a N) U w r =
      fun p => gluedHeight T J φ U w d r h (S w) (a w) (N w) (r*p.1,p.2) := by
  funext p
  unfold innerHeight
  rw [gluedSelection_paste,show outward w*(outward w*(r*p.1)) = r*p.1 by cases w <;> simp [outward]]

theorem innerHeight_regular (w : Wing)
    (g : GluedWing T J φ U w d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ (S w) (e w) (a w) (N w) (y w))
    (valid : U.valid) (rp : 0 < r) :
    ContDiffOn ℝ 2 (innerHeight (gluedSelection T J φ U d r h S a N) U w r) (innerDomain U r) := by
  rw [innerHeight_glued]
  apply ContDiffOn.comp g.regular
    (show ContDiffOn ℝ 2 (fun p : Plane => (r*p.1,p.2)) (innerDomain U r) by fun_prop)
  intro p hp
  refine ⟨⟨mul_nonneg rp.le hp.1.1,?_⟩,hp.2⟩
  nlinarith only [(le_div_iff₀ (by positivity : 0 < 2*r)).mp hp.1.2,valid.1]

theorem centeredHeight_hessian (w : Wing)
    (g : GluedWing T J φ U w d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ (S w) (e w) (a w) (N w) (y w))
    (valid : U.valid) (rp : 0 < r) :
    let W := centeredHeight J φ w r (innerHeight (gluedSelection T J φ U d r h S a N) U w r)
    let D := innerDomain U r
    ContDiffOn ℝ 2 W D ∧ ∀ p ∈ D,
      ‖iteratedFDerivWithin ℝ 2 W D p‖ ≤ Bᵥ*r+KΓ*r^2+Bₗₗ*r+2*(Bₘ*r) := by
  let D := innerDomain U r
  let D' := Icc 0 (U.δ/r) ×ˢ Icc U.Llo U.Lhi
  let W := centeredHeight J φ w r (innerHeight (gluedSelection T J φ U d r h S a N) U w r)
  have eq : W = fun p : Plane => innerExcess J φ w r (gluedHeight T J φ U w d r h (S w) (a w) (N w)) p.1 p.2 := by
    unfold W centeredHeight
    rw [innerHeight_glued]
    rfl
  have inc : D ⊆ D' := by
    intro p hp
    refine ⟨⟨hp.1.1,(le_div_iff₀ rp).mpr ?_⟩,hp.2⟩
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*r)).mp hp.1.2,valid.1]
  have reg (p : Plane) (hp : p ∈ D) : ContDiffWithinAt ℝ 2 W D' p := by
    rw [eq]; exact (g.centered p.2 hp.2 p.1 hp.1).1
  have uni := innerDomain_unique valid rp
  have uni' : UniqueDiffOn ℝ D' := (uniqueDiffOn_Icc (div_pos valid.1 rp)).prod (uniqueDiffOn_Icc valid.2.1)
  change ContDiffOn ℝ 2 W D ∧ _
  refine ⟨fun p hp => (reg p hp).mono inc,fun p hp => ?_⟩
  rw [restrict_hessian inc uni uni' reg hp,eq]
  exact (g.centered p.2 hp.2 p.1 hp.1).2.2.2.2.2

/-- The first outward edge is from the actual first stopped chain. Its
endpoint, and the height at its source, are values of the same pasted
height, including at the section and at a phase seam. -/
theorem outward_edge {M : Selection} (w : Wing) (rp : 0 < r)
    (chains : ∀ L ∈ Icc U.Llo U.Lhi, ∀ u ∈ Icc 0 (U.δ/2),
      ∃ k z, PaperStoppedChain T J U w d r h L u M k z)
    {p : Plane} (hp : p ∈ innerDomain U r) :
    let Y := innerHeight M U w r
    ‖innerPoint w r Y p‖ ≤ d/2 ∧
    ∃ z', z'-p.1 ∈ Icc (h*r/8) (3*(h*r)) ∧
      branch (inverseTable (oriented T w)) (vector J (r^2) (r^2*p.2)) U.stageRegion (outward w) h
        (innerPoint w r Y p) (innerPoint w r Y (z',p.2)) := by
  have ur : r*p.1 ∈ Icc 0 (U.δ/2) :=
    ⟨mul_nonneg rp.le hp.1.1,by nlinarith only [(le_div_iff₀ (by positivity : 0 < 2*r)).mp hp.1.2]⟩
  obtain ⟨k,z,c⟩ := chains p.2 hp.2 (r*p.1) ur
  have at0 : z 0 = p.1 := c.node0.trans (by field_simp)
  have kpos := c.positive
  have bd := c.room 0 (Nat.zero_le _)
  rw [at0] at bd
  have br := (c.return_branch 0 kpos _).mpr rfl
  rw [at0,show -w.sign = outward w by cases w <;> simp [Wing.sign,outward]] at br
  have ms := c.mesh 0 kpos
  rw [at0] at ms
  exact ⟨bd,z 1,ms,br⟩

theorem section_detuning_column (w : Wing)
    (g : GluedWing T J φ U w d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ (S w) (e w) (a w) (N w) (y w))
    (valid : U.valid) (rp : 0 < r) {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) :
    fderivWithin ℝ (innerHeight (gluedSelection T J φ U d r h S a N) U w r)
      (innerDomain U r) (0,L) (0,1) = derivWithin (y w) (Icc U.Llo U.Lhi) L := by
  let D := innerDomain U r
  let I := Icc U.Llo U.Lhi
  let Y := innerHeight (gluedSelection T J φ U d r h S a N) U w r
  have hp : (0,L) ∈ D := ⟨⟨le_rfl,(div_pos valid.1 (by positivity)).le⟩,hl⟩
  have line : HasDerivAt (fun l : ℝ => ((0,l):Plane)) (0,1) L :=
    (hasDerivAt_const L (0:ℝ)).prodMk (hasDerivAt_id' L)
  have der := (((innerHeight_regular w g valid rp) _ hp).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have col := der.comp_hasDerivWithinAt L line.hasDerivWithinAt
    (show MapsTo (fun l : ℝ => ((0,l):Plane)) I D from fun l h =>
      ⟨⟨le_rfl,(div_pos valid.1 (by positivity)).le⟩,h⟩)
  have same : EqOn (fun l => Y (0,l)) (y w) I := by
    intro l hl
    unfold Y
    rw [innerHeight_glued]
    simp only [mul_zero]
    exact g.section_eq l hl
  exact (col.derivWithin (uniqueDiffOn_Icc valid.2.1 L hl)).symm.trans
    (derivWithin_congr same (same hl))

end
end RKPilot.SmallStep.CompactFold.FlowLimit
