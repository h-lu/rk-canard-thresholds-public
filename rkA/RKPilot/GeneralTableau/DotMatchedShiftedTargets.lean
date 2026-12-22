module
public import RKPilot.GeneralTableau.DotMatchedShiftedDrift

/-! Uniform estimates in the scaled target coordinates, through the full last image. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning AdmissionJets ActualDetuningReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ}
  {U : Uniform} {w : Wing} {d r h A E M W C K Q B : ℝ}
  {S : Plane→ℝ} {e : Plane≃ₜ Plane} {a : ℝ→ℝ} {N : ℝ→ℕ} {y : ℝ→ℝ}

structure ShiftedTargets (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (d r h D : ℝ) (S : Plane → ℝ) (a : ℝ → ℝ) (N : ℝ → ℕ) : Prop where
  drift : ∀ L ∈ Icc U.Llo U.Lhi, ∀ i ≤ N L, ∀ t ∈ Icc (3*U.δ/4) (a L),
    let p := point T J φ w d r h S i (t,L)
    let q := point T J φ w d r h S (i+1) (t,L)
    OverlapOrbit.radius w p - OverlapOrbit.radius w q ∈ Icc (h*r^2/8) (9/4*(h*r^2))
  regular : ∀ L ∈ Icc U.Llo U.Lhi, ∀ i ≤ N L+1, ∀ t ∈ Icc (3*U.δ/4) (a L),
    ContDiffAt ℝ 2 (phaseImage T J φ w d r h S i) (t,L)
  jets : ∀ L ∈ Icc U.Llo U.Lhi, ∀ t ∈ Icc (3*U.δ/4) (a L), ∀ i ≤ N L+1,
    let q := scaledPhase T J φ w d r h S i
    ∃ c : TargetChart q (t,L), ContDiffAt ℝ 7 c.phase (target q (t,L)) ∧
      ContDiffAt ℝ 7 c.height (target q (t,L)) ∧
        ∀ k ≤ 7, ‖iteratedFDeriv ℝ k c.height (target q (t,L))‖ ≤ D

private theorem physical_phase_regular {i : ℕ} {b : Plane} (rp : 0 < r)
    (curve : ContDiffAt ℝ 2 φ (point T J φ w d r h S i b).1)
    (reg : ContDiffAt ℝ 7 (scaledPhase T J φ w d r h S i) b) :
    ContDiffAt ℝ 2 (phaseImage T J φ w d r h S i) b := by
  let q := scaledPhase T J φ w d r h S i
  let X := fun v => r*(q v).1
  have x (v) : X v = OverlapOrbit.radius w (point T J φ w d r h S i v) :=
    mul_div_cancel₀ _ rp.ne'
  have back (v) : outward w*X v = (point T J φ w d r h S i v).1 := by
    rw [x,signed_distance]
  have smooth : ContDiffAt ℝ 2 q b := reg.of_le (by decide)
  have fast : ContDiffAt ℝ 2 X b := contDiffAt_const.mul smooth.fst
  have id : phaseImage T J φ w d r h S i =
      fun v => (X v,φ (outward w*X v)+r^2*(q v).2) := by
    funext v
    refine Prod.ext (x v).symm ?_
    let p := point T J φ w d r h S i v
    change p.2 = φ (outward w*X v)+r^2*((p.2-φ p.1)/r^2)
    rw [show outward w*X v = p.1 from back v,mul_div_cancel₀ _ (pow_ne_zero 2 rp.ne')]
    ring
  rw [id]
  rw [← back] at curve
  exact fast.prodMk ((curve.comp b (contDiffAt_const.mul fast)).add (contDiffAt_const.mul smooth.snd))

theorem uniform_shifted_targets (valid : U.valid) (a1 : 1 ≤ A) (e1 : 1 ≤ E) (mp : 0 < M)
    (w1 : 1 ≤ W) (cp : 0 < C) (kp : 0 < K) (q1 : 1 ≤ Q) (bp : 0 < B) :
    ∃ H > (0:ℝ), ∃ D ≥ (1:ℝ), ∀ {ρ : Radii} {n : ℕ} {J : Data ρ} {T : Table n}
      {φ : ℝ → ℝ} {w : Wing} {d r h : ℝ} {S e a N y},
      ShiftedSeed T J φ U w d r h A E M C K Q B S e a N y →
      U.δ ≤ 1 → 0 < r → 0 < h → r ≤ 1 → h ≤ 1/6 → r ≤ U.δ/8 → 18*E*h ≤ 1/4 → E*r^2 ≤ 1/32 →
      M*(1+W)+1 ≤ A → (∀ l ∈ Icc U.Llo U.Lhi, |l| ≤ W) →
      (∀ x, |x| < 2*U.δ → ContDiffAt ℝ 2 φ x) → h ≤ H →
      ShiftedTargets T J φ U w d r h D S a N := by
  let E₁ := bridgeNormalBudget E M W K Q
  let D₁ := bridgeFirstBudget A E M W C K Q B (U.Lhi-U.Llo)
  have D10 : 0≤D₁ := by
    have wd := sub_pos.mpr valid.2.1
    unfold D₁ bridgeFirstBudget inwardJetBudget detuningCost projectionConstant
    positivity
  have E11 : 1≤E₁ := q1.trans (le_max_left ..)
  obtain ⟨H₁,H₁p,D,D1,transport⟩ := uniform_inward_path_jets E11 bp.le D10 7 le_rfl
  refine ⟨H₁,H₁p,max D (A+E),D1.trans (le_max_left ..),?_⟩
  intro ρ n J T φ w d r h S e a N y g δ1 rp hp r1 h6 rδ small νcap cap width curve hh
  have Hcell : h*r ∈ Ioc 0 H₁ := ⟨mul_pos hp rp,(mul_le_of_le_one_right hp.le r1).trans hh⟩
  refine ⟨fun _ hl _ hi _ ht => g.drift valid δ1 rp hp (zero_le_one.trans e1) mp.le νcap
    (by linarith only [small]) cap width hl hi ht,?_,?_⟩
  · intro L hl i hi t ht
    have reg := g.phase_high_regular valid rp hp mp.le cap width hl ht i hi
    apply physical_phase_regular rp _ reg
    cases i with
    | zero =>
      apply curve
      have loc := (g.launch L hl).2
      change |outward w*t| < 2*U.δ
      rw [abs_mul,show |outward w| = 1 by cases w <;> norm_num [outward],one_mul,
        abs_of_nonneg (by linarith only [ht.1,valid.1] : 0 ≤ t)]
      linarith only [ht.2,loc,valid.1]
    | succ i => exact (g.domain L hl i (by omega) t ht).target_curve
  intro L hl t ht i hi
  obtain ⟨s,charts,value,path⟩ := g.phase_jet_path valid δ1 rp hp r1
    h6 rδ e1 a1 mp.le (zero_le_one.trans w1) cp.le kp.le q1 small cap width hl ht
  let q := scaledPhase T J φ w d r h S
  let p := fun i => target (q i) (t,L)
  have jets := transport (h*r) Hcell _ _ _ s (N L+1) path
  obtain ⟨c,eq,cr⟩ := charts i hi
  have reg := g.phase_high_regular valid rp hp mp.le cap width hl ht i hi
  refine ⟨c,cr,target_height_c7 c reg cr,?_⟩
  intro k hk
  rw [← eq]
  by_cases z : k=0
  · rw [z,norm_iteratedFDeriv_zero]
    exact (value i hi).trans (le_max_right ..)
  · exact (jets i hi k (by omega) hk).trans (le_max_left ..)

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
