module
public import ActualDetuningReadback
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.BaseStage
import all RKPilot.GeneralTableau.OverlapOrbit

/-! Dependence of the actual continued RK images on launch abscissa and detuning. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Metric Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)} {T : Table n} {J : Data ρ}
  {φ : ℝ → ℝ} {U : Uniform} {w : Wing} {d r h L ℓ : ℝ} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}

/-- The input is a physical point and a free detuning. -/
def physicalStep (T : Table n) (J : Data ρ) (w : Wing) (d ν h : ℝ) (b : Plane × ℝ) : Plane :=
  advance T J d ν h b.2 w b.1

def BranchRegular (T : Table n) (J : Data ρ) (U : Uniform) (w : Wing) (d ν h L : ℝ) : Prop :=
  ∀ p y, branch (oriented T w) (vector J ν (ν*L)) U.stageRegion w.sign h p y →
    physicalStep T J w d ν h (p,L) = y ∧ ContDiffAt ℝ ω (physicalStep T J w d ν h) (p,L)

/-- A continued branch supplies its stage rows strictly inside the ball. Their
parameterized implicit solve identifies the actual selector on a neighbourhood. -/
theorem branch_regular {a K ν B : ℝ}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (box : FieldBox Ω ρ G a K (1/128)) (hJ : J ∈ G)
    (reg : ∀ z, ‖z‖ ≤ a → ContDiffAt ℝ ω (physicalRates J) z)
    (region : U.stageRegion = ball 0 d) (dp : 0 < d) (da : d ≤ a)
    (hν : ν ∈ Icc 0 1) (νa : ν ≤ a) (la : |ν*L| < a) (hh : 0 ≤ h)
    (row : A06.RowBound (oriented T w).1 B) (small : |w.sign*h| *B*K ≤ 1/2) :
    BranchRegular T J U w d ν h L := by
  intro p y br
  obtain ⟨s,_,_,path,out⟩ := br
  obtain ⟨rows,inside,_⟩ := path h ⟨hh,le_rfl⟩
  have ds : ‖s h‖ < d := (pi_norm_lt_iff dp).mpr fun j =>
    mem_ball_zero_iff.mp (region ▸ inside j)
  let q : (Plane × ℝ) → Plane := Prod.fst
  let V := fun b : (Plane × ℝ) × Plane => vector J ν (ν*b.1.2) b.2
  let z := (p,L)
  let k := fun b : Plane × ℝ => boxStages (oriented T w) (fun v => V (b,v)) d (w.sign*h) (q b)
  have kp := zero_le_one.trans box.bound_one
  have lip : ∀ᶠ b : Plane × ℝ in 𝓝 z, ∀ v u, ‖v‖ ≤ d → ‖u‖ ≤ d →
      ‖V (b,v)-V (b,u)‖ ≤ K*‖v-u‖ := by
    have openL : ∀ᶠ b : Plane × ℝ in 𝓝 z, |ν*b.2| < a :=
      (show Continuous (fun b : Plane × ℝ => |ν*b.2|) by fun_prop).continuousAt.eventually_lt continuousAt_const la
    filter_upwards [openL] with b hb v u hv hu
    exact (field_slice hΩ hn box (by norm_num) hJ hν νa hb.le).lip _ _ (hv.trans da) (hu.trans da)
  have joint {v : Plane} (hv : ‖v‖ ≤ d) : ContDiffAt ℝ ω V (z,v) :=
    (slowScale ν).contDiff.contDiffAt.comp (z,v)
      ((reg (v,(ν,ν*L)) (norm_prod_le_iff.mpr ⟨hv.trans da,
        norm_prod_le_iff.mpr ⟨(abs_of_nonneg hν.1).trans_le νa,la.le⟩⟩)).comp
        (f := fun b : (Plane × ℝ) × Plane => (b.2,(ν,ν*b.1.2))) (z,v) (by fun_prop))
  have uniq (u) (hu : ‖u‖ < d)
      (ru : Stages (oriented T w).1 (vector J ν (ν*L)) (w.sign*h) p u) : u = s h := by
    have b := update_contraction (p := (w.sign*h,p)) kp row lip.self_of_nhds small hu.le ds.le
    let update := stageUpdate (oriented T w).1 (vector J ν (ν*L)) (w.sign*h,p)
    change ‖update u-update (s h)‖ ≤ _ at b
    rw [show update u = u from (funext ru).symm,
      show update (s h) = s h from (funext rows).symm] at b
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [b]))
  have sel : k z = s h := boxStages_eq ds rows uniq
  obtain ⟨sr,_⟩ := parameter_stage_germ (q := q) (V := V) ds rows contDiffAt_fst
    (fun j => joint ((norm_le_pi_norm _ j).trans ds.le)) kp row small lip
  have sk : ContDiffAt ℝ ω k z := sr
  refine ⟨?_,?_⟩
  · change stepOutput _ _ _ p (k z) = _
    rw [sel,out]
  · exact contDiffAt_fst.add ((ContDiffAt.sum fun j _ =>
      ((joint ((norm_le_pi_norm (k z) j).trans (sel ▸ ds.le))).comp z
        (contDiffAt_id.prodMk (contDiffAt_pi.mp sk j))).const_smul ((oriented T w).2.1 j)).const_smul (w.sign*h))

abbrev point (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (w : Wing) (d r h : ℝ)
    (S : Plane → ℝ) (i : ℕ) (b : Plane) := arcPoint T J φ w d r h b.2 S i b.1

theorem point_succ (i : ℕ) (b : Plane) :
    point T J φ w d r h S (i+1) b =
      physicalStep T J w d (r^2) h (point T J φ w d r h S i b,b.2) := by
  unfold point arcPoint orbit physicalStep
  rw [Function.iterate_succ_apply']

theorem launch_regular {t : ℝ} (c : CollarChoice T J φ U w d r h ℓ S e)
    (curve : ContDiffAt ℝ 2 φ (outward w*t)) :
    ContDiffAt ℝ 2 (point T J φ w d r h S 0) (t,L) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,sel⟩ := c
  have x : ContDiffAt ℝ 2 (fun b : Plane => outward w*b.1) (t,L) := by fun_prop
  exact x.prodMk ((curve.comp (t,L) x).add
    (contDiffAt_const.mul (sel.smooth.contDiffAt.comp (t,L) (x.prodMk contDiffAt_snd))))

/-- All finite prefixes, including the edge whose target is on or beyond
the section. The detuning column here keeps the launch phase fixed. -/
theorem point_regular {t : ℝ} {k : ℕ} (stage : BranchRegular T J U w d (r^2) h L)
    (c : CollarChoice T J φ U w d r h ℓ S e) (curve : ContDiffAt ℝ 2 φ (outward w*t))
    (edges : ∀ i < k, branch (oriented T w) (vector J (r^2) (r^2*L)) U.stageRegion w.sign h
      (point T J φ w d r h S i (t,L)) (point T J φ w d r h S (i+1) (t,L))) :
    ContDiffAt ℝ 2 (point T J φ w d r h S k) (t,L) := by
  induction k with
  | zero => exact launch_regular c curve
  | succ k ih =>
    have prev := ih fun i hi => edges i (by omega)
    have current := (stage _ _ (edges k (by omega))).2.of_le (show (2 : ℕ∞ω) ≤ ω by simp)
    simpa only [Function.comp_def,funext (point_succ (T := T) (J := J) (φ := φ) (w := w) (d := d) (r := r) (h := h) (S := S) k)]
      using current.comp (t,L) (prev.prodMk contDiffAt_snd)

open ActualDetuningReadback in
theorem image_regular {t a C : ℝ} {N i : ℕ} (stage : BranchRegular T J U w d (r^2) h L)
    (c : CollarChoice T J φ U w d r h ℓ S e) (curve : ContDiffAt ℝ 2 φ (outward w*t))
    (arc : SectionArc T J φ U w d r h L C S a N) (hi : i ≤ N+1) (ht : t ∈ Icc (3*U.δ/4) a) :
    ContDiffAt ℝ 2 (phaseImage T J φ w d r h S i) (t,L) := by
  have reg := point_regular stage c curve (k := i) fun j hj => (arc.edge j (by omega) t ht _).mpr rfl
  exact (contDiffAt_const.mul reg.fst).prodMk reg.snd

/-- Full launch-phase response of the actual stage iterate. -/
theorem launch_column_step {b : Plane} {i : ℕ}
    (reg : DifferentiableAt ℝ (point T J φ w d r h S i) b)
    (stage : DifferentiableAt ℝ (physicalStep T J w d (r^2) h) (point T J φ w d r h S i b,b.2)) :
    let p := point T J φ w d r h S
    fderiv ℝ (p (i+1)) b (0,1) =
      fderiv ℝ (physicalStep T J w d (r^2) h) (p i b,b.2) (fderiv ℝ (p i) b (0,1),1) := by
  exact congrArg (fun A : Plane →L[ℝ] Plane => A (0,1)) <|
    ((stage.hasFDerivAt.comp b (reg.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall (point_succ i))).fderiv

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
