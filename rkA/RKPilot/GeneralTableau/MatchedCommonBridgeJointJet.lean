module
public import RKPilot.GeneralTableau.MatchedCommonExteriorRegularity
public import RKPilot.GeneralTableau.BridgeDetuningSeam
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeAdmission
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.BaseStage
import all RKPilot.GeneralTableau.OverlapOrbit

/-! Joint phase and fixed-target regularity on the literal
retained physical stages. The launch graph is the existing
completed fixed graph, not a separate CollarChoice. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

variable {n : ℕ} {ρ : Radii} {T : Table n} {φ : ℝ→ℝ} {U : Uniform}
  {w : Wing} {d r h L : ℝ} {S : Plane→ℝ}

set_option maxHeartbeats 2500000 in
theorem canonical_branch_joint_regular {ν B K W : ℝ}
    (region : U.stageRegion=ball 0 d) (dp : 0<d) (K1 : 1≤K)
    (la : |L|<W) (hh : 0≤h)
    (row : A06.RowBound (oriented T w).1 B) (small : |w.sign*h| *B*K≤1/2)
    (pl : ∀ l, |l|≤W → ∀ p q : Plane, ‖p‖≤d → ‖q‖≤d →
      ‖vector (canonicalDatum ρ) ν (ν*l) p-vector (canonicalDatum ρ) ν (ν*l) q‖≤K*‖p-q‖) :
    BranchRegular T (canonicalDatum ρ) U w d ν h L := by
  intro p y br
  obtain ⟨s,_,_,path,out⟩ := br
  obtain ⟨rows,inside,_⟩ := path h ⟨hh,le_rfl⟩
  have ds : ‖s h‖ < d := (pi_norm_lt_iff dp).mpr fun j =>
    mem_ball_zero_iff.mp (region ▸ inside j)
  let q : (Plane × ℝ) → Plane := Prod.fst
  let V := fun b : (Plane × ℝ) × Plane => vector (canonicalDatum ρ) ν (ν*b.1.2) b.2
  let z := (p,L)
  let k := fun b : Plane × ℝ => boxStages (oriented T w) (fun v => V (b,v)) d (w.sign*h) (q b)
  have kp := zero_le_one.trans K1
  have lip : ∀ᶠ b : Plane × ℝ in 𝓝 z, ∀ v u, ‖v‖ ≤ d → ‖u‖ ≤ d →
      ‖V (b,v)-V (b,u)‖ ≤ K*‖v-u‖ := by
    have openL : ∀ᶠ b : Plane × ℝ in 𝓝 z, |b.2| < W :=
      (show Continuous (fun b : Plane × ℝ => |b.2|) by fun_prop).continuousAt.eventually_lt continuousAt_const la
    filter_upwards [openL] with b hb v u hv hu
    exact pl b.2 hb.le v u hv hu
  have joint {v : Plane} (_hv : ‖v‖≤d) : ContDiffAt ℝ ω V (z,v) := by
    have poly : V=(fun b : (Plane×ℝ)×Plane=>(b.2.1^2-b.2.2,ν*(b.2.1-ν*b.1.2))) := by
      funext b; exact canonical_vector _ _ _
    rw [poly]
    fun_prop
  have uniq (u) (hu : ‖u‖ < d)
      (ru : Stages (oriented T w).1 (vector (canonicalDatum ρ) ν (ν*L)) (w.sign*h) p u) : u = s h := by
    have b := update_contraction (p := (w.sign*h,p)) kp row lip.self_of_nhds small hu.le ds.le
    let update := stageUpdate (oriented T w).1 (vector (canonicalDatum ρ) ν (ν*L)) (w.sign*h,p)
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

/-- The full joint C² of every retained phase image, including the
last edge. The physical selector is the continued original branch. -/
theorem same_completed_phase_joint_regular {a K C Csection : ℝ} {N i : ℕ} {t : ℝ}
    {P : State→State} {σ : Plane→Plane}
    (stage : BranchRegular T (canonicalDatum ρ) U w d (r^2) h L)
    (sr : ContDiff ℝ 2 S) (curve : ContDiffAt ℝ 2 φ (outward w*t))
    (g : SameCompletedArc (ρ:=ρ) T φ U w d r h K C Csection L P S σ a N)
    (hi : i≤N+1) (ht : t∈Icc (3*U.δ/4) a) :
    ContDiffAt ℝ 2 (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L) := by
  let J := canonicalDatum ρ
  have reg (k : ℕ) (hk : k≤N+1) : ContDiffAt ℝ 2 (point T J φ w d r h S k) (t,L) := by
    induction k with
    | zero =>
      have x : ContDiffAt ℝ 2 (fun b : Plane=>outward w*b.1) (t,L) := by fun_prop
      exact x.prodMk ((curve.comp (t,L) x).add
        (contDiffAt_const.mul (sr.contDiffAt.comp (t,L) (x.prodMk contDiffAt_snd))))
    | succ k ih =>
      have prev := ih (by omega)
      have edge := (g.arc.edge k (by omega) t ht _).mpr rfl
      have current := (stage _ _ edge).2.of_le (show (2:ℕ∞ω)≤ω by simp)
      simpa only [Function.comp_def,funext (point_succ (T:=T) (J:=J) (φ:=φ) (w:=w) (d:=d) (r:=r) (h:=h) (S:=S) k)]
        using current.comp (t,L) (prev.prodMk contDiffAt_snd)
  exact (contDiffAt_const.mul (reg i hi).fst).prodMk (reg i hi).snd

/-- Read the actual fixed-target C² germ at every retained point,
also at phase endpoints. No interval choice varies in this local
implicit solve. -/
theorem same_completed_target_joint_chart {a K C Csection : ℝ} {N i : ℕ} {t : ℝ}
    {P : State→State} {σ : Plane→Plane}
    (stage : BranchRegular T (canonicalDatum ρ) U w d (r^2) h L)
    (sr : ContDiff ℝ 2 S) (curve : ContDiffAt ℝ 2 φ (outward w*t))
    (g : SameCompletedArc (ρ:=ρ) T φ U w d r h K C Csection L P S σ a N)
    (hi : i≤N+1) (ht : t∈Icc (3*U.δ/4) a) :
    Nonempty (TargetChart (phaseImage T (canonicalDatum ρ) φ w d r h S i) (t,L)) := by
  have reg := same_completed_phase_joint_regular stage sr curve g hi ht
  exact target_chart reg (projection_positive g.arc hi ht reg)

/-- Adjacent phase copies agree as full two-variable germs, by
the literal completed graph identity inside the open RK core.
There is no need to extend the closed detuning interval's
pointwise stack choices N(L) to a smooth choice. -/
theorem same_completed_seam_germ {a m : ℝ} {i : ℕ} {P : State→State}
    (rp : 0<r) (buf : CompletionBuffer U w m)
    (ha : base w L a∈buf.core)
    (agree : ∀ z∈buf.core, P (z,S z)=originalMap T (canonicalDatum ρ) φ w d (r^2) h (z,S z))
    (fixed : ∀ z, (P (z,S z)).2=S (P (z,S z)).1)
    (frozen : ∀ z,(numericalGraphBase P S z).2=z.2) :
    ∀ᶠ b : Plane in 𝓝 (a,L), point T (canonicalDatum ρ) φ w d r h S (i+1) b =
      point T (canonicalDatum ρ) φ w d r h S i (completedInwardRadius P S w b.2 b.1,b.2) := by
  have c : Continuous (fun b : Plane=>base w b.2 b.1) := by unfold base; fun_prop
  filter_upwards [c.continuousAt.tendsto.eventually (buf.core_open.mem_nhds ha)] with b hb
  let z := base w b.2 b.1
  let p := collarGraphPoint φ (r^2) S z
  let y := advance T (canonicalDatum ρ) d (r^2) h b.2 w p
  have pq : P (z,S z)=dividedEndpoint φ (r^2) z y := agree z hb
  have yd : base w b.2 (completedInwardRadius P S w b.2 b.1)=(P (z,S z)).1 :=
    OverlapOrbit.rebase (frozen z)
  have full : y=collarGraphPoint φ (r^2) S (P (z,S z)).1 := by
    have x : (P (z,S z)).1.1=y.1 := congrArg (fun v : State=>v.1.1) pq
    have v : S (P (z,S z)).1=dividedHeight φ (r^2) y := by
      rw [←fixed z]; exact congrArg Prod.snd pq
    refine Prod.ext x.symm ?_
    dsimp [collarGraphPoint,chartInput,liftHeight]
    rw [v,x]
    unfold dividedHeight
    field_simp [rp.ne']; ring
  change (advance T (canonicalDatum ρ) d (r^2) h b.2 w)^[i+1] p =
    (advance T (canonicalDatum ρ) d (r^2) h b.2 w)^[i]
      (collarGraphPoint φ (r^2) S (base w b.2 (completedInwardRadius P S w b.2 b.1)))
  rw [Function.iterate_succ_apply,yd]
  exact congrArg ((advance T (canonicalDatum ρ) d (r^2) h b.2 w)^[i]) full

/-- Actual fixed-target height, first jet and Hessian agree
across the adjacent retained phase copies. The equality is
on a joint open germ in outward target and detuning. -/
theorem same_completed_target_seam_jet {a lo m : ℝ} {i : ℕ} {P : State→State}
    (rp : 0<r) (buf : CompletionBuffer U w m)
    (ha : base w L a∈buf.core)
    (agree : ∀ z∈buf.core, P (z,S z)=originalMap T (canonicalDatum ρ) φ w d (r^2) h (z,S z))
    (fixed : ∀ z, (P (z,S z)).2=S (P (z,S z)).1)
    (frozen : ∀ z,(numericalGraphBase P S z).2=z.2)
    (cont : Continuous (numericalGraphBase P S))
    (endpoint : completedInwardRadius P S w L a=lo)
    (g : TargetChart (phaseImage T (canonicalDatum ρ) φ w d r h S i) (lo,L))
    (k : TargetChart (phaseImage T (canonicalDatum ρ) φ w d r h S (i+1)) (a,L)) :
    TargetSeam g k := by
  let q := phaseImage T (canonicalDatum ρ) φ w d r h S
  let p := target (q (i+1)) (a,L)
  let lift := fun z : Plane => (k.phase z,z.2)
  let inner := fun b : Plane => (completedInwardRadius P S w b.2 b.1,b.2)
  have atOuter : lift p = (a,L) := Prod.ext k.atTarget rfl
  have atInner : inner (a,L) = (lo,L) := Prod.ext endpoint rfl
  have toOuter : Tendsto lift (𝓝 p) (𝓝 (a,L)) := atOuter ▸ (k.smooth.continuousAt.prodMk continuousAt_snd).tendsto
  have cint : Continuous inner := by
    have c : Continuous (fun b : Plane=>base w b.2 b.1) := by unfold base; fun_prop
    exact (show Continuous (fun b : Plane=>outward w*(numericalGraphBase P S (base w b.2 b.1)).1) from
      (cont.comp c).fst.const_mul _).prodMk continuous_snd
  have toInner : Tendsto (inner ∘ lift) (𝓝 p) (𝓝 (lo,L)) := atInner ▸ (cint.tendsto (a,L)).comp toOuter
  have seam : ∀ᶠ b in 𝓝 (a,L), q (i+1) b = q i (inner b) := by
    filter_upwards [same_completed_seam_germ (T:=T) (d:=d) (i:=i) rp buf ha agree fixed frozen] with b hb
    exact congrArg (fun v : Plane => (radius w v,v.2)) hb
  have shared : p = target (q i) (lo,L) := by
    have coord : (q (i+1) (a,L)).1 = (q i (lo,L)).1 := congrArg Prod.fst (seam.self_of_nhds.trans (congrArg (q i) atInner))
    exact Prod.ext coord rfl
  have same : k.height =ᶠ[𝓝 p] g.height := by
    filter_upwards [toOuter.eventually seam,k.right,toInner.eventually g.on_image] with z step hx equal
    change g.height (target (q i) (inner (lift z))) = (q i (inner (lift z))).2 at equal
    have hits : target (q i) (inner (lift z)) = z := Prod.ext ((congrArg Prod.fst step).symm.trans hx) rfl
    rw [hits,← step] at equal
    exact equal.symm
  exact ⟨shared,same,same.fderiv_eq.trans (congrArg (fderiv ℝ g.height) shared),
    fun v u => (SecondVariation.congr same v u).trans (congrArg (fun z => secondVariation g.height z v u) shared)⟩


end
end RKPilot.SmallStep.CompactFold.CommonCompletion
