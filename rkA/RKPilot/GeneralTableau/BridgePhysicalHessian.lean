module
public import RKPilot.GeneralTableau.BridgeDetuningTransport
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.BaseStage

/-! The Hessian of a continued physical RK step with free detuning.
Both input norms measure the change of the physical parameter λ = ν L. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Metric Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open scoped Topology ContDiff
noncomputable section

private def orientation (w : Wing) : Plane →L[ℝ] Plane :=
  ((outward w) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (.snd ℝ ℝ ℝ)

private theorem orientation_norm (w : Wing) (p : Plane) : ‖orientation w p‖ = ‖p‖ := by
  change max |outward w*p.1| |p.2| = max |p.1| |p.2|
  cases w <;> simp [outward]

set_option maxHeartbeats 1600000 in
/-- An edge of the original oriented RK map. The estimate includes the two
physical state coordinates and the detuning column in one quadratic form. -/
theorem physical_cell_hessian {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {n : ℕ} {T : Table n} {U : Uniform} {w : Wing} {a K d ν h L B D : ℝ} {p dest : Plane}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (box : FieldBox Ω ρ G a K (1/128)) (hj : J ∈ G)
    (reg : ∀ z, ‖z‖ ≤ a → ContDiffAt ℝ ω (physicalRates J) z)
    (db : ∀ z, ‖z‖ < a → ‖fderiv ℝ (physicalRates J) z‖ ≤ K)
    (dp : 0 ≤ D) (lip : ∀ z u, ‖z‖ ≤ 3*a/4 → ‖u‖ ≤ 3*a/4 →
      ‖fderiv ℝ (physicalRates J) z-fderiv ℝ (physicalRates J) u‖ ≤ D*‖z-u‖)
    (region : U.stageRegion = ball 0 d) (bd : 0 < d) (da : d ≤ a/2)
    (hν : ν ∈ Icc 0 1) (par : ‖((ν,ν*L):Plane)‖ ≤ a/2) (hp : 0 ≤ h)
    (bp : 0 ≤ B) (row : A06.RowBound (oriented T w).1 B) (wt : ∑ j, |(oriented T w).2.1 j| ≤ B)
    (small : |w.sign*h| *B*K ≤ 1/2)
    (br : branch (oriented T w) (vector J ν (ν*L)) U.stageRegion w.sign h p dest)
    (v : Plane × ℝ) :
    |(fderiv ℝ (cell T J w d ν h) (frame w p,L) v).1-v.1.1| ≤
      (2*B*K)*h*max ‖v.1‖ |ν*v.2| ∧
    ‖secondVariation (cell T J w d ν h) (frame w p,L) v v‖ ≤
      (8*B*D)*h*(max ‖v.1‖ |ν*v.2|)^2 := by
  let q := (orientation w).comp (ContinuousLinearMap.fst ℝ Plane ℝ)
  let z := (frame w p,L)
  let P := (0 : (Plane × ℝ) →L[ℝ] ℝ).prod (ν • ContinuousLinearMap.snd ℝ Plane ℝ)
  let parMap := fun t : Plane × ℝ => ((ν,ν*t.2) : Plane)
  have aff : parMap = fun t => ((ν,0):Plane)+P t := by funext t; ext <;> simp [parMap,P]
  let f := fun y : Plane × Plane => slowScale ν (physicalRates J y)
  let τ := w.sign*h
  let V := fun y : (Plane × ℝ) × Plane => f (y.2,parMap y.1)
  let stages := fun t : Plane × ℝ => boxStages (oriented T w) (fun y => V (t,y)) d τ (q t)
  let out := fun t => q t+τ • ∑ j, (oriented T w).2.1 j • f (stages t j,parMap t)
  have atP : q z = p := by cases w <;> ext <;> simp [q,z,orientation,frame,OverlapOrbit.radius,outward]
  have ap := box.radius_pos
  have kp := zero_le_one.trans box.bound_one
  have params : ‖parMap z‖ ≤ a/2 := par
  have νa : ν ≤ a := (le_abs_self ν).trans ((norm_fst_le ((ν,ν*L):Plane)).trans (par.trans (by linarith)))
  have la : |ν*L| < a := (norm_snd_le ((ν,ν*L):Plane)).trans_lt (par.trans_lt (by linarith))
  obtain ⟨s,_,_,path,_⟩ := br
  obtain ⟨rows,inside,_⟩ := path h ⟨hp,le_rfl⟩
  have ds : ‖s h‖ < d := (pi_norm_lt_iff bd).mpr fun j => mem_ball_zero_iff.mp (region ▸ inside j)
  have rows' : Stages (oriented T w).1 (fun y => V (z,y)) τ (q z) (s h) := atP ▸ rows
  have slice : ∀ᶠ t : Plane × ℝ in 𝓝 z, ∀ u y, ‖u‖ ≤ d → ‖y‖ ≤ d →
      ‖V (t,u)-V (t,y)‖ ≤ K*‖u-y‖ := by
    have near : ∀ᶠ t : Plane × ℝ in 𝓝 z, |ν*t.2| < a :=
      (show Continuous (fun t : Plane × ℝ => |ν*t.2|) by fun_prop).continuousAt.eventually_lt continuousAt_const la
    filter_upwards [near] with t ht u y hu hy
    exact (field_slice hΩ hn box (by norm_num) hj hν νa ht.le).lip u y
      (hu.trans (da.trans (by linarith))) (hy.trans (da.trans (by linarith)))
  have boxAt (j) : ‖(s h j,parMap z)‖ < 3*a/4 :=
    (norm_prod_le_iff.mpr ⟨(norm_le_pi_norm _ j).trans (ds.le.trans da),params⟩).trans_lt (by linarith)
  have preg : ContDiff ℝ ω parMap := aff ▸ contDiff_const.add P.contDiff
  have freg (j) : ContDiffAt ℝ ω f (s h j,parMap z) :=
    (slowScale ν).contDiff.contDiffAt.comp _ (reg _ ((boxAt j).le.trans (by linarith)))
  have joint (j) : ContDiffAt ℝ ω V (z,s h j) :=
    (freg j).comp (f := fun y : (Plane × ℝ) × Plane => (y.2,parMap y.1)) (z,s h j)
      (contDiffAt_snd.prodMk (preg.contDiffAt.comp _ contDiffAt_fst))
  obtain ⟨sr,sol⟩ := parameter_stage_germ (q := q) (V := V) ds rows' q.contDiff.contDiffAt joint kp row small slice
  have sel : stages z = s h := boxStages_eq ds rows' fun u hu ru => by
    have dist := update_contraction (p := (τ,q z)) kp row slice.self_of_nhds small hu.le ds.le
    let update := stageUpdate (oriented T w).1 (fun y => V (z,y)) (τ,q z)
    change ‖update u-update (s h)‖ ≤ _ at dist
    rw [show update u = u from (funext ru).symm,
      show update (s h) = s h from (funext rows').symm] at dist
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [dist]))
  have sr' : ContDiffAt ℝ ω stages z := sr
  have fr (j) : ContDiffAt ℝ 2 f (stages z j,parMap z) := sel ▸ (freg j).of_le (by decide)
  have first (j) : ‖fderiv ℝ f (stages z j,parMap z)‖ ≤ K := by
    rw [sel]
    let y := (s h j,parMap z)
    have inside : ‖y‖ < a := (boxAt j).trans (by linarith)
    rw [show fderiv ℝ f y = _ from ((slowScale ν).hasFDerivAt.comp y
      ((reg y inside.le).differentiableAt (by decide)).hasFDerivAt).fderiv]
    exact ContinuousLinearMap.opNorm_le_bound _ kp fun u => (slowScale_bound hν _).trans
      ((fderiv ℝ (physicalRates J) y).le_of_opNorm_le (db y inside) u)
  have second (j) (u v : Plane × Plane) :
      ‖secondVariation f (stages z j,parMap z) u v‖ ≤ D*‖u‖*‖v‖ := by
    rw [sel]
    let y := (s h j,parMap z)
    have nD : ‖fderiv ℝ (fderiv ℝ (physicalRates J)) y‖ ≤ D := norm_fderiv_le_of_lip' ℝ dp
      (by filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (boxAt j)] with t ht
          exact lip t y ht.le (boxAt j).le)
    rw [show secondVariation f y u v = _ from SecondVariation.linear_comp (slowScale ν)
      ((reg y ((boxAt j).le.trans (by linarith))).of_le (by decide)) u v,SecondVariation.apply_eq]
    exact (slowScale_bound hν _).trans
      (((fderiv ℝ (fderiv ℝ (physicalRates J)) y) u).le_of_opNorm_le
        ((fderiv ℝ (fderiv ℝ (physicalRates J)) y).le_of_opNorm_le nD u) v)
  have size : ‖(fderiv ℝ q z v,fderiv ℝ parMap z v)‖ ≤ max ‖v.1‖ |ν*v.2| := by
    rw [q.fderiv,show fderiv ℝ parMap z = P from aff ▸ (P.hasFDerivAt.const_add _).fderiv]
    apply norm_prod_le_iff.mpr
    exact ⟨(orientation_norm w v.1).trans_le (le_max_left ..),by change max |(0:ℝ)| |ν*v.2| ≤ _; rw [abs_zero,max_eq_right (abs_nonneg _)]; exact le_max_right ..⟩
  have rs : ∀ᶠ t in 𝓝 z, ∀ j, stages t j = q t+τ • ∑ k, (oriented T w).1 j k • f (stages t k,parMap t) := sol
  have est := (SecondVariation.stage_output (s := fun j t => stages t j)
    q.contDiff.contDiffAt (preg.contDiffAt.of_le (by decide)) (fun j => (contDiffAt_pi.mp sr' j).of_le (by decide))
    fr rs row wt bp kp dp small first second size size (SecondVariation.linear q z v v)
    (aff ▸ SecondVariation.affine P (ν,0) z v v))
  have ore : ContDiffAt ℝ 2 out z := q.contDiff.contDiffAt.add ((ContDiffAt.sum fun j _ =>
    ((fr j).comp z (((contDiffAt_pi.mp sr' j).of_le (by decide)).prodMk
      (preg.contDiffAt.of_le (by decide)))).const_smul ((oriented T w).2.1 j)).const_smul τ)
  have time : |τ| = h := by cases w <;> simp [τ,Wing.sign,abs_of_nonneg hp]
  constructor
  · have derivOut := ((orientation w).hasFDerivAt.comp z (ore.differentiableAt (by decide)).hasFDerivAt).fderiv
    change |(fderiv ℝ (fun t => orientation w (out t)) z v).1-v.1.1| ≤ _
    rw [show fderiv ℝ (fun t => orientation w (out t)) z = _ from derivOut]
    have inv : orientation w (q v) = v.1 := by cases w <;> ext <;> simp [q,orientation,outward]
    have dx := norm_fst_le (orientation w (fderiv ℝ out z v-q v))
    rw [orientation_norm] at dx
    rw [map_sub,inv] at dx
    have firstEst := est.2.2.1
    rw [q.fderiv,time] at firstEst
    exact dx.trans (firstEst.trans_eq (by ring))
  · change ‖secondVariation (fun t => orientation w (out t)) z v v‖ ≤ _
    rw [SecondVariation.linear_comp (orientation w) ore,orientation_norm]
    exact est.2.1.trans_eq (by rw [time]; ring)

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
