module
public import RKPilot.GeneralTableau.BridgePhysicalHessian
import all RKPilot.GeneralTableau.BridgePhysicalHessian
import all RKPilot.GeneralTableau.StageSecondVariation
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.BaseStage

/-! Componentwise mixed second variation of the physical RK output. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Metric Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 1600000 in
/-- The slow output retains its prefactor ν even when one argument moves
the physical state and the other changes the physical parameter νL. -/
theorem physical_cell_mixed {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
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
    (v₁ v₂ : Plane × ℝ) :
    let Q := secondVariation (cell T J w d ν h) (frame w p,L) v₁ v₂
    let cost := (8*B*D)*h*(max ‖v₁.1‖ |ν*v₁.2|)*(max ‖v₂.1‖ |ν*v₂.2|)
    |Q.1| ≤ cost ∧ |Q.2| ≤ ν*cost := by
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
  let W := fun j t => (stages t j,parMap t)
  let rate := fun j t => physicalRates J (W j t)
  let M := fun v : Plane × ℝ => max ‖v.1‖ |ν*v.2|
  have Wreg (j) : ContDiffAt ℝ 2 (W j) z :=
    ((contDiffAt_pi.mp sr' j).of_le (by decide)).prodMk (preg.contDiffAt.of_le (by decide))
  have fj (j) : ContDiffAt ℝ 2 (physicalRates J) (W j z) := by
    change ContDiffAt ℝ 2 (physicalRates J) (stages z j,parMap z)
    rw [sel]; exact (reg _ ((boxAt j).le.trans (by linarith))).of_le (by decide)
  have db' (j) : ‖fderiv ℝ (physicalRates J) (W j z)‖ ≤ K := by
    change ‖fderiv ℝ (physicalRates J) (stages z j,parMap z)‖ ≤ K
    rw [sel]; exact db _ ((boxAt j).trans (by linarith))
  have second (j) (u v : Plane × Plane) :
      ‖secondVariation (physicalRates J) (W j z) u v‖ ≤ D*‖u‖*‖v‖ := by
    have inside : ‖W j z‖ < 3*a/4 := by change ‖(stages z j,parMap z)‖ < _; rw [sel]; exact boxAt j
    have nD := norm_fderiv_le_of_lip' ℝ dp
      (f := fderiv ℝ (physicalRates J)) (x₀ := W j z)
      (by filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds inside] with t ht
          exact lip t _ ht.le inside.le)
    rw [SecondVariation.apply_eq]
    exact ((fderiv ℝ (fderiv ℝ (physicalRates J)) (W j z)) u).le_of_opNorm_le
      ((fderiv ℝ (fderiv ℝ (physicalRates J)) (W j z)).le_of_opNorm_le nD u) v
  have f1 (j) : ‖fderiv ℝ f (W j z)‖ ≤ K := by
    rw [show fderiv ℝ f (W j z) = _ from ((slowScale ν).hasFDerivAt.comp _
      ((fj j).differentiableAt (by decide)).hasFDerivAt).fderiv]
    exact ContinuousLinearMap.opNorm_le_bound _ kp fun u => (slowScale_bound hν _).trans
      ((fderiv ℝ (physicalRates J) _).le_of_opNorm_le (db' j) u)
  have f2 (j) (u v : Plane × Plane) : ‖secondVariation f (W j z) u v‖ ≤ D*‖u‖*‖v‖ := by
    rw [show secondVariation f (W j z) u v = _ from SecondVariation.linear_comp (slowScale ν) (fj j) u v]
    exact (slowScale_bound hν _).trans (second j u v)
  have size (v : Plane × ℝ) : ‖(fderiv ℝ q z v,fderiv ℝ parMap z v)‖ ≤ M v := by
    rw [q.fderiv,show fderiv ℝ parMap z = P from aff ▸ (P.hasFDerivAt.const_add _).fderiv]
    apply norm_prod_le_iff.mpr
    exact ⟨(orientation_norm w v.1).trans_le (le_max_left ..),by
      change max |(0:ℝ)| |ν*v.2| ≤ _; rw [abs_zero,max_eq_right (abs_nonneg _)]; exact le_max_right ..⟩
  have rs : ∀ᶠ t in 𝓝 z, ∀ j, stages t j = q t+τ • ∑ k, (oriented T w).1 j k • f (W k t) := sol
  have affinePar (a b) : secondVariation parMap z a b = 0 := aff ▸ SecondVariation.affine P (ν,0) z a b
  have est (weights : Fin n → ℝ) (bounded : ∑ j, |weights j| ≤ B) (u v : Plane × ℝ) :=
    SecondVariation.stage_output (T := ((oriented T w).1,weights,(oriented T w).2.2))
      (s := fun j t => stages t j) q.contDiff.contDiffAt (preg.contDiffAt.of_le (by decide))
      (fun j => (contDiffAt_pi.mp sr' j).of_le (by decide)) fr rs row bounded bp kp dp small f1 f2
      (size u) (size v) (SecondVariation.linear q z u v) (affinePar u v)
  have first (j) (v : Plane × ℝ) : ‖fderiv ℝ (W j) z v‖ ≤ 2*M v := by
    have m0 := (norm_nonneg _).trans (size v)
    have diff := (est ((oriented T w).1 j) (row j) v v).2.2.1
    have eq : (fun t => stages t j) =ᶠ[𝓝 z] fun t => q t+τ • ∑ k, (oriented T w).1 j k • f (W k t) := rs.mono fun x hx => hx j
    change ‖fderiv ℝ _ z v-fderiv ℝ q z v‖ ≤ _ at diff
    rw [← eq.fderiv_eq] at diff
    rw [show fderiv ℝ (W j) z = _ from (((contDiffAt_pi.mp sr' j).differentiableAt (by decide)).hasFDerivAt.prodMk
      (preg.differentiable (by decide) z).hasFDerivAt).fderiv]
    apply norm_prod_le_iff.mpr
    refine ⟨?_,((norm_snd_le _).trans (size v)).trans (by linarith)⟩
    change ‖fderiv ℝ (fun x => stages x j) z v‖ ≤ _
    linarith only [diff,mul_le_mul_of_nonneg_right small m0,(norm_fst_le _).trans (size v),
      norm_le_norm_sub_add (fderiv ℝ (fun x => stages x j) z v) (fderiv ℝ q z v)]
  let m := M v₁*M v₂
  have m0 : 0 ≤ m := mul_nonneg ((norm_nonneg _).trans (size v₁)) ((norm_nonneg _).trans (size v₂))
  have cost (j) : ‖secondVariation (rate j) z v₁ v₂‖ ≤ 8*D*m := by
    rw [show secondVariation (rate j) z v₁ v₂ = _ from SecondVariation.comp (fj j) (Wreg j) v₁ v₂]
    have sj := (norm_le_pi_norm (fun j => secondVariation (fun t => stages t j) z v₁ v₂) j).trans
      (est _ wt v₁ v₂).1
    have w₂ := SecondVariation.prod ((contDiffAt_pi.mp sr' j).of_le (by decide))
      (preg.contDiffAt.of_le (by decide)) v₁ v₂
    change secondVariation (W j) z v₁ v₂ = _ at w₂
    rw [w₂,affinePar]
    apply (norm_add_le ..).trans
    have lin := (fderiv ℝ (physicalRates J) (W j z)).le_of_opNorm_le (db' j)
      (secondVariation (fun t => stages t j) z v₁ v₂,0)
    simp only [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] at lin
    have bil := (second j _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (first j v₁) dp)
      (first j v₂) (norm_nonneg _) (mul_nonneg dp ((norm_nonneg _).trans (first j v₁))))
    dsimp only [m]
    nlinarith only [lin,mul_le_mul_of_nonneg_left sj kp,bil,mul_le_mul_of_nonneg_right small (mul_nonneg dp m0)]
  let acc := τ • ∑ j, (oriented T w).2.1 j • secondVariation (rate j) z v₁ v₂
  have time : |τ| = h := by cases w <;> simp [τ,Wing.sign,abs_of_nonneg hp]
  have bound : ‖acc‖ ≤ 8*B*D*h*M v₁*M v₂ := by
    change ‖τ • _‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,time]
    exact (mul_le_mul_of_nonneg_left (weighted_sum _ _ wt (by positivity : 0 ≤ 8*D*m) cost) hp).trans_eq
      (by dsimp [m]; ring)
  have rr (j) : ContDiffAt ℝ 2 (rate j) z := (fj j).comp (f := W j) z (Wreg j)
  have scaled (j) := (slowScale ν).contDiff.contDiffAt.comp (f := rate j) z (rr j)
  have outReg : ContDiffAt ℝ 2 out z := q.contDiff.contDiffAt.add ((ContDiffAt.sum fun j _ =>
    (scaled j).const_smul ((oriented T w).2.1 j)).const_smul τ)
  have factor : secondVariation out z v₁ v₂ = slowScale ν acc := by
    rw [show secondVariation out z v₁ v₂ = _ from SecondVariation.row q.contDiff.contDiffAt scaled τ _ v₁ v₂,
      SecondVariation.linear,zero_add]
    have entry (j) : secondVariation (slowScale ν ∘ rate j) z v₁ v₂ = _ :=
      SecondVariation.linear_comp (slowScale ν) (rr j) v₁ v₂
    simp only [acc,map_smul,map_sum,entry]
  change |(secondVariation (fun t => orientation w (out t)) z v₁ v₂).1| ≤ _ ∧
    |(secondVariation (fun t => orientation w (out t)) z v₁ v₂).2| ≤ _
  rw [SecondVariation.linear_comp (orientation w) outReg,factor]
  constructor
  · change |outward w*acc.1| ≤ _
    rw [abs_mul,show |outward w| = 1 by cases w <;> norm_num [outward],one_mul]
    exact (norm_fst_le _).trans bound
  · change |ν*acc.2| ≤ _
    rw [abs_mul,abs_of_nonneg hν.1]
    exact mul_le_mul_of_nonneg_left ((norm_snd_le _).trans bound) hν.1

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
