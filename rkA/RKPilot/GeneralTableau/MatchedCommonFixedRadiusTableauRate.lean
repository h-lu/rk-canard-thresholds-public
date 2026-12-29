module
public import RKPilot.GeneralTableau.MatchedCommonFixedRadiusResidual
import all RKPilot.CoupledFoldStages
import all RKPilot.FoldResidualStages

/-! R40. The R34 divided rate on the actual selected implicit
stage rows with varying tableau entries. The derivatives in the
rate control remain derivatives in the five input coordinates;
joint regularity is used to choose their bounds before the method. -/
@[expose] public section
namespace RKPilot.SmallStep.FoldResidual
open Set Filter Metric A06
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {n : ℕ}

private theorem row_joint_smooth :
    ContDiff ℝ ω (fun z : Matrix (Fin n) (Fin n) ℝ×Vec n=>row z.1 z.2) := by
  apply contDiff_pi.mpr
  intro i
  simp only [row_apply]
  apply ContDiff.sum
  intro j _
  fun_prop

private theorem row_smooth_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E→Matrix (Fin n) (Fin n) ℝ} {v : E→Vec n} (a : ContDiff ℝ ω A) (b : ContDiff ℝ ω v) :
    ContDiff ℝ ω (fun x=>row (A x) (v x)) :=
  row_joint_smooth.comp (a.prodMk b)

private theorem row_smoothAt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E→Matrix (Fin n) (Fin n) ℝ} {v : E→Vec n} {x : E}
    (a : ContDiffAt ℝ ω A x) (b : ContDiffAt ℝ ω v x) :
    ContDiffAt ℝ ω (fun z=>row (A z) (v z)) x :=
  row_joint_smooth.contDiffAt.comp x (a.prodMk b)

attribute [local fun_prop] row_smooth_comp row_smoothAt_comp

/-- The row bound has room to increase at each actual open stage
domain point. This is needed for varying matrices, including
points at which the original row bound holds with equality. -/
private theorem enlarge_stage_row_bound {B : ℝ} {p : Params}
    (_B0 : 0≤B) (hp : p∈domain B 0) :
    ∃ B'>B,p∈domain B' 0 := by
  let C := |p.1| *(1+|2*p.2.1+0|)
  have C0 : 0≤C := by unfold C; positivity
  have e : B*C<1/16 := by
    convert hp.1 using 1; unfold C size; ring
  let ε := (1/16-B*C)/(2*(C+1))
  have ep : 0<ε := div_pos (sub_pos.mpr e) (by positivity)
  have law : ε*(2*(C+1))=1/16-B*C := by
    unfold ε
    field_simp
  refine ⟨B+ε,lt_add_of_pos_right B ep,?_,hp.2⟩
  change size (B+ε) p.1 (2*p.2.1+0)<1/16
  have re : size (B+ε) p.1 (2*p.2.1+0)=(B+ε)*C := by unfold size C; ring
  rw [re]
  nlinarith only [e,law,ep,mul_nonneg ep.le C0]

/-- The unique selected coupled rows are analytic locally in
the matrix, affine detuning, signed step and original shifted
input. The IFT germ is identified by actual row uniqueness. -/
theorem selected_joint_tableau_smooth {A : Matrix (Fin n) (Fin n) ℝ} {B l : ℝ} {p : Params}
    (B0 : 0≤B) (rows : RowBound A B) (hl : |l|<1) (hp : p∈domain B 0) :
    ContDiffAt ℝ ω (fun q : Matrix (Fin n) (Fin n) ℝ×ℝ×Params=>selected q.1 0 q.2.1 q.2.2) (A,l,p) := by
  let q₀ : (Matrix (Fin n) (Fin n) ℝ×ℝ×Params) := (A,l,p)
  let X := selected A 0 l p
  let G := fun a : (Matrix (Fin n) (Fin n) ℝ×ℝ×Params)×Blocks n=>a.2-update a.1.1 0 a.1.2.1 a.1.2.2 a.2
  obtain ⟨bound,fixed,_⟩ := selected_spec B0 rows hl.le hp
  have inside : ‖X‖<1 := by
    change ‖X‖≤size B p.1 (2*p.2.1+0)*3 at bound
    linarith only [bound,hp.1]
  obtain ⟨J,hJ,_⟩ := stage_inverse (l:=l) B0 rows hp inside
  have reg : ContDiff ℝ ω G := by unfold G update coupling excess; fun_prop
  have hf := reg.contDiffAt (x:=(q₀,X))
  have ins : HasFDerivAt (fun v : Blocks n=>(q₀,v)) (.inr ℝ (Matrix (Fin n) (Fin n) ℝ×ℝ×Params) (Blocks n)) X :=
    (hasFDerivAt_const q₀ X).prodMk (hasFDerivAt_id X)
  have part := (hf.differentiableAt (by decide)).hasFDerivAt.comp X ins
  have inv : ((fderiv ℝ G (q₀,X)).comp (.inr ℝ (Matrix (Fin n) (Fin n) ℝ×ℝ×Params) (Blocks n))).IsInvertible :=
    ⟨J,hJ.unique part⟩
  let g := hf.implicitFunction (by decide) inv
  have hg : ContDiffAt ℝ ω g q₀ := hf.contDiffAt_implicitFunction (by decide) inv
  have hg0 : g q₀=X := hf.implicitFunction_apply_self (by decide) inv
  have near : ∀ᶠ q in 𝓝 q₀, ‖g q‖<1 :=
    hg.continuousAt.norm.eventually_lt continuousAt_const (hg0 ▸ inside)
  obtain ⟨B',B'B,dom⟩ := enlarge_stage_row_bound B0 hp
  have rownear : ∀ᶠ q : (Matrix (Fin n) (Fin n) ℝ×ℝ×Params) in 𝓝 q₀, RowBound q.1 B' := by
    have each (i : Fin n) : ∀ᶠ q : (Matrix (Fin n) (Fin n) ℝ×ℝ×Params) in 𝓝 q₀, ∑ j,|q.1 i j|<B' :=
      (show Continuous (fun q : (Matrix (Fin n) (Fin n) ℝ×ℝ×Params)=>∑ j,|q.1 i j|) by fun_prop).continuousAt.eventually_lt
        continuousAt_const ((rows i).trans_lt B'B)
    filter_upwards [Filter.eventually_all.mpr each] with q hq
    exact fun i=>(hq i).le
  have lnear : ∀ᶠ q : (Matrix (Fin n) (Fin n) ℝ×ℝ×Params) in 𝓝 q₀, |q.2.1|<1 :=
    (show Continuous (fun q : (Matrix (Fin n) (Fin n) ℝ×ℝ×Params)=>|q.2.1|) by fun_prop).continuousAt.eventually_lt continuousAt_const hl
  have pnear : ∀ᶠ q : (Matrix (Fin n) (Fin n) ℝ×ℝ×Params) in 𝓝 q₀, q.2.2∈domain B' 0 :=
    (show Continuous (fun q : (Matrix (Fin n) (Fin n) ℝ×ℝ×Params)=>q.2.2) by fun_prop).continuousAt.tendsto.eventually
      ((domain_open B' 0).mem_nhds dom)
  apply hg.congr_of_eventuallyEq
  filter_upwards [pnear,lnear,rownear,near,hf.eventually_apply_implicitFunction (by decide) inv] with q hq hL hA hgq heq
  have zero : G (q₀,X)=0 := sub_eq_zero.mpr fixed.symm
  change G (q,g q)=G (q₀,X) at heq
  exact ((selected_spec (B0.trans B'B.le) hA hL.le hq).2.2 (g q)
    (mem_stageBall.mpr hgq.le) (sub_eq_zero.mp (heq.trans zero)).symm).symm

private theorem shift_joint_smooth :
    ContDiff ℝ ω (shift : Table n→ℝ) := by
  unfold shift Cubic.alpha Cubic.beta
  fun_prop

private theorem mean_joint_smooth :
    ContDiff ℝ ω (fun z : Table n×Vec n=>mean z.1 z.2) := by
  simp only [mean_apply]
  apply ContDiff.sum
  intro i _
  fun_prop

private theorem shift_smooth_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E→Table n} (ht : ContDiff ℝ ω T) :
    ContDiff ℝ ω (fun z=>shift (T z)) := shift_joint_smooth.comp ht

private theorem shift_smoothAt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E→Table n} {x : E} (ht : ContDiffAt ℝ ω T x) :
    ContDiffAt ℝ ω (fun z=>shift (T z)) x := shift_joint_smooth.contDiffAt.comp x ht

private theorem mean_smoothAt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E→Table n} {v : E→Vec n} {x : E}
    (ht : ContDiffAt ℝ ω T x) (hv : ContDiffAt ℝ ω v x) :
    ContDiffAt ℝ ω (fun z=>mean (T z) (v z)) x :=
  mean_joint_smooth.contDiffAt.comp x (ht.prodMk hv)

attribute [local fun_prop] shift_smooth_comp shift_smoothAt_comp mean_smoothAt_comp

/-- Joint smoothness of the literal selected-stage mode, including
zero time. The shifted input varies with the tableau as well. -/
theorem fixed_radius_stage_mode_joint_regular {T : Table n} {B : ℝ} {p : FixedRadiusStageInput}
    (B0 : 0≤B) (rows : RowBound T.1 B) (dom : fixedRadiusStageDomain T B p) :
    ContDiffAt ℝ ω (fun z : Table n×FixedRadiusStageInput=>fixedRadiusStageMode z.1 z.2) (T,p) := by
  let q := fun z : (Table n×FixedRadiusStageInput)=>(z.1.1,fixedRadiusShiftedInput z.1 z.2)
  let S := fun z : (Table n×FixedRadiusStageInput)=>selected (q z).1 0 (q z).2.1 (q z).2.2
  have qr : ContDiff ℝ ω q := by unfold q fixedRadiusShiftedInput; fun_prop
  have sr0 := selected_joint_tableau_smooth (A:=T.1) (l:=p.1)
    (p:=(fixedRadiusShiftedInput T p).2) B0 rows dom.1 dom.2
  have sr : ContDiffAt ℝ ω S (T,p) := sr0.comp (T,p)
    (f:=q) (g:=fun a : Matrix (Fin n) (Fin n) ℝ×ℝ×Params=>selected a.1 0 a.2.1 a.2.2) qr.contDiffAt
  have eq : (fun z : (Table n×FixedRadiusStageInput)=>fixedRadiusStageMode z.1 z.2)=fun z=>
      (S z).1*(S z).1-(S z).2-(shift z.1*z.2.2.1^2) • (1:Vec n) := by
    funext z i
    unfold fixedRadiusStageMode S q fixedRadiusShiftedInput excess
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    ring
  rw [eq]
  exact (sr.fst.mul sr.fst).sub sr.snd |>.sub
    (show ContDiffAt ℝ ω (fun z : (Table n×FixedRadiusStageInput)=>(shift z.1*z.2.2.1^2) • (1:Vec n)) (T,p) by fun_prop)

theorem fixed_radius_divided_stage_joint_regular {T : Table n} {B : ℝ} {p : FixedRadiusStageInput}
    (B0 : 0≤B) (rows : RowBound T.1 B) (dom : fixedRadiusStageDomain T B p) :
    ContDiffAt ℝ ω (fun z : Table n×FixedRadiusStageInput=>fixedRadiusStageFirst z.1 z.2) (T,p) ∧
    ContDiffAt ℝ ω (fun z : Table n×FixedRadiusStageInput=>fixedRadiusStageSecond z.1 z.2) (T,p) := by
  have dr := fixed_radius_stage_mode_joint_regular B0 rows dom
  have mr : ContDiffAt ℝ ω (fun z : (Table n×FixedRadiusStageInput)=>mode z.1) (T,p) := by unfold mode; fun_prop
  have hr : ContDiffAt ℝ ω (fun z : (Table n×FixedRadiusStageInput)=>fixedRadiusHigher z.1 (fixedRadiusFast z.2) z.2.2.2.2
      (fixedRadiusStageMode z.1 z.2)) (T,p) := by unfold fixedRadiusHigher fixedRadiusFast; dsimp only; fun_prop
  have f : ContDiffAt ℝ ω (fun z : (Table n×FixedRadiusStageInput)=>fixedRadiusStageFirst z.1 z.2) (T,p) := by
    unfold fixedRadiusStageFirst fixedRadiusAccel
    dsimp only
    fun_prop
  refine ⟨f,?_⟩
  unfold fixedRadiusStageSecond
  fun_prop

/-- The full R34 division-free residual rate, jointly with the
tableau. No order-two identities are differentiated across
tableau families; the formula is smooth on an open neighbourhood
of each admitted actual tableau/input pair. -/
theorem fixed_radius_residual_rate_joint_regular {T : Table n} {B : ℝ} {q : FixedRadiusStageInput×ℝ}
    (B0 : 0≤B) (rows : RowBound T.1 B) (dom : fixedRadiusStageDomain T B q.1)
    (an : fixedRadiusFast q.1≠0) :
    ContDiffAt ℝ ω (fun z : Table n×(FixedRadiusStageInput×ℝ)=>fixedRadiusResidualRate z.1 z.2) (T,q) := by
  obtain ⟨df,ds⟩ := fixed_radius_divided_stage_joint_regular B0 rows dom
  have df' := df.comp (T,q) (show ContDiffAt ℝ ω (fun z : (Table n×(FixedRadiusStageInput×ℝ))=>(z.1,z.2.1)) (T,q) by fun_prop)
  have ds' := ds.comp (T,q) (show ContDiffAt ℝ ω (fun z : (Table n×(FixedRadiusStageInput×ℝ))=>(z.1,z.2.1)) (T,q) by fun_prop)
  have r1 : ContDiffAt ℝ ω (fun z : (Table n×(FixedRadiusStageInput×ℝ))=>fixedRadiusRowMeanOne z.1 z.2.1) (T,q) := by
    unfold fixedRadiusRowMeanOne
    fun_prop
  have r2 : ContDiffAt ℝ ω (fun z : (Table n×(FixedRadiusStageInput×ℝ))=>fixedRadiusMeanTwo z.1 z.2.1) (T,q) := by
    unfold fixedRadiusMeanTwo
    fun_prop
  have ar : (1/2-q.1.2.2.2)≠0 := an
  have sl : ContDiffAt ℝ ω (fun z : (Table n×(FixedRadiusStageInput×ℝ))=>fixedRadiusSlope z.2.1) (T,q) := by
    unfold fixedRadiusSlope fixedRadiusFast
    fun_prop
  have cu : ContDiffAt ℝ ω (fun z : (Table n×(FixedRadiusStageInput×ℝ))=>fixedRadiusCurvature z.2.1) (T,q) := by
    unfold fixedRadiusCurvature fixedRadiusFast
    fun_prop
  have m1 : ContDiffAt ℝ ω (fun z : (Table n×(FixedRadiusStageInput×ℝ))=>fixedRadiusMeanOne z.1 z.2.1) (T,q) := by
    unfold fixedRadiusMeanOne fixedRadiusAccel
    fun_prop
  have ba : ContDiffAt ℝ ω (fun z : (Table n×(FixedRadiusStageInput×ℝ))=>fixedRadiusBaseRate z.1 z.2.1) (T,q) := by
    unfold fixedRadiusBaseRate fixedRadiusFast
    fun_prop
  unfold fixedRadiusResidualRate fixedRadiusFast
  dsimp only
  fun_prop

end
end RKPilot.SmallStep.FoldResidual

namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open A06 FoldResidual
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section

private theorem oriented_tableau_regular {n : ℕ} (w : Wing) :
    ContDiff ℝ ω (fun T : Table n=>oriented T w) := by
  cases w
  · exact contDiff_id
  · unfold oriented inverseTable
    fun_prop

set_option maxHeartbeats 2000000 in
/-- R34's literal rate control with one constant for an entire
compact coefficient set of a fixed stage count. The estimates
differentiate only the actual rate input, not the method label,
and the compact box includes both signed steps and the chord. -/
theorem fixed_radius_rate_control_compact {n : ℕ} {tables : Set (Table n)} {U : Uniform}
    {d r h0 B K : ℝ} (cp : IsCompact tables) (B1 : 1≤B)
    (data : ∀ T∈tables, orderTwo T ∧ RowBound T.1 B ∧ RowBound (inverseTable T).1 B ∧
      HermiteMixedFaces T U d r h0 B) :
    ∃ D≥1, ∀ T∈tables, ∀ w, FixedRadiusRateControl T w U r h0 K D := by
  classical
  let box := fixedRadiusRateBox U r h0 K
  have cb : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) |>.prod isCompact_Icc
  have cv : Convex ℝ box := (convex_Icc ..).prod ((convex_Icc ..).prod ((convex_Icc ..).prod (convex_Icc ..))) |>.prod (convex_Icc ..)
  have joint : IsCompact (tables×ˢbox) := cp.prod cb
  obtain ⟨M,bM⟩ := joint.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  let P := |M|+1
  have P1 : 1≤P := by unfold P; linarith only [abs_nonneg M]
  have sz (T : Table n) (hT : T∈tables) (p : FixedRadiusStageInput×ℝ) (hp : p∈box) :
      ‖(T,p)‖≤P := (bM (T,p) ⟨hT,hp⟩).trans (by unfold P; linarith only [le_abs_self M])
  have wing (w : Wing) : ∃ D≥1,∀ T∈tables, FixedRadiusRateControl T w U r h0 K D := by
    let R := fun z : Table n×(FixedRadiusStageInput×ℝ)=>fixedRadiusResidualRate (oriented z.1 w) z.2
    have reg (z : Table n×(FixedRadiusStageInput×ℝ)) (hz : z∈tables×ˢbox) : ContDiffAt ℝ ∞ R z := by
      obtain ⟨ord,rows,inv,faces⟩ := data z.1 hz.1
      have rd : RowBound (oriented z.1 w).1 B := by cases w <;> assumption
      obtain ⟨dom,an⟩ := fixed_radius_rate_box_regular (w:=w) B1 ord faces z.2 hz.2
      have jr := fixed_radius_residual_rate_joint_regular (zero_le_one.trans B1) rd dom an
      have ir : ContDiff ℝ ω (fun q : Table n×(FixedRadiusStageInput×ℝ)=>(oriented q.1 w,q.2)) :=
        ((oriented_tableau_regular w).comp contDiff_fst).prodMk contDiff_snd
      exact (jr.comp z ir.contDiffAt).of_le (by simp)
    obtain ⟨C,C1,j⟩ := compact_finite_jet_bound joint reg 2
    let D := 2*C*P^2
    have D1 : 1≤D := by
      have a := mul_le_mul C1 (one_le_pow₀ P1 (n:=2)) (by norm_num : 0≤(1:ℝ)) (zero_le_one.trans C1)
      unfold D
      nlinarith only [a]
    refine ⟨D,D1,?_⟩
    intro T hT
    let F := fixedRadiusResidualRate (oriented T w)
    have fr (p : FixedRadiusStageInput×ℝ) (hp : p∈box) : ContDiffAt ℝ ∞ F p :=
      (reg (T,p) ⟨hT,hp⟩).comp p (show ContDiffAt ℝ ∞ (fun z : FixedRadiusStageInput×ℝ=>(T,z)) p by fun_prop)
    have jet (p : FixedRadiusStageInput×ℝ) (hp : p∈box) : FiniteJetBound 2 D F p := by
      let i := fun z : FixedRadiusStageInput×ℝ=>(T,z)
      have jt : FiniteJetBound 2 P (fun _ : FixedRadiusStageInput×ℝ=>T) p := by
        refine ⟨contDiffAt_const,?_⟩
        intro k hk
        by_cases zero : k=0
        · subst k
          rw [norm_iteratedFDeriv_zero]
          exact (norm_fst_le (T,p)).trans (sz T hT p hp)
        · rw [iteratedFDeriv_const_of_ne zero,Pi.zero_apply,norm_zero]
          exact zero_le_one.trans P1
      have jp : FiniteJetBound 2 P (id : FixedRadiusStageInput×ℝ→FixedRadiusStageInput×ℝ) p :=
        FiniteJetBound.linear (ContinuousLinearMap.id ℝ (FixedRadiusStageInput×ℝ))
          (ContinuousLinearMap.norm_id_le.trans P1) ((norm_snd_le (T,p)).trans (sz T hT p hp)) 2
      have ji : FiniteJetBound 2 P i p := jt.prodMk jp
      exact (j (T,p) ⟨hT,hp⟩).comp ji P1
    refine ⟨jet,?_,?_⟩
    · intro p hp q hq
      have e := cv.norm_image_sub_le_of_norm_fderiv_le (f:=F)
        (fun x hx=>(fr x hx).differentiableAt (by simp))
        (fun x hx=>by rw [←norm_iteratedFDeriv_one]; exact (jet x hx).bound 1 (by decide)) hq hp
      simpa only [Real.norm_eq_abs] using e
    · intro p hp q hq
      exact cv.norm_image_sub_le_of_norm_fderiv_le (f:=fderiv ℝ F)
        (fun x hx=>((jet x hx).regular.fderiv_right (m:=1) (by decide)).differentiableAt (by decide))
        (fun x hx=>by rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]; exact (jet x hx).bound 2 le_rfl)
        hq hp
  obtain ⟨D,D1,attract⟩ := wing .attracting
  obtain ⟨E,_,repel⟩ := wing .repelling
  exact ⟨max D E,D1.trans (le_max_left ..),fun T hT w=>by
    cases w
    · exact fixed_radius_rate_control_mono (attract T hT) (le_max_left ..)
    · exact fixed_radius_rate_control_mono (repel T hT) (le_max_right ..)⟩

/-- This is the missing R34 compact-tableau rate interface:
D is chosen before the method, wing or any stage input. The
radius and common mixed-domain upper faces are fixed first. -/
theorem uniform_fixed_radius_rate_control (F : Family) {U : Uniform}
    {d r h0 B K : ℝ} (B1 : 1≤B)
    (data : ∀ θ : F.Param, let T := F.atParam θ
      RowBound T.1 B ∧ RowBound (inverseTable T).1 B ∧ HermiteMixedFaces T U d r h0 B) :
    ∃ D≥1, ∀ θ : F.Param, ∀ w, FixedRadiusRateControl (F.atParam θ) w U r h0 K D := by
  classical
  have each (i : Fin F.pieces) : ∃ D≥1,∀ x : F.label i,∀ w,
      FixedRadiusRateControl (F.table i x) w U r h0 K D := by
    let := F.topology i
    let : CompactSpace (F.label i) := F.compact i
    have cp : IsCompact (Set.range (F.table i)) := isCompact_range (F.continuous i)
    obtain ⟨D,D1,ctl⟩ := fixed_radius_rate_control_compact (K:=K) cp B1 (fun T hT=>by
      obtain ⟨x,rfl⟩ := hT
      exact ⟨F.order i x,data ⟨i,x⟩⟩)
    exact ⟨D,D1,fun x=>ctl (F.table i x) (mem_range_self x)⟩
  choose D D1 ctl using each
  let C := 1+∑ i,D i
  have C1 : 1≤C := by
    unfold C
    have h : 0≤∑ i : Fin F.pieces,D i := Finset.sum_nonneg (fun i _=>zero_le_one.trans (D1 i))
    linarith only [h]
  refine ⟨C,C1,?_⟩
  intro θ w
  have b := Finset.single_le_sum (f:=D) (fun i _=>zero_le_one.trans (D1 i)) (Finset.mem_univ θ.1)
  exact fixed_radius_rate_control_mono (ctl θ.1 θ.2 w) (by unfold C; linarith only [b])

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
