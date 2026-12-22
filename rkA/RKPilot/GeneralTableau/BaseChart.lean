module
public import RKPilot.GeneralTableau.JointStage
import all RKPilot.GeneralTableau.NormalContraction
import all RKPilot.GeneralTableau.BaseField

/-! Uniform local fixed-height charts for the actual oriented physical step. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section
variable {ρ Ω : Radii} {G : Set (Data ρ)} {n : ℕ}

/-- All quantities use the same simultaneous stages. The two operator norms
refer to the entire base (x,L), measured at a fixed divided height. -/
structure baseCell (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (d ν h v C : ℝ)
    (w : Wing) (z : Plane) : Prop where
  stage_regular : ContDiffAt ℝ ω (chartStages (oriented T w) J φ d ν (w.sign*h) v) z
  tangent_rows : baseTangentRows (oriented T w) J φ d ν (w.sign*h) v z
  stage_variation : ∀ a : Plane, ‖a‖ = 1 → ∀ i,
    ‖(fderiv ℝ (chartStages (oriented T w) J φ d ν (w.sign*h) v) z a) i-
      a.1 • criticalTangent φ z.1‖ ≤ C*h*ν
  physical : ∀ p, branch (oriented T w) (vector J ν (ν*z.2)) (ball 0 d) w.sign h (chartInput φ ν v z) p
    ↔ p = chartOutput (oriented T w) J φ d ν (w.sign*h) v z
  output_regular : ContDiffAt ℝ ω (chartOutput (oriented T w) J φ d ν (w.sign*h) v) z
  height_regular : ContDiffAt ℝ ω (fun u => dividedHeight φ ν (chartOutput (oriented T w) J φ d ν (w.sign*h) v u)) z
  travel : |(chartOutput (oriented T w) J φ d ν (w.sign*h) v z).1-z.1| ≤ C*h*ν
  height_travel : |dividedHeight φ ν (chartOutput (oriented T w) J φ d ν (w.sign*h) v z)-v| ≤ C*h
  L11 : ‖fderiv ℝ (fun u => (chartOutput (oriented T w) J φ d ν (w.sign*h) v u).1-u.1) z‖ ≤ C*h*ν
  L21 : ‖fderiv ℝ (fun u => dividedHeight φ ν (chartOutput (oriented T w) J φ d ν (w.sign*h) v u)) z‖ ≤ C*h

private theorem rates_secant {J : Data ρ} {d K η : ℝ} (box : FieldBox Ω ρ G d K η)
    (hJ : J ∈ G) {z u : Plane × Plane} (hz : ‖z‖ ≤ d) (hu : ‖u‖ ≤ d) :
    ‖physicalRates J z-physicalRates J u‖ ≤ K*‖z-u‖ := by
  have b := box.lipschitz J hJ z.1 u.1 z.2.1 u.2.1 z.2.2 u.2.2
    (insert_eq z ▸ (insert_bound z).trans hz) (insert_eq u ▸ (insert_bound u).trans hu)
  rw [← insert_eq z,← insert_eq u,← map_sub] at b
  exact b.trans (mul_le_mul_of_nonneg_left (insert_bound _) (by linarith [box.bound_one]))

private theorem output_derivative_bounds {φ : ℝ → ℝ} {p : Plane → Plane} {ν h C T D : ℝ}
    {z : Plane} (νp : 0 < ν) (hp : 0 ≤ h) (Cp : 0 ≤ C) (Tp : 0 ≤ T) (Dp : 0 ≤ D)
    (dp : DifferentiableAt ℝ p z) (g : DifferentiableAt ℝ φ (p z).1)
    (slope : |deriv φ (p z).1| ≤ 1) (curve : |deriv φ (p z).1-deriv φ z.1| ≤ 2*D*(T*h*ν))
    (col : ∀ a : Plane, ‖a‖ = 1 → ‖fderiv ℝ p z a-a.1 • criticalTangent φ z.1‖ ≤ C*h*ν) :
    ‖fderiv ℝ (fun u => (p u).1-u.1) z‖ ≤ C*h*ν ∧
    ‖fderiv ℝ (fun u => dividedHeight φ ν (p u)) z‖ ≤ (2*C+2*D*T)*h := by
  let J := fderiv ℝ p z
  have dx := dp.hasFDerivAt.fst
  have dy := dp.hasFDerivAt.snd
  constructor
  · rw [show fderiv ℝ (fun u => (p u).1-u.1) z = _ from
      (dx.sub (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).fderiv]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro a ha
    simpa [criticalTangent] using (norm_fst_le _).trans (col a ha)
  · have height := (dy.sub (g.hasDerivAt.comp_hasFDerivAt z dx)).const_smul ν⁻¹
    have hf : (fun u => dividedHeight φ ν (p u)) = fun u => ν⁻¹ • ((p u).2-φ (p u).1) := by
      funext u; simp [dividedHeight,div_eq_inv_mul]
    rw [hf,show fderiv ℝ (fun u => ν⁻¹ • ((p u).2-φ (p u).1)) z = _ from height.fderiv]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro a ha
    let E := J a-a.1 • criticalTangent φ z.1
    have e := col a ha
    change ‖E‖ ≤ C*h*ν at e
    have x := (norm_fst_le E).trans e
    have y := (norm_snd_le E).trans e
    have a1 := (norm_fst_le a).trans ha.le
    change |a.1| ≤ 1 at a1
    have identity : (J a).2-deriv φ (p z).1*(J a).1 =
        E.2-deriv φ (p z).1*E.1+(deriv φ z.1-deriv φ (p z).1)*a.1 := by
      dsimp [E,criticalTangent]; ring
    change |ν⁻¹*((J a).2-deriv φ (p z).1 * (J a).1)| ≤ _
    rw [identity,abs_mul,abs_inv,abs_of_pos νp,← div_eq_inv_mul]
    apply (div_le_iff₀ νp).mpr
    apply (abs_add_le ..).trans
    apply (add_le_add (abs_sub ..) le_rfl).trans
    rw [abs_mul,abs_mul,abs_sub_comm (deriv φ z.1)]
    change |E.1| ≤ _ at x
    change |E.2| ≤ _ at y
    linarith only [y,mul_le_mul slope x (abs_nonneg _) zero_le_one,
      mul_le_mul curve a1 (abs_nonneg _) (by positivity : 0 ≤ 2*D*(T*h*ν))]

set_option maxHeartbeats 1100000 in
theorem uniform_joint_base_cells {F : Family} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
    {R H A d K η B W : ℝ} (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (geo : CollarChartBounds Ω G F U φ R H A d K η B W)
    (valid : U.valid) (d8 : U.δ ≤ 1/8) (a1 : 1 ≤ A) :
    ∃ C > (0:ℝ), ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Icc 0 H, ∀ w (z : Plane),
      |z.1| ≤ 5*U.δ/2 → z.2 ∈ Icc (U.Llo-1) (U.Lhi+1) → ∀ v, |v| ≤ A+1 →
        baseCell (F.atParam θ) J (φ J) d (r^2) h v C w z ∧
        jointCell (oriented (F.atParam θ) w) J (φ J) d (r^2) (w.sign*h) z v (C*h*r^2) := by
  have box := geo.field
  have dp := box.radius_pos
  have kp : 0 ≤ K := by linarith [box.bound_one]
  have bp : 0 ≤ B := by linarith [geo.budget]
  have δp := valid.1
  obtain ⟨D,d1,jets⟩ := uniform_rate_derivative hΩ hn box
  have Dp : 0 ≤ D := by linarith
  let Q := A+W+2
  have Q1 : 1 ≤ Q := by dsimp [Q]; linarith [geo.width]
  have Qp : 0 ≤ Q := by linarith
  let T₀ := 2*B*K*Q
  let M := 2*D*Q+K
  let C₀ := 2*B*M
  have Tp : 0 ≤ T₀ := by dsimp [T₀]; positivity
  have Mp : 0 ≤ M := by dsimp [M]; positivity
  have Cp : 0 ≤ C₀ := by dsimp [C₀]; positivity
  let C := 1+2*T₀+2*C₀+2*D*T₀
  have Cpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C,Cpos,?_⟩
  intro J hJ θ r hr h hh w z hx hL v hv
  obtain ⟨reg,db,lip⟩ := jets J hJ
  have graph := geo.graph J hJ
  obtain ⟨tangent,curve⟩ := critical_tangent_bounds box geo.tolerance hJ δp d8 geo.room graph reg Dp lip
  let ν := r^2
  let τ := w.sign*h
  let T := oriented (F.atParam θ) w
  let q := chartInput (φ J) ν v z
  let c := criticalPoint (φ J) z.1
  let V := vector J ν (ν*z.2)
  let S := chartStages T J (φ J) d ν τ v
  let p := chartOutput T J (φ J) d ν τ v
  obtain ⟨row,wt⟩ := geo.tables θ w
  have νp : 0 < ν := sq_pos_of_pos hr.1
  have hp := hh.1
  obtain ⟨ν1,heightBudget,detuneBudget⟩ := geo.radii r hr
  have parBound : ‖chartParams ν z‖ ≤ d/8 := by
    refine norm_prod_le_iff.mpr ⟨(abs_of_pos νp).trans_le ?_,?_⟩
    · linarith only [detuneBudget,mul_le_mul_of_nonneg_left geo.width νp.le,show r^2 = ν from rfl]
    · change |ν*z.2| ≤ _
      rw [abs_mul,abs_of_pos νp]
      exact (mul_le_mul_of_nonneg_left (geo.detuning _ hL) νp.le).trans detuneBudget
  have prSmall := (norm_fst_le (chartParams ν z)).trans parBound
  have lamSmall := (norm_snd_le (chartParams ν z)).trans parBound
  change |ν| ≤ d/8 at prSmall
  change |ν*z.2| ≤ d/8 at lamSmall
  have slice := field_slice hΩ hn box geo.tolerance.1 hJ ⟨νp.le,ν1⟩
    ((le_abs_self ν).trans (prSmall.trans (by linarith))) (lamSmall.trans (by linarith))
  have hs : |w.sign| = 1 := by cases w <;> norm_num [Wing.sign]
  have ht : |τ| = h := by simp [τ,abs_mul,hs,abs_of_nonneg hp]
  have step : h*B*K ≤ U.δ/16 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.2 bp) kp).trans geo.steps
  have small : |τ| *B*K ≤ 1/2 := ht ▸ (by linarith : h*B*K ≤ 1/2)
  have xb : |z.1| < 3*U.δ := hx.trans_lt (by linarith)
  obtain ⟨yb,crit,gx,_⟩ := graph z.1 xb.le
  have qn : ‖q‖ ≤ d/2 := by
    apply norm_prod_le_iff.mpr
    refine ⟨xb.le.trans geo.room.le,?_⟩
    change |φ J z.1+ν*v| ≤ _
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos νp]
    linarith only [yb,mul_le_mul_of_nonneg_left (show |v| ≤ A+2 by linarith) νp.le,heightBudget,
      show r^2 = ν from rfl,dp]
  have cn : ‖c‖ ≤ d/2 := norm_prod_le_iff.mpr
    ⟨norm_prod_le_iff.mpr ⟨xb.le.trans geo.room.le,yb.trans (by linarith)⟩,
     by change ‖(0:Plane)‖ ≤ d/2; rw [norm_zero]; linarith⟩
  obtain ⟨path⟩ := stage_path T V dp hp geo.budget box.bound_one row (ht ▸ small)
    (by linarith [geo.room]) slice.bounded slice.lip q qn
  have sel : S z = path.stages τ := boxStages_path path ht.le
  have srows : Stages T.1 V τ q (S z) := sel ▸ path.rows _ ht.le
  have sn : ‖S z‖ < d := sel ▸ path.inside _ ht.le
  have bParam : ‖chartParams ν z‖ ≤ Q*ν := by
    refine norm_prod_le_iff.mpr ⟨(abs_of_pos νp).trans_le (le_mul_of_one_le_left νp.le Q1),?_⟩
    change |ν*z.2| ≤ _
    rw [abs_mul,abs_of_pos νp,mul_comm]
    exact mul_le_mul_of_nonneg_right ((geo.detuning _ hL).trans (by dsimp [Q]; linarith)) νp.le
  have qc : ‖q-c.1‖ ≤ Q*ν := by
    apply norm_prod_le_iff.mpr
    constructor
    · change |z.1-z.1| ≤ _; simp; positivity
    · change |φ J z.1+ν*v-φ J z.1| ≤ _
      rw [add_sub_cancel_left,abs_mul,abs_of_pos νp,mul_comm]
      exact mul_le_mul_of_nonneg_right (hv.trans (by dsimp [Q]; linarith [geo.width])) νp.le
  have qz : ‖(q,chartParams ν z)-c‖ ≤ Q*ν :=
    norm_prod_le_iff.mpr ⟨qc,by simpa [c,criticalPoint] using bParam⟩
  have qbox : ‖(q,chartParams ν z)‖ ≤ d :=
    norm_prod_le_iff.mpr ⟨qn.trans (by linarith),parBound.trans (by linarith)⟩
  have fsmall := (norm_fst_le _).trans ((rates_secant box hJ qbox (cn.trans (by linarith))).trans
    (mul_le_mul_of_nonneg_left qz kp))
  change |(parts J ν (ν*z.2) q).1-(parts J 0 0 (z.1,φ J z.1)).1| ≤ _ at fsmall
  rw [crit,sub_zero] at fsmall
  have speed : ‖V q‖ ≤ K*Q*ν := by
    refine norm_prod_le_iff.mpr ⟨fsmall.trans_eq (by ring),?_⟩
    change |ν*(parts J ν (ν*z.2) q).2| ≤ _
    rw [abs_mul,abs_of_pos νp,mul_comm]
    have b := box.bounded J hJ q ν (ν*z.2) (coords_le (qn.trans (by linarith))
      (prSmall.trans (by linarith)) (lamSmall.trans (by linarith)))
    exact mul_le_mul_of_nonneg_right (((norm_snd_le _).trans b).trans
      (le_mul_of_one_le_right kp Q1)) νp.le
  have stageTravel (i : Fin (F.stages θ.1)) : ‖S z i-q‖ ≤ Q*ν := by
    rw [sel]
    have b := (path.travel _ ht.le i).trans (mul_le_mul_of_nonneg_left speed (by positivity))
    rw [ht] at b
    nlinarith only [b,mul_le_mul_of_nonneg_right (ht ▸ small) (mul_nonneg Qp νp.le)]
  have rough (b : Fin (F.stages θ.1) → ℝ) (hb : ∑ j, |b j| ≤ B) :
      ‖stepOutput b V τ q (S z)-q‖ ≤ U.δ/16 := by
    exact (row_travel hb kp (fun j => slice.bounded _ ((norm_le_pi_norm _ j).trans sn.le))).trans
      (by rw [ht,← mul_assoc]; exact step)
  have stageBox (i : Fin (F.stages θ.1)) : ‖(S z i,chartParams ν z)‖ ≤ 3*d/4 := by
    apply norm_prod_le_iff.mpr
    constructor
    · have b := rough _ (row i)
      rw [← show S z i = stepOutput (T.1 i) V τ q (S z) from srows i] at b
      change ‖S z i‖ ≤ 3*d/4
      linarith [norm_le_norm_sub_add (S z i) q,geo.room]
    · linarith
  have nearLip : ∀ᶠ a : Plane in 𝓝 z, ∀ y u, ‖y‖ ≤ d → ‖u‖ ≤ d →
      ‖vector J ν (ν*a.2) y-vector J ν (ν*a.2) u‖ ≤ K*‖y-u‖ := by
    have nh : ∀ᶠ a : Plane in 𝓝 z, |ν*a.2| < d :=
      (show Continuous (fun a : Plane => |ν*a.2|) by fun_prop).continuousAt.eventually_lt continuousAt_const
        (lamSmall.trans_lt (by linarith))
    exact nh.mono fun a ha => (field_slice hΩ hn box geo.tolerance.1 hJ ⟨νp.le,ν1⟩
      ((le_abs_self ν).trans (prSmall.trans (by linarith))) ha.le).lip
  have qr : ContDiffAt ℝ ω (chartInput (φ J) ν v) z :=
    contDiffAt_fst.prodMk ((gx.comp z contDiffAt_fst).add contDiffAt_const)
  have joint (j : Fin (F.stages θ.1)) :
      ContDiffAt ℝ ω (fun b : Plane × Plane => vector J ν (ν*b.1.2) b.2) (z,S z j) :=
    (slowScale ν).contDiff.contDiffAt.comp (z,S z j) ((reg _ ((stageBox j).trans (by linarith))).comp
      (f := fun b : Plane × Plane => (b.2,chartParams ν b.1)) (z,S z j)
      (contDiffAt_snd.prodMk (contDiffAt_const.prodMk (contDiffAt_const.mul (contDiffAt_snd.comp _ contDiffAt_fst)))))
  obtain ⟨sr,nearRows⟩ := parameter_stage_germ sn srows qr joint kp row small nearLip
  obtain ⟨pr,tangRows⟩ := base_row_derivatives gx sr
    (fun j => reg _ ((stageBox j).trans (by linarith))) nearRows
  have pace (j : Fin (F.stages θ.1)) : ‖V (S z j)‖ ≤ 2*K*Q*ν := by
    have b := (slice.lip _ _ ((norm_le_pi_norm _ j).trans sn.le) (qn.trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left (stageTravel j) kp)
    linarith only [b,speed,norm_le_norm_sub_add (V (S z j)) (V q)]
  have ptravel : ‖p z-q‖ ≤ T₀*h*ν := (row_travel wt (by positivity) pace).trans_eq (by rw [ht]; dsimp [T₀]; ring)
  have xtravel := (norm_fst_le _).trans ptravel
  change |(p z).1-z.1| ≤ _ at xtravel
  have xout : |(p z).1| < 3*U.δ := by
    have b := (norm_fst_le _).trans (rough _ wt)
    change |(p z).1-z.1| ≤ _ at b
    linarith [show |(p z).1| ≤ |(p z).1-z.1|+|z.1| from norm_le_norm_sub_add (p z).1 z.1]
  have slope (u : ℝ) (hu : |u| < 3*U.δ) : |deriv (φ J) u| ≤ 1 :=
    (norm_snd_le (criticalTangent (φ J) u)).trans (tangent u hu).1
  have gxout := (graph _ xout.le).2.2.1
  have htReg : ContDiffAt ℝ ω (fun u => dividedHeight (φ J) ν (p u)) z :=
    (pr.snd.sub (gxout.comp z pr.fst)).div_const ν
  have heightTravel : |dividedHeight (φ J) ν (p z)-v| ≤ (2*T₀)*h := by
    have b := (convex_Ioo (-(3*U.δ)) (3*U.δ)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun u hu => (graph u (abs_lt.mpr hu).le).2.2.1.differentiableAt (by decide))
      (fun u hu => slope u (abs_lt.mpr hu)) (abs_lt.mp xb) (abs_lt.mp xout)
    have yp := (norm_snd_le _).trans ptravel
    change |(p z).2-(φ J z.1+ν*v)| ≤ _ at yp
    rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul] at b
    rw [show dividedHeight (φ J) ν (p z)-v =
      (((p z).2-(φ J z.1+ν*v))-(φ J (p z).1-φ J z.1))/ν by unfold dividedHeight; field_simp; ring,
      abs_div,abs_of_pos νp]
    apply (div_le_iff₀ νp).mpr
    exact (abs_sub ..).trans (by linarith only [yp,b,xtravel])
  have col (a : Plane) (ha : ‖a‖ = 1) :
      (∀ i, ‖(fderiv ℝ S z a) i-a.1 • criticalTangent (φ J) z.1‖ ≤ C₀*h*ν) ∧
      ‖fderiv ℝ p z a-a.1 • criticalTangent (φ J) z.1‖ ≤ C₀*h*ν := by
    let e := a.1 • criticalTangent (φ J) z.1
    let rates := fun i => chartRateDeriv J ν (S z i) z
    have a1 := (norm_fst_le a).trans ha.le
    have en : ‖e‖ ≤ 1 := by
      rw [norm_smul]; exact (mul_le_mul a1 (tangent _ xb).1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have seed (i : Fin (F.stages θ.1)) : ‖rates i (e,(0,ν*a.2))‖ ≤ M*ν := by
      have close : ‖(S z i,chartParams ν z)-c‖ ≤ 2*Q*ν := by
        have b := norm_sub_le_norm_sub_add_norm_sub (S z i) q c.1
        exact norm_prod_le_iff.mpr ⟨by change ‖S z i-c.1‖ ≤ 2*Q*ν; linarith only [b,stageTravel i,qc],
          by change ‖chartParams ν z-(0:Plane)‖ ≤ 2*Q*ν; rw [sub_zero]; linarith only [bParam,mul_nonneg Qp νp.le]⟩
      have cancel := (tangent _ xb).2
      apply base_forcing (F := physicalRates J) (c := c) ⟨νp.le,ν1⟩ Dp kp Qp en ha.le
        (db _ ((stageBox i).trans_lt (by linarith))) (lip _ _ (stageBox i) (cn.trans (by linarith))) close
      rw [show (e,(0:Plane)) = a.1 • (criticalTangent (φ J) z.1,(0:Plane)) by simp [e],map_smul,Prod.smul_fst,cancel,smul_zero]
    have bd (i : Fin (F.stages θ.1)) (u : Plane) : ‖rates i (u,0)‖ ≤ K*‖u‖ := by
      apply (slowScale_bound ⟨νp.le,ν1⟩ _).trans
      exact ((fderiv ℝ (physicalRates J) _).le_opNorm _).trans
        (mul_le_mul (db _ ((stageBox i).trans_lt (by linarith))) (by simp [Prod.norm_def]) (norm_nonneg _) kp)
    obtain ⟨rs,out⟩ := tangRows a
    obtain ⟨stageBound,estimate⟩ := coupled_base_variation rates kp bp (mul_nonneg Mp νp.le) small row wt bd seed rs
    have factor : 2*|τ| *B*(M*ν) = C₀*h*ν := by rw [ht]; dsimp [C₀]; ring
    refine ⟨fun i => (stageBound i).trans_eq factor,?_⟩
    change fderiv ℝ p z a = _ at out
    rw [out,add_sub_cancel_left]
    exact estimate.trans_eq factor
  obtain ⟨b11,b21⟩ := output_derivative_bounds νp hp Cp Tp Dp (pr.differentiableAt (by decide))
    (gxout.differentiableAt (by decide)) (slope _ xout)
    ((curve _ _ xb xout).trans (mul_le_mul_of_nonneg_left xtravel (by positivity))) (fun a ha => (col a ha).2)
  have factors := mul_nonneg Dp Tp
  have grow {a b : ℝ} (le : a ≤ b) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le hp) νp.le
  have jc := joint_chart_cell gx gxout sn srows joint kp νp.le row wt small nearLip
  have size : 2*B*K ≤ C := by
    have b : 2*B*K ≤ T₀ := le_mul_of_one_le_right (by positivity) Q1
    dsimp [C]; linarith only [b,Tp,Cp,mul_nonneg Dp Tp]
  refine ⟨?_,jc.endpoint,jc.height,jc.vertical.trans ?_⟩
  · refine ⟨sr,tangRows,fun a ha i => ((col a ha).1 i).trans (grow (by dsimp [C]; linarith)),?_,pr,htReg,xtravel.trans (grow (by dsimp [C]; linarith)),
      heightTravel.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hp),
      b11.trans (grow (by dsimp [C]; linarith)),
      b21.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hp)⟩
    intro dest
    change branch T V (ball 0 d) w.sign h q dest ↔ dest = stepOutput T.2.1 V τ q (S z)
    rw [sel]
    exact path.branch_iff hs hp le_rfl dest
  · rw [ht]
    exact (show 2*h*B*K*ν = (2*B*K)*h*ν by ring).le.trans (grow size)

/-- Fixed-height specialization of the simultaneous state calculation. -/
theorem uniform_base_cells {F : Family} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
    {R H A d K η B W : ℝ} (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (geo : CollarChartBounds Ω G F U φ R H A d K η B W)
    (valid : U.valid) (d8 : U.δ ≤ 1/8) (a1 : 1 ≤ A) :
    ∃ C > (0:ℝ), ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Icc 0 H, ∀ w (z : Plane),
      |z.1| ≤ 5*U.δ/2 → z.2 ∈ Icc (U.Llo-1) (U.Lhi+1) → ∀ v, |v| ≤ A+1 →
        baseCell (F.atParam θ) J (φ J) d (r^2) h v C w z := by
  obtain ⟨C,cp,cells⟩ := uniform_joint_base_cells hΩ hn geo valid d8 a1
  exact ⟨C,cp,fun J hJ θ r hr h hh w z hx hL v hv => (cells J hJ θ r hr h hh w z hx hL v hv).1⟩

end
end RKPilot.SmallStep.CompactFold
