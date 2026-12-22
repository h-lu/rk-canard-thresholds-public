module
public import RKPilot.GeneralTableau.StageSecondVariation
public import RKPilot.GeneralTableau.BaseInverse

/-! Uniform Hessian columns of the actual divided RK step. The last input
direction varies detuning and normal height at fixed physical abscissa. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section

private abbrev State := Plane × ℝ
private def xCoord : State →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.fst ℝ Plane ℝ)
private def detuningCoord : State →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.fst ℝ Plane ℝ)
private def heightCoord : State →L[ℝ] ℝ := .snd ℝ Plane ℝ

/-- Ambient second derivatives at an input of the step. A transverse
direction has zero x-component and may change both L and divided height. -/
structure transverseSecondJet (X N : Plane × ℝ → ℝ) (s : Plane × ℝ) (ν h C : ℝ) : Prop where
  base_regular : ContDiffAt ℝ 2 X s
  normal_regular : ContDiffAt ℝ 2 N s
  bounds : ∀ a b : Plane × ℝ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → b.1.1 = 0 →
    |secondVariation X s a b| ≤ C*h*ν*(|a.1.1|+ν) ∧
    |secondVariation N s a b| ≤ C*h*(|a.1.1|+ν)

private theorem input_variation {φ : ℝ → ℝ} {ν : ℝ} {s : State}
    (νp : 0 ≤ ν) (reg : ContDiffAt ℝ 2 φ s.1.1) (slope : |deriv φ s.1.1| ≤ 1) :
    let q := fun t : State => chartInput φ ν t.2 t.1
    ContDiffAt ℝ 2 q s ∧
      (∀ a : State, (fderiv ℝ q s a).1 = a.1.1 ∧
        (‖a‖ ≤ 1 → ‖fderiv ℝ q s a‖ ≤ |a.1.1|+ν)) ∧
      ∀ a b : State, b.1.1 = 0 → secondVariation q s a b = 0 := by
  let vx := ν • heightCoord
  let y := fun t : State => φ (xCoord t)+vx t
  have g : ContDiffAt ℝ 2 φ (xCoord s) := reg
  have c : ContDiffAt ℝ 2 (fun t => φ (xCoord t)) s := g.comp s xCoord.contDiff.contDiffAt
  have gy := c.add vx.contDiff.contDiffAt
  have dy := ((g.differentiableAt (by decide)).hasFDerivAt.comp s xCoord.hasFDerivAt).add vx.hasFDerivAt
  have dq := xCoord.hasFDerivAt.prodMk dy
  refine ⟨xCoord.contDiff.contDiffAt.prodMk gy,?_,?_⟩
  · intro a
    change (fderiv ℝ (fun t => (xCoord t,y t)) s a).1 = _ ∧ (‖a‖ ≤ 1 → ‖fderiv ℝ (fun t => (xCoord t,y t)) s a‖ ≤ _)
    rw [show fderiv ℝ (fun t => (xCoord t,y t)) s = _ from dq.fderiv]
    refine ⟨rfl,fun ha => ?_⟩
    apply norm_prod_le_iff.mpr
    refine ⟨by change |a.1.1| ≤ _; linarith,?_⟩
    change |fderiv ℝ φ s.1.1 a.1.1+ν*a.2| ≤ _
    rw [fderiv_eq_deriv_mul]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg νp]
    have vb : |a.2| ≤ 1 := (norm_snd_le a).trans ha
    nlinarith only [mul_le_mul_of_nonneg_right slope (abs_nonneg a.1.1),
      mul_le_mul_of_nonneg_left vb νp]
  · intro a b hb
    change secondVariation (fun t => (xCoord t,φ (xCoord t)+vx t)) s a b = _
    rw [SecondVariation.prod xCoord.contDiff.contDiffAt gy,SecondVariation.linear,
      SecondVariation.add c vx.contDiff.contDiffAt,SecondVariation.linear,
      SecondVariation.comp (g := xCoord) g xCoord.contDiff.contDiffAt,SecondVariation.linear]
    simp [SecondVariation.apply_eq, xCoord.fderiv,show xCoord b = 0 from hb]

private theorem height_variation {φ : ℝ → ℝ} {p : State → Plane} {s a b : State}
    {ν D Q M k : ℝ} (νp : 0 < ν) (dp : 0 ≤ D)
    (mp : 0 ≤ M) (pr : ContDiffAt ℝ 2 p s) (g : ContDiffAt ℝ 2 φ (p s).1)
    (slope : |deriv φ (p s).1| ≤ 1) (curv : ‖iteratedFDeriv ℝ 2 φ (p s).1‖ ≤ 2*D)
    (out : ‖secondVariation p s a b‖ ≤ Q)
    (xa : |(fderiv ℝ p s a).1| ≤ 2*M) (xb : |(fderiv ℝ p s b).1| ≤ k) :
    |secondVariation (fun t => dividedHeight φ ν (p t)) s a b| ≤ (2*Q+2*D*(2*M)*k)/ν := by
  let X := fun t => (p t).1
  let Y := fun t => (p t).2
  have xr : ContDiffAt ℝ 2 X s := pr.fst
  have yr : ContDiffAt ℝ 2 Y s := pr.snd
  have gx : ContDiffAt ℝ 2 (fun t => φ (X t)) s := g.comp s xr
  let res := fun t => Y t-φ (X t)
  let scale := ν⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have eq : (fun t => dividedHeight φ ν (p t)) = fun t => scale (res t) := by
    funext t
    simp [scale,res,X,Y,dividedHeight,div_eq_inv_mul]
  have rr : ContDiffAt ℝ 2 res s := yr.sub gx
  rw [eq,SecondVariation.linear_comp scale rr]
  change |ν⁻¹*secondVariation res s a b| ≤ _
  rw [abs_mul,abs_inv,abs_of_pos νp,← div_eq_inv_mul]
  apply div_le_div_of_nonneg_right _ νp.le
  change |secondVariation (fun t => Y t-φ (X t)) s a b| ≤ _
  rw [SecondVariation.sub yr gx,SecondVariation.comp (g := X) g xr,
    show secondVariation X s a b = _ from SecondVariation.linear_comp (.fst ℝ ℝ ℝ) pr a b,
    show secondVariation Y s a b = _ from SecondVariation.linear_comp (.snd ℝ ℝ ℝ) pr a b]
  have dx : fderiv ℝ X s = (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ p s) :=
    (pr.differentiableAt (by decide)).hasFDerivAt.fst.fderiv
  have fx : |(secondVariation p s a b).1| ≤ Q := (norm_fst_le _).trans out
  have fy : |(secondVariation p s a b).2| ≤ Q := (norm_snd_le _).trans out
  have term := (iteratedFDeriv ℝ 2 φ (p s).1).le_opNorm ![(fderiv ℝ p s a).1,(fderiv ℝ p s b).1]
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Real.norm_eq_abs] at term
  have ab := mul_le_mul xa xb (abs_nonneg _) (by positivity)
  have hh := term.trans (mul_le_mul curv ab (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity))
  rw [dx,fderiv_eq_deriv_mul]
  apply (abs_sub ..).trans ((add_le_add (le_refl _) (abs_add_le ..)).trans ?_)
  rw [abs_mul]
  change |(secondVariation p s a b).2| + (|deriv φ (p s).1| * |(secondVariation p s a b).1| +
    |secondVariation φ (p s).1 (fderiv ℝ p s a).1 (fderiv ℝ p s b).1|) ≤ _
  change |secondVariation φ (p s).1 (fderiv ℝ p s a).1 (fderiv ℝ p s b).1| ≤ _ at hh
  linarith only [fy,mul_le_mul slope fx (abs_nonneg _) zero_le_one,hh,
    show 2*D*(2*M*k) = 2*D*(2*M)*k by ring]

variable {ρ Ω : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
variable {R H A d K η B W : ℝ}

/-- Both physical output coordinates are evaluated on the selected stage
branch. The estimates hold on the buffered rectangle used for both cutoffs. -/
theorem uniform_divided_transverse_second (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (geo : CollarChartBounds Ω G F U φ R H A d K η B W)
    (valid : U.valid) (d8 : U.δ ≤ 1/8) :
    ∃ C > (0:ℝ), ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Icc 0 H, ∀ w,
      ∀ z ∈ chartRectangle U, ∀ v, |v| ≤ A+1 →
      let p := fun s : Plane × ℝ => chartOutput (oriented (F.atParam θ) w) J (φ J) d
        (r^2) (w.sign*h) s.2 s.1
      (∀ dest, branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*z.2)) U.stageRegion
        w.sign h (chartInput (φ J) (r^2) v z) dest ↔ dest = p (z,v)) ∧
      transverseSecondJet (fun s => (p s).1) (fun s => dividedHeight (φ J) (r^2) (p s))
        (z,v) (r^2) h C := by
  have box := geo.field
  have dpos := box.radius_pos
  have kp : 0 ≤ K := by linarith [box.bound_one]
  have bp : 0 ≤ B := by linarith [geo.budget]
  have δp := valid.1
  have room := geo.room
  obtain ⟨D,d1,jets⟩ := uniform_rate_derivative hΩ hn box
  have dp : 0 ≤ D := by linarith
  let C := 16*B*D+8*D*B*K
  have cp : 0 < C := by
    have Bpos : 0 < B := by linarith [geo.budget]
    have Dpos : 0 < D := by linarith
    dsimp [C]
    positivity
  refine ⟨C,cp,?_⟩
  intro J hJ θ r hr h hh w z hz v hv
  let ν := r^2
  let τ := w.sign*h
  let T := oriented (F.atParam θ) w
  let s : State := (z,v)
  let q := fun t : State => chartInput (φ J) ν t.2 t.1
  let par := fun t : State => chartParams ν t.1
  let field := fun y : Plane × Plane => slowScale ν (physicalRates J y)
  let V := vector J ν (ν*z.2)
  let S := fun t : State => chartStages T J (φ J) d ν τ t.2 t.1
  let p := fun t : State => chartOutput T J (φ J) d ν τ t.2 t.1
  obtain ⟨reg,db,lip⟩ := jets J hJ
  obtain ⟨tan,curve⟩ := critical_tangent_bounds box geo.tolerance hJ δp d8 room
    (geo.graph J hJ) reg dp lip
  have νp : 0 < ν := sq_pos_of_pos hr.1
  obtain ⟨ν1,vr,lr⟩ := geo.radii r hr
  have νb : ν ∈ Icc (0:ℝ) 1 := ⟨νp.le,ν1⟩
  have hp := hh.1
  have hx := abs_le.mpr hz.1
  have xroom : |z.1| < 3*U.δ := by linarith only [hx,δp]
  have parNorm : ‖par s‖ ≤ d/8 := by
    refine norm_prod_le_iff.mpr ⟨(abs_of_pos νp).trans_le ((le_mul_of_one_le_right νp.le geo.width).trans lr),?_⟩
    change |ν*z.2| ≤ _
    rw [abs_mul,abs_of_pos νp]
    exact (mul_le_mul_of_nonneg_left (geo.detuning _ hz.2) νp.le).trans lr
  have νd := (norm_fst_le (par s)).trans parNorm
  have ld := (norm_snd_le (par s)).trans parNorm
  change |ν| ≤ d/8 at νd
  change |ν*z.2| ≤ d/8 at ld
  have slice := field_slice hΩ hn box geo.tolerance.1 hJ νb
    ((le_abs_self ν).trans (νd.trans (by linarith))) (ld.trans (by linarith))
  have graph := geo.graph J hJ
  have gx : ContDiffAt ℝ ω (φ J) z.1 := (graph _ xroom.le).2.2.1
  have slope (x : ℝ) (hx : |x| < 3*U.δ) : |deriv (φ J) x| ≤ 1 :=
    (norm_snd_le (criticalTangent (φ J) x)).trans (tan x hx).1
  have qn : ‖q s‖ ≤ d/2 := by
    refine norm_prod_le_iff.mpr ⟨xroom.le.trans room.le,?_⟩
    change |φ J z.1+ν*v| ≤ _
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos νp]
    linarith only [(graph _ xroom.le).1,vr,mul_le_mul_of_nonneg_left (show |v| ≤ A+2 by linarith) νp.le,
      show ν = r^2 from rfl,dpos]
  obtain ⟨rk,wt⟩ := geo.tables θ w
  have sign : |w.sign| = 1 := by cases w <;> norm_num [Wing.sign]
  have ht : |τ| = h := by simp [τ,abs_mul,sign,abs_of_nonneg hp]
  have step := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.2 bp) kp).trans geo.steps
  have small : h*B*K ≤ 1/2 := by linarith only [step,d8]
  obtain ⟨path⟩ := stage_path T V dpos hp geo.budget box.bound_one rk small
    (by linarith only [step,room,dpos]) slice.bounded slice.lip (q s) qn
  have sel : S s = path.stages τ := boxStages_path path ht.le
  have out : p s = path.out τ := by change stepOutput _ _ _ _ (S s) = _; rw [sel]; rfl
  have sbox (i) : ‖(S s i,par s)‖ < 3*d/4 := by
    rw [Prod.norm_def,max_lt_iff]
    refine ⟨?_,parNorm.trans_lt (by linarith)⟩
    have travel := (path.travel τ ht.le i).trans (mul_le_mul_of_nonneg_left
      (slice.bounded (q s) (qn.trans (by linarith))) (by positivity))
    rw [← sel,ht] at travel
    linarith only [travel,qn,step,room,dpos,norm_le_norm_sub_add (S s i) (q s)]
  have xout : |(p s).1| < 3*U.δ := by
    have travel := (norm_fst_le _).trans (path.output_bound ht.le kp wt slice.bounded)
    rw [← out,ht] at travel
    change |(p s).1-z.1| ≤ h*(B*K) at travel
    have tri : |(p s).1| ≤ |(p s).1-z.1|+|z.1| := norm_le_norm_sub_add (p s).1 z.1
    linarith only [travel,step,hx,δp,tri]
  have yreg : ContDiffAt ℝ ω (φ J) (p s).1 := (graph _ xout.le).2.2.1
  have qr : ContDiffAt ℝ ω q s := xCoord.contDiff.contDiffAt.prodMk
    ((gx.comp s xCoord.contDiff.contDiffAt).add ((ν • heightCoord).contDiff.contDiffAt))
  let Lpar : State →L[ℝ] Plane := (0 : State →L[ℝ] ℝ).prod (ν • detuningCoord)
  have paraff : par = fun t => (ν,0)+Lpar t := by funext t; ext <;> simp [par,chartParams,Lpar,detuningCoord]
  have dr (t : State) : HasFDerivAt par Lpar t := paraff ▸ Lpar.hasFDerivAt.const_add _
  have preg : ContDiff ℝ ω par := paraff ▸ contDiff_const.add Lpar.contDiff
  have fieldReg (j) : ContDiffAt ℝ ω field (S s j,par s) := (slowScale ν).contDiff.contDiffAt.comp _
    (reg _ ((sbox j).le.trans (by linarith)))
  have joint (j) : ContDiffAt ℝ ω (fun y : State × Plane => vector J ν (ν*y.1.1.2) y.2) (s,S s j) := by
    change ContDiffAt ℝ ω (fun t : State × Plane => field (t.2,par t.1)) _
    exact (fieldReg j).comp (f := fun t : State × Plane => (t.2,par t.1)) (s,S s j)
      (contDiffAt_snd.prodMk (preg.contDiffAt.comp _ contDiffAt_fst))
  have near : ∀ᶠ t : State in 𝓝 s, |ν*t.1.2| < d :=
    (show Continuous (fun t : State => |ν*t.1.2|) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (ld.trans_lt (by linarith))
  obtain ⟨sr,nearRows⟩ := parameter_stage_germ (q := q) (T := T)
    (V := fun y : State × Plane => vector J ν (ν*y.1.1.2) y.2)
    (sel ▸ path.inside τ ht.le) (sel ▸ path.rows τ ht.le) qr joint kp rk (ht ▸ small)
    (near.mono fun t lt => (field_slice hΩ hn box geo.tolerance.1 hJ νb
      ((le_abs_self ν).trans (νd.trans (by linarith))) lt.le).lip)
  have stages : ContDiffAt ℝ ω S s := sr
  have pr : ContDiffAt ℝ ω p s := qr.add ((ContDiffAt.sum fun j _ =>
    ((fieldReg j).comp s ((contDiffAt_pi.mp stages j).prodMk preg.contDiffAt)).const_smul
      (T.2.1 j)).const_smul τ)
  have ht2 : ContDiffAt ℝ 2 (fun t => dividedHeight (φ J) ν (p t)) s :=
    ((pr.snd.sub (yreg.comp s pr.fst)).div_const ν).of_le (by simp)
  refine ⟨fun dest => ?_,pr.fst.of_le (by simp),ht2,?_⟩
  · rw [geo.region]
    exact (path.branch_iff sign hp le_rfl dest).trans (out ▸ Iff.rfl)
  intro a b ha hb bx
  obtain ⟨_,qj,q₂⟩ := input_variation (s := s) νp.le (gx.of_le (by simp)) (slope _ xroom)
  let M := |a.1.1|+ν
  have mp : 0 ≤ M := add_nonneg (abs_nonneg _) νp.le
  have pars (c : State) (hc : ‖c‖ ≤ 1) : ‖fderiv ℝ par s c‖ ≤ ν := by
    rw [(dr s).fderiv]
    have cb := (norm_snd_le c.1).trans ((norm_fst_le c).trans hc)
    apply norm_prod_le_iff.mpr
    refine ⟨by change |(0:ℝ)| ≤ ν; simpa using νp.le,?_⟩
    change |ν*c.1.2| ≤ ν
    rw [abs_mul,abs_of_pos νp]
    exact mul_le_of_le_one_right νp.le cb
  have left : ‖(fderiv ℝ q s a,fderiv ℝ par s a)‖ ≤ M :=
    norm_prod_le_iff.mpr ⟨(qj a).2 ha,(pars a ha).trans (le_add_of_nonneg_left (abs_nonneg _))⟩
  have right : ‖(fderiv ℝ q s b,fderiv ℝ par s b)‖ ≤ ν :=
    norm_prod_le_iff.mpr ⟨by simpa only [bx,abs_zero,zero_add] using (qj b).2 hb,pars b hb⟩
  have db' (j) : ‖fderiv ℝ field (S s j,par s)‖ ≤ K := by
    have regj := reg (S s j,par s) ((sbox j).le.trans (by linarith))
    rw [show fderiv ℝ field (S s j,par s) = _ from
      ((slowScale ν).hasFDerivAt.comp _ (regj.differentiableAt (by decide)).hasFDerivAt).fderiv]
    exact ContinuousLinearMap.opNorm_le_bound _ kp fun u => (slowScale_bound νb _).trans
      ((fderiv ℝ (physicalRates J) _).le_of_opNorm_le (db _ ((sbox j).trans (by linarith))) u)
  have hess (j) (u v : Plane × Plane) : ‖secondVariation field (S s j,par s) u v‖ ≤ D*‖u‖*‖v‖ := by
    let y := (S s j,par s)
    have normD : ‖fderiv ℝ (fderiv ℝ (physicalRates J)) y‖ ≤ D := norm_fderiv_le_of_lip' ℝ dp
      (by filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (sbox j)] with t ht
          exact lip t y ht.le (sbox j).le)
    rw [show secondVariation field y u v = _ from SecondVariation.linear_comp (slowScale ν)
      ((reg y ((sbox j).le.trans (by linarith))).of_le (by simp)) u v,SecondVariation.apply_eq]
    exact (slowScale_bound νb _).trans
      (((fderiv ℝ (fderiv ℝ (physicalRates J)) y) u).le_of_opNorm_le
        ((fderiv ℝ (fderiv ℝ (physicalRates J)) y).le_of_opNorm_le normD u) v)
  have rs : ∀ᶠ t in 𝓝 s, ∀ i, S t i = q t+τ • ∑ j, T.1 i j • field (S t j,par t) := nearRows
  obtain ⟨_,second,firstA,firstB⟩ := SecondVariation.stage_output (field := field) (s := fun j t => S t j)
    (qr.of_le (by simp)) (preg.contDiffAt.of_le (by simp)) (fun j => (contDiffAt_pi.mp stages j).of_le (by simp))
    (fun j => (fieldReg j).of_le (by simp)) rs rk wt bp kp dp (ht ▸ small) db' hess left right
    (q₂ a b bx) (paraff ▸ SecondVariation.affine Lpar (ν,0) s a b)
  change ‖secondVariation p s a b‖ ≤ 8*|τ| *B*D*M*ν at second
  change ‖fderiv ℝ p s a-fderiv ℝ q s a‖ ≤ 2*|τ| *B*K*M at firstA
  change ‖fderiv ℝ p s b-fderiv ℝ q s b‖ ≤ 2*|τ| *B*K*ν at firstB
  rw [ht] at second firstA firstB
  have xa := (norm_fst_le _).trans firstA
  have xb := (norm_fst_le _).trans firstB
  change |(fderiv ℝ p s a).1-(fderiv ℝ q s a).1| ≤ _ at xa
  change |(fderiv ℝ p s b).1-(fderiv ℝ q s b).1| ≤ _ at xb
  rw [(qj b).1,bx,sub_zero] at xb
  rw [(qj a).1] at xa
  have xa' : |(fderiv ℝ p s a).1| ≤ 2*M := by
    have am : |a.1.1| ≤ M := le_add_of_nonneg_right νp.le
    have tri : |(fderiv ℝ p s a).1| ≤ |(fderiv ℝ p s a).1-a.1.1|+|a.1.1| := norm_le_norm_sub_add (fderiv ℝ p s a).1 a.1.1
    linarith only [xa,am,tri,mul_le_mul_of_nonneg_right small mp]
  have curv : ‖iteratedFDeriv ℝ 2 (φ J) (p s).1‖ ≤ 2*D := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ,iteratedDeriv_one]
    apply norm_deriv_le_of_lip' (by positivity)
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds xout] with x hx
    exact curve _ x xout hx
  have V₂ := height_variation νp dp mp (pr.of_le (by simp))
    (yreg.of_le (by simp)) (slope _ xout) curv second xa' xb
  have budget : 8*B*D ≤ C := by dsimp [C]; nlinarith only [mul_nonneg bp dp,mul_nonneg (mul_nonneg dp bp) kp]
  constructor
  · change |secondVariation (fun t => (p t).1) s a b| ≤ C*h*ν*M
    rw [show secondVariation (fun t => (p t).1) s a b = _ from
      SecondVariation.linear_comp (.fst ℝ ℝ ℝ) (pr.of_le (by simp)) a b]
    exact ((norm_fst_le _).trans second).trans (calc
      8*h*B*D*M*ν = (8*B*D)*(h*ν*M) := by ring
      _ ≤ C*(h*ν*M) := mul_le_mul_of_nonneg_right budget (by positivity)
      _ = _ := by ring)
  · apply V₂.trans
    apply (div_le_iff₀ νp).mpr
    change _ ≤ C*h*M*ν
    dsimp only [C]
    exact le_of_eq (by ring)

end
end RKPilot.SmallStep.CompactFold
