module
public import RKPilot.GeneralTableau.CriticalCurvature
import all RKPilot.GeneralTableau.StageSecondVariation
import all RKPilot.GeneralTableau.BaseChart
import all RKPilot.GeneralTableau.StageMap

/-! Second variation of the actual positive- and negative-time RK rows along position. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section

private theorem scalar_second (φ : ℝ → ℝ) (x t : ℝ) :
    secondVariation φ x t t = t^2*positionCurvature φ x := by
  calc
    _ = secondVariation φ x (t • (1:ℝ)) (t • (1:ℝ)) := by simp
    _ = _ := by simp only [positionCurvature,SecondVariation.apply_eq,map_smul,smul_apply]; simp only [smul_eq_mul]; ring

private theorem output_position_height {φ : ℝ → ℝ} {p : ℝ → Plane} {x ν h C Q D L H : ℝ}
    (pr : ContDiffAt ℝ 2 p x) (g : ContDiffAt ℝ 2 φ (p x).1)
    (νp : 0 < ν) (ν1 : ν ≤ 1) (hp : 0 ≤ h) (hH : h ≤ H)
    (cp : 0 ≤ C) (lp : 0 ≤ L)
    (travel : |(p x).1-x| ≤ C*h*ν)
    (first : |(fderiv ℝ p x 1).1-1| ≤ C*h*ν)
    (second : ‖secondVariation p x 1 1-(0,positionCurvature φ x)‖ ≤ Q*h*ν)
    (slope : |deriv φ (p x).1| ≤ 1) (curv : |positionCurvature φ (p x).1| ≤ 2*D)
    (shift : |positionCurvature φ (p x).1-positionCurvature φ x| ≤ L*|(p x).1-x|) :
    |secondVariation (fun u => dividedHeight φ ν (p u)) x 1 1| ≤
      (2*Q+L*C+2*D*C*(C*H+2))*h := by
  let X := fun u => (p u).1
  let Y := fun u => (p u).2
  let N := fun u => dividedHeight φ ν (p u)
  let b := positionCurvature φ
  let t := (fderiv ℝ p x 1).1
  let k := secondVariation p x 1 1
  let s := C*h*ν
  have nonneg : 0 ≤ s := by dsimp [s]; positivity
  have dx : fderiv ℝ X x 1 = t := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1)
    (pr.differentiableAt (by decide)).hasFDerivAt.fst.fderiv
  let scale := ν • ContinuousLinearMap.id ℝ ℝ
  have eq : (fun u => scale (N u)) = fun u => Y u-φ (X u) := by
    funext u
    change ν*((Y u-φ (X u))/ν) = _
    field_simp
  have nr : ContDiffAt ℝ 2 N x := (pr.snd.sub (g.comp x pr.fst)).div_const ν
  have law := congrArg (fun f : ℝ → ℝ => secondVariation f x 1 1) eq
  rw [SecondVariation.linear_comp scale nr, SecondVariation.sub (f := Y) (g := fun u => φ (X u)) pr.snd (g.comp x pr.fst),
    SecondVariation.comp (g := X) g pr.fst,dx,scalar_second φ (X x) t,
    show secondVariation X x 1 1 = k.1 from SecondVariation.linear_comp (.fst ℝ ℝ ℝ) pr 1 1,
    show secondVariation Y x 1 1 = k.2 from SecondVariation.linear_comp (.snd ℝ ℝ ℝ) pr 1 1,
    fderiv_eq_deriv_mul] at law
  have expr : ν*secondVariation N x 1 1 =
      (k.2-b x) - deriv φ (X x)*k.1 + (b x-b (X x)) - (t^2-1)*b (X x) := by
    change ν*secondVariation N x 1 1 = k.2-(deriv φ (X x)*k.1+t^2*b (X x)) at law
    rw [law]; ring
  have px : |k.1| ≤ Q*h*ν := by simpa [k] using (norm_fst_le _).trans second
  have py : |k.2-b x| ≤ Q*h*ν := (norm_snd_le _).trans second
  have sH : s ≤ C*H := (mul_le_of_le_one_right (mul_nonneg cp hp) ν1).trans (mul_le_mul_of_nonneg_left hH cp)
  have ft : |t-1| ≤ s := first
  have plus : |t+1| ≤ C*H+2 := by
    rw [show t+1 = (t-1)+2 by ring]
    exact (abs_add_le ..).trans (by rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith)
  have square : |t^2-1| ≤ s*(C*H+2) := by
    rw [show t^2-1 = (t-1)*(t+1) by ring,abs_mul]
    exact mul_le_mul ft plus (abs_nonneg _) nonneg
  have sh : |b x-b (X x)| ≤ L*s := by
    rw [abs_sub_comm]; exact shift.trans (mul_le_mul_of_nonneg_left travel lp)
  have qn := (norm_nonneg _).trans second
  have e := congrArg abs expr
  rw [abs_mul,abs_of_pos νp] at e
  apply (le_of_mul_le_mul_left ?_ νp : |secondVariation N x 1 1| ≤ _)
  rw [e]
  apply (abs_sub ..).trans
  apply (add_le_add ((abs_add_le ..).trans (add_le_add (abs_sub ..) le_rfl)) le_rfl).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (add_le_add (add_le_add py (mul_le_mul slope px (abs_nonneg _) zero_le_one)) sh)
    (mul_le_mul square curv (abs_nonneg _) ((abs_nonneg _).trans square))).trans_eq (by dsimp [s]; ring)

private theorem second_stage_rows {n : ℕ} {T : Table n} {q : ℝ → Plane} {S : Fin n → ℝ → Plane}
    {F : Plane × Plane → Plane} {par : Plane} {τ ν B K M x : ℝ} {a : Plane}
    (qr : ContDiffAt ℝ 2 q x) (sr : ∀ j, ContDiffAt ℝ 2 (S j) x)
    (fr : ∀ j, ContDiffAt ℝ 2 F (S j x,par))
    (rows : ∀ᶠ y in 𝓝 x, ∀ i, S i y = q y+τ • ∑ j, T.1 i j • slowScale ν (F (S j y,par)))
    (input : secondVariation q x 1 1 = a)
    (rk : A06.RowBound T.1 B) (wt : ∑ j, |T.2.1 j| ≤ B)
    (νb : ν ∈ Icc 0 1) (bp : 0 ≤ B) (kp : 0 ≤ K) (mp : 0 ≤ M)
    (small : |τ| *B*K ≤ 1/2) (db : ∀ j, ‖fderiv ℝ F (S j x,par)‖ ≤ K)
    (seed : ∀ j, ‖slowScale ν (rateAcceleration F (S j x,par) (fderiv ℝ (S j) x 1,0) (a,0))‖ ≤ M*ν) :
    let p := fun y => q y+τ • ∑ j, T.2.1 j • slowScale ν (F (S j y,par))
    ‖secondVariation p x 1 1-a‖ ≤ 2*|τ| *B*(M*ν) := by
  let W := fun j y => (S j y,par)
  let rate := fun j y => slowScale ν (F (W j y))
  let l := fun j => secondVariation (S j) x 1 1-a
  let k := fun j => secondVariation (rate j) x 1 1
  have wr (j) : ContDiffAt ℝ 2 (W j) x := (sr j).prodMk contDiffAt_const
  have rr (j) : ContDiffAt ℝ 2 (rate j) x := (slowScale ν).contDiff.contDiffAt.comp x ((fr j).comp x (wr j))
  have rateBound (j) : ‖k j‖ ≤ K*‖l‖+M*ν := by
    have dw := ((sr j).differentiableAt (by decide)).hasFDerivAt.prodMk (hasFDerivAt_const par x)
    have eq : k j = slowScale ν (fderiv ℝ F (W j x) (l j,0)) +
        slowScale ν (rateAcceleration F (W j x) (fderiv ℝ (S j) x 1,0) (a,0)) := by
      change secondVariation (fun y => slowScale ν (F (W j y))) x 1 1 = _
      rw [SecondVariation.linear_comp (slowScale ν) (f := fun y => F (W j y)) ((fr j).comp x (wr j)),
        SecondVariation.comp (g := W j) (fr j) (wr j),
        show secondVariation (W j) x 1 1 = _ from SecondVariation.prod (sr j) (contDiffAt_const (c := par)) 1 1,
        show secondVariation (fun _ : ℝ => par) x 1 1 = 0 by simp [SecondVariation.apply_eq],
        show fderiv ℝ (W j) x = _ from dw.fderiv]
      rw [show (secondVariation (S j) x 1 1,(0:Plane)) = (l j,0)+(a,0) by simp [l],rateAcceleration]
      simp only [map_add,add_assoc]
      rfl
    rw [eq]
    exact (norm_add_le ..).trans (add_le_add ((slowScale_bound νb _).trans
      (((fderiv ℝ F (W j x)).le_of_opNorm_le (db j) _).trans (mul_le_mul_of_nonneg_left
        (by simpa [Prod.norm_def] using norm_le_pi_norm l j) kp))) (seed j))
  have lr (i) : l i = τ • ∑ j, T.1 i j • k j := by
    dsimp only [l]
    rw [SecondVariation.congr (rows.mono fun _ hy => hy i),SecondVariation.row qr rr,input,add_sub_cancel_left]
  have out := (SecondVariation.forced_rows bp kp (mul_nonneg mp νb.1) small rk wt rateBound lr).2
  dsimp only
  rw [SecondVariation.row qr rr,input,add_sub_cancel_left]
  exact out


/-- Unit position direction at fixed detuning and divided height. -/
def positionAxis : Plane × ℝ := ((1,0),0)

variable {ρ Ω : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
variable {R H A d K η B W : ℝ}

/-- The physical position Hessian of the base increment is O(hν). After subtracting
the transported critical height, the divided normal position Hessian is O(h). -/
theorem uniform_divided_position_second (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (geo : CollarChartBounds Ω G F U φ R H A d K η B W)
    (valid : U.valid) (d8 : U.δ ≤ 1/8) (a1 : 1 ≤ A) :
    ∃ C > (0:ℝ), ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Icc 0 H, ∀ w,
      ∀ z ∈ chartRectangle U, ∀ v, |v| ≤ A+1 →
      let p := fun s : Plane × ℝ => chartOutput (oriented (F.atParam θ) w) J (φ J) d
        (r^2) (w.sign*h) s.2 s.1
      |secondVariation (fun s => (p s).1) (z,v) positionAxis positionAxis| ≤ C*h*r^2 ∧
      |secondVariation (fun s => dividedHeight (φ J) (r^2) (p s)) (z,v) positionAxis positionAxis| ≤ C*h := by
  have box := geo.field
  have dpos := box.radius_pos
  have kp : 0 ≤ K := by linarith [box.bound_one]
  have bp : 0 ≤ B := by linarith [geo.budget]
  obtain ⟨D,d1,jets⟩ := uniform_rate_derivative hΩ hn box
  have dp : 0 ≤ D := by linarith
  obtain ⟨P,pp,hessLip⟩ := uniform_rate_hessian_lipschitz hΩ hn box
  obtain ⟨C₀,cp,cells⟩ := uniform_joint_base_cells hΩ hn geo valid d8 a1
  let Q := A+W+2
  let H₁ := max H 1
  let V₁ := C₀*H₁
  let L := 12*D^2+2*P
  let M := D*(2*Q)*(2*D)+D*V₁*((1+V₁)+1)+P*(2*Q) + (K*(2*D)+D)
  let Q₂ := 2*B*M
  have Q1 : 1 ≤ Q := by dsimp [Q]; linarith [geo.width]
  have qp : 0 ≤ Q := by linarith
  have H1 : 0 ≤ H₁ := zero_le_one.trans (le_max_right ..)
  have vp : 0 ≤ V₁ := mul_nonneg cp.le H1
  have lp : 0 ≤ L := by dsimp [L]; positivity
  have mp : 0 ≤ M := by dsimp [M]; positivity
  have q₂p : 0 ≤ Q₂ := by dsimp [Q₂]; positivity
  let C := 1+Q₂+(2*Q₂+L*C₀+2*D*C₀*(C₀*H₁+2))
  have cpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C,cpos,?_⟩
  intro J hJ θ r hr h hh w z hz v hv
  let ν := r^2
  let τ := w.sign*h
  let T := oriented (F.atParam θ) w
  let x := z.1
  let base := fun u : ℝ => (u,z.2)
  let q := fun u => chartInput (φ J) ν v (base u)
  let par := chartParams ν z
  let c := criticalPoint (φ J) x
  let t := positionVelocity (φ J) x
  let b := positionCurvature (φ J) x
  let a : Plane := (0,b)
  let S := fun u => chartStages T J (φ J) d ν τ v (base u)
  let out := fun u => chartOutput T J (φ J) d ν τ v (base u)
  let rate := physicalRates J
  let V := vector J ν (ν*z.2)
  have hp := hh.1
  have hH := hh.2.trans (le_max_left H 1)
  have νp : 0 < ν := sq_pos_of_pos hr.1
  obtain ⟨ν1,vr,lr⟩ := geo.radii r hr
  have νb : ν ∈ Icc (0:ℝ) 1 := ⟨νp.le,ν1⟩
  obtain ⟨rk,wt⟩ := geo.tables θ w
  have sgn : |w.sign| = 1 := by cases w <;> norm_num [Wing.sign]
  have ht : |τ| = h := by simp [τ,abs_mul,sgn,abs_of_nonneg hp]
  have step := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.2 bp) kp).trans geo.steps
  have small : h*B*K ≤ 1/2 := by linarith only [step,d8]
  have δp := valid.1
  have room := geo.room
  have hx : |x| ≤ 5*U.δ/2 := abs_le.mpr hz.1
  have xi : |x| < 3*U.δ := by linarith
  have gr := geo.graph J hJ
  obtain ⟨reg,db,jac⟩ := jets J hJ
  have lip := hessLip J hJ
  obtain ⟨curve,shift⟩ := critical_curvature_bounds box geo.tolerance hJ δp d8 room gr reg dp pp jac lip
  obtain ⟨cn,cancel,_⟩ := critical_acceleration box geo.tolerance hJ room gr reg xi
  have cn' : ‖c‖ < 3*d/4 := cn.trans_lt (by linarith)
  have tan := (critical_tangent_bounds box geo.tolerance hJ δp d8 room gr reg dp jac).1
  have tn : ‖t‖ ≤ 1 := norm_prod_le_iff.mpr ⟨(tan _ xi).1,by change ‖(0:Plane)‖ ≤ 1; simp⟩
  have an : ‖(a,(0:Plane))‖ ≤ 2*D := by simpa [a,b,Prod.norm_def] using curve x xi
  have accel : (a,(0:Plane)) = b • verticalAxis := by ext <;> simp [a,verticalAxis]
  have psmall (bound : ℝ) (h₁ : ν ≤ bound) (h₂ : ν*|z.2| ≤ bound) : ‖par‖ ≤ bound := by
    apply norm_prod_le_iff.mpr
    exact ⟨(abs_of_pos νp).trans_le h₁,by change |ν*z.2| ≤ _; rwa [abs_mul,abs_of_pos νp]⟩
  have lcap := mul_le_mul_of_nonneg_left (geo.detuning _ hz.2) νp.le
  have pn : ‖par‖ ≤ d/8 := psmall _ ((le_mul_of_one_le_right νp.le geo.width).trans lr) (lcap.trans lr)
  have pnQ : ‖par‖ ≤ Q*ν := psmall _ (le_mul_of_one_le_left νp.le Q1)
    (lcap.trans (by rw [mul_comm]; apply mul_le_mul_of_nonneg_right _ νp.le; dsimp [Q]; linarith))
  have qn : ‖q x‖ < d/2 := by
    rw [Prod.norm_def,max_lt_iff]
    refine ⟨xi.trans room,?_⟩
    change |φ J x+ν*v| < _
    apply (abs_add_le ..).trans_lt
    rw [abs_mul,abs_of_pos νp]
    linarith only [(gr _ xi.le).1,mul_le_mul_of_nonneg_left (show |v| ≤ A+2 by linarith) νp.le,vr,
      show ν = r^2 from rfl,dpos]
  have qc : ‖q x-c.1‖ ≤ Q*ν := by
    apply norm_prod_le_iff.mpr
    constructor
    · change |x-x| ≤ _; simp; positivity
    · change |φ J x+ν*v-φ J x| ≤ _
      rw [add_sub_cancel_left,abs_mul,abs_of_pos νp,mul_comm]
      exact mul_le_mul_of_nonneg_right (hv.trans (by dsimp [Q]; linarith [geo.width])) νp.le
  have nearC : ‖(q x,par)-c‖ ≤ Q*ν := norm_prod_le_iff.mpr ⟨qc,by simpa [c,criticalPoint] using pnQ⟩
  have state : ‖(q x,par)‖ ≤ d := norm_prod_le_iff.mpr ⟨qn.le.trans (by linarith),pn.trans (by linarith)⟩
  have slice := field_slice hΩ hn box geo.tolerance.1 hJ νb
    ((le_abs_self ν).trans (((norm_fst_le par).trans pn).trans (by linarith)))
    (((norm_snd_le par).trans pn).trans (by linarith))
  have sec := (norm_fst_le _).trans ((rates_secant box hJ state (cn.trans (by linarith))).trans
    (mul_le_mul_of_nonneg_left nearC kp))
  change |(rate (q x,par)).1-(parts J 0 0 (x,φ J x)).1| ≤ _ at sec
  rw [(gr _ xi.le).2.1,sub_zero] at sec
  have speed : ‖V (q x)‖ ≤ K*Q*ν := by
    apply norm_prod_le_iff.mpr
    refine ⟨sec.trans_eq (by ring),?_⟩
    change |ν*(parts J ν (ν*z.2) (q x)).2| ≤ _
    rw [abs_mul,abs_of_pos νp,mul_comm]
    have sz := box.bounded J hJ (q x) ν (ν*z.2) (coords_le (qn.le.trans (by linarith))
      (((norm_fst_le par).trans pn).trans (by linarith)) (((norm_snd_le par).trans pn).trans (by linarith)))
    exact mul_le_mul_of_nonneg_right (((norm_snd_le _).trans sz).trans (le_mul_of_one_le_right kp Q1)) νp.le
  have pathAt {u : ℝ} (hu : ‖q u‖ ≤ d/2) := stage_path T V dpos hp geo.budget box.bound_one rk small
    (by linarith only [step,room,dpos]) slice.bounded slice.lip (q u) hu
  obtain ⟨path⟩ := pathAt qn.le
  have sel : S x = path.stages τ := boxStages_path path ht.le
  have endpoint : out x = path.out τ := by change stepOutput _ _ _ _ (S x) = _; rw [sel]; rfl
  have travel (i) : ‖S x i-q x‖ ≤ Q*ν := by
    have tr := (path.travel τ ht.le i).trans (mul_le_mul_of_nonneg_left speed (by positivity))
    rw [← sel,ht] at tr
    nlinarith only [tr,mul_le_mul_of_nonneg_right small (mul_nonneg qp νp.le)]
  have sz (i) : ‖(S x i,par)‖ < 3*d/4 := by
    rw [Prod.norm_def,max_lt_iff]
    refine ⟨?_,pn.trans_lt (by linarith)⟩
    have tr := (path.travel τ ht.le i).trans (mul_le_mul_of_nonneg_left
      (slice.bounded (q x) (qn.le.trans (by linarith))) (by positivity))
    rw [← sel,ht] at tr
    linarith only [tr,qn,step,room,dpos,norm_le_norm_sub_add (S x i) (q x)]
  have sc (i) : ‖(S x i,par)-c‖ ≤ (2*Q)*ν := norm_prod_le_iff.mpr
    ⟨(norm_sub_le_norm_sub_add_norm_sub (S x i) (q x) c.1).trans (by linarith only [travel i,qc]),
      by change ‖par-(0:Plane)‖ ≤ _; rw [sub_zero]; linarith only [pnQ,mul_nonneg qp νp.le]⟩
  have xo : |(out x).1| < 3*U.δ := by
    have tr := (norm_fst_le _).trans (path.output_bound ht.le kp wt slice.bounded)
    rw [← endpoint,ht] at tr
    change |(out x).1-x| ≤ h*(B*K) at tr
    have tri : |(out x).1| ≤ |(out x).1-x|+|x| := norm_le_norm_sub_add (out x).1 x
    linarith only [tr,step,δp,hx,tri]
  obtain ⟨cell,joint⟩ := cells J hJ θ r hr h hh w z hx hz.2 v hv
  have dbase : HasDerivAt base ((1,0):Plane) x := (hasDerivAt_id x).prodMk (hasDerivAt_const x z.2)
  have baseR : ContDiff ℝ ω base := contDiff_id.prodMk contDiff_const
  have sr (j) : ContDiffAt ℝ 2 (fun u => S u j) x :=
    ((contDiffAt_pi.mp cell.stage_regular j).comp x baseR.contDiffAt).of_le (by simp)
  have col (i) : ‖(fderiv ℝ (fun u => S u i) x 1, (0:Plane))-t‖ ≤ V₁*ν := by
    have ds := hasDerivAt_pi.mp ((cell.stage_regular.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x dbase) i
    have dv : fderiv ℝ (fun u => S u i) x 1 =
        (fderiv ℝ (chartStages T J (φ J) d ν τ v) z (1,0)) i := by
      rw [fderiv_apply_one_eq_deriv]; exact ds.deriv
    rw [dv]
    have col := cell.stage_variation ((1,0):Plane) (by norm_num [Prod.norm_def]) i
    have bd := col.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH cp.le) νp.le)
    simpa [t,positionVelocity,Prod.norm_def] using bd
  have hess {y : Plane × Plane} (hy : ‖y‖ < 3*d/4) : ‖fderiv ℝ (fderiv ℝ rate) y‖ ≤ D := by
    apply norm_fderiv_le_of_lip' ℝ dp
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with u hu
    exact jac _ _ hu.le hy.le
  have ref : ‖slowScale ν (rateAcceleration rate c t (a,0))‖ ≤ (K*(2*D)+D)*ν := by
    let f := rateAcceleration rate c t (a,0)
    have fast : f.1 = 0 := by rw [show f = rateAcceleration rate c t (a,0) from rfl,accel]; exact cancel
    let H₂ := fderiv ℝ (fderiv ℝ rate) c
    have bd : ‖f‖ ≤ K*(2*D)+D := by
      simp only [f,rateAcceleration,SecondVariation.apply_eq]
      exact (norm_add_le ..).trans (add_le_add
        (((fderiv ℝ rate c).le_of_opNorm_le (db _ (cn'.trans (by linarith))) _).trans (mul_le_mul_of_nonneg_left an kp))
        (((H₂ t).le_of_opNorm_le ((H₂.le_of_opNorm_le (hess cn') t).trans (mul_le_of_le_one_right dp tn)) t).trans
          (mul_le_of_le_one_right dp tn)))
    apply norm_prod_le_iff.mpr
    exact ⟨by change |f.1| ≤ _; rw [fast,abs_zero]; positivity,by
      change |ν*f.2| ≤ _; rw [abs_mul,abs_of_pos νp,mul_comm]
      exact mul_le_mul_of_nonneg_right ((norm_snd_le f).trans bd) νp.le⟩
  have seed (i) : ‖slowScale ν (rateAcceleration rate (S x i,par)
      (fderiv ℝ (fun u => S u i) x 1,0) (a,0))‖ ≤ M*ν := by
    let u : Plane × Plane := (fderiv ℝ (fun u => S u i) x 1,0)
    have un : ‖u‖ ≤ 1+V₁ := by
      linarith only [norm_le_norm_sub_add u t,col i,tn,mul_le_of_le_one_right vp ν1]
    have err := rateAcceleration_secant dp pp (sc i) (col i) tn un an (jac _ _ (sz i).le cn'.le)
      (hess (sz i)) (lip _ _ (sz i).le cn'.le _ _)
    let f := rateAcceleration rate (S x i,par) u (a,0)
    let g := rateAcceleration rate c t (a,0)
    have tri := norm_le_norm_sub_add (slowScale ν f) (slowScale ν g)
    rw [← map_sub] at tri
    change ‖slowScale ν f‖ ≤ _
    linarith only [tri,(slowScale_bound νb _).trans err,ref,
      show M*ν = (D*(2*Q)*(2*D)+D*V₁*((1+V₁)+1)+P*(2*Q))*ν+(K*(2*D)+D)*ν by dsimp [M]; ring]
  have gx := (gr _ xi.le).2.2.1
  have qr : ContDiffAt ℝ 2 q x := contDiffAt_id.prodMk ((gx.of_le (by simp)).add contDiffAt_const)
  have rows : ∀ᶠ y in 𝓝 x, ∀ i, S y i = q y+τ • ∑ j, T.1 i j • slowScale ν (rate (S y j,par)) := by
    filter_upwards [qr.continuousAt.norm.eventually_lt continuousAt_const qn] with y hy
    obtain ⟨p⟩ := pathAt hy.le
    change ∀ i, S y i = q y+τ • ∑ j, T.1 i j • V (S y j)
    rw [show S y = p.stages τ from boxStages_path p ht.le]
    exact p.rows τ ht.le
  have inp : secondVariation q x 1 1 = a := by
    change secondVariation (fun u : ℝ => (u,φ J u+ν*v)) x 1 1 = _
    rw [SecondVariation.prod (f := fun u : ℝ => u) (g := fun u => φ J u+ν*v) contDiffAt_id
        ((gx.of_le (by simp)).add contDiffAt_const),
      SecondVariation.add (f := φ J) (g := fun _ => ν*v) (gx.of_le (by simp)) contDiffAt_const,
      show secondVariation (fun u : ℝ => u) x 1 1 = 0 from SecondVariation.linear (.id ℝ ℝ) _ _ _]
    simp [a,b,positionCurvature,SecondVariation.apply_eq]
  have second := second_stage_rows (T := T) (S := fun j u => S u j) qr sr
    (fun j => (reg _ ((sz j).le.trans (by linarith))).of_le (by simp)) rows inp rk wt νb bp kp mp
    (ht ▸ small) (fun j => db _ ((sz j).trans (by linarith))) seed
  change ‖secondVariation out x 1 1-a‖ ≤ 2*|τ| *B*(M*ν) at second
  rw [ht] at second
  have diff₂ := second.trans_eq (show 2*h*B*(M*ν) = Q₂*h*ν by dsimp [Q₂]; ring)
  have pr : ContDiffAt ℝ 2 out x := (cell.output_regular.comp x baseR.contDiffAt).of_le (by simp)
  have first : |(fderiv ℝ out x 1).1-1| ≤ C₀*h*ν := by
    let f := chartOutput T J (φ J) d ν τ v
    have df := (cell.output_regular.differentiableAt (by decide)).hasFDerivAt
    have eq₁ : fderiv ℝ out x 1 = fderiv ℝ f z (1,0) := by
      rw [fderiv_apply_one_eq_deriv]; exact (df.comp_hasDerivAt x dbase).deriv
    have h := (fderiv ℝ (fun u => (f u).1-u.1) z).le_of_opNorm_le cell.L11 ((1,0):Plane)
    rw [show fderiv ℝ (fun u => (f u).1-u.1) z = _ from (df.fst.sub hasFDerivAt_fst).fderiv] at h
    rw [eq₁]
    simpa [Prod.norm_def] using h
  have xb : |secondVariation (fun u => (out u).1) x 1 1| ≤ Q₂*h*ν := by
    rw [show secondVariation (fun u => (out u).1) x 1 1 = _ from SecondVariation.linear_comp (.fst ℝ ℝ ℝ) pr 1 1]
    simpa [a] using (norm_fst_le _).trans diff₂
  have nb := output_position_height pr ((gr _ xo.le).2.2.1.of_le (by simp)) νp ν1 hp hH cp.le lp
    cell.travel first diff₂ ((norm_snd_le _).trans (tan _ xo).1) (curve _ xo) (shift _ _ xi xo)
  let line := fun u : ℝ => (base u,v)
  have lin : ContDiff ℝ 2 line := (baseR.prodMk contDiff_const).of_le (by simp)
  have dl : HasDerivAt line positionAxis x := dbase.prodMk (hasDerivAt_const x v)
  have transfer {f : Plane × ℝ → ℝ} (regf : ContDiffAt ℝ 2 f (z,v)) :
      secondVariation (fun u => f (line u)) x 1 1 = secondVariation f (z,v) positionAxis positionAxis := by
    have ld : fderiv ℝ line x 1 = positionAxis := by rw [fderiv_apply_one_eq_deriv]; exact dl.deriv
    let A : ℝ →L[ℝ] Plane × ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight positionAxis
    have leq : line = fun u => (((0,z.2),v):Plane × ℝ)+A u := by ext <;> simp [line,base,A,positionAxis]
    rw [SecondVariation.comp (g := line) regf lin.contDiffAt,ld,show secondVariation line x 1 1 = 0 from
      leq ▸ SecondVariation.affine A _ x 1 1,map_zero,zero_add]
  dsimp only
  rw [← transfer (joint.endpoint.fst.of_le (by simp)),← transfer (joint.height.of_le (by simp))]
  have grow : Q₂ ≤ C := by dsimp [C]; linarith only [q₂p,mul_nonneg lp cp.le,
    show 0 ≤ 2*D*C₀*(C₀*H₁+2) by positivity]
  constructor
  · exact xb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right grow hp) νp.le)
  · exact nb.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [q₂p]) hp)

end
end RKPilot.SmallStep.CompactFold
