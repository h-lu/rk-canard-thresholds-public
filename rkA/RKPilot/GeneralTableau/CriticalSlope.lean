module
public import RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.Field
import all RKPilot.GeneralTableau.Collar
import Mathlib.Analysis.Analytic.Order

/-! The critical graph on a neighbourhood of the two physical collars. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Asymptotics Physical
open scoped Topology ContDiff
noncomputable section
variable {ρ Ω : Radii} {G : Set (Data ρ)}

private def errorXY (J : Data ρ) (x y : ℂ) : ℂ :=
  (rates J ![x,y,0,0]).1 - x^2

/-- The cubic error on a parabolic box, including complex horizontal discs
on which the horizontal derivative will be estimated. -/
private theorem parabolic_box (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) :
    ∃ a > (0:ℝ), ∃ M > (0:ℝ), ∀ J ∈ G, ∀ s ∈ Ioo (0:ℝ) a, ∀ x y : ℂ,
      ‖x‖ ≤ 4*s → ‖y‖ ≤ 32*s^2 →
      ![x,y,0,0] ∈ disc ρ ∧ ‖errorXY J x y‖ ≤ M*s^3 := by
  obtain ⟨d,dp,d1,inc⟩ := complex_box hΩ
  have inc' : closedBall (0:C4) (4*d) ⊆ disc ρ := fun z hz i => (inc hz i).trans (hΩ i).2
  obtain ⟨N,n1,bound⟩ := rates_bounded hn inc'
  let a := d/32
  have ap : 0 < a := by dsimp [a]; positivity
  have a1 : a ≤ 1 := by dsimp [a]; linarith
  refine ⟨a,ap,(N+16)/a^3,by positivity,?_⟩
  intro J hJ s hs x y hx hy
  let X := x/(s:ℂ)
  let Y := y/(s:ℂ)^2
  have ss : (s:ℂ) ≠ 0 := by exact_mod_cast hs.1.ne'
  have Xb : ‖X‖ ≤ 4 := by
    simpa [X,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.1,div_le_iff₀ hs.1] using hx
  have Yb : ‖Y‖ ≤ 32 := by
    simpa [Y,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.1,
      div_le_iff₀ (sq_pos_of_pos hs.1)] using hy
  let z := fun t : ℂ => (![t*X,t^2*Y,0,0] : C4)
  have zreg (t : ℂ) : ContDiffAt ℂ ω z t := by
    apply contDiffAt_pi.mpr; intro i; fin_cases i <;> dsimp [z] <;> fun_prop
  have room {t : ℂ} (ht : ‖t‖ < a) : z t ∈ closedBall 0 (4*d) := by
    rw [mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    have ht2 : ‖t‖^2 ≤ a := by nlinarith [mul_le_mul_of_nonneg_left (ht.le.trans a1) (norm_nonneg t)]
    intro i
    fin_cases i
    · change ‖t*X‖ ≤ _
      rw [norm_mul]
      have := mul_le_mul ht.le Xb (norm_nonneg _) ap.le
      dsimp [a] at this; linarith
    · change ‖t^2*Y‖ ≤ _
      rw [norm_mul,norm_pow]
      have := mul_le_mul ht2 Yb (norm_nonneg _) ap.le
      dsimp [a] at this; linarith
    all_goals change ‖(0:ℂ)‖ ≤ _; simp; linarith
  let R := fun t => extend J.2.1 (z t)
  let e := fun t : ℂ => errorXY J (t*X) (t^2*Y)
  have hj := (hn.2.2.2 J hJ).1
  have rjet (k : ℕ) (hk : k < 3) : iteratedDeriv k R 0 = 0 := by
    have eq : (fun t : ℂ => fun i : Fin 4 => t^(if i=0 then 1 else 2 : ℕ)*(![X,Y,0,0] : C4) i) = z := by
      funext t i; fin_cases i <;> simp [z]
    have raw := hj.2.2 (![X,Y,0,0] : C4) k (by omega : k < 4)
    convert raw using 2
    funext t; exact congrArg (extend J.2.1) (congrFun eq t).symm
  have ar : AnalyticAt ℂ R 0 := (hj.1 _ (inc' (room (by simpa using ap)))).comp (zreg 0).analyticAt
  obtain ⟨g,hg,fg⟩ := (natCast_le_analyticOrderAt ar).mp
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ar).mpr rjet)
  have big : R =O[𝓝 0] fun t : ℂ => t^3 := by
    have b := (isBigO_refl (fun t : ℂ => t^3) (𝓝 0)).mul (hg.continuousAt.tendsto.isBigO_one ℂ)
    exact b.congr' (by filter_upwards [fg] with t ht; simpa using ht.symm) (by simp)
  let c : ℂ := J.1 0*X^3 + J.1 1*X*Y
  have ee (t : ℂ) : e t = c*t^3+R t := by simp [e,errorXY,rates,c,R,z]; ring
  have z0 : z 0 = 0 := by ext i; fin_cases i <;> simp [z]
  have ez : e 0 = 0 := by rw [ee]; simp [R,z0,zero_remainder (by decide) hj]
  have little : (fun t => e t-e 0) =o[𝓝 0] (fun t : ℂ => ‖t-0‖^2) := by
    have h := isLittleO_pow_pow (𝕜 := ℂ) (by decide : 2 < 3)
    simpa [ez,ee,norm_pow] using ((h.const_mul_left c).add (big.trans_isLittleO h)).norm_right
  have ediff : DifferentiableOn ℂ e (ball 0 a) := by
    intro t ht
    have an := (rates_analytic hn hJ (inc' (room (mem_ball_zero_iff.mp ht)))).comp (zreg t).analyticAt
    exact ((analyticAt_fst.comp an).differentiableAt.sub (by fun_prop : DifferentiableAt ℂ (fun t : ℂ => (t*X)^2) t)).differentiableWithinAt
  have maps : MapsTo e (ball 0 a) (closedBall (e 0) (N+16)) := by
    intro t ht
    rw [ez,mem_closedBall,dist_zero_right]
    have t1 := (mem_ball_zero_iff.mp ht).le.trans a1
    have x4 : ‖t*X‖ ≤ 4 := by rw [norm_mul]; simpa using mul_le_mul t1 Xb (norm_nonneg _) zero_le_one
    apply (norm_sub_le ..).trans
    rw [norm_pow]
    nlinarith only [(norm_fst_le (rates J (z t))).trans (bound J hJ _ (room (mem_ball_zero_iff.mp ht))),
      sq_le_sq' (by linarith [norm_nonneg (t*X)]) x4]
  have sbox : (s:ℂ) ∈ ball 0 a := by simpa [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos hs.1] using hs.2
  have backx : (s:ℂ)*X = x := by dsimp [X]; field_simp
  have backy : (s:ℂ)^2*Y = y := by dsimp [Y]; field_simp
  refine ⟨by simpa only [z,backx,backy] using inc' (room (mem_ball_zero_iff.mp sbox)),?_⟩
  have b := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO ediff maps little sbox
  rw [ez,dist_zero_right,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.1] at b
  simpa only [e,backx,backy] using
    b.trans_eq (show (N+16)*(s/a)^3 = (N+16)/a^3*s^3 by ring)


private theorem xy_real (J : Data ρ) (x y : ℝ) :
    (parts J 0 0 (x,y)).1 = x^2-y+(errorXY J x y).re := by
  rw [rates_real]
  simp [errorXY,coords,Complex.sub_re,← Complex.ofReal_pow]

private theorem horizontal_error {J : Data ρ} {x y s M : ℝ} (sp : 0 < s)
    (hx : |x| ≤ 3*s) (hn : normalized G) (hJ : J ∈ G)
    (est : ∀ t : ℂ, ‖t‖ ≤ 4*s → ![t,(y:ℂ),0,0] ∈ disc ρ ∧ ‖errorXY J t y‖ ≤ M*s^3) :
    ∃ e : ℝ, |e| ≤ 2*M*s^2 ∧
      HasDerivAt (fun t : ℝ => (parts J 0 0 (t,y)).1) (2*x+e) x := by
  let f := fun t : ℂ => errorXY J t y
  have an {t : ℂ} (ht : ‖t‖ ≤ 4*s) : AnalyticAt ℂ f t := by
    have c : ContDiffAt ℂ ω (fun t : ℂ => (![t,(y:ℂ),0,0] : C4)) t := by
      apply contDiffAt_pi.mpr; intro i; fin_cases i <;> simp <;> fun_prop
    exact ((analyticAt_fst.comp (rates_analytic hn hJ (est t ht).1)).comp (f := fun t : ℂ => (![t,(y:ℂ),0,0] : C4)) c.analyticAt).sub (by fun_prop : AnalyticAt ℂ (fun t : ℂ => t^2) t)
  have xc : ‖(x:ℂ)‖ ≤ 4*s := by simpa [Real.norm_eq_abs] using hx.trans (by linarith : 3*s ≤ 4*s)
  have domain {t : ℂ} (ht : t ∈ ball (x:ℂ) s) : ‖t‖ ≤ 4*s := by
    rw [mem_ball,dist_eq_norm] at ht
    have h := norm_le_norm_sub_add t (x:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at h; linarith
  have b := Complex.norm_deriv_le_div_of_mapsTo_ball (f := f)
    (fun t ht => (an (domain ht)).differentiableAt.differentiableWithinAt)
    (R₂ := 2*M*s^3) (fun t ht => by
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le ..).trans (by linarith only [(est t (domain ht)).2,(est x xc).2])) sp
  refine ⟨(deriv f x).re,(Complex.abs_re_le_norm _).trans (b.trans_eq (by field_simp)),?_⟩
  have df := (an xc).differentiableAt.hasDerivAt.real_of_complex
  have dp := (((hasDerivAt_id x).pow 2).sub_const y).fun_add df
  simpa [xy_real,f] using dp

/-- Vertical derivative of the fast field, on the interior of the common box.
The estimate is unaffected by a fixed detuning or a positive radius. -/
theorem fast_vertical {d K η ε lam : ℝ} (box : FieldBox Ω ρ G d K η)
    (hη : 0 ≤ η) {J : Data ρ} (hJ : J ∈ G) {z : Plane} (hz : ‖z‖ < d)
    (he : |ε| ≤ d) (hl : |lam| ≤ d)
    (hf : DifferentiableAt ℝ (fun y => (parts J ε lam (z.1,y)).1) z.2) :
    |1+deriv (fun y => (parts J ε lam (z.1,y)).1) z.2| ≤ η := by
  let f := fun y : ℝ => (parts J ε lam (z.1,y)).1
  have dy := (norm_snd_le z).trans_lt hz
  have dx := (norm_fst_le z).trans_lt hz
  have c : ∀ᶠ y : ℝ in 𝓝 z.2, |y| < d :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const dy
  have bound : ∀ᶠ y in 𝓝 z.2, ‖(y+f y)-(z.2+f z.2)‖ ≤ η*‖y-z.2‖ := by
    filter_upwards [c] with y hy
    have b := box.transverse J hJ (z.1,y) z ε ε lam lam rfl
      (coords_le (norm_prod_le_iff.mpr ⟨dx.le,hy.le⟩) he hl) (coords_le hz.le he hl)
    apply b.trans
    apply mul_le_mul_of_nonneg_left _ hη
    exact (coords_fixed ..).trans (norm_prod_le_iff.mpr ⟨by simp,le_rfl⟩)
  have dsum := ((hasDerivAt_id z.2).fun_add hf.hasDerivAt).deriv
  change deriv (fun y => y+f y) z.2 = _ at dsum
  simpa only [dsum,Real.norm_eq_abs] using norm_deriv_le_of_lip' hη bound

private theorem implicit_graph {f : Plane → ℝ} {φ : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ω f (x,φ x)) (hc : ContinuousAt φ x)
    (hz : ∀ᶠ t in 𝓝 x, f (t,φ t) = f (x,φ x))
    (hy : (fderiv ℝ f (x,φ x)) (0,1) ≠ 0) :
    ContDiffAt ℝ ω φ x ∧
      (fderiv ℝ f (x,φ x)) (1,0) + deriv φ x * (fderiv ℝ f (x,φ x)) (0,1) = 0 := by
  let D := fderiv ℝ f (x,φ x)
  have inv : (D.comp (.inr ℝ ℝ ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hy),ContinuousLinearMap.ext_ring ?_⟩
    simp [ContinuousLinearEquiv.unitsEquivAut_apply,D]
  have he := (continuousAt_id.prodMk hc).tendsto.eventually (hf.eventually_apply_eq_iff_implicitFunction (by decide) inv)
  have reg : ContDiffAt ℝ ω φ x := (hf.contDiffAt_implicitFunction (by decide) inv).congr_of_eventuallyEq
    (by filter_upwards [he,hz] with t ht eq using (ht.mp eq).symm)
  have tang := (hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (reg.differentiableAt (by decide)).hasDerivAt)
  have zero := tang.unique ((hasDerivAt_const x (f (x,φ x))).congr_of_eventuallyEq hz)
  have split : ((1,deriv φ x) : Plane) = (1,0)+deriv φ x • ((0,1) : Plane) := by ext <;> simp
  change D (1,deriv φ x) = 0 at zero
  rw [split,map_add,map_smul] at zero
  exact ⟨reg,zero⟩


/-- A single collar width and the derivative of the actual critical graph,
including room on both sides for stage and output abscissae. -/
theorem uniform_critical_slope (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    {d K η : ℝ} (box : FieldBox Ω ρ G d K η) (η0 : 0 ≤ η) (ηsmall : η ≤ 1/128) :
    ∃ δ > (0:ℝ), 3*δ < d/2 ∧ δ ≤ 1/8 ∧ ∃ φ : Data ρ → ℝ → ℝ, ∀ J ∈ G,
      φ J 0 = 0 ∧ ∀ x, |x| ≤ 3*δ → |φ J x| ≤ d/4 ∧
        (parts J 0 0 (x,φ J x)).1 = 0 ∧ ContDiffAt ℝ ω (φ J) x ∧
          |deriv (φ J) x-2*x| ≤ δ/8 := by
  obtain ⟨a,ap,ad,φ,graph⟩ := critical_interval box (by linarith)
  obtain ⟨b,bp,M,Mp,par⟩ := parabolic_box hΩ hn
  let δ := min (min (a/8) (b/2)) (min (1/(64*M)) (1/8))
  have dp : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num))
  have da : δ ≤ a/8 := (min_le_left ..).trans (min_le_left ..)
  have db : δ < b := lt_of_le_of_lt ((min_le_left ..).trans (min_le_right ..) : δ ≤ b/2) (by linarith)
  have dM : δ*M ≤ 1/64 := by
    have b := (le_div_iff₀ (by positivity : 0 < 64*M)).mp ((min_le_right ..).trans (min_le_left ..) : δ ≤ 1/(64*M))
    linarith
  refine ⟨δ,dp,by linarith,(min_le_right ..).trans (min_le_right ..),φ,?_⟩
  intro J hJ
  obtain ⟨zero,lip,crit⟩ := graph J hJ
  refine ⟨zero,?_⟩
  intro x hx
  have xa : |x| < a := hx.trans_lt (by linarith)
  obtain ⟨yb,eq⟩ := crit x xa.le
  let y := φ J x
  let p : Plane := (x,y)
  have ins : ‖p‖ < d := by
    rw [Prod.norm_def,max_lt_iff]; exact ⟨xa.trans_le ad,yb.trans_lt (by linarith)⟩
  have admiss {v : ℝ} (hv : |v| ≤ d) : ‖coords (x,v) 0 0‖ ≤ d :=
    coords_le (norm_prod_le_iff.mpr ⟨xa.le.trans ad,hv⟩) (by simpa using box.radius_pos.le) (by simpa using box.radius_pos.le)
  have bd := box.transverse J hJ p (x,0) 0 0 0 0 rfl (admiss (yb.trans (by linarith)))
      (admiss (by simpa using box.radius_pos.le))
  have dist : ‖coords p 0 0-coords (x,0) 0 0‖ ≤ |y| := (coords_fixed ..).trans
    (norm_prod_le_iff.mpr ⟨by simp [p],by simp [p]⟩)
  change |(y+(parts J 0 0 (x,φ J x)).1)-(0+(parts J 0 0 (x,0)).1)| ≤ _ at bd
  rw [eq,add_zero,zero_add] at bd
  have ydiff := bd.trans (mul_le_mul_of_nonneg_left dist η0)
  have est := par J hJ δ ⟨dp,db⟩
  have x4 : ‖(x:ℂ)‖ ≤ 4*δ := by simpa [Real.norm_eq_abs] using hx.trans (by linarith : 3*δ ≤ 4*δ)
  have e0 := (Complex.abs_re_le_norm _).trans (est x 0 x4 (by simp; positivity)).2
  have f0 : |(parts J 0 0 (x,0)).1| ≤ x^2 + M*δ^3 := by
    rw [xy_real,sub_zero,Complex.ofReal_zero]
    exact (abs_add_le ..).trans (by rw [abs_of_nonneg (sq_nonneg x)]; linarith only [e0])
  have py : |y| ≤ 32*δ^2 := by
    have tri := norm_le_norm_sub_add y (parts J 0 0 (x,0)).1
    change |y| ≤ |y-(parts J 0 0 (x,0)).1| + |(parts J 0 0 (x,0)).1| at tri
    have xx := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
    nlinarith only [tri,ydiff,f0,xx,mul_le_mul_of_nonneg_right ηsmall (abs_nonneg y),
      mul_le_mul_of_nonneg_right dM (sq_nonneg δ), sq_nonneg δ]
  let f := fun u : Plane => (parts J 0 0 u).1
  have reg : ContDiffAt ℝ ω f p := (vector_analytic hn hJ
    (fun i => (box.contained _ (admiss (yb.trans (by linarith))) i).trans (hΩ i).2)).fst
  let D := fderiv ℝ f p
  have fx := (reg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  have fy := (reg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  change HasDerivAt (fun t => (parts J 0 0 (x,t)).1) (D (0,1)) y at fy
  have vert := fast_vertical box η0 hJ ins (by simpa using box.radius_pos.le) (by simpa using box.radius_pos.le) fy.differentiableAt
  change |1+deriv (fun t => (parts J 0 0 (x,t)).1) y| ≤ η at vert
  rw [fy.deriv] at vert
  have dy : D (0,1) ≤ -(1/2) := by linarith [(abs_le.mp vert).2]
  obtain ⟨e,eb,hdx⟩ := horizontal_error dp hx hn hJ (fun t ht => est t y ht (by simpa [Real.norm_eq_abs] using py))
  have ex : D (1,0) = 2*x+e := fx.unique hdx
  have nh : Icc (-a) a ∈ 𝓝 x := Icc_mem_nhds (abs_lt.mp xa).1 (abs_lt.mp xa).2
  obtain ⟨analytic,tang⟩ := implicit_graph reg (lip.continuousOn.continuousAt nh)
    (by filter_upwards [nh] with t ht; exact (crit t (abs_le.mpr ht)).2.trans eq.symm) (by change D (0,1) ≠ 0; linarith)
  change D (1,0)+deriv (φ J) x*D (0,1) = 0 at tang
  let u := deriv (φ J) x-2*x
  have iden : (-D (0,1))*u = e+2*x*(1+D (0,1)) := by dsimp [u]; linarith only [tang,ex]
  have bnd := abs_add_le e (2*x*(1+D (0,1)))
  rw [← iden,abs_mul,abs_of_nonneg (by linarith : 0 ≤ -D (0,1)),abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at bnd
  refine ⟨yb,eq,analytic,?_⟩
  change |u| ≤ δ/8
  have gain : -(D (0,1)) ≥ 1-η := by linarith [(abs_le.mp vert).2]
  nlinarith only [bnd,eb,mul_le_mul hx vert (abs_nonneg _) (by linarith : 0 ≤ 3*δ),
    mul_le_mul_of_nonneg_left ηsmall dp.le,mul_le_mul_of_nonneg_right dM dp.le,
    mul_le_mul_of_nonneg_right (by linarith : 1-1/128 ≤ -D (0,1)) (abs_nonneg u),dp.le]

end
end RKPilot.SmallStep.CompactFold
