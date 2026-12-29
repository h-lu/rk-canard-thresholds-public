module
public import RKPilot.GeneralTableau.DividedStepSecond
import all RKPilot.GeneralTableau.Field
import all RKPilot.GeneralTableau.BaseField
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-! Quantitative second differentiation of the fast critical-graph identity. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section
variable {ρ Ω : Radii} {G : Set (Data ρ)}

set_option maxSynthPendingDepth 10

private abbrev Args := Plane × Plane

/-- A third Cauchy estimate controls the variation of the physical rate Hessian
on the same inner box used for the stage rows. -/
theorem uniform_rate_hessian_lipschitz (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) {d K η : ℝ} (box : FieldBox Ω ρ G d K η) :
    ∃ P ≥ (0:ℝ), ∀ J ∈ G, ∀ z u : Plane × Plane, ‖z‖ ≤ 3*d/4 → ‖u‖ ≤ 3*d/4 → ∀ a b,
      ‖secondVariation (physicalRates J) z a b - secondVariation (physicalRates J) u a b‖ ≤
        P*‖z-u‖*‖a‖*‖b‖ := by
  have dp := box.radius_pos
  have inc : closedBall (0:C4) d ⊆ disc ρ := fun z hz i =>
    (box.contained z (by simpa using hz) i).trans (hΩ i).2
  obtain ⟨M,m1,bound⟩ := rates_bounded hn inc
  let e := d/16
  let P₁ := 2*(M+d)/e
  let P₂ := 2*P₁/e
  let P₃ := 2*P₂/e
  have ep : 0 < e := by dsimp [e]; positivity
  have pp : 0 ≤ P₃ := by dsimp [P₃,P₂,P₁]; positivity
  refine ⟨P₃,pp,?_⟩
  intro J hJ
  let f := complexParts J
  have reg {z : C4} (hz : ‖z‖ ≤ d) : AnalyticAt ℂ f z := by
    have h := (rates_analytic hn hJ (inc (by simpa using hz))).contDiffAt (n := ω)
    exact ((h.fst.sub (contDiffAt_apply ℂ (fun _ : Fin 4 => ℂ) 1 z)).prodMk h.snd).analyticAt
  have size {z : C4} (hz : ‖z‖ ≤ d) : ‖f z‖ ≤ M+d := by
    have b := bound J hJ z (by simpa using hz)
    exact norm_prod_le_iff.mpr ⟨(norm_sub_le ..).trans
      (add_le_add ((norm_fst_le _).trans b) ((norm_le_pi_norm z 1).trans hz)),
      ((norm_snd_le _).trans b).trans (by linarith)⟩
  have db {z : C4} (hz : ‖z‖ ≤ 15*d/16) : ‖fderiv ℂ f z‖ ≤ P₁ :=
    derivative_on_inner ep (fun _ hu => (reg (by dsimp [e] at hu; linarith)).differentiableAt)
      (fun _ hu => size (by dsimp [e] at hu; linarith)) hz
  have ddb {z : C4} (hz : ‖z‖ ≤ 14*d/16) : ‖fderiv ℂ (fderiv ℂ f) z‖ ≤ P₂ :=
    derivative_on_inner ep (fun _ hu => (reg (by dsimp [e] at hu; linarith)).fderiv.differentiableAt)
      (fun _ hu => db (by dsimp [e] at hu; linarith)) hz
  let H := fderiv ℂ (fderiv ℂ f)
  have d₃ {z : C4} (hz : ‖z‖ ≤ 3*d/4) : ‖fderiv ℂ H z‖ ≤ P₃ :=
    derivative_on_inner ep (fun _ hu => (reg (by dsimp [e] at hu; linarith)).fderiv.fderiv.differentiableAt)
      (fun _ hu => ddb (by dsimp [e] at hu; linarith)) hz
  have repr (z a b : Args) (hz : ‖z‖ ≤ 3*d/4) :
      secondVariation (physicalRates J) z a b = extractRe (H (insertCoords z) (insertCoords a) (insertCoords b)) := by
    have hc := reg ((insert_bound z).trans (hz.trans (by linarith)))
    have hr := (hc.restrictScalars (𝕜 := ℝ)).contDiffAt (n := 2)
    rw [physical_repr]
    change secondVariation (fun t => extractRe (f (insertCoords t))) z a b = _
    rw [SecondVariation.linear_comp extractRe (f := fun t => f (insertCoords t)) (hr.comp z insertCoords.contDiff.contDiffAt),
      SecondVariation.comp (g := insertCoords) hr insertCoords.contDiff.contDiffAt,
      SecondVariation.linear, map_zero,zero_add,insertCoords.fderiv]
    congr 1
    unfold secondVariation
    rw [← (hc.contDiffAt (n := 2)).restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
    exact iteratedFDeriv_two_apply f (insertCoords z) ![insertCoords a,insertCoords b]
  intro z u hz hu a b
  have lip := (convex_closedBall (0:C4) (3*d/4)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
    (fun y hy => (reg (by rw [mem_closedBall,dist_zero_right] at hy; linarith)).fderiv.fderiv.differentiableAt)
    (fun y hy => d₃ (by simpa using hy))
    (x := insertCoords u) (y := insertCoords z) (by simpa using (insert_bound u).trans hu)
    (by simpa using (insert_bound z).trans hz)
  rw [← map_sub] at lip
  rw [repr z a b hz,repr u a b hu,← map_sub]
  let Δ := H (insertCoords z)-H (insertCoords u)
  have cap : ‖Δ‖ ≤ P₃*‖z-u‖ := lip.trans (mul_le_mul_of_nonneg_left (insert_bound _) pp)
  apply (extract_bound _).trans
  change ‖Δ (insertCoords a) (insertCoords b)‖ ≤ _
  exact ((Δ (insertCoords a)).le_opNorm _).trans (mul_le_mul
    ((Δ.le_opNorm _).trans (mul_le_mul cap (insert_bound a) (norm_nonneg _) (by positivity)))
    (insert_bound b) (norm_nonneg _) (by positivity))


/-- Second derivative of a rate evaluated along a curve with velocity t
and acceleration a. -/
def rateAcceleration (F : Plane × Plane → Plane) (p t a : Plane × Plane) : Plane :=
  fderiv ℝ F p a + secondVariation F p t t

theorem rateAcceleration_secant {F : Plane × Plane → Plane} {p q t u a : Plane × Plane}
    {D P Z V T A s : ℝ} (dp : 0 ≤ D) (pp : 0 ≤ P)
    (dist : ‖p-q‖ ≤ Z*s) (velocity : ‖t-u‖ ≤ V*s)
    (un : ‖u‖ ≤ 1) (tn : ‖t‖ ≤ T) (an : ‖a‖ ≤ A)
    (jac : ‖fderiv ℝ F p-fderiv ℝ F q‖ ≤ D*‖p-q‖)
    (hess : ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ D)
    (lip : ‖secondVariation F p u u - secondVariation F q u u‖ ≤ P*‖p-q‖*‖u‖*‖u‖) :
    ‖rateAcceleration F p t a-rateAcceleration F q u a‖ ≤
      (D*Z*A + D*V*(T+1) + P*Z)*s := by
  let B := fderiv ℝ (fderiv ℝ F) p
  have bound (x y : Plane × Plane) : ‖B x y‖ ≤ D*‖x‖*‖y‖ :=
    (B x).le_of_opNorm_le (B.le_of_opNorm_le hess x) y
  have first := (fderiv ℝ F p-fderiv ℝ F q).le_of_opNorm_le
    (jac.trans (mul_le_mul_of_nonneg_left dist dp)) a
  have j := first.trans (mul_le_mul_of_nonneg_left an
    ((norm_nonneg _).trans (jac.trans (mul_le_mul_of_nonneg_left dist dp))))
  have us := (norm_nonneg _).trans velocity
  have ss := (norm_nonneg _).trans dist
  have left := (bound (t-u) t).trans (mul_le_mul (mul_le_mul_of_nonneg_left velocity dp) tn
    (norm_nonneg _) (mul_nonneg dp us))
  have right := (bound u (t-u)).trans (mul_le_mul (mul_le_mul_of_nonneg_left un dp) velocity
    (norm_nonneg _) (by positivity))
  have last := lip.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left dist pp) un
    (norm_nonneg _) (mul_nonneg pp ss)) un (norm_nonneg _) (by positivity))
  have eq : rateAcceleration F p t a-rateAcceleration F q u a =
      (fderiv ℝ F p-fderiv ℝ F q) a + B (t-u) t + B u (t-u) +
        (secondVariation F p u u-secondVariation F q u u) := by
    simp only [rateAcceleration,SecondVariation.apply_eq,B,map_sub,sub_apply]
    abel
  rw [eq]
  exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add j left)) right)) last).trans_eq (by ring))

def positionCurvature (φ : ℝ → ℝ) (x : ℝ) := secondVariation φ x 1 1
def positionVelocity (φ : ℝ → ℝ) (x : ℝ) : Plane × Plane := (criticalTangent φ x,0)
def verticalAxis : Plane × Plane := ((0,1),0)

private theorem curve_deriv {φ : ℝ → ℝ} {x : ℝ} (reg : ContDiffAt ℝ 2 φ x) :
    HasDerivAt (criticalPoint φ) (positionVelocity φ x) x :=
  ((hasDerivAt_id x).prodMk (reg.differentiableAt (by decide)).hasDerivAt).prodMk
    (hasDerivAt_const x (0:Plane))

private theorem curve_second {φ : ℝ → ℝ} {x : ℝ} (reg : ContDiffAt ℝ 2 φ x) :
    secondVariation (criticalPoint φ) x 1 1 = positionCurvature φ x • verticalAxis := by
  change secondVariation (fun x : ℝ => ((x,φ x),(0:Plane))) x 1 1 = _
  rw [SecondVariation.prod (f := fun u : ℝ => (u,φ u)) (g := fun _ => (0:Plane))
    (contDiffAt_id.prodMk reg) contDiffAt_const,
    SecondVariation.prod (f := fun u : ℝ => u) contDiffAt_id reg]
  have i := SecondVariation.linear (ContinuousLinearMap.id ℝ ℝ) x 1 1
  have c : secondVariation (fun _ : ℝ => (0:Plane)) x 1 1 = 0 := by simp [SecondVariation.apply_eq]
  change secondVariation (fun x : ℝ => x) x 1 1 = 0 at i
  simp [i,c,verticalAxis,positionCurvature]

/-- The fast acceleration vanishes on the critical graph. The vertical
Jacobian in this identity has absolute value at least one half. -/
theorem critical_acceleration {d K η δ : ℝ} {J : Data ρ} {φ : ℝ → ℝ}
    (box : FieldBox Ω ρ G d K η) (tol : η ∈ Icc 0 (1/128)) (hJ : J ∈ G)
    (room : 3*δ < d/2)
    (graph : ∀ x, |x| ≤ 3*δ → |φ x| ≤ d/4 ∧ (parts J 0 0 (x,φ x)).1 = 0 ∧
      ContDiffAt ℝ ω φ x ∧ |deriv φ x-2*x| ≤ δ/8)
    (reg : ∀ z, ‖z‖ ≤ d → ContDiffAt ℝ ω (physicalRates J) z) {x : ℝ} (hx : |x| < 3*δ) :
    ‖criticalPoint φ x‖ ≤ d/2 ∧
    (rateAcceleration (physicalRates J) (criticalPoint φ x) (positionVelocity φ x)
      (positionCurvature φ x • verticalAxis)).1 = 0 ∧
    1/2 ≤ |(fderiv ℝ (physicalRates J) (criticalPoint φ x) verticalAxis).1| := by
  let c := criticalPoint φ
  let F := physicalRates J
  have dp := box.radius_pos
  have cn : ‖c x‖ ≤ d/2 := norm_prod_le_iff.mpr
    ⟨norm_prod_le_iff.mpr ⟨hx.le.trans room.le,((graph _ hx.le).1).trans (by linarith)⟩,
    by change ‖(0:Plane)‖ ≤ d/2; simp; linarith⟩
  have f := reg _ (cn.trans (by linarith))
  have g := (graph x hx.le).2.2.1.of_le (show (2:ℕ∞ω) ≤ ω by simp)
  have cr : ContDiffAt ℝ 2 c x := (contDiffAt_id.prodMk g).prodMk contDiffAt_const
  have dr := curve_deriv g
  have v : fderiv ℝ c x 1 = positionVelocity φ x :=
    (congrArg (fun D : ℝ →L[ℝ] Args => D 1) dr.hasFDerivAt.fderiv).trans (by simp)
  let fast := ContinuousLinearMap.fst ℝ ℝ ℝ
  have zero : (fun x => fast (F (c x))) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    exact (graph _ hy.le).2.1
  have eq := SecondVariation.congr zero 1 1
  rw [SecondVariation.linear_comp fast (f := fun x => F (c x)) ((f.of_le (by simp)).comp x cr),
    SecondVariation.comp (g := c) (f.of_le (by simp)) cr,curve_second g,v] at eq
  have dv := fast.hasFDerivAt.comp_hasDerivAt (φ x)
    ((f.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (φ x)
      (((hasDerivAt_const (φ x) x).prodMk (hasDerivAt_id (φ x))).prodMk (hasDerivAt_const (φ x) (0:Plane))))
  change HasDerivAt (fun b => (parts J 0 0 (x,b)).1) (fderiv ℝ F (c x) verticalAxis).1 (φ x) at dv
  have vert := fast_vertical box tol.1 hJ (z := (x,φ x))
    ((norm_fst_le (c x)).trans_lt (cn.trans_lt (by linarith)))
    (by simpa using dp.le) (by simpa using dp.le) dv.differentiableAt
  rw [dv.deriv] at vert
  refine ⟨cn,eq.trans (by simp [SecondVariation.apply_eq]),?_⟩
  have neg := (abs_le.mp vert).2
  change 1/2 ≤ |(fderiv ℝ F (c x) verticalAxis).1|
  rw [abs_of_nonpos (by linarith [tol.2])]
  linarith [tol.2]

/-- The same second differentiated identity bounds the spatial change of
the critical curvature, including between the input and its transported abscissa. -/
theorem critical_curvature_bounds {d K η δ D P : ℝ} {J : Data ρ} {φ : ℝ → ℝ}
    (box : FieldBox Ω ρ G d K η) (tol : η ∈ Icc 0 (1/128)) (hJ : J ∈ G)
    (δp : 0 < δ) (d8 : δ ≤ 1/8) (room : 3*δ < d/2)
    (graph : ∀ x, |x| ≤ 3*δ → |φ x| ≤ d/4 ∧ (parts J 0 0 (x,φ x)).1 = 0 ∧
      ContDiffAt ℝ ω φ x ∧ |deriv φ x-2*x| ≤ δ/8)
    (reg : ∀ z, ‖z‖ ≤ d → ContDiffAt ℝ ω (physicalRates J) z)
    (dp : 0 ≤ D) (pp : 0 ≤ P)
    (jac : ∀ z u, ‖z‖ ≤ 3*d/4 → ‖u‖ ≤ 3*d/4 →
      ‖fderiv ℝ (physicalRates J) z-fderiv ℝ (physicalRates J) u‖ ≤ D*‖z-u‖)
    (lip : ∀ z u, ‖z‖ ≤ 3*d/4 → ‖u‖ ≤ 3*d/4 → ∀ a b,
      ‖secondVariation (physicalRates J) z a b-secondVariation (physicalRates J) u a b‖ ≤
      P*‖z-u‖*‖a‖*‖b‖) :
    (∀ x, |x| < 3*δ → |positionCurvature φ x| ≤ 2*D) ∧
    ∀ x y, |x| < 3*δ → |y| < 3*δ →
      |positionCurvature φ y-positionCurvature φ x| ≤ (12*D^2+2*P)*|y-x| := by
  let c := criticalPoint φ
  let t := positionVelocity φ
  let b := positionCurvature φ
  let F := physicalRates J
  have dpos := box.radius_pos
  obtain ⟨tan,slope⟩ := critical_tangent_bounds box tol hJ δp d8 room graph reg dp jac
  have spec (x) (hx : |x| < 3*δ) := critical_acceleration box tol hJ room graph reg hx
  have tn (x) (hx : |x| < 3*δ) : ‖t x‖ ≤ 1 := norm_prod_le_iff.mpr ⟨(tan x hx).1,by change ‖(0:Plane)‖ ≤ 1; simp⟩
  have vn : ‖verticalAxis‖ = 1 := by norm_num [verticalAxis,Prod.norm_def]
  have hess (x) (hx : |x| < 3*δ) : ‖fderiv ℝ (fderiv ℝ F) (c x)‖ ≤ D := by
    have cn := (spec x hx).1
    have inside : ‖c x‖ < 3*d/4 := cn.trans_lt (by linarith)
    exact norm_fderiv_le_of_lip' ℝ dp (by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds inside] with y hy
      exact jac y _ hy.le inside.le)
  have curvature (x) (hx : |x| < 3*δ) : |b x| ≤ 2*D := by
    obtain ⟨_,cancel,vert⟩ := spec x hx
    let B := fderiv ℝ (fderiv ℝ F) (c x)
    have hh := (norm_fst_le _).trans ((B (t x)).le_opNorm (t x))
    have cap := hh.trans (mul_le_mul ((B.le_of_opNorm_le (hess x hx) (t x)).trans
      (mul_le_of_le_one_right dp (tn x hx))) (tn x hx) (norm_nonneg _) dp)
    simp only [rateAcceleration,SecondVariation.apply_eq] at cancel
    change (fderiv ℝ F (c x) (b x • verticalAxis) + B (t x) (t x)).1 = 0 at cancel
    rw [map_smul,Prod.fst_add,Prod.smul_fst,smul_eq_mul] at cancel
    have eq : b x*(fderiv ℝ F (c x) verticalAxis).1 = -(B (t x) (t x)).1 := by linarith
    have ab := congrArg abs eq
    rw [abs_mul,abs_neg] at ab
    change |(B (t x) (t x)).1| ≤ D*1 at cap
    linarith only [ab,cap,mul_le_mul_of_nonneg_left vert (abs_nonneg (b x))]
  refine ⟨curvature,?_⟩
  intro x y hx hy
  have dist : ‖c y-c x‖ ≤ 1*|y-x| := by
    apply (convex_Ioo (-(3*δ)) (3*δ)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun u hu => (curve_deriv ((graph u (abs_lt.mpr hu).le).2.2.1.of_le (by simp))).differentiableAt)
      (fun u hu => by rw [(curve_deriv ((graph u (abs_lt.mpr hu).le).2.2.1.of_le (by simp))).deriv]
                      exact tn _ (abs_lt.mpr hu)) (abs_lt.mp hx) (abs_lt.mp hy)
  have vel : ‖t y-t x‖ ≤ (2*D)*|y-x| := by
    simpa [t,positionVelocity,criticalTangent,Prod.norm_def,Real.norm_eq_abs] using slope x y hx hy
  obtain ⟨xn,xc,_⟩ := spec x hx
  obtain ⟨yn,yc,vert⟩ := spec y hy
  have xn' := xn.trans (show d/2 ≤ 3*d/4 by linarith)
  have yn' := yn.trans (show d/2 ≤ 3*d/4 by linarith)
  have ac : ‖b x • verticalAxis‖ ≤ 2*D := by rw [norm_smul,vn,mul_one]; exact curvature x hx
  have cap := (norm_fst_le _).trans (rateAcceleration_secant dp pp dist vel
    (tn x hx) (tn y hy) ac (jac _ _ yn' xn') (hess y hy) (lip _ _ yn' xn' _ _))
  change |(rateAcceleration F (c y) (t y) (b x • verticalAxis)).1-
    (rateAcceleration F (c x) (t x) (b x • verticalAxis)).1| ≤ _ at cap
  rw [xc,sub_zero] at cap
  have eq : (rateAcceleration F (c y) (t y) (b x • verticalAxis)).1 =
      (b x-b y)*(fderiv ℝ F (c y) verticalAxis).1 := by
    change (rateAcceleration F (c y) (t y) (b y • verticalAxis)).1 = 0 at yc
    simp only [rateAcceleration,map_smul,Prod.fst_add,Prod.smul_fst,smul_eq_mul] at yc ⊢
    linarith only [yc,sub_mul (b x) (b y) (fderiv ℝ F (c y) verticalAxis).1]
  rw [eq,abs_mul,abs_sub_comm (b x)] at cap
  change |b y-b x| ≤ _
  linarith only [cap,mul_le_mul_of_nonneg_left vert (abs_nonneg (b y-b x)),
    show (12*D^2+2*P)*|y-x| = 2*((D*1*(2*D)+D*(2*D)*(1+1)+P*1)*|y-x|) by ring]

end
end RKPilot.SmallStep.CompactFold
