module
public import RKPilot.GeneralTableau.ActualTangent
import all RKPilot.GeneralTableau.ActualCollar
import all RKPilot.GeneralTableau.ActualTangent
import all RKPilot.GeneralTableau.BaseChart
import all RKPilot.GeneralTableau.CriticalCurvature
import all RKPilot.GeneralTableau.NormalConsistency

/-! Uniform physical reference coefficients on the punctured bridge. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Physical
open scoped ContDiff Topology
noncomputable section
namespace InnerReference

variable {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ} {φ : ℝ → ℝ}

def transverse (J : Data ρ) (φ : ℝ → ℝ) (x : ℝ) :=
  deriv (fun y => (parts J 0 0 (x,y)).1) (φ x)

/-- Uniform control of the physical coefficients. The quotient is evaluated only
at nonzero abscissae. Its two-point bound has no inverse power of either abscissa. -/
structure Bounds (J : Data ρ) (φ : ℝ → ℝ) (δ K : ℝ) : Prop where
  speed : ∀ x, |x| ≤ δ → x ≠ 0 → collarReducedSpeed J φ x ∈ Icc (1/4) 2
  slope : ∀ x, |x| ≤ δ → x ≠ 0 → deriv φ x/x ∈ Icc 1 3
  vertical : ∀ x, |x| ≤ δ → transverse J φ x ∈ Icc (-2) (-(1/2))
  fast : ∀ x L W, |x| ≤ δ → x ≠ 0 →
    criticalFast J φ (x,L) (collarGamma J φ (x,L)+W) = collarReducedSpeed J φ x+transverse J φ x*W
  height : ∀ x L, |x| ≤ δ → x ≠ 0 → |collarGamma J φ (x,L)| ≤ K*(1+|L|)
  change : ∀ x y L, |x| ≤ δ → |y| ≤ δ → x ≠ 0 → y ≠ 0 →
    |collarGamma J φ (y,L)-collarGamma J φ (x,L)| ≤ K*(1+|L|)*|y-x|

private theorem restrict_box {a d K η : ℝ} (box : FieldBox Ω ρ G a K η) (dp : 0 < d) (da : d ≤ a) :
    FieldBox Ω ρ G d K η where
  radius_pos := dp
  radius_le_one := da.trans box.radius_le_one
  bound_one := box.bound_one
  contained := fun z hz => box.contained z (hz.trans da)
  bounded := fun J hJ p ε l hp => box.bounded J hJ p ε l (hp.trans da)
  lipschitz := fun J hJ p q ε η l μ hp hq => box.lipschitz J hJ p q ε η l μ (hp.trans da) (hq.trans da)
  origin := box.origin
  transverse := fun J hJ p q ε e l μ eq hp hq => box.transverse J hJ p q ε e l μ eq (hp.trans da) (hq.trans da)

/-- The normalized fast field has zero derivative along the horizontal axis. -/
private theorem horizontal_jet (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (hJ : J ∈ G)
    (reg : DifferentiableAt ℝ (physicalRates J) 0) :
    (fderiv ℝ (physicalRates J) 0 ((1,0),0)).1 = 0 := by
  let c := fun t : ℂ => (![t,0,0,0] : C4)
  let f := fun t => extend J.2.1 (c t)
  have c0 : c 0 = 0 := by ext i; fin_cases i <;> simp [c]
  have ca : ContDiffAt ℂ ω c 0 := by apply contDiffAt_pi.mpr; intro i; fin_cases i <;> simp [c] <;> fun_prop
  have h0 : (0 : C4) ∈ disc ρ := fun i => by simpa using (hΩ i).1.trans (hΩ i).2
  have rem := (hn.2.2.2 J hJ).1
  have fa : AnalyticAt ℂ f 0 := (rem.1 _ (c0 ▸ h0)).comp ca.analyticAt
  have ray : (fun t : ℂ => fun i : Fin 4 => t^(if i=0 then 1 else 2 : ℕ) *
      (![1,0,0,0] : C4) i) = c := by funext t i; fin_cases i <;> simp [c]
  have fd : deriv f 0 = 0 := by
    have eq := congrArg (fun g : ℂ → C4 => fun t => extend J.2.1 (g t)) ray
    simpa only [eq,iteratedDeriv_one] using rem.2.2 (![1,0,0,0] : C4) 1 (by decide)
  have fr := fa.differentiableAt.hasDerivAt.real_of_complex
  rw [fd] at fr
  have dx := hasDerivAt_id (0:ℝ)
  have axis : HasDerivAt (fun x : ℝ => (parts J 0 0 (x,0)).1) 0 0 := by
    simpa [parts,f,c] using (((dx.pow 2).fun_add ((dx.pow 3).const_mul (J.1 0))).fun_add fr)
  have line : HasDerivAt (fun x : ℝ => (((x,0),0) : Plane × Plane)) ((1,0),0) 0 :=
    (dx.prodMk (hasDerivAt_const 0 (0:ℝ))).prodMk (hasDerivAt_const 0 (0:Plane))
  have jac := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
    (reg.hasFDerivAt.comp_hasDerivAt 0 line)
  exact jac.unique axis

/-- Compare two normalized chords by running their parameters from zero to one. -/
private theorem quotient_secant {f : ℝ → ℝ} {δ C x y : ℝ} (cp : 0 ≤ C)
    (zero : f 0 = 0) (reg : ∀ t, |t| ≤ δ → DifferentiableAt ℝ f t)
    (lip : ∀ t u, |t| ≤ δ → |u| ≤ δ → |deriv f t-deriv f u| ≤ C*|t-u|)
    (hx : |x| ≤ δ) (hy : |y| ≤ δ) (xn : x ≠ 0) (yn : y ≠ 0) :
    |f y/y-f x/x| ≤ C*|y-x| := by
  let g := fun t : ℝ => f (t*y)/y-f (t*x)/x
  have loc {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : |u| ≤ δ) : |t*u| ≤ δ := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg u) ht.2).trans hu
  have der (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt g (deriv f (t*y)-deriv f (t*x)) t := by
    have leg (u : ℝ) (hu : |u| ≤ δ) (un : u ≠ 0) :
        HasDerivAt (fun a : ℝ => f (a*u)/u) (deriv f (t*u)) t := by
      simpa [un] using (((reg _ (loc ht hu)).hasDerivAt.comp t ((hasDerivAt_id t).mul_const u)).div_const u)
    exact (leg y hy yn).fun_sub (leg x hx xn)
  have b := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := g)
    (fun t ht => (der t ht).differentiableAt) (fun t ht => by
      rw [(der t ht).deriv,Real.norm_eq_abs]
      apply (lip _ _ (loc ht hy) (loc ht hx)).trans
      rw [← mul_sub,abs_mul,abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ht.2) cp)
    (x := 0) (y := 1) (by constructor <;> norm_num) (by constructor <;> norm_num)
  simpa [g,zero] using b

private theorem curvature_eq (f : ℝ → ℝ) (x : ℝ) : positionCurvature f x = deriv (deriv f) x := by
  simp [positionCurvature,secondVariation,iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,Fin.prod_univ_two,iteratedDeriv_succ]

private theorem quotient_band {f : ℝ → ℝ} {δ a b x : ℝ} (zero : f 0 = 0)
    (reg : ∀ t, |t| ≤ δ → DifferentiableAt ℝ f t)
    (bounds : ∀ t, |t| ≤ δ → deriv f t ∈ Icc a b) (hx : |x| ≤ δ) (nz : x ≠ 0) :
    f x/x ∈ Icc a b := by
  rcases lt_or_gt_of_ne nz with neg | pos
  · have inside {t} (ht : t ∈ Icc x 0) : |t| ≤ δ := by
      rw [abs_of_nonpos ht.2]; linarith only [ht.1,(abs_le.mp hx).1]
    obtain ⟨t,ht,e⟩ := exists_deriv_eq_slope f neg
      (fun t ht => (reg t (inside ht)).continuousAt.continuousWithinAt)
      (fun t ht => (reg t (inside ⟨ht.1.le,ht.2.le⟩)).differentiableWithinAt)
    simpa [e,zero] using bounds t (inside ⟨ht.1.le,ht.2.le⟩)
  · have inside {t} (ht : t ∈ Icc 0 x) : |t| ≤ δ := by
      rw [abs_of_nonneg ht.1]; exact ht.2.trans (abs_le.mp hx).2
    obtain ⟨t,ht,e⟩ := exists_deriv_eq_slope f pos
      (fun t ht => (reg t (inside ht)).continuousAt.continuousWithinAt)
      (fun t ht => (reg t (inside ⟨ht.1.le,ht.2.le⟩)).differentiableWithinAt)
    simpa [e,zero] using bounds t (inside ⟨ht.1.le,ht.2.le⟩)

private def referenceConstant (K D Cq Cm : ℝ) :=
  let A := 2*(2+K)
  A+2*(Cq+2*Cm+D+A*D)

private theorem coefficient_bounds {δ K D Cq Cm : ℝ} (Kp : 0 ≤ K) (Dp : 0 ≤ D)
    (qp : 0 ≤ Cq) (mp : 0 ≤ Cm)
    (reg : ∀ x, |x| ≤ δ → DifferentiableAt ℝ (physicalRates J) (criticalPoint φ x))
    (db : ∀ x, |x| ≤ δ → ‖fderiv ℝ (physicalRates J) (criticalPoint φ x)‖ ≤ K)
    (jac : ∀ x y, |x| ≤ δ → |y| ≤ δ →
      ‖fderiv ℝ (physicalRates J) (criticalPoint φ y)-fderiv ℝ (physicalRates J) (criticalPoint φ x)‖ ≤ D*|y-x|)
    (vert : ∀ x, |x| ≤ δ → transverse J φ x ∈ Icc (-2) (-(1/2)))
    (vertEq : ∀ x, |x| ≤ δ → transverse J φ x = (fderiv ℝ (physicalRates J) (criticalPoint φ x) verticalAxis).1)
    (margins : ∀ x, |x| ≤ δ → x ≠ 0 → deriv φ x/x ∈ Icc 1 3 ∧
      (parts J 0 0 (x,φ x)).2/x ∈ Icc (3/4) (5/4))
    (secants : ∀ x y, |x| ≤ δ → |y| ≤ δ → x ≠ 0 → y ≠ 0 →
      |deriv φ y/y-deriv φ x/x| ≤ Cm*|y-x| ∧
      |(parts J 0 0 (y,φ y)).2/y-(parts J 0 0 (x,φ x)).2/x| ≤ Cq*|y-x|) :
    Bounds J φ δ (referenceConstant K D Cq Cm) := by
  let Q := collarReducedSpeed J φ
  let c := transverse J φ
  let f := fun x L => criticalFast J φ (x,L) 0
  let γ := fun x L => collarGamma J φ (x,L)
  let A := 2*(2+K)
  let C := Cq+2*Cm
  have Ap : 0 ≤ A := by dsimp [A]; positivity
  have Cp : 0 ≤ C := by dsimp [C]; positivity
  have AC : A ≤ referenceConstant K D Cq Cm := by
    change A ≤ A+2*(C+D+A*D); linarith only [Cp,Dp,mul_nonneg Ap Dp]
  have cabs {x} (hx : |x| ≤ δ) : 1/2 ≤ |c x| := by
    obtain ⟨_,b⟩ := vert x hx
    rw [abs_of_nonpos (by change transverse J φ x ≤ 0; linarith)]
    simpa using neg_le_neg b
  have law {x} (hx : |x| ≤ δ) (nx : x ≠ 0) :
      Q x*(deriv φ x/x) = (parts J 0 0 (x,φ x)).2/x := by
    have mn : deriv φ x ≠ 0 := by
      intro h; have := (margins x hx nx).1.1; rw [h,zero_div] at this; norm_num at this
    dsimp [Q,collarReducedSpeed]; field_simp
  have speed {x} (hx : |x| ≤ δ) (nx : x ≠ 0) : Q x ∈ Icc (1/4) 2 := by
    obtain ⟨m,q⟩ := margins x hx nx
    have eq := law hx nx
    have pos : 0 < deriv φ x/x := by linarith only [m.1]
    constructor
    · apply le_of_mul_le_mul_right _ pos; rw [eq]; linarith only [m.2,q.1]
    · apply le_of_mul_le_mul_right _ pos; rw [eq]; linarith only [m.1,q.2]
  have qabs {x} (hx : |x| ≤ δ) (nx : x ≠ 0) : |Q x| ≤ 2 := by
    obtain ⟨a,b⟩ := speed hx nx; exact abs_le.mpr ⟨by linarith,b⟩
  have flen (L : ℝ) : ‖(((0,0),(1,L)) : Plane × Plane)‖ ≤ 1+|L| := by
    simp [Prod.norm_def]
  have fsize (x L : ℝ) (hx : |x| ≤ δ) : |f x L| ≤ K*(1+|L|) :=
    (norm_fst_le _).trans (((fderiv ℝ (physicalRates J) _).le_of_opNorm_le (db x hx) _).trans
      (mul_le_mul_of_nonneg_left (flen L) Kp))
  have product (x L : ℝ) (hx : |x| ≤ δ) : γ x L*c x = Q x-f x L := by
    have nz : c x ≠ 0 := by intro e; have b := cabs hx; rw [e,abs_zero] at b; norm_num at b
    have eq := criticalFast_zero (z := (x,L)) (reg x hx)
    change f x L = _ at eq
    rw [eq]
    change ((_ - _ - L*_) / c x)*c x = Q x-(_+L*_)
    rw [div_mul_cancel₀ _ nz]; change Q x-_-_ = _; ring
  have height (x L : ℝ) (hx : |x| ≤ δ) (nx : x ≠ 0) : |γ x L| ≤ A*(1+|L|) := by
    have e := congrArg abs (product x L hx)
    rw [abs_mul] at e
    have b := (abs_sub (Q x) _).trans (add_le_add (qabs hx nx) (fsize x L hx))
    dsimp [A]
    nlinarith only [e,b,mul_le_mul_of_nonneg_left (cabs hx) (abs_nonneg (γ x L)),abs_nonneg L]
  refine ⟨fun _ => speed,fun x hx nx => (margins x hx nx).1,vert,?_,?_,?_⟩
  · intro x L W hx _
    rw [criticalFast_affine (z := (x,L)) (reg x hx)]
    change f x L+(γ x L+W)*c x = Q x+c x*W
    linarith only [product x L hx,add_mul (γ x L) W (c x),mul_comm W (c x)]
  · intro x L hx nx
    exact (height x L hx nx).trans (mul_le_mul_of_nonneg_right AC (by positivity))
  intro x y L hx hy nx ny
  let Δ := |y-x|
  let l := 1+|L|
  have lp : 0 ≤ l := by dsimp [l]; positivity
  have dpos : 0 ≤ Δ := abs_nonneg _
  obtain ⟨ms,qs⟩ := secants x y hx hy nx ny
  let m := fun x => deriv φ x/x
  let q := fun x => (parts J 0 0 (x,φ x)).2/x
  have eqQ : (Q y-Q x)*m y = (q y-q x)-Q x*(m y-m x) := by
    have ex : Q x*m x = q x := law hx nx
    have ey : Q y*m y = q y := law hy ny
    rw [← ex,← ey]; ring
  have dQ : |Q y-Q x| ≤ C*Δ := by
    have tri := abs_sub (q y-q x) (Q x*(m y-m x))
    rw [← eqQ,abs_mul,abs_mul] at tri
    have my : 1 ≤ |m y| := (margins y hy ny).1.1.trans (le_abs_self _)
    dsimp [C]
    nlinarith only [tri,le_mul_of_one_le_right (abs_nonneg (Q y-Q x)) my,qs,
      mul_le_mul (qabs hx nx) ms (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
  let diff := fderiv ℝ (physicalRates J) (criticalPoint φ y)-fderiv ℝ (physicalRates J) (criticalPoint φ x)
  have column (v : Plane × Plane) := (norm_fst_le (diff v)).trans (diff.le_of_opNorm_le (jac x y hx hy) v)
  have dc : |c y-c x| ≤ D*Δ := by
    simpa only [c,Δ,Real.norm_eq_abs,vertEq y hy,vertEq x hx,diff,sub_apply,Prod.fst_sub,
      show ‖verticalAxis‖ = 1 by norm_num [verticalAxis,Prod.norm_def],mul_one]
      using column verticalAxis
  have df : |f y L-f x L| ≤ l*(D*Δ) := by
    apply (column (((0,0),(1,L)) : Plane × Plane)).trans
    rw [mul_comm l]; exact mul_le_mul_of_nonneg_left (flen L) (by positivity)
  have eq : (γ y L-γ x L)*c y = (Q y-Q x)-(f y L-f x L)-γ x L*(c y-c x) := by
    linarith only [product x L hx,product y L hy,sub_mul (γ y L) (γ x L) (c y),mul_sub (γ x L) (c y) (c x)]
  have tri := (abs_sub ..).trans (add_le_add (abs_sub (Q y-Q x) (f y L-f x L)) (le_refl |γ x L*(c y-c x)|))
  rw [← eq,abs_mul,abs_mul] at tri
  have b := mul_le_mul (height x L hx nx) dc (abs_nonneg _) (mul_nonneg Ap lp)
  have add := mul_nonneg (mul_nonneg Cp dpos) (abs_nonneg L)
  change |γ y L-γ x L| ≤ (A+2*(C+D+A*D))*l*Δ
  dsimp only [l] at *
  nlinarith only [tri,mul_le_mul_of_nonneg_left (cabs hy) (abs_nonneg (γ y L-γ x L)),
    dQ,df,b,add,mul_nonneg (mul_nonneg Ap lp) dpos]

private theorem on_curve {a δ K D P : ℝ} (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (box : FieldBox Ω ρ G a K (1/128)) (hJ : J ∈ G) (dp : 0 < δ) (d8 : δ ≤ 1/8) (room : 3*δ < a/2)
    (Dp : 0 ≤ D) (Pp : 0 ≤ P) (origin : φ 0 = 0)
    (small : (12*D^2+2*P+(D+2*K*D))*a ≤ 1/8)
    (graph : ∀ x, |x| ≤ 3*δ → |φ x| ≤ a/4 ∧ (parts J 0 0 (x,φ x)).1 = 0 ∧
      ContDiffAt ℝ ω φ x ∧ |deriv φ x-2*x| ≤ δ/8)
    (reg : ∀ p, ‖p‖ ≤ a → ContDiffAt ℝ ω (physicalRates J) p)
    (db : ∀ p, ‖p‖ < a → ‖fderiv ℝ (physicalRates J) p‖ ≤ K)
    (lip : ∀ p q, ‖p‖ ≤ 3*a/4 → ‖q‖ ≤ 3*a/4 →
      ‖fderiv ℝ (physicalRates J) p-fderiv ℝ (physicalRates J) q‖ ≤ D*‖p-q‖)
    (hess : ∀ p q, ‖p‖ ≤ 3*a/4 → ‖q‖ ≤ 3*a/4 → ∀ u v,
      ‖secondVariation (physicalRates J) p u v-secondVariation (physicalRates J) q u v‖ ≤ P*‖p-q‖*‖u‖*‖v‖) :
    Bounds J φ (2*δ) (referenceConstant K D (D+2*K*D) (12*D^2+2*P)) := by
  let c := criticalPoint φ
  let m := deriv φ
  let q := fun x => (parts J 0 0 (x,φ x)).2
  let t := positionVelocity φ
  let df := fderiv ℝ (physicalRates J)
  let Cq := D+2*K*D
  let Cm := 12*D^2+2*P
  have ap := box.radius_pos
  have Kp := zero_le_one.trans box.bound_one
  have cqp : 0 ≤ Cq := by dsimp [Cq]; positivity
  have cmp : 0 ≤ Cm := by dsimp [Cm]; positivity
  have sz : Cm*a ≤ 1/8 ∧ Cq*a ≤ 1/8 := by
    change (Cm+Cq)*a ≤ _ at small
    constructor <;> nlinarith only [small,mul_nonneg cqp ap.le,mul_nonneg cmp ap.le]
  have tol : (1/128 : ℝ) ∈ Icc 0 (1/128) := by constructor <;> norm_num
  obtain ⟨tan,sl⟩ := critical_tangent_bounds box tol hJ dp d8 room graph reg Dp lip
  have curv := (critical_curvature_bounds box tol hJ dp d8 room graph reg Dp Pp lip hess).2
  have wide {x : ℝ} (hx : |x| ≤ 2*δ) : |x| < 3*δ := by linarith
  have cn {x : ℝ} (hx : |x| ≤ 2*δ) : ‖c x‖ ≤ a/2 := norm_prod_le_iff.mpr
    ⟨norm_prod_le_iff.mpr ⟨(wide hx).le.trans room.le,((graph x (wide hx).le).1).trans (by linarith)⟩,
      by change ‖(0:Plane)‖ ≤ a/2; rw [norm_zero]; positivity⟩
  have vel {x : ℝ} (hx : |x| ≤ 2*δ) : ‖t x‖ ≤ 1 :=
    norm_prod_le_iff.mpr ⟨(tan x (wide hx)).1,by change ‖(0:Plane)‖ ≤ 1; simp⟩
  have dc {x : ℝ} (hx : |x| ≤ 2*δ) : HasDerivAt c (t x) x :=
    curve_deriv ((graph x (wide hx).le).2.2.1.of_le (by simp))
  have dist {x y : ℝ} (hx : |x| ≤ 2*δ) (hy : |y| ≤ 2*δ) : ‖c y-c x‖ ≤ |y-x| := by
    simpa using (convex_Icc (-(2*δ)) (2*δ)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := c) (C := 1)
      (fun u hu => (dc (abs_le.mpr hu)).differentiableAt)
      (fun u hu => by rw [(dc (abs_le.mpr hu)).deriv]; exact vel (abs_le.mpr hu)) (abs_le.mp hx) (abs_le.mp hy)
  have jac (x y : ℝ) (hx : |x| ≤ 2*δ) (hy : |y| ≤ 2*δ) : ‖df (c y)-df (c x)‖ ≤ D*|y-x| :=
    (lip _ _ ((cn hy).trans (by linarith)) ((cn hx).trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left (dist hx hy) Dp)
  have regular {x : ℝ} (hx : |x| ≤ 2*δ) := (reg _ ((cn hx).trans (by linarith))).differentiableAt (by decide)
  have vertical (x : ℝ) (hx : |x| ≤ 2*δ) :
      transverse J φ x = (df (c x) verticalAxis).1 ∧ transverse J φ x ∈ Icc (-2) (-(1/2)) := by
    have dv := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (φ x)
      ((regular hx).hasFDerivAt.comp_hasDerivAt (φ x)
       (((hasDerivAt_const (φ x) x).prodMk (hasDerivAt_id (φ x))).prodMk (hasDerivAt_const (φ x) (0:Plane))))
    change HasDerivAt (fun y => (parts J 0 0 (x,y)).1) (df (c x) verticalAxis).1 (φ x) at dv
    have bound := fast_vertical box tol.1 hJ (z := (x,φ x))
      ((norm_fst_le (c x)).trans_lt ((cn hx).trans_lt (by linarith)))
      (by simpa using ap.le) (by simpa using ap.le) dv.differentiableAt
    refine ⟨dv.deriv,?_⟩
    change |1+transverse J φ x| ≤ 1/128 at bound
    constructor <;> linarith only [(abs_le.mp bound).1,(abs_le.mp bound).2]
  have zmem : |(0:ℝ)| ≤ 2*δ := by rw [abs_zero]; positivity
  have cz : c 0 = 0 := by simp [c,criticalPoint,origin]
  have reg0 := (reg 0 (by simpa using ap.le)).differentiableAt (by decide)
  have m0 : m 0 = 0 := by
    have eq := (tan 0 (wide zmem)).2
    change (df (c 0) (t 0)).1 = 0 at eq
    have e : t 0 = (((1,0),0) : Plane × Plane)+m 0 • verticalAxis := by
      ext <;> simp [t,m,positionVelocity,criticalTangent,verticalAxis]
    have hv := (vertical 0 zmem).2.2
    rw [(vertical 0 zmem).1,cz] at hv
    rw [cz,e,map_add,map_smul,Prod.fst_add,Prod.smul_fst,smul_eq_mul,
      show (df 0 ((1,0),0)).1 = 0 from horizontal_jet hΩ hn hJ reg0,zero_add] at eq
    exact (mul_eq_zero.mp eq).resolve_right (ne_of_lt (by linarith))
  have md {x : ℝ} (hx : |x| ≤ 2*δ) : DifferentiableAt ℝ m x :=
    ((graph x (wide hx).le).2.2.1.derivWithin (by simp)).differentiableAt (by decide : (ω : ℕ∞ω) ≠ 0)
  have mlip (x y : ℝ) (hx : |x| ≤ 2*δ) (hy : |y| ≤ 2*δ) :
      |deriv m x-deriv m y| ≤ Cm*|x-y| := by
    simpa only [curvature_eq,m,Cm] using curv y x (wide hy) (wide hx)
  have dd {t : ℝ} (ht : t ∈ Icc 0 δ) : |t| ≤ 2*δ := by rw [abs_of_nonneg ht.1]; linarith only [ht.2,dp]
  obtain ⟨s,hs,mid⟩ := exists_deriv_eq_slope m dp
    (fun t ht => (md (dd ht)).continuousAt.continuousWithinAt)
    (fun t ht => (md (dd ⟨ht.1.le,ht.2.le⟩)).differentiableWithinAt)
  rw [m0,sub_zero,sub_zero] at mid
  have slope := (graph δ (by rw [abs_of_pos dp]; linarith)).2.2.2
  change |m δ-2*δ| ≤ δ/8 at slope
  have middle : |deriv m s-2| ≤ 1/8 := by
    rw [mid,show m δ/δ-2 = (m δ-2*δ)/δ by field_simp,abs_div,abs_of_pos dp,div_le_iff₀ dp]
    linarith
  have mrange (x : ℝ) (hx : |x| ≤ 2*δ) : deriv m x ∈ Icc 1 3 := by
    have d := (abs_sub x s).trans (add_le_add hx ((abs_of_pos hs.1).trans_le hs.2.le))
    have e := (mlip x s hx (dd ⟨hs.1.le,hs.2.le⟩)).trans
      ((mul_le_mul_of_nonneg_left (d.trans (by linarith only [room,ap])) cmp).trans sz.1)
    constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2,(abs_le.mp middle).1,(abs_le.mp middle).2]
  have dq {x : ℝ} (hx : |x| ≤ 2*δ) : HasDerivAt q (df (c x) (t x)).2 x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x
      ((regular hx).hasFDerivAt.comp_hasDerivAt x (dc hx))
  obtain ⟨qzero,horizontal⟩ := slow_axis_jet hn hJ (fun i => by simpa using (hΩ i).1.trans (hΩ i).2) reg0
  have q0 : q 0 = 0 := by simpa only [q,origin] using qzero
  have qd0 : deriv q 0 = 1 := by
    rw [(dq zmem).deriv,cz,show t 0 = (((1,0),0) : Plane × Plane) by
      change ((1,m 0),(0:Plane)) = _; rw [m0]]
    exact horizontal
  have qlip (x y : ℝ) (hx : |x| ≤ 2*δ) (hy : |y| ≤ 2*δ) :
      |deriv q x-deriv q y| ≤ Cq*|x-y| := by
    have vdiff : ‖t x-t y‖ ≤ 2*D*|x-y| := by
      simpa [t,positionVelocity,criticalTangent,Prod.norm_def,Real.norm_eq_abs] using sl y x (wide hy) (wide hx)
    have bv := (norm_snd_le _).trans (((df (c x)-df (c y)).le_of_opNorm_le (jac y x hy hx) _).trans
      (mul_le_of_le_one_right (mul_nonneg Dp (abs_nonneg _)) (vel hx)))
    have bt := (norm_snd_le _).trans (((df (c y)).le_of_opNorm_le (db _ ((cn hy).trans_lt (by linarith))) _).trans
      (mul_le_mul_of_nonneg_left vdiff Kp))
    rw [(dq hx).deriv,(dq hy).deriv,show (df (c x) (t x)).2-(df (c y) (t y)).2 =
      ((df (c x)-df (c y)) (t x)).2+(df (c y) (t x-t y)).2 by simp [sub_apply,map_sub]]
    exact (abs_add_le ..).trans ((add_le_add bv bt).trans_eq (by dsimp [Cq]; ring))
  have qrange (x : ℝ) (hx : |x| ≤ 2*δ) : deriv q x ∈ Icc (3/4) (5/4) := by
    have e := (qlip x 0 hx zmem)
    rw [qd0,sub_zero] at e
    have b := e.trans ((mul_le_mul_of_nonneg_left (hx.trans (by linarith)) cqp).trans sz.2)
    constructor <;> linarith only [(abs_le.mp b).1,(abs_le.mp b).2]
  exact coefficient_bounds Kp Dp cqp cmp (fun _ hx => regular hx) (fun _ hx => db _ ((cn hx).trans_lt (by linarith)))
    jac (fun x hx => (vertical x hx).2) (fun x hx => (vertical x hx).1)
    (fun _ hx nz => ⟨quotient_band m0 (fun _ h => md h) mrange hx nz,
      quotient_band q0 (fun _ h => (dq h).differentiableAt) qrange hx nz⟩)
    (fun _ _ hx hy nx ny => ⟨quotient_secant cmp m0 (fun _ h => md h) mlip hx hy nx ny,
      quotient_secant cqp q0 (fun _ h => (dq h).differentiableAt) qlip hx hy nx ny⟩)

/-- The same critical curve carries the nonvanishing quotient and a uniform
spatial Lipschitz bound for Γ on the punctured bridge. -/
theorem uniform (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) {a K : ℝ}
    (box : FieldBox Ω ρ G a K (1/128)) :
    ∃ δ > (0:ℝ), 3*δ < a/2 ∧ δ ≤ 1/8 ∧ ∃ ψ : Data ρ → ℝ → ℝ, ∃ M > (0:ℝ), ∀ J ∈ G,
      (ψ J 0 = 0 ∧ ∀ x, |x| ≤ 3*δ → |ψ J x| ≤ a/4 ∧ (parts J 0 0 (x,ψ J x)).1 = 0 ∧
        ContDiffAt ℝ ω (ψ J) x ∧ |deriv (ψ J) x-2*x| ≤ δ/8) ∧ Bounds J (ψ J) (2*δ) M := by
  obtain ⟨D,D1,jets⟩ := uniform_rate_derivative hΩ hn box
  obtain ⟨P,Pp,hess⟩ := uniform_rate_hessian_lipschitz hΩ hn box
  have dp := zero_lt_one.trans_le D1
  have kp := zero_lt_one.trans_le box.bound_one
  let C := 12*D^2+2*P+(D+2*K*D)
  have cp : 0 < C := by dsimp [C]; positivity
  let d := min a (1/(8*C))
  have dpos : 0 < d := lt_min box.radius_pos (by positivity)
  have da : d ≤ a := min_le_left ..
  have small : C*d ≤ 1/8 := by
    have b := (le_div_iff₀ (by positivity : 0 < 8*C)).mp (min_le_right a (1/(8*C)))
    nlinarith only [b]
  have inner := restrict_box box dpos da
  obtain ⟨δ,δp,room,d8,ψ,curves⟩ := uniform_critical_slope hΩ hn inner (by norm_num) le_rfl
  refine ⟨δ,δp,by linarith,d8,ψ,_,show 0 < referenceConstant K D (D+2*K*D) (12*D^2+2*P) by
    dsimp [referenceConstant]; positivity,?_⟩
  intro J hJ
  obtain ⟨origin,graph⟩ := curves J hJ
  obtain ⟨reg,db,jac⟩ := jets J hJ
  refine ⟨⟨origin,fun x hx => ⟨(graph x hx).1.trans (by linarith),(graph x hx).2⟩⟩,?_⟩
  exact on_curve hΩ hn inner hJ δp d8 room dp.le Pp origin small graph
    (fun p hp => reg p (hp.trans da)) (fun p hp => db p (hp.trans_le da))
    (fun _ _ hp hq => jac _ _ (by linarith only [hp,da]) (by linarith only [hq,da]))
    (fun _ _ hp hq => hess J hJ _ _ (by linarith only [hp,da]) (by linarith only [hq,da]))

/-- Transfer the physical coefficients to the already selected critical curve. -/
theorem on_selected {a d K δ M : ℝ} {U : Uniform} {ψ : ℝ → ℝ}
    (box : FieldBox Ω ρ G a K (1/128)) (hJ : J ∈ G) (valid : U.valid)
    (region : U.stageRegion = ball 0 d) (crit : critical J U φ)
    (δd : 2*U.δ < d)
    (da : d ≤ a) (dd : d ≤ 2*δ) (room : 3*δ < a/2) (δp : 0 < δ)
    (graph : ∀ x, |x| ≤ 3*δ → |ψ x| ≤ a/4 ∧ (parts J 0 0 (x,ψ x)).1 = 0 ∧
      ContDiffAt ℝ ω ψ x ∧ |deriv ψ x-2*x| ≤ δ/8)
    (ref : Bounds J ψ (2*δ) M) : Bounds J φ U.δ M := by
  have dp := valid.1
  have agree (x : ℝ) (hx : |x| < 2*U.δ) : φ x = ψ x := by
    have wide : |x| ≤ 3*δ := by linarith only [hx,δd,dd,δp]
    obtain ⟨zero,inside⟩ := crit.2.2 x (by obtain ⟨lo,hi⟩ := abs_le.mp hx.le; exact ⟨by linarith,hi⟩)
    have pn := mem_ball_zero_iff.mp (region ▸ valid.2.2.2.2.2.2.2 inside)
    exact ActualTangent.critical_eq box (by norm_num) hJ (pn.le.trans da)
      (norm_prod_le_iff.mpr ⟨wide.trans (by linarith only [room,box.radius_pos]),
        (graph x wide).1.trans (by linarith only [box.radius_pos])⟩) zero (graph x wide).2.1
  have wide {x : ℝ} (hx : |x| ≤ U.δ) : |x| ≤ 2*δ := by linarith only [hx,dp,δd,dd]
  have eq {x : ℝ} (hx : |x| ≤ U.δ) : φ x = ψ x := agree _ (by linarith only [hx,dp])
  have der {x : ℝ} (hx : |x| ≤ U.δ) : deriv φ x = deriv ψ x := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
      (show |x| < 2*U.δ by linarith only [hx,dp])] with y hy using agree y hy
  have γ {x} (hx : |x| ≤ U.δ) (L) : collarGamma J φ (x,L) = collarGamma J ψ (x,L) := by
    simp only [collarGamma,eq hx,der hx]
  have Q {x} (hx : |x| ≤ U.δ) : collarReducedSpeed J φ x = collarReducedSpeed J ψ x := by
    simp only [collarReducedSpeed,eq hx,der hx]
  have c {x} (hx : |x| ≤ U.δ) : transverse J φ x = transverse J ψ x := by simp only [transverse,eq hx]
  refine ⟨fun x hx nx => Q hx ▸ ref.speed x (wide hx) nx,fun x hx nx => der hx ▸ ref.slope x (wide hx) nx,
    fun x hx => c hx ▸ ref.vertical x (wide hx),?_,?_,?_⟩
  · intro x L W hx nx
    simpa only [γ hx L,Q hx,c hx,criticalFast,criticalPoint,eq hx] using ref.fast x L W (wide hx) nx
  · intro x L hx nx; rw [γ hx]; exact ref.height x L (wide hx) nx
  · intro x y L hx hy nx ny; rw [γ hx,γ hy]; exact ref.change x y L (wide hx) (wide hy) nx ny

end InnerReference
end
end RKPilot.SmallStep.CompactFold
