module
public import RKPilot.GeneralTableau.BaseField
public import RKPilot.GeneralTableau.NormalContraction

/-! Tangential cancellation and variation of the actual critical tangent. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section
variable {ρ : Radii}

def criticalPoint (φ : ℝ → ℝ) (x : ℝ) : Plane × Plane := ((x,φ x),0)
def criticalTangent (φ : ℝ → ℝ) (x : ℝ) : Plane := (1,deriv φ x)

/-- The fast component of the derivative vanishes along the critical curve, and
the change in its physical slope is controlled by the same four-variable rate jet. -/
theorem critical_tangent_bounds {Ω : Radii} {G : Set (Data ρ)} {J : Data ρ} {φ : ℝ → ℝ}
    {d K η δ D : ℝ} (box : FieldBox Ω ρ G d K η) (tol : η ∈ Icc 0 (1/128))
    (hJ : J ∈ G) (dp : 0 < δ) (d8 : δ ≤ 1/8) (room : 3*δ < d/2)
    (graph : ∀ x, |x| ≤ 3*δ → |φ x| ≤ d/4 ∧ (parts J 0 0 (x,φ x)).1 = 0 ∧
      ContDiffAt ℝ ω φ x ∧ |deriv φ x-2*x| ≤ δ/8)
    (reg : ∀ z, ‖z‖ ≤ d → ContDiffAt ℝ ω (physicalRates J) z)
    (Dp : 0 ≤ D) (lip : ∀ z u, ‖z‖ ≤ 3*d/4 → ‖u‖ ≤ 3*d/4 →
      ‖fderiv ℝ (physicalRates J) z-fderiv ℝ (physicalRates J) u‖ ≤ D*‖z-u‖) :
    (∀ x, |x| < 3*δ → ‖criticalTangent φ x‖ ≤ 1 ∧
      ((fderiv ℝ (physicalRates J) (criticalPoint φ x)) (criticalTangent φ x,0)).1 = 0) ∧
    ∀ x y, |x| < 3*δ → |y| < 3*δ → |deriv φ y-deriv φ x| ≤ 2*D*|y-x| := by
  let c := criticalPoint φ
  let t := criticalTangent φ
  let F := physicalRates J
  let J' := fderiv ℝ F
  have pos := box.radius_pos
  have cn (x : ℝ) (hx : |x| ≤ 3*δ) : ‖c x‖ ≤ d/2 :=
    norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨hx.trans room.le,
      ((graph x hx).1).trans (by linarith)⟩,by change ‖(0:Plane)‖ ≤ d/2; rw [norm_zero]; linarith⟩
  have slope (x : ℝ) (hx : |x| ≤ 3*δ) : |deriv φ x| ≤ 1 := by
    have e := (graph x hx).2.2.2
    have b := norm_le_norm_sub_add (deriv φ x) (2*x)
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at b
    linarith
  have tn (x : ℝ) (hx : |x| ≤ 3*δ) : ‖t x‖ ≤ 1 :=
    norm_prod_le_iff.mpr ⟨by norm_num [t,criticalTangent],slope x hx⟩
  have dc (x : ℝ) (hx : |x| ≤ 3*δ) : HasDerivAt c (t x,0) x :=
    ((hasDerivAt_id x).prodMk ((graph x hx).2.2.1.differentiableAt (by decide)).hasDerivAt).prodMk
      (hasDerivAt_const x (0:Plane))
  have tangent (x : ℝ) (hx : |x| < 3*δ) : (J' (c x) (t x,0)).1 = 0 := by
    have dr := ((reg _ ((cn _ hx.le).trans (by linarith))).differentiableAt (by decide)).hasFDerivAt
    have rate := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x
      (dr.comp_hasDerivAt x (dc x hx.le))
    apply rate.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with u hu
    exact (graph u hu.le).2.1
  refine ⟨fun x hx => ⟨tn _ hx.le,tangent x hx⟩,?_⟩
  intro x y hx hy
  have dist : ‖c y-c x‖ ≤ |y-x| := by
    have b := (convex_Icc (-(3*δ)) (3*δ)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (f := c) (C := 1)
      (fun u hu => (dc u (abs_le.mpr hu)).differentiableAt)
      (fun u hu => by
        have hu' := abs_le.mpr hu
        rw [(dc u hu').deriv]
        exact norm_prod_le_iff.mpr ⟨tn _ hu',by simp⟩)
      (x := x) (y := y) (abs_le.mp hx.le)
      (abs_le.mp hy.le)
    simpa using b
  let v : Plane × Plane := ((0,1),0)
  have dv := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (φ y)
    (((reg _ ((cn y hy.le).trans (by linarith))).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (φ y)
      (((hasDerivAt_const (φ y) y).prodMk (hasDerivAt_id (φ y))).prodMk (hasDerivAt_const (φ y) (0:Plane))))
  change HasDerivAt (fun b => (parts J 0 0 (y,b)).1) (J' (c y) v).1 (φ y) at dv
  have vert := fast_vertical box tol.1 hJ (z := (y,φ y))
    ((norm_fst_le (c y)).trans_lt ((cn y hy.le).trans_lt (by linarith)))
    (by simpa using pos.le) (by simpa using pos.le) dv.differentiableAt
  rw [dv.deriv] at vert
  have denom : 1/2 ≤ |(J' (c y) v).1| := by
    have neg := (abs_le.mp vert).2
    rw [abs_of_nonpos (by linarith [tol.2])]
    linarith [tol.2]
  let a : Plane × Plane := (t x,0)
  have an : ‖a‖ ≤ 1 := norm_prod_le_iff.mpr ⟨tn _ hx.le,by change ‖(0:Plane)‖ ≤ 1; norm_num⟩
  have b := (norm_fst_le _).trans ((J' (c y)-J' (c x)).le_opNorm a)
  have l := lip (c y) (c x) ((cn y hy.le).trans (by linarith)) ((cn x hx.le).trans (by linarith))
  have bd := b.trans (mul_le_mul (l.trans (mul_le_mul_of_nonneg_left dist Dp)) an (norm_nonneg _)
    (mul_nonneg Dp (abs_nonneg _)))
  have eq : a = (t y,0)+(deriv φ x-deriv φ y) • v := by
    ext <;> simp [a,t,criticalTangent,v]
  change |(J' (c y) a).1-(J' (c x) (t x,0)).1| ≤ D*|y-x| *1 at bd
  rw [tangent x hx,sub_zero,eq,map_add,map_smul,Prod.fst_add,Prod.smul_fst,tangent y hy,
    zero_add,smul_eq_mul,abs_mul,abs_sub_comm (deriv φ x)] at bd
  linarith only [bd,mul_le_mul_of_nonneg_left denom (abs_nonneg (deriv φ y-deriv φ x))]

end
end RKPilot.SmallStep.CompactFold
