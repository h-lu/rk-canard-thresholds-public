module
public import RKPilot.GeneralTableau.NormalStrip
import all RKPilot.GeneralTableau.NormalStrip

/-! Cutoff estimates and exact inversion of a fixed-height base chart on the plane. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section

def chartRectangle (U : Uniform) : Set Plane :=
  Icc (-(5*U.δ/2)) (5*U.δ/2) ×ˢ Icc (U.Llo-1) (U.Lhi+1)

structure ChartCutoff (U : Uniform) (w : Wing) (χ : Plane → ℝ) (K : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  range : ∀ z, χ z ∈ Icc 0 1
  support : ∀ z, χ z ≠ 0 → nearCollar U.δ w z.1 ∧ z.2 ∈ Icc (U.Llo-1) (U.Lhi+1)
  plateau : ∀ z ∈ normalBase U w, χ z = 1
  open_base : IsOpen (normalBase U w)
  collar_base : collar U.δ w ×ˢ Icc U.Llo U.Lhi ⊆ normalBase U w
  derivative : ∀ z ∈ chartRectangle U, ‖fderiv ℝ χ z‖ ≤ K

theorem uniform_chart_cutoff {U : Uniform} (v : U.valid) :
    ∃ K > (0:ℝ), ∃ χ : Wing → Plane → ℝ, ∀ w, ChartCutoff U w (χ w) K := by
  have single (w : Wing) : ∃ k : ℝ, ∃ χ, ChartCutoff U w χ k := by
    obtain ⟨χ,reg,range,support,op,sub,one⟩ := base_cutoff v w
    have kc : IsCompact (chartRectangle U) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨b,hb⟩ := kc.bddAbove_image (continuous_norm.comp (reg.continuous_fderiv (by decide))).continuousOn
    exact ⟨b,χ,reg,range,support,one,op,sub,fun z hz => hb (mem_image_of_mem _ hz)⟩
  choose k χ prop using single
  let K := max 1 (max (k .attracting) (k .repelling))
  refine ⟨K,lt_of_lt_of_le zero_lt_one (le_max_left ..),χ,?_⟩
  intro w
  have b : k w ≤ K := by
    cases w
    · exact (le_max_left ..).trans (le_max_right ..)
    · exact (le_max_right ..).trans (le_max_right ..)
  exact {prop w with derivative := fun z hz => ((prop w).derivative z hz).trans b}

/-- Pasting by zero uses regularity on the closed support, including its boundary. -/
theorem chart_cutoff_product {U : Uniform} {w : Wing} {χ f : Plane → ℝ} {K b l : ℝ}
    (cut : ChartCutoff U w χ K) (kp : 0 ≤ K) (bp : 0 ≤ b) (lp : 0 ≤ l)
    (localBound : ∀ z ∈ chartRectangle U, ContDiffAt ℝ ∞ f z ∧ |f z| ≤ b ∧ ‖fderiv ℝ f z‖ ≤ l) :
    ContDiff ℝ ∞ (fun z => χ z*f z) ∧ ∀ z, ‖fderiv ℝ (fun y => χ y*f y) z‖ ≤ b*K+l := by
  suffices all : ∀ z : Plane, ContDiffAt ℝ ∞ (fun y => χ y*f y) z ∧
      ‖fderiv ℝ (fun y => χ y*f y) z‖ ≤ b*K+l from
    ⟨contDiff_iff_contDiffAt.mpr fun z => (all z).1,fun z => (all z).2⟩
  intro z
  by_cases hz : z ∈ chartRectangle U
  · obtain ⟨reg,sz,db⟩ := localBound z hz
    have df := ((cut.smooth.differentiable (by decide) z).hasFDerivAt.mul
      (reg.differentiableAt (by decide)).hasFDerivAt).fderiv
    refine ⟨cut.smooth.contDiffAt.mul reg,?_⟩
    rw [show fderiv ℝ (fun y => χ y*f y) z = _ from df]
    have c := cut.range z
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg c.1]
    linarith only [mul_le_mul c.2 db (norm_nonneg _) zero_le_one,
      mul_le_mul sz (cut.derivative z hz) (norm_nonneg _) bp]
  · have closed : IsClosed (chartRectangle U) := isClosed_Icc.prod isClosed_Icc
    have zero : (fun y => χ y*f y) =ᶠ[𝓝 z] (fun _ => (0:ℝ)) := by
      filter_upwards [closed.isOpen_compl.mem_nhds hz] with y hy
      have van : χ y = 0 := by
        by_contra h
        obtain ⟨hx,hl⟩ := cut.support y h
        exact hy ⟨abs_le.mp hx.1,hl⟩
      rw [van,zero_mul]
    exact ⟨contDiffAt_const.congr_of_eventuallyEq zero,by rw [zero.fderiv_eq]; simpa using add_nonneg (mul_nonneg bp kp) lp⟩

/-- The exact inverse is defined at every target of the entire base plane.
The lower Lipschitz factor retains the step and the radius. -/
theorem invert_horizontal {u : Plane → ℝ} {k : ℝ} (kp : 0 ≤ k) (kh : k ≤ 1/2)
    (smooth : ContDiff ℝ ∞ u) (db : ∀ z, ‖fderiv ℝ u z‖ ≤ k) :
    ∃ e : Plane ≃ₜ Plane, (∀ z, e z = (z.1+u z,z.2)) ∧ ContDiff ℝ ∞ (e : Plane → Plane) ∧
      ContDiff ℝ ∞ (e.symm : Plane → Plane) ∧ (∀ z, (e.symm z).2 = z.2) ∧
      ∀ a b, (1-k)*‖e.symm a-e.symm b‖ ≤ ‖a-b‖ := by
  let inc := fun z : Plane => (u z,(0:ℝ))
  let f := fun z : Plane => z+inc z
  let idL := ContinuousLinearEquiv.refl ℝ Plane
  have reg : ContDiff ℝ ∞ inc := smooth.prodMk contDiff_const
  have lip (x y : Plane) : ‖inc x-inc y‖ ≤ k*‖x-y‖ := by
    have b := (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (fun z _ => smooth.differentiable (by decide) z) (fun z _ => db z) (mem_univ y) (mem_univ x)
    simpa [inc,Prod.norm_def] using b
  have approx : ApproximatesLinearOn f (idL : Plane →L[ℝ] Plane) univ ⟨k,kp⟩ := by
    intro x _ y _
    change ‖(x+inc x)-(y+inc y)-(x-y)‖ ≤ k*‖x-y‖
    rw [show (x+inc x)-(y+inc y)-(x-y) = inc x-inc y by abel]
    exact lip x y
  let e := approx.toHomeomorph f (f' := idL) (Or.inr (by
    simp only [idL,ContinuousLinearEquiv.refl_symm,ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.nnNorm_id,inv_one]
    exact_mod_cast (show k < 1 by linarith)))
  have eq (z : Plane) : e z = f z := rfl
  have fReg : ContDiff ℝ ∞ f := contDiff_id.add reg
  have regE : ContDiff ℝ ∞ (e : Plane → Plane) := fReg
  have jac (z : Plane) : ∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt e (L : Plane →L[ℝ] Plane) z := by
    have dj := (reg.differentiable (by decide) z).hasFDerivAt
    have b := norm_fderiv_le_of_lip' ℝ kp (f := inc) (Filter.Eventually.of_forall fun y => lip y z)
    obtain ⟨L,hL,_⟩ := A06.inverse_of_half (-fderiv ℝ inc z) (by simpa using b.trans kh)
    refine ⟨L,?_⟩
    rw [hL,sub_neg_eq_add]
    exact (hasFDerivAt_id z).add dj
  choose L dL using jac
  refine ⟨e,fun z => by rw [eq]; ext <;> simp [f,inc],regE,e.contDiff_symm dL regE,?_,?_⟩
  · intro z
    have h := congrArg Prod.snd (e.apply_symm_apply z)
    simpa [eq,f,inc] using h
  · intro a b
    let x := e.symm a
    let y := e.symm b
    have sub : (x-y) = (a-b)-(inc x-inc y) := by
      rw [← e.apply_symm_apply a,← e.apply_symm_apply b,eq,eq]
      change x-y = (x+inc x-(y+inc y))-(inc x-inc y)
      abel
    have tri := norm_sub_le (a-b) (inc x-inc y)
    rw [← sub] at tri
    linarith only [tri,lip x y]

end
end RKPilot.SmallStep.CompactFold
