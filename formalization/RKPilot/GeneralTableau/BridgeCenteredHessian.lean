module
public import RKPilot.GeneralTableau.BridgeReferenceCurvature
public import RKPilot.GeneralTableau.ActualMixedTransport

/-! The complete centered Hessian on a true inverse chart, with closed
spatial slices and agreement of the entire Hessian at chart seams. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing ReferenceJets
open scoped ContDiff Topology
noncomputable section

variable {ρ : Radii} {J : Data ρ} {φ : ℝ → ℝ} {w : Wing}

theorem spatial_slice_hessian {W : Plane → ℝ} {z L : ℝ} (reg : ContDiffAt ℝ 2 W (z,L)) :
    secondVariation (fun s : ℝ => W (s,L)) z 1 1 =
      secondVariation W (z,L) (1,0) (1,0) := by
  let A : ℝ →L[ℝ] Plane := (ContinuousLinearMap.id ℝ ℝ).prod 0
  let line := fun s : ℝ => (s,L)
  have form : line = fun s => (0,L)+A s := by
    funext s; ext <;> simp [line,A]
  have smooth : ContDiffAt ℝ 2 line z := contDiffAt_id.prodMk contDiffAt_const
  have der : fderiv ℝ line z = A := form ▸ (A.hasFDerivAt.const_add (0,L)).fderiv
  change secondVariation (fun s => W (line s)) z 1 1 = _
  rw [SecondVariation.comp (g := line) reg smooth,
    show secondVariation line z 1 1 = 0 by rw [form,SecondVariation.affine],
    map_zero,zero_add,der,show A 1 = (1,0) by simp [A]]

/-- The sharp conversion from uncentered divided curvature to centered
curvature. The physical reference incurs a factor r², not a loss of 1/r. -/
theorem centered_spatial_component {g : Plane → ℝ} {r z L B KΓ : ℝ}
    (reg : ContDiffAt ℝ 2 (fun p : Plane => innerExcess J φ w r g p.1 p.2) (z,L))
    (vr : ContDiffAt ℝ 2 (fun s => dividedSlice φ w r L g (r*s)) z)
    (uncentered : |secondVariation (fun s => dividedSlice φ w r L g (r*s)) z 1 1| ≤ B*r)
    (reference : JetBound (𝕜 := ℝ) 2 KΓ (fun x => continuedReference J φ x L) (outward w*(r*z))) :
    |secondVariation (fun p : Plane => innerExcess J φ w r g p.1 p.2) (z,L) (1,0) (1,0)| ≤
      B*r+KΓ*r^2 := by
  rw [← spatial_slice_hessian reg]
  exact (centered_spatial_estimate vr uncentered (reference.regular.of_le (by decide))).trans
    (by linarith only [mul_le_mul_of_nonneg_left (reference_curvature_bound reference) (sq_nonneg r)])

private theorem plane_linear_norm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Plane →L[ℝ] Y) {B C : ℝ} (e₁ : ‖A (1,0)‖ ≤ B) (e₂ : ‖A (0,1)‖ ≤ C) :
    ‖A‖ ≤ B+C := by
  have bp := (norm_nonneg _).trans e₁
  have cp := (norm_nonneg _).trans e₂
  apply ContinuousLinearMap.opNorm_le_bound A (add_nonneg bp cp)
  intro v
  have law : A v = v.1 • A (1,0)+v.2 • A (0,1) := by
    have split : v = v.1 • ((1,0):Plane)+v.2 • ((0,1):Plane) := by ext <;> simp
    conv_lhs => rw [split]
    rw [map_add,map_smul,map_smul]
  rw [law]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul]
  have fst := mul_le_mul (norm_fst_le v) e₁ (norm_nonneg _) (norm_nonneg _)
  have snd := mul_le_mul (norm_snd_le v) e₂ (norm_nonneg _) (norm_nonneg _)
  linarith only [fst,snd]

/-- All four entries of the genuine joint Hessian, and its operator norm
for the product norm on the (z,L) plane. -/
structure CenteredHessian (W : Plane → ℝ) (p : Plane) (Bzz Bll Bm : ℝ) : Prop where
  regular : ContDiffAt ℝ 2 W p
  zz_bound : |secondVariation W p (1,0) (1,0)| ≤ Bzz
  ll_bound : |secondVariation W p (0,1) (0,1)| ≤ Bll
  zl_bound : |secondVariation W p (1,0) (0,1)| ≤ Bm
  lz_bound : |secondVariation W p (0,1) (1,0)| ≤ Bm
  norm_bound : ‖iteratedFDeriv ℝ 2 W p‖ ≤ Bzz+Bll+2*Bm

theorem centered_full_hessian {W : Plane → ℝ} {z L lo hi Bzz Bll Bm : ℝ}
    (mixed : CenteredMixedHessian W (z,L) Bm)
    (spatial : |secondVariation W (z,L) (1,0) (1,0)| ≤ Bzz)
    (detuning : |derivWithin (derivWithin (fun l => W (z,l)) (Icc lo hi)) (Icc lo hi) L| ≤ Bll)
    (width : lo < hi) (hl : L ∈ Icc lo hi) :
    CenteredHessian W (z,L) Bzz Bll Bm := by
  have ll : |secondVariation W (z,L) (0,1) (0,1)| ≤ Bll := by
    rwa [closed_slice_hessian mixed.regular width hl EventuallyEq.rfl] at detuning
  have lz := mixed.symmetric ▸ mixed.mixed_bound
  refine ⟨mixed.regular,spatial,ll,mixed.mixed_bound,lz,?_⟩
  let A := fderiv ℝ (fderiv ℝ W) (z,L)
  have zrow : ‖A (1,0)‖ ≤ Bzz+Bm :=
    plane_linear_norm _ (by simpa only [Real.norm_eq_abs,SecondVariation.apply_eq] using spatial)
      (by simpa only [Real.norm_eq_abs,SecondVariation.apply_eq] using mixed.mixed_bound)
  have lrow : ‖A (0,1)‖ ≤ Bm+Bll :=
    plane_linear_norm _ (by simpa only [Real.norm_eq_abs,SecondVariation.apply_eq] using lz)
      (by simpa only [Real.norm_eq_abs,SecondVariation.apply_eq] using ll)
  rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
  exact (plane_linear_norm A zrow lrow).trans_eq (by ring)

/-- Twice differentiating a spatial slice at a closed interval face gives
the ambient spatial Hessian. A pasted height may be supplied as y provided
its germ on the closed interval agrees with the inverse chart. -/
theorem closed_spatial_hessian {W : Plane → ℝ} {y : ℝ → ℝ} {z L lo hi : ℝ}
    (reg : ContDiffAt ℝ 2 W (z,L)) (width : lo < hi) (hz : z ∈ Icc lo hi)
    (agree : y =ᶠ[𝓝[Icc lo hi] z] fun s => W (s,L)) :
    derivWithin (derivWithin y (Icc lo hi)) (Icc lo hi) z =
      secondVariation W (z,L) (1,0) (1,0) := by
  let line := fun s : ℝ => (s,L)
  let dz : Plane := (1,0)
  have dl (s : ℝ) : HasDerivAt line dz s := (hasDerivAt_id' s).prodMk (hasDerivAt_const s L)
  have first : derivWithin y (Icc lo hi) =ᶠ[𝓝[Icc lo hi] z] fun s => fderiv ℝ W (line s) dz := by
    apply agree.derivWithin.trans
    filter_upwards [self_mem_nhdsWithin,((dl z).continuousAt.tendsto.eventually
      (reg.eventually (by decide))).filter_mono nhdsWithin_le_nhds] with s hI hgl
    exact ((hgl.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (dl s)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc width s hI)
  rw [first.derivWithin_eq_of_mem hz,SecondVariation.apply_eq]
  exact ((ContinuousLinearMap.apply ℝ ℝ dz).hasFDerivAt.comp_hasDerivAt z
    (((reg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt z (dl z))
    ).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc width z hz)

/-- The physical target seam gives equality of the centered chart germs
under the (same) inner rescaling, hence equality of the whole Hessian. -/
theorem centered_target_seam {r : ℝ} {q q' : Plane → Plane} {b b' : Plane}
    {g : TargetChart q b} {k : TargetChart q' b'} (rp : 0 < r) (seam : TargetSeam g k) :
    let p := ((q b).1/r,b.2)
    let p' := ((q' b').1/r,b'.2)
    let W := fun (height : Plane → ℝ) (z : Plane) => innerExcess J φ w r height z.1 z.2
    p' = p ∧ W k.height =ᶠ[𝓝 p'] W g.height ∧
      iteratedFDeriv ℝ 2 (W k.height) p' = iteratedFDeriv ℝ 2 (W g.height) p := by
  let p := ((q b).1/r,b.2)
  let p' := ((q' b').1/r,b'.2)
  let W := fun (height : Plane → ℝ) (z : Plane) => innerExcess J φ w r height z.1 z.2
  let lift := fun z : Plane => (r*z.1,z.2)
  have shared : p' = p := congrArg (fun z : Plane => (z.1/r,z.2)) seam.1
  have ht : lift p' = target q' b' := by
    have cancel : r*((q' b').1/r) = (q' b').1 := by field_simp
    exact Prod.ext cancel rfl
  have near : Tendsto lift (𝓝 p') (𝓝 (target q' b')) :=
    ht ▸ (show ContinuousAt lift p' by fun_prop).tendsto
  have eq : W k.height =ᶠ[𝓝 p'] W g.height := by
    filter_upwards [near.eventually seam.2.1] with v hv
    change k.height (r*v.1,v.2) = g.height (r*v.1,v.2) at hv
    simp only [W,innerExcess,hv]
  exact ⟨shared,eq,(eq.iteratedFDeriv ℝ 2).eq_of_nhds.trans
    (congrArg (iteratedFDeriv ℝ 2 (W g.height)) shared)⟩

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
