module
public import RKPilot.GeneralTableau.BridgeTransportColumns

/-! Exact conversion of the physical detuning Hessian to the centered
height at a fixed target abscissa, including either detuning face. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback CollarDetuning
open scoped Topology ContDiff
noncomputable section

theorem fixed_target_excess_hessian {ρ : Radii} {J : Data ρ} {φ : ℝ → ℝ} {w : Wing}
    {r u L lo hi : ℝ} {height : Plane → ℝ} (rp : 0 < r) (reg : ContDiffAt ℝ 2 height (u,L))
    (width : lo < hi) (hl : L ∈ Icc lo hi) :
    let I := Icc lo hi
    let W := innerExcess J φ w r height (u/r)
    derivWithin (derivWithin W I) I L = secondVariation height (u,L) (0,1) (0,1)/r^2 := by
  let x := outward w*u
  let α := referenceSlope J φ x
  let line := fun l : ℝ => (u,l)
  let e : Plane := (0,1)
  let I := Icc lo hi
  let S := innerExcess J φ w r height (u/r)
  have form : S = fun l => (height (line l)-φ x)/r^2-continuedReference J φ x l := by
    unfold S innerExcess; rw [show r*(u/r) = u by field_simp]
  have dl (l) : HasDerivAt line e l := (hasDerivAt_const l u).prodMk (hasDerivAt_id' l)
  have dr (l) : HasDerivAt (continuedReference J φ x) α l := by
    unfold continuedReference
    simpa using (((hasDerivAt_id' l).mul_const α).const_add
      (if x = 0 then limUnder (𝓝[≠] (0:ℝ)) (fun y => collarGamma J φ (y,0)) else collarGamma J φ (x,0)))
  have first : derivWithin S I =ᶠ[𝓝[I] L] fun l => fderiv ℝ height (line l) e/r^2-α := by
    filter_upwards [self_mem_nhdsWithin,((dl L).continuousAt.tendsto.eventually
      (reg.eventually (by decide))).filter_mono nhdsWithin_le_nhds] with l hI hgl
    rw [form]
    exact (((((hgl.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt l (dl l)).sub_const
      (φ x)).div_const (r^2)).sub (dr l)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc width l hI)
  have rate := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt L
    (((reg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt L (dl L))
  change derivWithin (derivWithin S I) I L = _
  rw [first.derivWithin_eq_of_mem hl,SecondVariation.apply_eq]
  exact ((rate.div_const (r^2)).sub_const α).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc width L hl)

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
