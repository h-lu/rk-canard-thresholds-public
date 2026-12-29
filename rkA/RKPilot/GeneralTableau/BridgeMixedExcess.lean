module
public import RKPilot.GeneralTableau.BridgeReferenceSlope
public import RKPilot.GeneralTableau.BridgeTransportColumns

/-! Read the spatial derivative of the closed-interval detuning column through zero. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit
open scoped Topology ContDiff
noncomputable section

variable {ρ : Radii} {J : Data ρ} {φ : ℝ → ℝ}

/-- The detuning coefficient only involves the transverse fast derivative
in the denominator. This formula is regular at the fold. -/
theorem referenceSlope_differentiable {x : ℝ} (curve : DifferentiableAt ℝ φ x)
    (reg : ContDiffAt ℝ 2 (physicalRates J) (criticalPoint φ x))
    (c : InnerReference.transverse J φ x ≠ 0) : DifferentiableAt ℝ (referenceSlope J φ) x := by
  let D := fun x => fderiv ℝ (physicalRates J) (criticalPoint φ x)
  have pointReg : DifferentiableAt ℝ (criticalPoint φ) x :=
    (differentiableAt_id.prodMk curve).prodMk (differentiableAt_const _)
  have pointCont := pointReg.continuousAt
  have dc : DifferentiableAt ℝ D x :=
    ((reg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).comp x pointReg
  have cols : ∀ᶠ y in 𝓝 x, let A := D y
      deriv (fun l => (parts J 0 l (y,φ y)).1) 0 = (A (0,(0,1))).1 ∧
      InnerReference.transverse J φ y = (A ((0,1),0)).1 := by
    filter_upwards [pointCont.tendsto.eventually (reg.eventually (by decide))] with y hy
    let p : Plane := (y,φ y)
    have lineL : HasDerivAt (fun l : ℝ => (p,((0,l):Plane))) ((0,(0,1)) : Plane × Plane) 0 :=
      (hasDerivAt_const (0:ℝ) p).prodMk ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id' (0:ℝ)))
    have lineY : HasDerivAt (fun v : ℝ => (((y,v):Plane),(0:Plane))) (((0,1),0) : Plane × Plane) (φ y) :=
      ((hasDerivAt_const (φ y) y).prodMk (hasDerivAt_id' (φ y))).prodMk (hasDerivAt_const (φ y) (0:Plane))
    have dyReg : DifferentiableAt ℝ (physicalRates J) (criticalPoint φ y) := hy.differentiableAt (by decide)
    have l := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      (dyReg.hasFDerivAt.comp_hasDerivAt (0:ℝ) lineL)
    have v := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (φ y)
      (dyReg.hasFDerivAt.comp_hasDerivAt (φ y) lineY)
    exact ⟨l.deriv,v.deriv⟩
  let f := fun y => -((D y) (0,(0,1))).1 / ((D y) ((0,1),0)).1
  have diff : DifferentiableAt ℝ f x :=
    (dc.clm_apply (differentiableAt_const ((0,(0,1)):Plane × Plane))).fst.neg.div
      (dc.clm_apply (differentiableAt_const (((0,1),0):Plane × Plane))).fst (cols.self_of_nhds.2 ▸ c)
  apply diff.congr_of_eventuallyEq
  filter_upwards [cols] with y hy
  rw [referenceSlope_eq,hy.1,hy.2]

/-- The secant bound on the reference includes a derivative at zero. -/
theorem referenceSlope_deriv_bound {x δ M : ℝ} (mp : 0 ≤ M) (hx : |x| < 2*δ)
    (lip : ∀ s t, |s| < 2*δ → |t| < 2*δ → s ≠ 0 →
      |referenceSlope J φ s-referenceSlope J φ t| ≤ M*|s-t|) :
    |deriv (referenceSlope J φ) x| ≤ M := by
  apply norm_deriv_le_of_lip' (f := referenceSlope J φ) (x₀ := x) mp
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
  change |referenceSlope J φ y-referenceSlope J φ x| ≤ M*|y-x|
  by_cases eq : y = x
  · simp [eq]
  by_cases nz : y = 0
  · rw [abs_sub_comm,abs_sub_comm y]; exact lip x y hx hy (fun h => eq (nz.trans h.symm))
  · exact lip y x hy hx nz

/-- The first slot of the height Hessian differentiates the fixed-target
detuning derivative in outward physical distance. -/
theorem physical_mixed_derivative {g : Plane → ℝ} {u L lo hi : ℝ} (reg : ContDiffAt ℝ 2 g (u,L))
    (width : lo < hi) (hl : L ∈ Icc lo hi) :
    HasDerivAt (fun s => derivWithin (fun l => g (s,l)) (Icc lo hi) L)
      (secondVariation g (u,L) (1,0) (0,1)) u := by
  let line := fun s : ℝ => (s,L)
  have dx : HasDerivAt line ((1,0):Plane) u := (hasDerivAt_id' u).prodMk (hasDerivAt_const u L)
  have d := (ContinuousLinearMap.apply ℝ ℝ ((0,1):Plane)).hasFDerivAt.comp_hasDerivAt u
    (((reg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u dx)
  rw [SecondVariation.apply_eq]
  apply d.congr_of_eventuallyEq
  filter_upwards [dx.continuousAt.tendsto.eventually (reg.eventually (by decide))] with s hs
  exact (((hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt L
    ((hasDerivAt_const L s).prodMk (hasDerivAt_id' L))).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc width L hl))

/-- At any fixed inner target, differentiate first within the closed L
interval and then in z. Only the affine L coefficient of Γ is needed.
In particular the formula applies at z=0. -/
theorem inner_mixed_derivative {g : Plane → ℝ} {w : Wing} {r z L lo hi : ℝ}
    (rp : 0 < r) (reg : ContDiffAt ℝ 2 g (r*z,L)) (width : lo < hi) (hl : L ∈ Icc lo hi)
    (alpha : DifferentiableAt ℝ (referenceSlope J φ) (outward w*(r*z))) :
    HasDerivAt (fun s => derivWithin (innerExcess J φ w r g s) (Icc lo hi) L)
      (secondVariation g (r*z,L) (1,0) (0,1)/r -
        outward w*r*deriv (referenceSlope J φ) (outward w*(r*z))) z := by
  let I := Icc lo hi
  let σ := outward w
  let v := secondVariation g (r*z,L) (1,0) (0,1)
  have mulR (s) : HasDerivAt (fun x : ℝ => r*x) r s := by simpa using (hasDerivAt_id' s).const_mul r
  have du := (physical_mixed_derivative reg width hl).comp z (mulR z)
  have ds := alpha.hasDerivAt.comp z ((mulR z).const_mul σ)
  have d := (du.div_const (r^2)).sub ds
  have scale : (v*r)/r^2 = v/r := by field_simp
  change HasDerivAt _ (v/r - σ*r*_) z
  rw [← scale,mul_comm (σ*r)]
  apply d.congr_of_eventuallyEq
  have line : ContinuousAt (fun s : ℝ => (r*s,L)) z := (mulR z).continuousAt.prodMk continuousAt_const
  filter_upwards [line.tendsto.eventually (reg.eventually (by decide))] with s hs
  let x := σ*(r*s)
  have dy := (hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt L
    ((hasDerivAt_const L (r*s)).prodMk (hasDerivAt_id' L))
  have ref : HasDerivAt (continuedReference J φ x) (referenceSlope J φ x) L := by
    unfold continuedReference
    simpa using (((hasDerivAt_id' L).mul_const (referenceSlope J φ x)).const_add
      (if x = 0 then limUnder (𝓝[≠] (0:ℝ)) (fun u => collarGamma J φ (u,0)) else collarGamma J φ (x,0)))
  have uniq := uniqueDiffOn_Icc width L hl
  change derivWithin (innerExcess J φ w r g s) I L =
    derivWithin (fun l => g (r*s,l)) I L/r^2 - referenceSlope J φ x
  have rate : derivWithin (fun l => g (r*s,l)) I L = _ := dy.hasDerivWithinAt.derivWithin uniq
  rw [rate]
  exact (((dy.sub_const (φ x)).div_const (r^2)).sub ref).hasDerivWithinAt.derivWithin uniq

/-- The two estimates at the same target. Physical height uses outward
distance u. Centered excess uses the inner coordinate z = u/r. -/
structure MixedReading (J : Data ρ) (φ : ℝ → ℝ) (w : Wing) (r : ℝ) (I : Set ℝ)
    (g : Plane → ℝ) (u L B : ℝ) : Prop where
  physical : HasDerivAt (fun s => derivWithin (fun l => g (s,l)) I L)
    (secondVariation g (u,L) (1,0) (0,1)) u
  physical_bound : |secondVariation g (u,L) (1,0) (0,1)| ≤ B*r^2
  centered : HasDerivAt (fun s => derivWithin (innerExcess J φ w r g s) I L)
    (secondVariation g (u,L) (1,0) (0,1)/r-outward w*r*deriv (referenceSlope J φ) (outward w*u)) (u/r)
  centered_bound :
    |secondVariation g (u,L) (1,0) (0,1)/r-outward w*r*deriv (referenceSlope J φ) (outward w*u)| ≤ B*r

theorem mixed_reading_of_height {g : Plane → ℝ} {w : Wing} {r u L lo hi B M : ℝ}
    (rp : 0 < r) (mp : 0 ≤ M) (reg : ContDiffAt ℝ 2 g (u,L)) (width : lo < hi) (hl : L ∈ Icc lo hi)
    (height : |secondVariation g (u,L) (1,0) (0,1)| ≤ B*r^2)
    (ref : DifferentiableAt ℝ (referenceSlope J φ) (outward w*u))
    (rate : |deriv (referenceSlope J φ) (outward w*u)| ≤ M) :
    MixedReading J φ w r (Icc lo hi) g u L (B+M) := by
  have cancel : r*(u/r) = u := by field_simp
  refine ⟨physical_mixed_derivative reg width hl,height.trans (by
    nlinarith only [mul_nonneg mp (sq_nonneg r)]),?_,?_⟩
  · have hd := inner_mixed_derivative (z := u/r) rp (cancel ▸ reg) width hl (cancel ▸ ref)
    rwa [cancel] at hd
  · apply (abs_sub ..).trans
    rw [abs_div,abs_of_pos rp,abs_mul,abs_mul,abs_of_pos rp,
      show |outward w| = 1 by cases w <;> norm_num [outward],one_mul]
    have divb : |secondVariation g (u,L) (1,0) (0,1)|/r ≤ B*r :=
      (div_le_iff₀ rp).mpr (height.trans_eq (by ring))
    linarith only [divb,mul_le_mul_of_nonneg_left rate rp.le]

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
