module
public import RKPilot.GeneralTableau.BridgeDetuningTransport
public import RKPilot.GeneralTableau.BridgeDetuningForcing

/-! Recenter the true fixed-target recurrence using the fixed-source forcing. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection ActualDetuningReadback
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {w : Wing}
  {U : Uniform} {d r h L F₁ : ℝ}

/-- One step in physical coordinates. The ordinate derivatives are divided by
ν and centered at the L coefficient of the reference at their own target. -/
def CenteredTransport (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (w : Wing) (d r h F₁ : ℝ)
    {q q' : Plane → Plane} {b : Plane} (g : TargetChart q b) (k : TargetChart q' b) : Prop :=
  let ν := r^2
  let p := q b
  let u := p.1
  let x := outward w*u
  let x' := outward w*(q' b).1
  let W := (p.2-φ x)/ν-collarGamma J φ (x,b.2)
  let A := fderiv ℝ (cell T J w d ν h) (p,b.2)
  let v := A ((0,1),0)
  let G := fderiv ℝ g.height (target q b)
  let K := fderiv ℝ k.height (target q' b)
  let μ := v.2-K (1,0)*v.1
  let α := referenceSlope J φ
  |(K (0,1)/ν-α x')-μ*(G (0,1)/ν-α x)| ≤
    |α x-α x'|+(1+|deriv φ x'-K (1,0)/outward w|)*(F₁*h*(ν+h*u*|W|))

theorem centered_transport {q q' : Plane → Plane} {t : ℝ}
    (g : TargetChart q (t,L)) (k : TargetChart q' (t,L))
    (step : q' (t,L) = cell T J w d (r^2) h (q (t,L),L))
    (transport : CellTransport (cell T J w d (r^2) h) g k)
    (smooth : DifferentiableAt ℝ (cell T J w d (r^2) h) (q (t,L),L))
    (curve : DifferentiableAt ℝ φ (outward w*(q' (t,L)).1))
    (rp : 0 < r) (width : U.Llo < U.Lhi) (hL : L ∈ Icc U.Llo U.Lhi)
    (forcing : ForcingOnTube T J φ U w d r h L F₁)
    (hu : (q (t,L)).1 ∈ Ioc 0 U.δ)
    (tube : let p := q (t,L); |(p.2-φ (outward w*p.1))/r^2-collarGamma J φ (outward w*p.1,L)| ≤ 1/64) :
    CenteredTransport T J φ w d r h F₁ g k := by
  let ν := r^2
  let p := q (t,L)
  let x := outward w*p.1
  let x' := outward w*(q' (t,L)).1
  let W := (p.2-φ x)/ν-collarGamma J φ (x,L)
  let α := referenceSlope J φ x
  let γ := fun l => collarGamma J φ (x,l)+W
  let F := cell T J w d ν h
  let A := fderiv ℝ F (p,L)
  let v := A ((0,1),0)
  let l := A (0,1)
  let V := (ν*α) • v+l
  let src := fun s : ℝ => (((p.1,φ x+ν*γ s),s):Plane × ℝ)
  let out := F ∘ src
  let inc := centeredIncrement T J φ w d ν h x W
  let G := fderiv ℝ g.height (target q (t,L))
  let K := fderiv ℝ k.height (target q' (t,L))
  let m := v.2-K (1,0)*v.1
  let c := deriv φ x'-K (1,0)/outward w
  let B := F₁*h*(ν+h*p.1*|W|)
  have nz : ν ≠ 0 := (sq_pos_of_pos rp).ne'
  have sg : outward w ≠ 0 := by cases w <;> norm_num [outward]
  have base : src L = (p,L) := by
    refine Prod.ext (Prod.ext rfl ?_) rfl
    change φ x+ν*(collarGamma J φ (x,L)+((p.2-φ x)/ν-collarGamma J φ (x,L))) = p.2
    field_simp; ring
  have dest : out L = q' (t,L) := by change F (src L) = _; rw [base]; exact step.symm
  have centered (s) : inc s = ((outward w*(out s).1-x)/ν,
      ((out s).2-φ (outward w*(out s).1))/ν-γ s) := by
    let a := rawOutput T J φ w d ν h ((x,s),γ s)
    have ox : outward w*(out s).1 = a.1 := by
      change outward w*(outward w*a.1) = a.1
      cases w <;> simp [outward]
    change ((a.1-x)/ν,(a.2-φ a.1)/ν-γ s) = _
    rw [ox]
    rfl
  have dγ : HasDerivAt γ α L := by
    have affine : γ = fun s => collarGamma J φ (x,0)+s*α+W :=
      funext fun s => congrArg (·+W) (reference_affine J φ x s)
    rw [affine]
    simpa using ((((hasDerivAt_id' L).mul_const α).const_add (collarGamma J φ (x,0))).add_const W)
  have ds : HasDerivAt src (((0,ν*α),1):Plane × ℝ) L :=
    ((hasDerivAt_const L p.1).prodMk ((dγ.const_mul ν).const_add (φ x))).prodMk (hasDerivAt_id' L)
  have split : A ((0,ν*α),1) = V := by
    rw [show (((0,ν*α),1):Plane × ℝ) = (ν*α) • (((0,1),0):Plane × ℝ)+(0,1) by ext <;> simp,map_add,map_smul]
  have dout : HasDerivAt out V L := split ▸ smooth.hasFDerivAt.comp_hasDerivAt_of_eq L ds base.symm
  have dx := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt L dout).const_mul (outward w)
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt L dout
  let X := outward w*V.1/ν
  let Y := (V.2-deriv φ x'*(outward w*V.1))/ν-α
  have rel := uniqueDiffOn_Icc width L hL
  have derivX : derivWithin (fun s => (inc s).1) (Icc U.Llo U.Lhi) L = X := by
    simp_rw [centered]
    exact ((dx.sub_const x).div_const ν).hasDerivWithinAt.derivWithin rel
  have derivY : derivWithin (fun s => (inc s).2) (Icc U.Llo U.Lhi) L = Y := by
    simp_rw [centered]
    have landed : outward w*(out L).1 = x' := congrArg (fun q : Plane => outward w*q.1) dest
    have dφ := curve.hasDerivAt.comp_of_eq L dx landed.symm
    exact (((dy.sub dφ).div_const ν).sub dγ).hasDerivWithinAt.derivWithin rel
  obtain ⟨bx,by'⟩ := forcing p.1 hu W tube
  change |derivWithin (fun s => (inc s).1) _ L| ≤ B at bx
  change |derivWithin (fun s => (inc s).2) _ L| ≤ B at by'
  rw [derivX] at bx
  rw [derivY] at by'
  let α' := referenceSlope J φ x'
  have iden : (K (0,1)/ν-α')-m*(G (0,1)/ν-α) = (α-α')+(Y+c*X) := by
    have first : K (0,1) = m*G (0,1)+l.2-K (1,0)*l.1 := transport.1
    rw [first]
    change _ = (α-α')+(((ν*α*v.2+l.2)-deriv φ x'*(outward w*(ν*α*v.1+l.1)))/ν-α+
      (deriv φ x'-K (1,0)/outward w)*(outward w*(ν*α*v.1+l.1)/ν))
    dsimp only [m]
    field_simp [nz,sg]; ring
  change |(K (0,1)/ν-α')-m*(G (0,1)/ν-α)| ≤ |α-α'|+(1+|c|)*B
  rw [iden]
  refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
  apply (abs_add_le ..).trans
  rw [abs_mul]
  linarith only [by',mul_le_mul_of_nonneg_left bx (abs_nonneg c)]
end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
