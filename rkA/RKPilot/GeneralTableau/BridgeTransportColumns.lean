module
public import RKPilot.GeneralTableau.ActualSectionDetuning
public import RKPilot.GeneralTableau.BridgeTransportSum
public import RKPilot.GeneralTableau.BridgeReferenceSlope

/-! Change the physical fixed-target jets to the variables z = outward*x/r, L. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback CollarDetuning
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {w : Wing}
  {d r h : ℝ} {q q' : Plane → Plane} {b : Plane}

/-- At fixed inner z the target physical distance is r*z. -/
def innerExcess (J : Data ρ) (φ : ℝ → ℝ) (w : Wing) (r : ℝ) (height : Plane → ℝ)
    (z L : ℝ) : ℝ :=
  let x := outward w*(r*z)
  (height (r*z,L)-φ x)/r^2-continuedReference J φ x L

def detuningColumn (J : Data ρ) (φ : ℝ → ℝ) (w : Wing) (r : ℝ) (g : TargetChart q b) :=
  fderiv ℝ g.height (target q b) (0,1)/r^2 - referenceSlope J φ (outward w*(q b).1)

theorem innerExcess_derivative (rp : 0 < r) (g : TargetChart q b) (reg : ContDiffAt ℝ 2 q b) :
    HasDerivAt (innerExcess J φ w r g.height ((q b).1/r)) (detuningColumn J φ w r g) b.2 := by
  let u := (q b).1
  let x := outward w*u
  have hline : HasDerivAt (fun l : ℝ => (u,l)) ((0,1) : Plane) b.2 :=
    (hasDerivAt_const _ u).prodMk (hasDerivAt_id' _)
  have dg := ((g.height_smooth reg).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt b.2 hline
  have α : HasDerivAt (continuedReference J φ x) (referenceSlope J φ x) b.2 := by
    unfold continuedReference
    simpa using (((hasDerivAt_id' b.2).mul_const (referenceSlope J φ x)).const_add
      (if x = 0 then limUnder (𝓝[≠] (0:ℝ)) (fun u => collarGamma J φ (u,0)) else collarGamma J φ (x,0)))
  have cancel : r*(u/r) = u := by field_simp
  change HasDerivAt (fun l => (g.height (r*(u/r),l)-φ (outward w*(r*(u/r))))/r^2 -
    continuedReference J φ (outward w*(r*(u/r))) l) _ _
  rw [cancel]
  exact ((dg.sub_const (φ x)).div_const (r^2)).sub α

def normalMultiplier (F : Plane × ℝ → Plane) (q : Plane → Plane) {b : Plane}
    {q' : Plane → Plane} (k : TargetChart q' b) : ℝ :=
  let v := fderiv ℝ F (q b,b.2) ((0,1),0)
  v.2-fderiv ℝ k.height (target q' b) (1,0)*v.1

/-- Physical divided slope with respect to outward distance, before subtracting Γ. -/
def dividedSlope (φ : ℝ → ℝ) (w : Wing) (r : ℝ) (g : TargetChart q b) : ℝ :=
  (fderiv ℝ g.height (target q b) (1,0)-deriv φ (outward w*(q b).1)*outward w)/r^2

private theorem chord_columns {X V : ℝ → ℝ} {a c t β η C : ℝ} (ac : a < c) (ht : t ∈ Icc a c)
    (dx : HasDerivAt X β t) (dv : HasDerivAt V η t)
    (bound : ∀ s ∈ Icc a c, |V s-V t| ≤ C*|X s-X t|) : |η| ≤ C*|β| := by
  let I := Icc a c
  have : (𝓝[I \ {t}] t).NeBot :=
    accPt_principal_iff_nhdsWithin.mp ((uniqueDiffOn_Icc ac t ht).accPt)
  have dv' := (hasDerivWithinAt_iff_tendsto_slope.mp (dv.hasDerivWithinAt (s := I))).abs
  have dx' := (hasDerivWithinAt_iff_tendsto_slope.mp (dx.hasDerivWithinAt (s := I))).abs
  apply le_of_tendsto_of_tendsto dv' (tendsto_const_nhds.mul dx')
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [slope_def_field,abs_div]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (bound s hs.1) (abs_nonneg _)

theorem signed_distance (w : Wing) (p : Plane) : outward w*radius w p = p.1 := by
  cases w <;> simp [OverlapOrbit.radius,outward]

/-- The secants of the retained arc also bound its target tangent at the
two closed endpoints. The division by the phase derivative cancels here. -/
theorem dividedSlope_bound {U : Uniform} {S : Plane → ℝ} {L C a t : ℝ} {i N : ℕ}
    (rp : 0 < r) (ac : 3*U.δ/4 < a) (ht : t ∈ Icc (3*U.δ/4) a)
    (arc : SectionArc T J φ U w d r h L C S a N) (hi : i ≤ N+1)
    (g : TargetChart (phaseImage T J φ w d r h S i) (t,L))
    (reg : ContDiffAt ℝ 2 (phaseImage T J φ w d r h S i) (t,L))
    (curve : DifferentiableAt ℝ φ (point T J φ w d r h S i (t,L)).1) :
    |dividedSlope φ w r g| ≤ C := by
  let p := fun s => point T J φ w d r h S i (s,L)
  let q := phaseImage T J φ w d r h S i
  let X := fun s => (q (s,L)).1
  let V := fun s => dividedHeight φ (r^2) (p s)
  let A := fderiv ℝ q (t,L) (1,0)
  let σ := outward w
  let slope := dividedSlope φ w r g
  have pos : 0 < A.1 := projection_positive arc hi ht reg
  have γ := (g.columns reg pos).1
  have line : HasDerivAt (fun s : ℝ => (s,L)) ((1,0):Plane) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t L)
  have dc := (reg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t line
  have dx : HasDerivAt X A.1 t := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t dc
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t dc
  have phys : HasDerivAt (fun s => (p s).1) (σ*A.1) t := by
    simpa only [X,q,phaseImage,σ,p,point,signed_distance] using dx.const_mul σ
  have dv : HasDerivAt V ((A.2-deriv φ (p t).1*(σ*A.1))/r^2) t :=
    ((dy.sub (curve.hasDerivAt.comp t phys)).div_const (r^2))
  have val (s) (hs : s ∈ Icc (3*U.δ/4) a) : |V s-V t| ≤ C*|X s-X t| := by
    have sec := arc.divided i hi t ht s hs
    change |V s-V t| ≤ C*r*|X s/r-X t/r| at sec
    rw [← sub_div,abs_div,abs_of_pos rp] at sec
    exact sec.trans_eq (by field_simp)
  have est := chord_columns ac ht dx dv val
  have equal : (A.2-deriv φ (p t).1*(σ*A.1))/r^2 = slope*A.1 := by
    have gcol : fderiv ℝ g.height (target q (t,L)) (1,0)*A.1 = A.2 :=
      (eq_div_iff pos.ne').mp γ
    dsimp only [slope,dividedSlope]
    rw [show outward w*(q (t,L)).1 = (p t).1 from signed_distance ..]
    change (A.2-deriv φ (p t).1*(σ*A.1))/r^2 =
      ((fderiv ℝ g.height (target q (t,L)) (1,0)-deriv φ (p t).1*σ)/r^2)*A.1
    rw [← gcol]; ring
  rwa [equal,abs_mul,abs_of_pos pos,mul_le_mul_iff_left₀ pos] at est

/-- Vertical differentiation of the physical selector in divided coordinates. -/
theorem multiplier_in_divided_chart (rp : 0 < r) (k : TargetChart q' b)
    (step : q' b = cell T J w d (r^2) h (q b,b.2))
    (reg : DifferentiableAt ℝ (cell T J w d (r^2) h) (q b,b.2))
    (curve : DifferentiableAt ℝ φ (outward w*(q' b).1))
    (diff : DifferentiableAt ℝ (image T J φ w d (r^2) h b.2)
      ((q b).1,((q b).2-φ (outward w*(q b).1))/r^2)) :
    let B := fderiv ℝ (image T J φ w d (r^2) h b.2)
      ((q b).1,((q b).2-φ (outward w*(q b).1))/r^2) (0,1)
    normalMultiplier (cell T J w d (r^2) h) q k = B.2-dividedSlope φ w r k*B.1 := by
  let F := cell T J w d (r^2) h
  let p := q b
  let u := p.1
  let σ := outward w
  let ν := r^2
  let y := fun v => φ (σ*u)+ν*v
  let v₀ := (p.2-φ (σ*u))/ν
  let src := fun v => (((u,y v),b.2) : Plane × ℝ)
  let out := F ∘ src
  let f := image T J φ w d ν h b.2
  let A := fderiv ℝ F (p,b.2) ((0,1),0)
  let B := fderiv ℝ f (u,v₀) (0,1)
  let c := deriv φ (σ*(q' b).1)
  let K := fderiv ℝ k.height (target q' b) (1,0)
  have nz : ν ≠ 0 := (sq_pos_of_pos rp).ne'
  have src0 : src v₀ = (p,b.2) := by
    refine Prod.ext (Prod.ext rfl ?_) rfl
    change φ (σ*u)+ν*((p.2-φ (σ*u))/ν) = p.2
    field_simp; ring
  have ds : HasDerivAt src (ν • (((0,1),0) : Plane × ℝ)) v₀ := by
    simpa [src,y] using (((hasDerivAt_const v₀ u).prodMk (((hasDerivAt_id' v₀).const_mul ν).const_add
      (φ (σ*u)))).prodMk (hasDerivAt_const v₀ b.2))
  have dout : HasDerivAt out (ν • A) v₀ := by
    simpa only [map_smul] using reg.hasFDerivAt.comp_hasDerivAt_of_eq v₀ ds src0.symm
  have dest : out v₀ = q' b := by change F (src v₀) = _; rw [src0]; exact step.symm
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt v₀ dout
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt v₀ dout
  have dc := curve.hasDerivAt.comp_of_eq v₀ (dx.const_mul σ)
    (congrArg (fun a : Plane => σ*a.1) dest).symm
  have divided := (diff.hasFDerivAt.comp_hasDerivAt v₀
    ((hasDerivAt_const v₀ u).prodMk (hasDerivAt_id' v₀)))
  have vertical : (fun v => (f (u,v)).2) = fun v =>
      ((out v).2-φ (σ*(out v).1))/ν := by
    funext v
    let dest := advance T J d ν h b.2 w (σ*u,y v)
    change (dest.2-φ dest.1)/ν = (dest.2-φ (outward w*radius w dest))/ν
    rw [signed_distance]
  have bx : B.1 = ν*A.1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt v₀ divided).unique dx
  have dyDiv : HasDerivAt (fun v => (f (u,v)).2) ((ν*A.2-c*(σ*(ν*A.1)))/ν) v₀ := by
    rw [vertical]
    exact (dy.sub dc).div_const ν
  have bycol : B.2 = (ν*A.2-c*(σ*(ν*A.1)))/ν :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt v₀ divided).unique dyDiv
  change A.2-K*A.1 = B.2-((K-c*σ)/ν)*B.1
  rw [bx,bycol]
  field_simp; ring

/-- In the divided chart the two terms forming μ have no remaining inverse
power of r. The horizontal vertical-input column is of size h*r². -/
theorem multiplier_bound {P C : ℝ} (rp : 0 < r) (k : TargetChart q' b)
    (step : q' b = cell T J w d (r^2) h (q b,b.2))
    (reg : DifferentiableAt ℝ (cell T J w d (r^2) h) (q b,b.2))
    (curve : DifferentiableAt ℝ φ (outward w*(q' b).1))
    (jet : CellJet (image T J φ w d (r^2) h b.2)
      ((q b).1,((q b).2-φ (outward w*(q b).1))/r^2) r h P)
    (slope : |dividedSlope φ w r k| ≤ C) :
    |normalMultiplier (cell T J w d (r^2) h) q k| ≤ 1-h*(q b).1/4+P*(1+C)*h*r^2 := by
  let u := (q b).1
  let F := cell T J w d (r^2) h
  let B := fderiv ℝ (image T J φ w d (r^2) h b.2)
    (u,((q b).2-φ (outward w*u))/r^2) (0,1)
  have iden := multiplier_in_divided_chart rp k step reg curve jet.regular
  have b₁ : |B.1| ≤ P*h*r^2 := by
    simpa [B,Prod.norm_def] using jet.projection ((0,1):Plane)
  have b₂ : |B.2| ≤ 1-h*u/4+P*h*r^2 := jet.normal
  rw [iden]
  apply (abs_sub ..).trans
  rw [abs_mul]
  have cp := (abs_nonneg _).trans slope
  linarith only [b₂, mul_le_mul slope b₁ (abs_nonneg _) cp,
    show C*(P*h*r^2)+P*h*r^2 = P*(1+C)*h*r^2 by ring]

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
