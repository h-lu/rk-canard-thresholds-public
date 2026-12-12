module
public import RKPilot.GeneralTableau.BridgeTransportArc

/-! The derivative of the outgoing horizontal coordinate when the incoming
target abscissa is held fixed and the selected graph follows detuning. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback CollarDetuning
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
  {d r h t L : ℝ} {q q' : Plane → Plane} {b : Plane}

def horizontalColumn (F : Plane × ℝ → Plane) (g : TargetChart q b) (v : Plane) : ℝ :=
  (fderiv ℝ F (q b,b.2) ((v.1,fderiv ℝ g.height (target q b) v),v.2)).1

theorem horizontal_split (F : Plane × ℝ → Plane) (g : TargetChart q b) (v : Plane) :
    horizontalColumn F g v = v.1*horizontalColumn F g (1,0)+v.2*horizontalColumn F g (0,1) := by
  let G := fderiv ℝ g.height (target q b)
  let A := fderiv ℝ F (q b,b.2)
  let lift := ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod G).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let col := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (A.comp lift)
  change col v = v.1*col (1,0)+v.2*col (0,1)
  have eq : v = v.1 • ((1,0):Plane)+v.2 • ((0,1):Plane) := by ext <;> simp
  conv_lhs => rw [eq,map_add,map_smul,map_smul]
  rfl

theorem horizontal_spatial {F : Plane × ℝ → Plane} (g : TargetChart q b)
    (step : ∀ z, q' z = F (q z,z.2)) (rg : ContDiffAt ℝ 2 q b)
    (pos : 0 < (fderiv ℝ q b (1,0)).1) (fr : DifferentiableAt ℝ F (q b,b.2)) :
    horizontalColumn F g (1,0) = baseFactor q q' b := by
  let v := fderiv ℝ q b (1,0)
  let G := fderiv ℝ g.height (target q b)
  let A := fderiv ℝ F (q b,b.2)
  have col : G (1,0)*v.1 = v.2 := (eq_div_iff pos.ne').mp (g.columns rg pos).1
  have eq : ((v,0):Plane × ℝ) = v.1 • (((1,G (1,0)),0):Plane × ℝ) :=
    Prod.ext (Prod.ext (by simp) (by change v.2 = v.1*G (1,0); linarith only [col])) (by simp)
  have ds := ((rg.differentiableAt (by decide)).hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  have dx := congrArg (fun D : Plane →L[ℝ] Plane => D (1,0))
    ((fr.hasFDerivAt.comp b ds).congr_of_eventuallyEq (Eventually.of_forall step)).fderiv
  change fderiv ℝ q' b (1,0) = A (v,0) at dx
  rw [eq,map_smul] at dx
  apply (eq_div_iff pos.ne').mpr
  change (A ((1,G (1,0)),0)).1*v.1 = (fderiv ℝ q' b (1,0)).1
  rw [dx,mul_comm]; rfl

/-- The response is computed on the graph through its actual incoming
target. The fixed-excess column and the vertical column are bounded
separately, before the inverse horizontal derivative is taken. -/
theorem horizontal_detuning_bound {B F V Kt : ℝ} (g : TargetChart q (t,L))
    (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 ≤ h) (h1 : h ≤ 1)
    (fp : 0 ≤ F)
    (smooth : DifferentiableAt ℝ (cell T J w d (r^2) h) (q (t,L),L))
    (width : U.Llo < U.Lhi) (hl : L ∈ Icc U.Llo U.Lhi)
    (force : ForcingOnTube T J φ U w d r h L F) (hu : (q (t,L)).1 ∈ Ioc 0 U.δ)
    (tube : let p := q (t,L); |(p.2-φ (outward w*p.1))/r^2-collarGamma J φ (outward w*p.1,L)| ≤ 1/64)
    (height : let p := q (t,L); |(p.2-φ (outward w*p.1))/r^2-collarGamma J φ (outward w*p.1,L)| ≤ Kt*r)
    (first : |detuningColumn J φ w r g| ≤ B*r)
    (vertical : |(fderiv ℝ (cell T J w d (r^2) h) (q (t,L),L) ((0,1),0)).1| ≤ V*h) :
    |horizontalColumn (cell T J w d (r^2) h) g (0,1)| ≤
      (F*(1+U.δ*Kt)+B*V)*h*r^3 := by
  let ν := r^2
  let p := q (t,L)
  let x := outward w*p.1
  let α := referenceSlope J φ x
  let W := (p.2-φ x)/ν-collarGamma J φ (x,L)
  let γ := fun l => collarGamma J φ (x,l)+W
  let f := cell T J w d ν h
  let src := fun l : ℝ => (((p.1,φ x+ν*γ l),l):Plane × ℝ)
  let A := fderiv ℝ f (p,L)
  let Z := A ((0,ν*α),1)
  let col := detuningColumn J φ w r g
  have nz : ν ≠ 0 := (sq_pos_of_pos rp).ne'
  have base : src L = (p,L) := by
    refine Prod.ext (Prod.ext rfl ?_) rfl
    change φ x+ν*(collarGamma J φ (x,L)+((p.2-φ x)/ν-collarGamma J φ (x,L))) = p.2
    field_simp; ring
  have dg : HasDerivAt γ α L := by
    have eq : γ = fun l => collarGamma J φ (x,0)+l*α+W := funext fun l =>
      congrArg (·+W) (reference_affine J φ x l)
    rw [eq]
    simpa using ((((hasDerivAt_id' L).mul_const α).const_add (collarGamma J φ (x,0))).add_const W)
  have ds : HasDerivAt src (((0,ν*α),1):Plane × ℝ) L :=
    ((hasDerivAt_const L p.1).prodMk ((dg.const_mul ν).const_add (φ x))).prodMk (hasDerivAt_id' L)
  have dx := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt L
    (smooth.hasFDerivAt.comp_hasDerivAt_of_eq L ds base.symm)).const_mul (outward w)
  have repr (l) : (centeredIncrement T J φ w d ν h x W l).1 =
      (outward w*(f (src l)).1-x)/ν := by
    let a := rawOutput T J φ w d ν h ((x,l),γ l)
    have iden : outward w*(outward w*a.1) = a.1 := by cases w <;> simp [outward]
    change (a.1-x)/ν = (outward w*(outward w*a.1)-x)/ν
    rw [iden]
  have derivX : derivWithin (fun l => (centeredIncrement T J φ w d ν h x W l).1)
      (Icc U.Llo U.Lhi) L = outward w*Z.1/ν := by
    simp_rw [repr]
    exact ((dx.sub_const x).div_const ν).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc width L hl)
  have centered := (force p.1 hu W tube).1
  rw [derivX,abs_div,abs_mul,show |outward w| = 1 by cases w <;> norm_num [outward],one_mul,
    abs_of_pos (sq_pos_of_pos rp),div_le_iff₀ (sq_pos_of_pos rp)] at centered
  let G := fderiv ℝ g.height (target q (t,L))
  have gg : G (0,1) = ν*α+ν*col := by
    change G (0,1) = ν*α+ν*(G (0,1)/ν-α)
    field_simp; ring
  have split : (((0,G (0,1)),1):Plane × ℝ) = ((0,ν*α),1)+(ν*col) • (((0,1),0):Plane × ℝ) := by
    ext <;> simp [gg]
  change |(A ((0,G (0,1)),1)).1| ≤ _
  rw [split,map_add,map_smul]
  change |Z.1+ν*col*(A ((0,1),0)).1| ≤ _
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_pos (sq_pos_of_pos rp)]
  have loss : h*p.1*|W| ≤ U.δ*(Kt*r) := mul_le_mul
    ((mul_le_of_le_one_left hu.1.le h1).trans hu.2) height (abs_nonneg _) (hu.1.trans_le hu.2).le
  have bound : r^2+h*p.1*|W| ≤ (1+U.δ*Kt)*r := by
    nlinarith only [loss,mul_le_mul_of_nonneg_right r1 rp.le]
  have bx := centered.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (mul_nonneg fp hp)) (sq_nonneg r))
  have bv := mul_le_mul (mul_le_mul_of_nonneg_left first (sq_nonneg r)) vertical (abs_nonneg _)
    (mul_nonneg (sq_nonneg r) ((abs_nonneg _).trans first))
  exact (add_le_add bx bv).trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
