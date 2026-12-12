module
public import RKPilot.GeneralTableau.BridgeTransportColumns
public import RKPilot.GeneralTableau.BridgeSpatialStages

/-! Spatial second variation at fixed detuning on a regraphed actual RK arc. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback
open scoped Topology ContDiff
noncomputable section

def tangentSlope (p : ℝ → Plane) (t : ℝ) := (deriv p t).2/(deriv p t).1

/-- The second derivative of divided height with respect to outward physical
distance, computed from any regular parametrization of the arc. -/
def graphCurvature (p : ℝ → Plane) (t : ℝ) :=
  let a := secondVariation p t 1 1
  (a.2-tangentSlope p t*a.1)/(deriv p t).1^2

private theorem scale_second {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : E → Y) (p v : E) (s : ℝ) :
    secondVariation f p (s • v) (s • v) = s • (s • secondVariation f p v v) := by
  simp only [SecondVariation.apply_eq,map_smul,smul_apply]

private theorem real_second (f : ℝ → ℝ) (p x : ℝ) :
    secondVariation f p x x = x^2*secondVariation f p 1 1 := by
  simpa [smul_eq_mul,pow_two,mul_assoc] using scale_second f p 1 x

/-- Differentiate the graph identity twice. The slope subtracts the acceleration
of the base and the squared phase speed converts both arguments. -/
theorem graph_curvature_at {p : ℝ → Plane} {V : ℝ → ℝ} {t : ℝ} (reg : ContDiffAt ℝ 2 p t)
    (vr : ContDiffAt ℝ 2 V (p t).1) (pos : 0 < (deriv p t).1)
    (onGraph : (fun s => V (p s).1) =ᶠ[𝓝 t] fun s => (p s).2) :
    deriv V (p t).1 = tangentSlope p t ∧ secondVariation V (p t).1 1 1 = graphCurvature p t := by
  let x := fun s => (p s).1
  let y := fun s => (p s).2
  let l := (deriv p t).1
  let a := secondVariation p t 1 1
  have der := (reg.differentiableAt (by decide)).hasDerivAt
  have dx : HasDerivAt x l t := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t der
  have dy : HasDerivAt y (deriv p t).2 t := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t der
  have first := dy.unique (((vr.differentiableAt (by decide)).hasDerivAt.comp t dx).congr_of_eventuallyEq onGraph.symm)
  have k : deriv V (p t).1 = tangentSlope p t := (eq_div_iff pos.ne').mpr first.symm
  refine ⟨k,(eq_div_iff (sq_pos_of_pos pos).ne').mpr ?_⟩
  have second := SecondVariation.congr onGraph 1 1
  rw [SecondVariation.comp (g := x) vr reg.fst,show secondVariation x t 1 1 = a.1 from
    SecondVariation.linear_comp (.fst ℝ ℝ ℝ) reg 1 1,show fderiv ℝ x t 1 = l from dx.deriv,
    show secondVariation (fun s => (p s).2) t 1 1 = a.2 from SecondVariation.linear_comp (.snd ℝ ℝ ℝ) reg 1 1,
    real_second] at second
  rw [fderiv_eq_deriv_mul,k] at second
  change _ * l^2 = a.2-tangentSlope p t*a.1
  linarith only [second]

/-- The quotient is evaluated on physical divided coordinates. Both inverse
factors belong to the very edge whose curvature is being propagated. -/
theorem spatial_curvature_step {p p' : ℝ → Plane} {f : Plane → Plane} {t : ℝ}
    (reg : ContDiffAt ℝ 2 p t) (fr : ContDiffAt ℝ 2 f (p t)) (law : p' = f ∘ p)
    (pos : 0 < (deriv p t).1) (pos' : 0 < (deriv p' t).1) :
    let k := tangentSlope p t
    let k' := tangentSlope p' t
    let A := fderiv ℝ f (p t)
    let Q := secondVariation f (p t) (1,k) (1,k)
    let D := (deriv p' t).1/(deriv p t).1
    graphCurvature p' t = ((A (0,1)).2-k'*(A (0,1)).1)/D^2*graphCurvature p t +
      (Q.2-k'*Q.1)/D^2 := by
  let A := fderiv ℝ f (p t)
  let a := secondVariation p t 1 1
  let a' := secondVariation p' t 1 1
  let l := (deriv p t).1
  let m := (deriv p' t).1
  let k := tangentSlope p t
  let k' := tangentSlope p' t
  let Q := secondVariation f (p t) (1,k) (1,k)
  have slope : k*l = (deriv p t).2 := div_mul_cancel₀ _ pos.ne'
  have slope' : k'*m = (deriv p' t).2 := div_mul_cancel₀ _ pos'.ne'
  have vec : deriv p t = l • ((1,k):Plane) := Prod.ext (by simp [l]) (by change _ = l*k; linarith only [slope])
  have dc : deriv p' t = A (deriv p t) := law ▸
    (fr.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      (reg.differentiableAt (by decide)).hasDerivAt |>.deriv
  rw [vec,map_smul] at dc
  have xx : m = l*(A (1,k)).1 := congrArg Prod.fst dc
  have yy : (deriv p' t).2 = l*(A (1,k)).2 := congrArg Prod.snd dc
  have ray : (A (1,k)).2 = k'*(A (1,k)).1 := by
    apply mul_left_cancel₀ pos.ne' (b := (A (1,k)).2) (c := k'*(A (1,k)).1)
    calc l*(A (1,k)).2 = k'*m := yy.symm.trans slope'.symm
         _ = _ := by rw [xx]; ring
  have decomp : a = a.1 • ((1,k):Plane)+(a.2-k*a.1) • ((0,1):Plane) := by
    ext <;> simp; ring
  have second : a' = A a + l • (l • Q) := by
    change secondVariation p' t 1 1 = _
    rw [law,show secondVariation (f ∘ p) t 1 1 = _ from SecondVariation.comp fr reg 1 1,
      show fderiv ℝ p t 1 = deriv p t from rfl,vec,scale_second]
  rw [show A a = _ from congrArg A decomp,map_add,map_smul,map_smul] at second
  have ex := congrArg Prod.fst second
  have ey := congrArg Prod.snd second
  change a'.1 = a.1*(A (1,k)).1+(a.2-k*a.1)*(A (0,1)).1+l*(l*Q.1) at ex
  change a'.2 = a.1*(A (1,k)).2+(a.2-k*a.1)*(A (0,1)).2+l*(l*Q.2) at ey
  change (a'.2-k'*a'.1)/m^2 = ((A (0,1)).2-k'*(A (0,1)).1)/(m/l)^2*
    ((a.2-k*a.1)/l^2)+(Q.2-k'*Q.1)/(m/l)^2
  rw [ex,ey,ray]
  field_simp [show l ≠ 0 from pos.ne',show m ≠ 0 from pos'.ne']; ring

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {w : Wing}
  {d r h t L : ℝ} {S : Plane → ℝ} {i : ℕ}

def dividedSlice (φ : ℝ → ℝ) (w : Wing) (r L : ℝ) (height : Plane → ℝ) (u : ℝ) :=
  (height (u,L)-φ (outward w*u))/r^2

/-- Read the actual curvature in the inner variable, including a last
target equal to zero. Multiplication by r² changes both arguments. -/
theorem inner_spatial_curvature (rp : 0 < r)
    (g : TargetChart (phaseImage T J φ w d r h S i) (t,L))
    (reg : ContDiffAt ℝ 2 (phaseImage T J φ w d r h S i) (t,L))
    (curve : ContDiffAt ℝ 2 φ (point T J φ w d r h S i (t,L)).1)
    (pos : 0 < (fderiv ℝ (phaseImage T J φ w d r h S i) (t,L) (1,0)).1) :
    let p := arcCoordinates T J φ w d r h L S i
    let u := (p t).1
    let V := dividedSlice φ w r L g.height
    ContDiffAt ℝ 2 p t ∧ tangentSlope p t = dividedSlope φ w r g ∧
      secondVariation (fun z => V (r*z)) (u/r) 1 1 = r^2*graphCurvature p t ∧
      ContDiffAt ℝ 2 (fun z => V (r*z)) (u/r) := by
  let q := phaseImage T J φ w d r h S i
  let p := arcCoordinates T J φ w d r h L S i
  let u := (p t).1
  let V := dividedSlice φ w r L g.height
  let σ := outward w
  have lift : ContDiffAt ℝ 2 (fun s : ℝ => (s,L)) t := contDiffAt_id.prodMk contDiffAt_const
  have qc := reg.comp (f := fun s : ℝ => (s,L)) t lift
  have xx (s) : σ*(p s).1 = (point T J φ w d r h S i (s,L)).1 := signed_distance ..
  have pc : ContDiffAt ℝ 2 p t := by
    have y := qc.snd.sub ((xx t ▸ curve).comp (f := fun s : ℝ => σ*(q (s,L)).1) t
      (contDiffAt_const.mul qc.fst))
    have eq : p = fun s => ((q (s,L)).1,((q (s,L)).2-φ (σ*(p s).1))/r^2) := by
      funext s; rw [xx]; rfl
    exact eq ▸ qc.fst.prodMk (y.div_const (r^2))
  have gh := g.height_smooth reg
  have gv : ContDiffAt ℝ 2 (fun s : ℝ => g.height (s,L)) u :=
    gh.comp (f := fun s : ℝ => (s,L)) u (contDiffAt_id.prodMk contDiffAt_const)
  let lin : ℝ →L[ℝ] ℝ := σ • ContinuousLinearMap.id ℝ ℝ
  have vr : ContDiffAt ℝ 2 V u :=
    (gv.sub ((xx t ▸ curve).comp (f := lin) u lin.contDiff.contDiffAt)).div_const _
  have cp : 0 < (deriv p t).1 := by
    have h₁ := (reg.differentiableAt (by decide)).hasFDerivAt.fst.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t L))
    exact (show (deriv p t).1 = _ from
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (pc.differentiableAt (by decide)).hasDerivAt).unique h₁) ▸ pos
  have graph : (fun s => V (p s).1) =ᶠ[𝓝 t] fun s => (p s).2 := by
    filter_upwards [lift.continuousAt.tendsto.eventually g.on_image] with s hs
    change g.height ((p s).1,L) = (q (s,L)).2 at hs
    change (g.height ((p s).1,L)-φ (σ*(p s).1))/r^2 = _
    rw [hs,xx]; rfl
  have read := graph_curvature_at pc vr cp graph
  have gv' := (gh.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_id' u).prodMk (hasDerivAt_const u L))
  have cs := (xx t ▸ curve.differentiableAt (by decide)).hasDerivAt.comp u ((hasDerivAt_id' u).const_mul σ)
  have sd : deriv V u = dividedSlope φ w r g := by
    change deriv (fun x => (g.height (x,L)-φ (σ*x))/r^2) u =
      (fderiv ℝ g.height (target q (t,L)) (1,0)-deriv φ (σ*(p t).1)*σ)/r^2
    simpa only [Function.comp_def,Pi.sub_apply,mul_one,id_eq] using ((gv'.sub cs).div_const (r^2)).deriv
  refine ⟨pc,read.1.symm.trans sd,?_⟩
  let scale : ℝ →L[ℝ] ℝ := r • ContinuousLinearMap.id ℝ ℝ
  have cancel : scale (u/r) = u := by change r*(u/r) = u; field_simp
  have rr : ContDiffAt ℝ 2 V (scale (u/r)) := by rw [cancel]; exact vr
  refine ⟨?_,rr.comp (f := scale) (u/r) scale.contDiff.contDiffAt⟩
  change secondVariation (fun z => V (scale z)) (u/r) 1 1 = _
  rw [SecondVariation.comp (g := scale) rr scale.contDiff.contDiffAt,SecondVariation.linear,map_zero,zero_add,
    scale.hasFDerivAt.fderiv,cancel,show scale 1 = r by simp [scale],real_second,read.2]

/-- Subtract the continued reference in the signed physical coordinate. Its
pure spatial Hessian enters with exactly r² at the actual inner target. -/
theorem centered_spatial_estimate {height : Plane → ℝ} {z B : ℝ}
    (vr : ContDiffAt ℝ 2 (fun s => dividedSlice φ w r L height (r*s)) z)
    (bound : |secondVariation (fun s => dividedSlice φ w r L height (r*s)) z 1 1| ≤ B*r)
    (gr : ContDiffAt ℝ 2 (fun x => continuedReference J φ x L) (outward w*(r*z))) :
    |secondVariation (fun s => innerExcess J φ w r height s L) z 1 1| ≤
      B*r + r^2*|secondVariation (fun x => continuedReference J φ x L) (outward w*(r*z)) 1 1| := by
  let V := fun s => dividedSlice φ w r L height (r*s)
  let γ := fun x => continuedReference J φ x L
  let lin : ℝ →L[ℝ] ℝ := (outward w*r) • ContinuousLinearMap.id ℝ ℝ
  have scale (s : ℝ) : lin s = outward w*(r*s) := by change (outward w*r)*s = _; ring
  have reg : ContDiffAt ℝ 2 γ (lin z) := by rw [scale]; exact gr
  have form : (fun s => innerExcess J φ w r height s L) = fun s => V s-γ (lin s) := by
    funext s; rw [scale]; rfl
  rw [form,SecondVariation.sub (f := V) (g := fun s => γ (lin s)) vr
    (reg.comp (f := lin) z lin.contDiff.contDiffAt),
    SecondVariation.comp (g := lin) reg lin.contDiff.contDiffAt,SecondVariation.linear,map_zero,zero_add,
    lin.hasFDerivAt.fderiv,show lin 1 = outward w*r by rw [scale,mul_one],real_second γ (lin z) (outward w*r)]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg (outward w*r)),
    show (outward w*r)^2 = r^2 by cases w <;> simp [outward],scale]
  exact add_le_add bound le_rfl

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
