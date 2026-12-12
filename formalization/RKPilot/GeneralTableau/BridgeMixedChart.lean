module
public import RKPilot.GeneralTableau.BridgeCurvatureBound
public import RKPilot.GeneralTableau.BridgeHorizontalDetuning
public import RKPilot.GeneralTableau.BridgeDetuningTransport

/-! Fixed-target mixed transport in outward physical distance and detuning. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback CollarDetuning
open scoped Topology ContDiff
noncomputable section

theorem launch_mixed_height {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ}
    {w : Wing} {d r h t L E : ℝ} {S : Plane → ℝ} (reg : ContDiff ℝ 2 S)
    (hess : ∀ p, ‖iteratedFDeriv ℝ 2 S p‖ ≤ E) (curve : ContDiffAt ℝ 2 φ (outward w*t))
    (g : TargetChart (phaseImage T J φ w d r h S 0) (t,L)) :
    |secondVariation g.height (target (phaseImage T J φ w d r h S 0) (t,L)) (1,0) (0,1)| ≤ E*r^2 := by
  let q := phaseImage T J φ w d r h S 0
  let X := outward w • ContinuousLinearMap.fst ℝ ℝ ℝ
  let P := X.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let V := r^2 • ContinuousLinearMap.id ℝ ℝ
  let b := (t,L)
  have fixed (z : Plane) : target q z = z := Prod.ext (radius_base w z.2 z.1) rfl
  have agree : g.height =ᶠ[𝓝 b] fun z => φ (X z)+V (S (P z)) := by
    filter_upwards [g.on_image] with z hz
    change g.height (target q z) = _ at hz
    rwa [fixed] at hz
  have cr := curve.comp (f := X) b X.contDiff.contDiffAt
  have sr := reg.contDiffAt.comp (f := P) b P.contDiff.contDiffAt
  rw [fixed,SecondVariation.congr agree,SecondVariation.add (f := fun z => φ (X z)) (g := fun z => V (S (P z))) cr (V.contDiff.contDiffAt.comp b sr),
    SecondVariation.comp (g := X) curve X.contDiff.contDiffAt,SecondVariation.linear,map_zero,zero_add,
    SecondVariation.linear_comp V (f := fun z => S (P z)) sr,SecondVariation.comp (g := P) reg.contDiffAt P.contDiff.contDiffAt,
    SecondVariation.linear,map_zero,zero_add,X.fderiv,P.fderiv,SecondVariation.apply_eq φ]
  have x0 : X (0,1) = 0 := by simp [X]
  rw [x0,map_zero,zero_add]
  change |r^2*secondVariation S (P b) (P (1,0)) (P (0,1))| ≤ _
  rw [abs_mul,abs_of_nonneg (sq_nonneg r),mul_comm E]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
  have hb := SecondVariation.norm_bound (hess (P b)) (P (1,0)) (P (0,1))
  cases w <;> simpa [P,X,outward,Prod.norm_def] using hb

/-- The two factors r from differentiating in z cancel the height division.
This gives the physical curvature needed for the horizontal shear term. -/
theorem physical_spatial_curvature {φ : ℝ → ℝ} {g : Plane → ℝ} {w : Wing} {u L r E D : ℝ}
    (rp : 0 < r) (reg : ContDiffAt ℝ 2 g (u,L)) (curve : ContDiffAt ℝ 2 φ (outward w*u))
    (curv : ‖iteratedFDeriv ℝ 2 φ (outward w*u)‖ ≤ D)
    (spatial : |secondVariation (fun s => dividedSlice φ w r L g (r*s)) (u/r) 1 1| ≤ E) :
    |secondVariation g (u,L) (1,0) (1,0)| ≤ D+E := by
  let x : ℝ →L[ℝ] ℝ := (outward w*r) • ContinuousLinearMap.id ℝ ℝ
  let p : ℝ →L[ℝ] Plane := (r • ContinuousLinearMap.id ℝ ℝ).prod 0
  let a := fun s : ℝ => ((0,L):Plane)+p s
  let V := (r^2)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have atA : a (u/r) = (u,L) := by ext <;> simp [a,p]; field_simp
  have atX : x (u/r) = outward w*u := by change outward w*r*(u/r) = _; field_simp
  have ar : ContDiffAt ℝ 2 a (u/r) := contDiffAt_const.add p.contDiff.contDiffAt
  have gr : ContDiffAt ℝ 2 g (a (u/r)) := atA ▸ reg
  have cr : ContDiffAt ℝ 2 φ (x (u/r)) := atX ▸ curve
  have form : (fun s => dividedSlice φ w r L g (r*s)) = fun s => V (g (a s)-φ (x s)) := by
    funext s
    simp [dividedSlice,a,p,x,V,div_eq_inv_mul,mul_assoc]
  rw [form,SecondVariation.linear_comp V (f := fun s => g (a s)-φ (x s)) ((gr.comp (f := a) _ ar).sub (cr.comp (f := x) _ x.contDiff.contDiffAt)),
    SecondVariation.sub (f := fun s => g (a s)) (g := fun s => φ (x s)) (gr.comp (f := a) _ ar) (cr.comp (f := x) _ x.contDiff.contDiffAt),
    SecondVariation.comp (g := a) gr ar,SecondVariation.affine, map_zero,zero_add,
    SecondVariation.comp (g := x) cr x.contDiff.contDiffAt,SecondVariation.linear,map_zero,zero_add,
    atA,atX,(p.hasFDerivAt.const_add ((0,L):Plane)).fderiv,x.fderiv] at spatial
  have ray : p 1 = r • ((1,0):Plane) := by ext <;> simp [p]
  have rx : x 1 = r • outward w := by simp [x,mul_comm]
  rw [ray,rx] at spatial
  simp only [SecondVariation.apply_eq,map_smul,smul_apply] at spatial
  change |(r^2)⁻¹*(r*(r*_)-r*(r*_))| ≤ E at spatial
  have cancel (s t : ℝ) : (r^2)⁻¹*(r*(r*s)-r*(r*t)) = s-t := by field_simp
  rw [cancel,← SecondVariation.apply_eq,← SecondVariation.apply_eq] at spatial
  have ref := SecondVariation.norm_bound curv (outward w) (outward w)
  have norm1 : ‖outward w‖ = 1 := by cases w <;> norm_num [outward]
  rw [norm1,mul_one,mul_one,Real.norm_eq_abs] at ref
  exact (norm_le_norm_sub_add (secondVariation g (u,L) (1,0) (1,0))
    (secondVariation φ (outward w*u) (outward w) (outward w))).trans ((add_le_add spatial ref).trans_eq (add_comm ..))

/-- Differentiate on the source axes. The moving horizontal target contributes
the outgoing spatial curvature multiplied by the detuning shear. -/
theorem mixed_cell_identity {q q' : Plane → Plane} {b : Plane} {f : Plane × ℝ → Plane}
    (g : TargetChart q b) (k : TargetChart q' b) (step : CellTransport f g k)
    (hd : horizontalColumn f g (1,0) ≠ 0) :
    let D := horizontalColumn f g (1,0)
    let Q := horizontalColumn f g (0,1)
    let G := fderiv ℝ g.height (target q b)
    let K := fderiv ℝ k.height (target q' b)
    let A := secondVariation f (q b,b.2) ((1,G (1,0)),0) ((0,G (0,1)),1)
    secondVariation k.height (target q' b) (1,0) (0,1) -
      normalMultiplier f q k/D*secondVariation g.height (target q b) (1,0) (0,1) =
      (A.2-K (1,0)*A.1)/D-Q*secondVariation k.height (target q' b) (1,0) (1,0) := by
  let D := horizontalColumn f g (1,0)
  let Q := horizontalColumn f g (0,1)
  let G := fderiv ℝ g.height (target q b)
  let K := fderiv ℝ k.height (target q' b)
  let A := secondVariation f (q b,b.2) ((1,G (1,0)),0) ((0,G (0,1)),1)
  have eq := step.2 (1,0) (0,1)
  change secondVariation k.height (target q' b) (D,0) (Q,1) =
    normalMultiplier f q k*secondVariation g.height (target q b) (1,0) (0,1)+A.2-K (1,0)*A.1 at eq
  rw [show ((D,0):Plane) = D • ((1,0):Plane) by ext <;> simp,
      show ((Q,1):Plane) = Q • ((1,0):Plane)+(0,1) by ext <;> simp] at eq
  simp only [SecondVariation.apply_eq,map_smul,smul_apply,map_add,smul_eq_mul] at eq
  dsimp only
  change _ - _/D*_ = (A.2-K (1,0)*A.1)/D-Q*_
  simp only [SecondVariation.apply_eq]
  field_simp [show D ≠ 0 from hd]
  linarith only [eq]

open Finset in
/-- Interpolate the already transported products with zero and two inverse
spatial columns, separately on each suffix of the mesh. -/
theorem mixed_transport_mass (m D f : ℕ → ℝ) {a b : ℕ}
    (ff : ∀ i ∈ Finset.Ico a b, 0 ≤ f i)
    (zero : transported (fun i => |m i|) f 16 a b ≤ 144)
    (two : transported (fun i => |m i/(D i)^2|) f 16 a b ≤ 144) :
    transported (fun i => |m i/D i|) f 16 a b ≤ 144 := by
  have seg (s : Finset ℕ) : 2*(∏ j ∈ s, |m j/D j|) ≤
      (∏ j ∈ s, |m j|)+(∏ j ∈ s, |m j/(D j)^2|) := by
    simp only [abs_div,abs_pow,prod_div_distrib,Finset.prod_pow]
    let x := ∏ j ∈ s, |m j|
    let y := ∏ j ∈ s, |D j|
    change 2*(x/y) ≤ x+x/y^2
    have xn : 0 ≤ x := prod_nonneg (fun _ _ => abs_nonneg _)
    simp only [div_eq_mul_inv,← inv_pow]
    nlinarith only [mul_nonneg xn (sq_nonneg (1-y⁻¹))]
  unfold transported at *
  have terms := sum_le_sum (s := Finset.Ico a b) fun i hi => mul_le_mul_of_nonneg_left (seg (Finset.Ico (i+1) b)) (ff i hi)
  simp only [mul_add,sum_add_distrib,show ∀ a b : ℝ, a*(2*b) = 2*(a*b) from fun _ _ => by ring,← mul_sum] at terms
  linarith only [seg (Finset.Ico a b),terms,zero,two]

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
