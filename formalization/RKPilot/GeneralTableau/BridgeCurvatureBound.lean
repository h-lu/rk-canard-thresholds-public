module
public import RKPilot.GeneralTableau.BridgeSpatialCurvature
public import RKPilot.GeneralTableau.BridgeTransportArc
import all RKPilot.GeneralTableau.ActualZeroSection

/-! Summation of the spatial Hessian recurrence for the divided height. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback
open scoped Topology ContDiff
noncomputable section

variable {n N : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
  {w : Wing} {d r h t L a C B E B₂ : ℝ} {S : Plane → ℝ}

private theorem launch_curvature (rp : 0 < r) (reg : ContDiff ℝ 2 S)
    (bound : ∀ p, ‖iteratedFDeriv ℝ 2 S p‖ ≤ B₂) :
    |graphCurvature (arcCoordinates T J φ w d r h L S 0) t| ≤ B₂ := by
  let lin : ℝ →L[ℝ] Plane := ((outward w) • ContinuousLinearMap.id ℝ ℝ).prod 0
  let f := fun s : ℝ => base w L s
  have form : f = fun s => ((0,L):Plane)+lin s := by funext s; ext <;> simp [f,base,lin]
  have fc : ContDiffAt ℝ 2 f t := by rw [form]; fun_prop
  have vf : ContDiffAt ℝ 2 (fun s => S (f s)) t := reg.contDiffAt.comp (f := f) t fc
  rw [launch_coordinates rp]
  let p := fun s : ℝ => (s,S (f s))
  have regp : ContDiffAt ℝ 2 p t := contDiffAt_id.prodMk vf
  have der := (hasDerivAt_id' t).prodMk (vf.differentiableAt (by decide)).hasDerivAt
  have one : (deriv p t).1 = 1 := congrArg Prod.fst der.deriv
  have eq := (graph_curvature_at regp vf (by rw [one]; norm_num) (Eventually.of_forall fun _ => rfl)).2
  change |graphCurvature p t| ≤ B₂
  rw [← eq,SecondVariation.comp (g := f) reg.contDiffAt fc,
    show secondVariation f t 1 1 = 0 by rw [form,SecondVariation.affine],map_zero,zero_add]
  have df : fderiv ℝ f t = lin := form ▸ (lin.hasFDerivAt.const_add ((0,L):Plane)).fderiv
  rw [df]
  have unit : ‖lin 1‖ = 1 := by cases w <;> norm_num [lin,outward,Prod.norm_def]
  simpa only [unit,mul_one,Real.norm_eq_abs] using SecondVariation.norm_bound (bound (f t)) (lin 1) (lin 1)

def spatialCost (C E B₂ : ℝ) := 144*(B₂+4*E*(1+C)^3)

/-- The necessary pure spatial estimate for (S2.26). This differentiates
(y−φ)/r² twice in z, at fixed L, on the same true regraphed branch. -/
theorem retained_spatial_curvature (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 ≤ h)
    (ep : 0 ≤ E) (cp : 0 ≤ C) (bp : 0 ≤ B₂) (regS : ContDiff ℝ 2 S)
    (hessS : ∀ p, ‖iteratedFDeriv ℝ 2 S p‖ ≤ B₂)
    (arc : SectionArc T J φ U w d r h L C S a N) (interval : 3*U.δ/4 < a)
    (ht : t ∈ Icc (3*U.δ/4) a) (stage : BranchRegular T J U w d (r^2) h L)
    (reg : ∀ i ≤ N+1, ContDiffAt ℝ 2 (phaseImage T J φ w d r h S i) (t,L))
    (curve : ∀ i ≤ N+1, ContDiffAt ℝ 2 φ (point T J φ w d r h S i (t,L)).1)
    (cell2 : ∀ i ≤ N, SpatialSecond (image T J φ w d (r^2) h L) (arcCoordinates T J φ w d r h L S i t) r h E)
    (mass : ArcTransport T J φ w d r h S (t,L) N B) :
    ∀ i ≤ N+1, ∀ g : TargetChart (phaseImage T J φ w d r h S i) (t,L),
      let z := (phaseImage T J φ w d r h S i (t,L)).1/r
      |secondVariation (fun s => dividedSlice φ w r L g.height (r*s)) z 1 1| ≤ spatialCost C E B₂*r := by
  let q := phaseImage T J φ w d r h S
  let b := (t,L)
  let p := arcCoordinates T J φ w d r h L S
  let f := image T J φ w d (r^2) h L
  let z := fun i => (q i b).1/r
  let H := h*r
  let μ := fun i => phaseMultiplier (cell T J w d (r^2) h) (q i) (q (i+1)) b
  let D := fun i => baseFactor (q i) (q (i+1)) b
  let v := fun i => r^2*graphCurvature (p i) t
  let A := B₂+4*E*(1+C)^3
  have ap : 0 ≤ A := by dsimp [A]; positivity
  have pos (i) (hi : i ≤ N+1) := projection_positive arc hi ht (reg i hi)
  have smooth (i) (hi : i ≤ N+1) : ContDiffAt ℝ 2 (p i) t := by
    obtain ⟨g⟩ := target_chart (reg i hi) (pos i hi)
    exact (inner_spatial_curvature rp g (reg i hi) (curve i hi) (pos i hi)).1
  have rx (i) (hi : i ≤ N+1) : (deriv (p i) t).1 = (fderiv ℝ (q i) b (1,0)).1 := by
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((smooth i hi).differentiableAt (by decide)).hasDerivAt).unique
      ((reg i hi).differentiableAt (by decide) |>.hasFDerivAt.fst.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t L)))
  have slope (i) (hi : i ≤ N+1) : |tangentSlope (p i) t| ≤ C := by
    obtain ⟨g⟩ := target_chart (reg i hi) (pos i hi)
    rw [(inner_spatial_curvature rp g (reg i hi) (curve i hi) (pos i hi)).2.1]
    exact dividedSlope_bound rp interval ht arc hi g (reg i hi) ((curve i hi).differentiableAt (by decide))
  have step (i) (hi : i ≤ N) :
      |v (i+1)-μ i/(D i)^2*v i| ≤ A*r*(H*(1+z i)) := by
    have ni : i ≤ N+1 := by omega
    have nj : i+1 ≤ N+1 := by omega
    obtain ⟨g⟩ := target_chart (reg (i+1) nj) (pos _ nj)
    let k := tangentSlope (p i) t
    let k' := tangentSlope (p (i+1)) t
    let Q := secondVariation f (p i t) (1,k) (1,k)
    have sec := cell2 i hi
    have law := spatial_curvature_step (smooth i ni) sec.regular (next_coordinates rp i)
      ((rx i ni) ▸ pos i ni) ((rx (i+1) nj) ▸ pos _ nj)
    have eqD : (deriv (p (i+1)) t).1/(deriv (p i) t).1 = D i := by rw [rx _ nj,rx _ ni]; rfl
    have boundD : (1/2:ℝ) ≤ D i := by
      have dx (j) (hj : j ≤ N+1) : deriv (fun s => (p j s).1) t = (deriv (p j) t).1 :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t ((smooth j hj).differentiableAt (by decide)).hasDerivAt).deriv
      have hD := (arc.distortion i hi t ht).2.2.1
      change (1/2:ℝ) ≤ deriv (fun s => (p (i+1) s).1) t/deriv (fun s => (p i s).1) t at hD
      rwa [dx _ nj,dx _ ni,eqD] at hD
    have fit : ((q i b).1,((q i b).2-φ (outward w*(q i b).1))/r^2) = p i t := by
      rw [show outward w*(q i b).1 = _ from signed_distance w (point T J φ w d r h S i b)]; rfl
    have out := (cell_smooth (i := i) (b := b) (stage _ _ ((arc.edge i hi t ht _).mpr rfl)).2).differentiableAt (by decide)
    have x' := signed_distance w (point T J φ w d r h S (i+1) b)
    have form := multiplier_in_divided_chart rp g (image_succ i b) out
      (x' ▸ (curve (i+1) nj).differentiableAt (by decide)) (fit ▸ sec.regular.differentiableAt (by decide))
    have mEq : μ i = (fderiv ℝ f (p i t) (0,1)).2-k'*(fderiv ℝ f (p i t) (0,1)).1 := by
      rw [show μ i = _ from phaseMultiplier_eq _ g (reg _ nj) (pos _ nj)]
      dsimp only at form
      rw [fit] at form
      rw [show k' = dividedSlope φ w r g from
        (inner_spatial_curvature rp g (reg _ nj) (curve _ nj) (pos _ nj)).2.1]
      exact form
    have iden : v (i+1)-μ i/(D i)^2*v i = r^2*((Q.2-k'*Q.1)/(D i)^2) := by
      change r^2*graphCurvature (p (i+1)) t-μ i/(D i)^2*(r^2*graphCurvature (p i) t) = _
      dsimp only at law
      rw [eqD,← mEq] at law
      rw [law]; ring
    have dir : ‖((1,k):Plane)‖ ≤ 1+C := norm_prod_le_iff.mpr
      ⟨by simpa using cp,(slope i ni).trans (by linarith)⟩
    have dsq : ‖((1,k):Plane)‖^2 ≤ (1+C)^2 := by gcongr
    have ν1 : r^2 ≤ 1 := by nlinarith only [mul_le_mul r1 r1 rp.le zero_le_one]
    have Bnn := mul_nonneg ep hp
    obtain ⟨bx,by'⟩ := sec.bounds ((1,k):Plane)
    have qx : |Q.1| ≤ E*h*(1+C)^2 := bx.trans (mul_le_mul
      (mul_le_of_le_one_right Bnn ν1) dsq (sq_nonneg _) Bnn)
    have qy : |Q.2| ≤ E*h*(1+C)^2 := by'.trans (mul_le_mul_of_nonneg_left dsq Bnn)
    have num : |Q.2-k'*Q.1| ≤ E*h*(1+C)^3 := by
      apply (abs_sub ..).trans
      rw [abs_mul]
      nlinarith only [qy,mul_le_mul (slope _ nj) qx (abs_nonneg _) cp]
    have sqD : 1/4 ≤ (D i)^2 := by nlinarith only [mul_le_mul boundD boundD (by norm_num) (show 0 ≤ D i by linarith)]
    have quot : |(Q.2-k'*Q.1)/(D i)^2| ≤ 4*(E*h*(1+C)^3) := by
      have dp : 0 < (D i)^2 := by linarith only [sqD]
      rw [abs_div,abs_of_pos dp,div_le_iff₀ dp]
      nlinarith only [num,mul_le_mul_of_nonneg_left sqD (show 0 ≤ E*h*(1+C)^3 by positivity)]
    rw [iden,abs_mul,abs_of_nonneg (sq_nonneg r)]
    refine (mul_le_mul_of_nonneg_left quot (sq_nonneg _)).trans ?_
    have zpos : 0 ≤ z i := div_nonneg (arc.positive i hi t ht).le rp.le
    have hA : 4*E*(1+C)^3 ≤ A := by dsimp [A]; linarith only [bp]
    have scale := mul_le_mul_of_nonneg_right hA (mul_nonneg hp (sq_nonneg r))
    dsimp only [H]
    nlinarith only [scale,mul_nonneg (mul_nonneg (mul_nonneg ap rp.le) (mul_nonneg hp rp.le)) zpos]
  intro j hj g
  have seed : |v 0| ≤ 16*(A*r) := by
    have ini := launch_curvature (T := T) (J := J) (φ := φ) (w := w) (d := d) (h := h) (t := t) (L := L) rp regS hessS
    change |r^2*graphCurvature (p 0) t| ≤ _
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    have bA : B₂ ≤ A := le_add_of_nonneg_right (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left ini (sq_nonneg r),mul_le_mul_of_nonneg_right bA rp.le,
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right rp.le r1) bp,mul_nonneg ap rp.le]
  change |secondVariation (fun s => dividedSlice φ w r L g.height (r*s)) ((p j t).1/r) 1 1| ≤ _
  rw [show secondVariation (fun s => dividedSlice φ w r L g.height (r*s)) ((p j t).1/r) 1 1 = v j from
    (inner_spatial_curvature rp g (reg j hj) (curve j hj) (pos j hj)).2.2.1]
  exact (bound_of_transport_mass (v := v) (mul_nonneg ap rp.le) (mass.2 0 j (Nat.zero_le _) hj).2.1 seed
    (fun i hi => step i (by omega))).trans_eq (by dsimp [A,spatialCost]; ring)

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
