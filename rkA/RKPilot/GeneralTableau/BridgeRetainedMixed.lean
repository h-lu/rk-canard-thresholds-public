module
public import RKPilot.GeneralTableau.BridgeMixedChart
public import RKPilot.GeneralTableau.BridgeMixedStages
import all RKPilot.GeneralTableau.ActualZeroSection

/-! Transport of the physical mixed derivative over the selected RK images. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback CollarDetuning
open scoped Topology ContDiff
noncomputable section

def mixedBudget (δ C B M F Kt V E D E₂ B₂ : ℝ) :=
  B₂ + 2*(13+C)*(E*(1+3*δ+C)*(1+B+M*δ)) +
    (F*(1+δ*Kt)+B*V)*(D+spatialCost C E₂ B₂)

set_option maxHeartbeats 2000000 in
theorem retained_mixed_height {ρ : Radii} {n N : ℕ} {J : Data ρ} {T : Table n} {φ : ℝ → ℝ}
    {U : Uniform} {w : Wing} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}
    {d r h t L ℓ a C F Kt B M V E D E₂ B₂ : ℝ}
    (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 < h) (h1 : h ≤ 1) (valid : U.valid) (hl : L ∈ Icc U.Llo U.Lhi)
    (cp : 0 ≤ C) (bp : 0 ≤ B) (mp : 0 ≤ M) (fp : 0 ≤ F) (kt : 0 ≤ Kt) (vp : 0 ≤ V)
    (ep : 0 ≤ E) (dp : 0 ≤ D) (ep₂ : 0 ≤ E₂) (bp₂ : 0 ≤ B₂)
    (travel : 3*(h*r^2) ≤ U.δ) (c : CollarChoice T J φ U w d r h ℓ S e) (regS : ContDiff ℝ 2 S)
    (hessS : ∀ p, ‖iteratedFDeriv ℝ 2 S p‖ ≤ B₂)
    (curve : ∀ x, |x| < 2*U.δ → ContDiffAt ℝ 2 φ x ∧ |deriv φ x| ≤ 3*|x| ∧ ‖iteratedFDeriv ℝ 2 φ x‖ ≤ D)
    (coeff : ∀ x, |x| < 2*U.δ → x ≠ 0 → |referenceSlope J φ x| ≤ M*|x|)
    (stage : BranchRegular T J U w d (r^2) h L)
    (ord : StrictMono (inward w e L)) (ended : inward w e L a = 3*U.δ/4)
    (ret : ArcRetention T J φ U w d r h L Kt S e) (force : ForcingOnTube T J φ U w d r h L F)
    (arc : SectionArc T J φ U w d r h L C S a N) (range : a ∈ Ioc (3*U.δ/4) (7*U.δ/8))
    (ht : t ∈ Icc (3*U.δ/4) a) (first : ArcTransport T J φ w d r h S (t,L) N B)
    (edges : ∀ i ≤ N, let p := point T J φ w d r h S i (t,L)
      EdgeDomain J φ U w (r^2) L p (point T J φ w d r h S (i+1) (t,L)) ∧
      SpatialSecond (image T J φ w d (r^2) h L) (coordinates φ w r p) r h E₂)
    (raw : ∀ i ≤ N, let p := phaseImage T J φ w d r h S i (t,L)
      let f := cell T J w d (r^2) h
      |(fderiv ℝ f (p,L) ((0,1),0)).1| ≤ V*h ∧ ∀ v₁ v₂ : Plane × ℝ,
        let A := secondVariation f (p,L) v₁ v₂
        let cost := E*h*(max ‖v₁.1‖ |r^2*v₁.2|)*(max ‖v₂.1‖ |r^2*v₂.2|)
        |A.1| ≤ cost ∧ |A.2| ≤ r^2*cost) :
    ∀ i ≤ N+1, let q := phaseImage T J φ w d r h S i
      |outward w*(q (t,L)).1| < 2*U.δ ∧ ∀ g : TargetChart q (t,L),
      |secondVariation g.height (target q (t,L)) (1,0) (0,1)| ≤
        144*mixedBudget U.δ C B M F Kt V E D E₂ B₂*r^2 := by
  let b := (t,L)
  let q := phaseImage T J φ w d r h S
  let p := fun i => point T J φ w d r h S i b
  let u := fun i => (q i b).1
  let f := cell T J w d (r^2) h
  let μ := fun i => phaseMultiplier f (q i) (q (i+1)) b
  let Δ := fun i => baseFactor (q i) (q (i+1)) b
  let fee := fun i => (h*r)*(1+u i/r)
  let A := E*(1+3*U.δ+C)*(1+B+M*U.δ)
  let Q := F*(1+U.δ*Kt)+B*V
  let K := D+spatialCost C E₂ B₂
  let budget := mixedBudget U.δ C B M F Kt V E D E₂ B₂
  have ud := valid.1
  have ap : 0 ≤ A := by dsimp [A]; positivity
  have qp : 0 ≤ Q := by dsimp [Q]; positivity
  have sp : 0 ≤ spatialCost C E₂ B₂ := by dsimp [spatialCost]; positivity
  have kp : 0 ≤ K := add_nonneg dp sp
  have split : budget = B₂+2*(13+C)*A+Q*K := rfl
  have budgetp : 0 ≤ budget := by rw [split]; positivity
  have rsmall : r^2 ≤ r := by nlinarith only [mul_le_of_le_one_right rp.le r1]
  have rone : r^2 ≤ 1 := rsmall.trans r1
  have σ : |outward w| = 1 := by cases w <;> norm_num [outward]
  have xu (i) : outward w*u i = (p i).1 := signed_distance ..
  have absx (i) : |outward w*u i| = |u i| := by rw [abs_mul,σ,one_mul]
  obtain ⟨a',_,hit,keep⟩ := ret
  obtain rfl : a' = a := ord.injective (hit.trans ended.symm)
  obtain ⟨len,_,kept,_⟩ := keep t ht
  have live : N ≤ len := by
    by_contra! fail
    exact (not_lt_of_ge kept.crossing.2) (div_pos (arc.positive (len+1) (by omega) t ht) rp)
  have pos (i) (hi : i ≤ N) : 0 < u i := arc.positive i hi t ht
  have stepSize (i) (hi : i ≤ N) : u i-u (i+1) ∈ Icc (h*r^2/8) (3*(h*r^2)) := by
    have dr := (kept.edge i (hi.trans live)).2
    change u i/r-u (i+1)/r ∈ _ at dr
    rw [← sub_div] at dr
    exact ⟨by nlinarith only [(le_div_iff₀ rp).mp dr.1],by nlinarith only [(div_le_iff₀ rp).mp dr.2]⟩
  have inside (i) (hi : i ≤ N+1) : |outward w*u i| < 2*U.δ := by
    rw [absx]
    cases i with
    | zero =>
      rw [abs_of_pos (pos 0 (Nat.zero_le _))]
      have ub : u 0 ≤ U.δ := (edges 0 (Nat.zero_le _)).1.source.2
      linarith only [ub,ud]
    | succ i =>
      have hN : i ≤ N := by omega
      have ub : u i ≤ U.δ := (edges i hN).1.source.2
      exact abs_lt.mpr ⟨by linarith only [(stepSize i hN).2,pos i hN,travel,ud],
        by linarith only [ub,(stepSize i hN).1,mul_nonneg hp.le (sq_nonneg r),ud]⟩
  have ini := curve (outward w*t) ((show u 0 = t from radius_base w L t) ▸ inside 0 (by omega))
  have reg (i) (hi : i ≤ N+1) : ContDiffAt ℝ 2 (q i) b := image_regular stage c ini.1 arc hi ht
  have proj (i) (hi : i ≤ N+1) := projection_positive arc hi ht (reg i hi)
  have curvature := retained_spatial_curvature rp r1 hp.le ep₂ cp bp₂ regS hessS arc range.1 ht stage reg
    (fun i hi => xu i ▸ (curve _ (inside i hi)).1) (fun i hi => (edges i hi).2) first
  have slope (i) (hi : i ≤ N+1) (g : TargetChart (q i) b) :
      |fderiv ℝ g.height (target (q i) b) (1,0)| ≤ 3*|u i|+C*r^2 := by
    have jet := curve _ (inside i hi)
    have ds := dividedSlope_bound rp range.1 ht arc hi g (reg i hi) (xu i ▸ jet.1.differentiableAt (by decide))
    let G := fderiv ℝ g.height (target (q i) b) (1,0)
    let s := deriv φ (outward w*u i)*outward w
    change |(G-s)/r^2| ≤ C at ds
    rw [abs_div,abs_of_pos (sq_pos_of_pos rp),div_le_iff₀ (sq_pos_of_pos rp)] at ds
    have sh : |s| ≤ 3*|u i| := by dsimp only [s]; rw [abs_mul,σ,mul_one,← absx]; exact jet.2.1
    exact (norm_le_norm_sub_add G s).trans ((add_le_add ds sh).trans_eq (add_comm ..))
  have step (i) (hi : i ≤ N) (g : TargetChart (q i) b) (k : TargetChart (q (i+1)) b) :
      |secondVariation k.height (target (q (i+1)) b) (1,0) (0,1) -
        μ i/Δ i*secondVariation g.height (target (q i) b) (1,0) (0,1)| ≤ budget*r^2*fee i := by
    have ni : i ≤ N+1 := by omega
    have nj : i+1 ≤ N+1 := by omega
    have sm := (cell_smooth (i := i) (b := b) (stage _ _ ((arc.edge i hi t ht _).mpr rfl)).2).differentiableAt (by decide)
    have dEq := horizontal_spatial g (image_succ i) (reg i ni) (proj i ni) sm
    have der (j) (hj : j ≤ N+1) : deriv (fun s => (arcCoordinates T J φ w d r h L S j s).1) t =
          (fderiv ℝ (q j) b (1,0)).1 := by
      have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (((reg j hj).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id' t).prodMk (hasDerivAt_const t L)))
      exact dx.deriv
    have denom := (arc.distortion i hi t ht).2.2.1
    dsimp only at denom
    rw [der _ nj,der _ ni] at denom
    change (1/2:ℝ) ≤ Δ i at denom
    have dp' : 0 < Δ i := by linarith
    let G := fderiv ℝ g.height (target (q i) b)
    let K' := fderiv ℝ k.height (target (q (i+1)) b) (1,0)
    let v₁ : Plane × ℝ := ((1,G (1,0)),0)
    let v₂ : Plane × ℝ := ((0,G (0,1)),1)
    let s := secondVariation f (q i b,L) v₁ v₂
    have hu := (edges i hi).1.source
    change u i ∈ Ioc 0 U.δ at hu
    have ui : 0 ≤ u i := hu.1.le
    have src : |u i| = u i := abs_of_pos hu.1
    have firstCol := first.1 i ni
    rw [phaseDetuning_eq g (reg i ni) (proj i ni)] at firstCol
    have α := coeff _ (inside i ni) (mul_ne_zero (by cases w <;> norm_num [outward]) hu.1.ne')
    rw [absx,src] at α
    have det : |G (0,1)| ≤ (B+M*U.δ)*r^2 := by
      let a := referenceSlope J φ (outward w*u i)
      change |G (0,1)/r^2-a| ≤ B*r at firstCol
      have tr := norm_le_norm_sub_add (G (0,1)/r^2) a
      change |G (0,1)/r^2| ≤ |G (0,1)/r^2-a|+|a| at tr
      rw [abs_div,abs_of_pos (sq_pos_of_pos rp)] at tr
      apply (div_le_iff₀ (sq_pos_of_pos rp)).mp
      linarith only [tr,firstCol,α,mul_le_of_le_one_right bp r1,mul_le_mul_of_nonneg_left hu.2 mp]
    have dir₁ : max ‖v₁.1‖ |r^2*v₁.2| ≤ 1+3*U.δ+C := by
      simp only [v₁,Prod.norm_def,Real.norm_eq_abs,abs_one,mul_zero,abs_zero,max_le_iff]
      have sb : |G (1,0)| ≤ 3*|u i|+C*r^2 := slope i ni g
      rw [src] at sb
      exact ⟨⟨by linarith,by linarith only [sb,hu.2,mul_le_of_le_one_right cp rone]⟩,by positivity⟩
    have dir₂ : max ‖v₂.1‖ |r^2*v₂.2| ≤ (1+B+M*U.δ)*r^2 := by
      simp only [v₂,Prod.norm_def,Real.norm_eq_abs,abs_zero,mul_one,abs_of_nonneg (sq_nonneg r),max_le_iff]
      exact ⟨⟨by positivity,by linarith only [det,sq_nonneg r]⟩,
        by nlinarith only [mul_nonneg (add_nonneg bp (mul_nonneg mp ud.le)) (sq_nonneg r)]⟩
    have rawCost := mul_le_mul (mul_le_mul_of_nonneg_left dir₁ (mul_nonneg ep hp.le)) dir₂
      ((norm_nonneg v₂.1).trans (le_max_left ..)) (by positivity)
    have sc : E*h*max ‖v₁.1‖ |r^2*v₁.2| *max ‖v₂.1‖ |r^2*v₂.2| ≤ A*h*r^2 :=
      rawCost.trans_eq (by dsimp only [A]; ring)
    obtain ⟨sx,sy⟩ := (raw i hi).2 v₁ v₂
    have ax : |s.1| ≤ A*h*r^2 := sx.trans sc
    have ay : |s.2| ≤ r^2*(A*h*r^2) := sy.trans (mul_le_mul_of_nonneg_left sc (sq_nonneg r))
    have out : |K'| ≤ (12+C)*(u i+r) := by
      have loc : |u (i+1)| ≤ u i+3*r := abs_le.mpr
        ⟨by linarith only [(stepSize i hi).2,mul_le_of_le_one_left (sq_nonneg r) h1,rsmall,hu.1],
         by linarith only [(stepSize i hi).1,mul_nonneg hp.le (sq_nonneg r),rp]⟩
      nlinarith only [slope (i+1) nj k,loc,mul_le_mul_of_nonneg_left rsmall cp,mul_nonneg cp hu.1.le,hu.1,rp]
    have nr : |s.2-K'*s.1| ≤ (13+C)*A*h*r^2*(u i+r) := by
      apply (abs_sub ..).trans
      rw [abs_mul]
      nlinarith only [ay,mul_le_mul out ax (abs_nonneg _) (by positivity : 0 ≤ (12+C)*(u i+r)),
        mul_le_mul_of_nonneg_right (rsmall.trans (le_add_of_nonneg_left hu.1.le))
          (by positivity : 0 ≤ A*h*r^2)]
    have divb : |(s.2-K'*s.1)/Δ i| ≤ 2*((13+C)*A*h*r^2*(u i+r)) := by
      rw [abs_div,abs_of_pos dp',div_le_iff₀ dp']
      nlinarith only [nr,mul_le_mul_of_nonneg_right denom (by positivity : 0 ≤ (13+C)*A*h*r^2*(u i+r))]
    have tube : |((q i b).2-φ (outward w*u i))/r^2-collarGamma J φ (outward w*u i,L)| ≤ Kt*r := by
      rw [xu]; exact (kept.height i (hi.trans live)).trans (min_le_right ..)
    have narrow : |((q i b).2-φ (outward w*u i))/r^2-collarGamma J φ (outward w*u i,L)| ≤ 1/64 := by
      rw [xu]; exact (edges i hi).1.tube
    have shear := horizontal_detuning_bound g rp r1 hp.le h1 fp sm valid.2.1 hl force hu narrow tube firstCol (raw i hi).1
    have sxreg := curve _ (inside (i+1) nj)
    have kb : |secondVariation k.height (target (q (i+1)) b) (1,0) (1,0)| ≤ K := by
      have bnd := physical_spatial_curvature rp (k.height_smooth (reg _ nj)) sxreg.1 sxreg.2.2 (curvature _ nj k)
      exact bnd.trans (add_le_add le_rfl (mul_le_of_le_one_right sp r1))
    have eq := mixed_cell_identity g k (actual_fixed_target_step stage c ini.1 arc hi ht g k) (dEq ▸ dp'.ne')
    dsimp only at eq
    rw [dEq,← phaseMultiplier_eq f k (reg _ nj) (proj _ nj)] at eq
    rw [eq]
    apply (abs_sub ..).trans
    rw [abs_mul]
    have total := add_le_add divb (mul_le_mul shear kb (abs_nonneg _) (by positivity : 0 ≤ Q*h*r^3))
    apply total.trans
    have pay : budget*r^2*fee i = budget*h*r^2*(u i+r) := by dsimp only [fee]; field_simp; ring
    rw [pay,split]
    nlinarith only [mul_nonneg (by positivity : 0 ≤ B₂*h*r^2) (add_nonneg hu.1.le rp.le),
      mul_nonneg (by positivity : 0 ≤ Q*K*h*r^2) hu.1.le]
  let m := fun i => μ i/Δ i
  let mass := transported (fun i => |m i|) fee 16 0
  have estimate (i) (hi : i ≤ N+1) (g : TargetChart (q i) b) :
      |secondVariation g.height (target (q i) b) (1,0) (0,1)| ≤ budget*r^2*mass i := by
    induction i with
    | zero =>
      rw [show mass 0 = 16 from transported_self ..]
      have seed := launch_mixed_height regS hessS ini.1 g
      have pay : B₂ ≤ budget := by rw [split]; linarith only [mul_nonneg (by positivity : 0 ≤ 2*(13+C)) ap,mul_nonneg qp kp]
      nlinarith only [seed,mul_le_mul_of_nonneg_right pay (sq_nonneg r),mul_nonneg budgetp (sq_nonneg r)]
    | succ i ih =>
      have hN : i ≤ N := by omega
      obtain ⟨prev⟩ := target_chart (reg i (by omega)) (proj i (by omega))
      have law := step i hN prev g
      have tri := abs_sub_le (secondVariation g.height (target (q (i+1)) b) (1,0) (0,1))
        (m i*secondVariation prev.height (target (q i) b) (1,0) (0,1)) 0
      rw [sub_zero,sub_zero,abs_mul] at tri
      rw [show mass (i+1) = mass i*|m i|+fee i from transported_succ _ _ _ (Nat.zero_le _)]
      nlinarith only [tri,law,mul_le_mul_of_nonneg_left (ih (by omega) prev) (abs_nonneg (m i))]
  intro i hi
  refine ⟨inside i hi,fun g => ?_⟩
  have both := first.2 0 i (Nat.zero_le _) hi
  have massBound : mass i ≤ 144 := mixed_transport_mass μ Δ fee (fun j hj => by
    have uj := (pos j (by have := (Finset.mem_Ico.mp hj).2; omega)).le
    dsimp only [fee]; positivity) both.1 both.2.1
  exact (estimate i hi g).trans ((mul_le_mul_of_nonneg_left massBound (by positivity)).trans_eq (by ring))

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
