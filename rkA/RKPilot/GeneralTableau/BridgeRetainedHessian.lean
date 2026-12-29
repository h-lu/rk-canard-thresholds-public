module
public import RKPilot.GeneralTableau.BridgeHessianPullback
public import RKPilot.GeneralTableau.BridgeDetuningHessianSeed
import all RKPilot.GeneralTableau.ActualZeroSection

/-! The physical target Hessian on all prefixes of one retained RK arc. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback CollarDetuning
open scoped Topology ContDiff
noncomputable section

def hessianBudget (A C B E D B₂ K : ℝ) :=
  D*A^2+B₂*(A^2+2*A)+K + (1+C)*E*(2*(1+C)*A+(1+B))^2

set_option maxHeartbeats 1600000 in
/-- A physical horizontal argument of size A r² and a detuning argument
of size one can be transported together. The normal multiplier absorbs the
loss from both inverse horizontal arguments at every step. -/
theorem retained_detuning_hessian {ρ : Radii} {n N : ℕ} {J : Data ρ} {T : Table n} {φ : ℝ → ℝ}
    {U : Uniform} {w : Wing} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}
    {d r h t L ℓ a C P F Kt B K M A E V D B₂ : ℝ}
    (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 < h) (h1 : h ≤ 1) (valid : U.valid) (hl : L ∈ Icc U.Llo U.Lhi)
    (cp : 0 ≤ C) (fp : 0 ≤ F) (kp : 0 ≤ K) (mp : 0 ≤ M) (bp : 0 ≤ B)
    (ep : 0 ≤ E) (dp : 0 ≤ D) (b₂p : 0 ≤ B₂) (ap : 0 < A)
    (smallD : C*r ≤ 1/4096) (smallM : P*(1+C)*r ≤ 1/4096)
    (wide : F*(1+U.δ*Kt)+B*V ≤ A/4096) (travel : 3*(h*r^2) ≤ U.δ)
    (c : CollarChoice T J φ U w d r h ℓ S e) (regS : ContDiff ℝ 2 S)
    (hessS : ∀ p, ‖iteratedFDeriv ℝ 2 S p‖ ≤ B₂)
    (crit : ∀ x, |x| < 2*U.δ → ContDiffAt ℝ 2 φ x ∧ |deriv φ x| ≤ 1 ∧ ‖iteratedFDeriv ℝ 2 φ x‖ ≤ D)
    (alpha : ∀ x, |x| < 2*U.δ → x ≠ 0 → |referenceSlope J φ x| ≤ M*|x|)
    (stage : BranchRegular T J U w d (r^2) h L)
    (ord : StrictMono (inward w e L)) (endpt : inward w e L a = 3*U.δ/4)
    (ret : ArcRetention T J φ U w d r h L Kt S e) (kr : Kt*r ≤ 1/128)
    (jet : JetTube T J φ U w d r h L Kt P) (forcing : ForcingOnTube T J φ U w d r h L F)
    (arc : SectionArc T J φ U w d r h L C S a N) (range : a ∈ Ioc (3*U.δ/4) (7*U.δ/8))
    (ht : t ∈ Icc (3*U.δ/4) a) (entry : EntranceJet J φ S (outward w*t) L (r^2) K)
    (transport : ArcTransport T J φ w d r h S (t,L) N B)
    (raw : ∀ i ≤ N,
      let p := phaseImage T J φ w d r h S i (t,L)
      let f := cell T J w d (r^2) h
      |(fderiv ℝ f (p,L) ((0,1),0)).1| ≤ V*h ∧
      ∀ v : Plane × ℝ, ‖secondVariation f (p,L) v v‖ ≤ E*h*(max ‖v.1‖ |r^2*v.2|)^2) :
    ∀ j ≤ N+1, ∀ g : TargetChart (phaseImage T J φ w d r h S j) (t,L), ∀ v : Plane,
      |v.1| ≤ A*r^2 → |v.2| ≤ 1 →
      |secondVariation g.height (target (phaseImage T J φ w d r h S j) (t,L)) v v| ≤
        144*hessianBudget A (1+C) (B+M*U.δ) E D B₂ K*r^3 := by
  let b := (t,L)
  let q := phaseImage T J φ w d r h S
  let p := fun i => point T J φ w d r h S i b
  let u := fun i => (q i b).1
  let z := fun i => u i/r
  let H := h*r
  let f := cell T J w d (r^2) h
  let μ := fun i => phaseMultiplier f (q i) (q (i+1)) b
  let m := fun i => μ i*(hessianStretch H)^2
  let S₀ := D*A^2+B₂*(A^2+2*A)+K
  let C₀ := 1+C
  let B₀ := B+M*U.δ
  let cost := hessianBudget A C₀ B₀ E D B₂ K
  let f₀ := (1+C₀)*E*(2*(1+C₀)*A+(1+B₀))^2
  have ud := valid.1
  have posH : 0 < H := mul_pos hp rp
  have H1 : H ≤ 1 := (mul_le_of_le_one_right hp.le r1).trans h1
  have s0 : 0 ≤ S₀ := by dsimp [S₀]; positivity
  have cp₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have f₀p : 0 ≤ f₀ := by dsimp [f₀]; positivity
  have splitCost : cost = S₀+f₀ := rfl
  have costp : 0 ≤ cost := splitCost ▸ add_nonneg s0 f₀p
  -- Positive product sum for the multiplier including both inverse arguments.
  let mass := fun j => transported (fun i => |m i|) (fun i => H*(1+z i)) 16 0 j
  obtain ⟨a',_,ea,keep⟩ := ret
  obtain rfl : a' = a := ord.injective (ea.trans endpt.symm)
  obtain ⟨len,_,kept,_⟩ := keep t ht
  have live : N ≤ len := by
    by_contra! fail
    exact (not_lt_of_ge kept.crossing.2) (div_pos (arc.positive (len+1) (by omega) t ht) rp)
  have mesh (i) (hi : i ≤ N) : z i-z (i+1) ∈ Icc (H/8) (3*H) := (kept.edge i (hi.trans live)).2
  have dist (i) (hi : i ≤ N) : u i-u (i+1) ∈ Icc (h*r^2/8) (3*(h*r^2)) := by
    have dr := mesh i hi
    change u i/r-u (i+1)/r ∈ _ at dr
    rw [← sub_div] at dr
    exact ⟨by nlinarith only [(le_div_iff₀ rp).mp dr.1],by nlinarith only [(div_le_iff₀ rp).mp dr.2]⟩
  have pos (i) (hi : i ≤ N) : 0 < u i := arc.positive i hi t ht
  have upper (i) (hi : i ≤ N+1) : u i < U.δ := by
    induction i with
    | zero => have start : u 0 = t := radius_base w L t
              linarith only [start,ht.2,range.2,ud]
    | succ i ih => linarith only [ih (by omega),(dist i (by omega)).1,mul_pos hp (sq_pos_of_pos rp)]
  have absu (i) (hi : i ≤ N+1) : |outward w*u i| < 2*U.δ := by
    rw [abs_mul,show |outward w| = 1 by cases w <;> norm_num [outward],one_mul]
    apply abs_lt.mpr
    constructor
    · cases i with
      | zero => linarith only [pos 0 (Nat.zero_le _),ud]
      | succ i => linarith only [(dist i (by omega)).2,travel,pos i (by omega),ud]
    · linarith only [upper i hi,ud]
  have start : u 0 = t := radius_base w L t
  have init := crit (outward w*t) (start ▸ absu 0 (by omega))
  have rx (i) : outward w*u i = (p i).1 := signed_distance ..
  have reg (i) (hi : i ≤ N+1) : ContDiffAt ℝ 2 (q i) b := image_regular stage c init.1 arc hi ht
  have positive (i) (hi : i ≤ N+1) := projection_positive arc hi ht (reg i hi)
  have slope (i) (hi : i ≤ N+1) (g : TargetChart (q i) b) : |fderiv ℝ g.height (target (q i) b) (1,0)| ≤ C₀ := by
    have hx := crit _ (absu i hi)
    have ds := dividedSlope_bound rp range.1 ht arc hi g (reg i hi) ((rx i ▸ hx.1).differentiableAt (by decide))
    let G := fderiv ℝ g.height (target (q i) b) (1,0)
    let s := deriv φ (outward w*u i)*outward w
    change |(G-s)/r^2| ≤ C at ds
    rw [abs_div,abs_of_pos (sq_pos_of_pos rp),div_le_iff₀ (sq_pos_of_pos rp)] at ds
    have sb : |s| ≤ 1 := by
      dsimp only [s]; rw [abs_mul,show |outward w| = 1 by cases w <;> norm_num [outward],mul_one]; exact hx.2.1
    have one : r^2 ≤ 1 := by nlinarith only [mul_le_mul r1 r1 rp.le zero_le_one]
    apply (norm_le_norm_sub_add G s).trans
    change |G-s|+|s| ≤ 1+C
    linarith only [ds,sb,mul_le_of_le_one_right cp one]
  -- At each physical edge the spatial column is the projection ratio D.
  -- The detuning column uses the centered forcing and the transported first jet.
  have edge (i) (hi : i ≤ N) (g : TargetChart (q i) b) (k : TargetChart (q (i+1)) b) :
      |m i| ≤ 1-H*z i/4+H/64 ∧
      ∀ M', (∀ v : Plane, |v.1| ≤ A*r^2 → |v.2| ≤ 1 →
        |secondVariation g.height (target (q i) b) v v| ≤ M') →
        ∀ v : Plane, |v.1| ≤ A*r^2 → |v.2| ≤ 1 →
        |secondVariation k.height (target (q (i+1)) b) v v| ≤ |m i| *M'+f₀*h*r^4 := by
    have ni : i ≤ N+1 := by omega
    have nj : i+1 ≤ N+1 := by omega
    have sm := (cell_smooth (i := i) (b := b) (stage _ _ ((arc.edge i hi t ht _).mpr rfl)).2).differentiableAt (by decide)
    have hj := (kept.height i (hi.trans live))
    have htube : |((q i b).2-φ (outward w*u i))/r^2-collarGamma J φ (outward w*u i,L)| ≤ min (1/128) (Kt*r) := by
      rw [rx]; exact le_min ((hj.trans (min_le_right ..)).trans kr) (hj.trans (min_le_right ..))
    have hu : u i ∈ Ioc 0 U.δ := ⟨pos i hi,(upper i ni).le⟩
    have cj := jet (coordinates φ w r (p i)) ⟨hu.1,upper i ni⟩ (by
      change |dividedHeight φ (r^2) (p i)-collarGamma J φ (outward w*u i,L)| ≤ _
      rw [rx]; exact le_min ((hj.trans (min_le_right ..)).trans kr) (hj.trans (min_le_right ..)))
    have fit : ((q i b).1,((q i b).2-φ (outward w*(q i b).1))/r^2) = coordinates φ w r (p i) := by
      change (u i,(_-φ (outward w*u i))/r^2) = _
      rw [rx]; rfl
    have targetCurve := crit _ (absu (i+1) nj)
    have sk := dividedSlope_bound rp range.1 ht arc nj k (reg _ nj)
      ((rx _ ▸ targetCurve.1).differentiableAt (by decide))
    have mb := multiplier_bound rp k (image_succ i b) sm (targetCurve.1.differentiableAt (by decide)) (fit ▸ cj) sk
    have muEq : μ i = normalMultiplier f (q i) k := phaseMultiplier_eq f k (reg _ nj) (positive _ nj)
    have hz : H*z i = h*u i := by dsimp [H,z]; field_simp
    have damping : |μ i| ≤ 1-H*z i/4+H/4096 := by
      rw [muEq,hz]; nlinarith only [mb,mul_le_mul_of_nonneg_left smallM posH.le]
    have zn : 0 ≤ z i := div_nonneg hu.1.le rp.le
    refine ⟨hessian_damping posH.le H1 zn damping,?_⟩
    have derivX (j) (hj : j ≤ N+1) : deriv (fun s => (arcCoordinates T J φ w d r h L S j s).1) t =
        (fderiv ℝ (q j) b (1,0)).1 := by
      have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (((reg j hj).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id' t).prodMk (hasDerivAt_const t L)))
      exact dx.deriv
    have ds := (arc.distortion i hi t ht).2
    dsimp only at ds
    rw [derivX _ nj,derivX _ ni] at ds
    have spatial := horizontal_spatial g (image_succ i) (reg i ni) (positive i ni) sm
    have near : |horizontalColumn f g (1,0)-1| ≤ H/4096 := by
      rw [spatial]; exact ds.1.trans (by nlinarith only [mul_le_mul_of_nonneg_left smallD posH.le])
    have lower : 1/2 ≤ horizontalColumn f g (1,0) := spatial ▸ ds.2.1
    have first := transport.1 i ni
    rw [phaseDetuning_eq g (reg i ni) (positive i ni)] at first
    have shear := horizontal_detuning_bound g rp r1 hp.le h1 fp sm valid.2.1 hl forcing hu
      (htube.trans (by linarith only [min_le_left (1/128:ℝ) (Kt*r)])) (htube.trans (min_le_right ..))
      first (raw i hi).1
    have shr : |horizontalColumn f g (0,1)| ≤ (A*r^2)*(H/4096) :=
      shear.trans (by dsimp only [H]; nlinarith only [mul_le_mul_of_nonneg_right wide (by positivity : 0 ≤ h*r^3)])
    have xb : |outward w*u i| = u i := by
      rw [abs_mul,show |outward w| = 1 by cases w <;> norm_num [outward],one_mul,abs_of_pos hu.1]
    have nx : outward w*u i ≠ 0 := mul_ne_zero (by cases w <;> norm_num [outward]) hu.1.ne'
    have coeff := alpha _ (absu i ni) nx
    rw [xb] at coeff
    let G := fderiv ℝ g.height (target (q i) b) (0,1)
    let α := referenceSlope J φ (outward w*u i)
    change |G/r^2-α| ≤ B*r at first
    have det : |G| ≤ B₀*r^2 := by
      have tr := norm_le_norm_sub_add (G/r^2) α
      change |G/r^2| ≤ |G/r^2-α|+|α| at tr
      rw [abs_div,abs_of_pos (sq_pos_of_pos rp)] at tr
      apply (div_le_iff₀ (sq_pos_of_pos rp)).mp
      dsimp only [B₀]
      change |α| ≤ M*u i at coeff
      linarith only [tr,first,coeff,mul_le_of_le_one_right bp r1,mul_le_mul_of_nonneg_left hu.2 mp]
    intro M' seed v vx vl
    have tr := hessian_pullback_step g k (actual_fixed_target_step stage c init.1 arc hi ht g k)
      (mul_pos ap (sq_pos_of_pos rp)) posH.le H1 (sq_nonneg r) (mul_nonneg ep hp.le) lower near shr
      (slope i ni g) det (slope _ nj k) (raw i hi).2 seed v vx vl
    rw [← muEq] at tr
    apply tr.trans_eq
    dsimp only [m,f₀]; ring
  have use (i) (hi : i ≤ N) : |m i| ≤ 1-H*z i/4+H/64 := by
    obtain ⟨g⟩ := target_chart (reg i (by omega)) (positive i (by omega))
    obtain ⟨k⟩ := target_chart (reg (i+1) (by omega)) (positive (i+1) (by omega))
    exact (edge i hi g k).1
  -- Induct on the image number, with a bound valid for every target chart.
  have uniform (j) (hj : j ≤ N+1) (g : TargetChart (q j) b) (v : Plane) (vx : |v.1| ≤ A*r^2) (vl : |v.2| ≤ 1) :
      |secondVariation g.height (target (q j) b) v v| ≤ cost*r^3*mass j := by
    induction j generalizing v with
    | zero =>
      rw [show mass 0 = 16 from transported_self ..]
      have initial := launch_hessian_rectangle rp r1 ap.le regS hessS init.1 init.2.2 entry g v vx vl
      change _ ≤ S₀*r^4 at initial
      have budget : S₀ ≤ cost := splitCost ▸ le_add_of_nonneg_right f₀p
      apply initial.trans
      nlinarith only [mul_le_mul_of_nonneg_left r1 (by positivity : 0 ≤ S₀*r^3),
        mul_le_mul_of_nonneg_right budget (pow_nonneg rp.le 3),mul_nonneg costp (pow_nonneg rp.le 3)]
    | succ i ih =>
      have hi : i ≤ N := by omega
      obtain ⟨prev⟩ := target_chart (reg i (by omega)) (positive i (by omega))
      have step := (edge i hi prev g).2 _ (ih (by omega) prev) v vx vl
      have plus : mass (i+1) = mass i*|m i|+H*(1+z i) := transported_succ _ _ _ (Nat.zero_le _)
      rw [plus]
      apply step.trans
      have fee : f₀ ≤ cost := splitCost ▸ le_add_of_nonneg_left s0
      have nn : 0 ≤ z i := div_nonneg (pos i hi).le rp.le
      dsimp only [H]
      nlinarith only [mul_le_mul_of_nonneg_right fee (by positivity : 0 ≤ h*r^4),
        mul_nonneg (by positivity : 0 ≤ cost*h*r^4) nn]
  intro j hj g v vx vl
  have floor : -(3:ℝ) ≤ z j := by
    cases j with
    | zero => linarith only [div_nonneg (pos 0 (Nat.zero_le _)).le rp.le]
    | succ i =>
      have hi : i ≤ N := by omega
      linarith only [(mesh i hi).2,H1,show 0 ≤ z i from div_nonneg (pos i hi).le rp.le]
  have bound : mass j ≤ 144 := transport_mass (m := m) (Nat.zero_le j) posH.le floor fun i _ h =>
    ⟨div_nonneg (pos i (by omega)).le rp.le,(mesh i (by omega)).1,use i (by omega)⟩
  exact (uniform j hj g v vx vl).trans ((mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq (by ring))

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
