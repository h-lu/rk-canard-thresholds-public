module
public import RKPilot.GeneralTableau.BaseChart
public import RKPilot.GeneralTableau.BaseCutoff
import all RKPilot.GeneralTableau.BaseChart
import all RKPilot.GeneralTableau.Collar

/-! First-order consistency in the physical divided height, uniformly down to
positive parameter faces. All outputs use the simultaneous continued stages. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Physical
open scoped ContDiff
noncomputable section
variable {ρ Ω : Radii} {G : Set (Data ρ)}

/-- The fast rate divided by ν at the critical face, with λ = ν L.
The derivative acts in the physical direction (0,v,1,L). -/
def criticalFast (J : Data ρ) (φ : ℝ → ℝ) (z : Plane) (v : ℝ) : ℝ :=
  (fderiv ℝ (physicalRates J) (criticalPoint φ z.1) ((0,v),(1,z.2))).1

/-- The oriented affine reduced normal rate in (S2.2)–(S2.4). -/
def criticalNormal (J : Data ρ) (φ : ℝ → ℝ) (w : Wing) (z : Plane) (v : ℝ) : ℝ :=
  w.sign * ((parts J 0 0 (z.1,φ z.1)).2 - deriv φ z.1 * criticalFast J φ z v)

/-- Formula (S2.4) in physical partial derivatives. -/
def collarGamma (J : Data ρ) (φ : ℝ → ℝ) (z : Plane) : ℝ :=
  let p : Plane := (z.1,φ z.1)
  let a := deriv (fun ε => (parts J ε 0 p).1) 0
  let b := deriv (fun l => (parts J 0 l p).1) 0
  ((parts J 0 0 p).2 / deriv φ z.1 - a - z.2*b) /
    deriv (fun y => (parts J 0 0 (z.1,y)).1) (φ z.1)

/-- The frozen detuning direction really gives the two physical parameter
partials in (S2.3), evaluated at fixed critical state. -/
theorem criticalFast_zero {J : Data ρ} {φ : ℝ → ℝ} {z : Plane}
    (reg : DifferentiableAt ℝ (physicalRates J) (criticalPoint φ z.1)) :
    let p : Plane := (z.1,φ z.1)
    criticalFast J φ z 0 = deriv (fun ε => (parts J ε 0 p).1) 0 +
      z.2 * deriv (fun l => (parts J 0 l p).1) 0 := by
  let p : Plane := (z.1,φ z.1)
  let D := fderiv ℝ (physicalRates J) (criticalPoint φ z.1)
  have e := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (reg.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 p).prodMk
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 (0:ℝ)))))
  have l := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (reg.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 p).prodMk
      ((hasDerivAt_const 0 (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ)))))
  change HasDerivAt (fun ε => (parts J ε 0 p).1) (D (0,(1,0))).1 0 at e
  change HasDerivAt (fun t => (parts J 0 t p).1) (D (0,(0,1))).1 0 at l
  change (D ((0,0),(1,z.2))).1 = _
  rw [e.deriv,l.deriv,show (((0,0),(1,z.2)) : Plane × Plane) = (0,(1,0)) + z.2 • (0,(0,1)) by
    ext <;> simp]
  rw [map_add,map_smul]
  rfl

private theorem criticalFast_affine {J : Data ρ} {φ : ℝ → ℝ} {z : Plane}
    (reg : DifferentiableAt ℝ (physicalRates J) (criticalPoint φ z.1)) (v : ℝ) :
    criticalFast J φ z v = criticalFast J φ z 0 +
      v * deriv (fun y => (parts J 0 0 (z.1,y)).1) (φ z.1) := by
  let a : Plane × Plane := ((0,1),0)
  have vert := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (φ z.1)
    (reg.hasFDerivAt.comp_hasDerivAt (φ z.1)
      (((hasDerivAt_const (φ z.1) z.1).prodMk (hasDerivAt_id (φ z.1))).prodMk
        (hasDerivAt_const (φ z.1) (0 : Plane))))
  change HasDerivAt (fun y => (parts J 0 0 (z.1,y)).1)
    (fderiv ℝ (physicalRates J) (criticalPoint φ z.1) a).1 (φ z.1) at vert
  have dir : (((0,v),(1,z.2)) : Plane × Plane) = ((0,0),(1,z.2)) + v • a := by
    ext <;> simp [a]
  simp only [criticalFast,dir,map_add,map_smul,Prod.fst_add,Prod.smul_fst,smul_eq_mul,vert.deriv]

theorem criticalNormal_affine {J : Data ρ} {φ : ℝ → ℝ} {z : Plane} (w : Wing)
    (reg : DifferentiableAt ℝ (physicalRates J) (criticalPoint φ z.1)) (v : ℝ) :
    criticalNormal J φ w z v = criticalNormal J φ w z 0 + reducedNormalSlope J φ w z.1 * v := by
  unfold criticalNormal reducedNormalSlope
  rw [criticalFast_affine reg v]
  ring

theorem collarGamma_root {J : Data ρ} {φ : ℝ → ℝ} {z : Plane} {w : Wing}
    (reg : DifferentiableAt ℝ (physicalRates J) (criticalPoint φ z.1))
    (neg : reducedNormalSlope J φ w z.1 < 0) :
    criticalNormal J φ w z (collarGamma J φ z) = 0 := by
  have nz := ne_of_lt neg
  unfold reducedNormalSlope at nz
  have p := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp nz).1).2
  have c := neg_ne_zero.mp (mul_ne_zero_iff.mp nz).2
  rw [criticalNormal_affine w reg]
  unfold criticalNormal reducedNormalSlope collarGamma
  rw [criticalFast_zero reg]
  field_simp
  ring

private theorem critical_chord {φ : ℝ → ℝ} {x y δ D : ℝ}
    (hx : |x| < 3*δ) (hy : |y| < 3*δ)
    (reg : ∀ t, |t| < 3*δ → DifferentiableAt ℝ φ t)
    (Dp : 0 ≤ D) (lip : ∀ t, |t| < 3*δ → |deriv φ t-deriv φ x| ≤ D*|t-x|) :
    |φ y-φ x-deriv φ x*(y-x)| ≤ D*|y-x|^2 := by
  have inside : uIcc x y ⊆ Ioo (-(3*δ)) (3*δ) :=
    Set.OrdConnected.uIcc_subset (inferInstance : OrdConnected (Ioo (-(3*δ)) (3*δ))) (abs_lt.mp hx) (abs_lt.mp hy)
  let line := fun t => φ t - t * deriv φ x
  have diff (t) (ht : t ∈ uIcc x y) :
      HasDerivAt line (deriv φ t-deriv φ x) t := by
    simpa [line] using ((reg t (abs_lt.mpr (inside ht))).hasDerivAt.fun_sub ((hasDerivAt_id t).mul_const (deriv φ x)))
  have mv := (convex_uIcc x y).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun t ht => (diff t ht).differentiableAt)
    (fun t ht => by
      rw [(diff t ht).deriv,Real.norm_eq_abs]
      exact (lip t (abs_lt.mpr (inside ht))).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc ht) Dp))
    left_mem_uIcc right_mem_uIcc
  change |(φ y-y*deriv φ x)-(φ x-x*deriv φ x)| ≤ D*|y-x| *|y-x| at mv
  rwa [show φ y-y*deriv φ x-(φ x-x*deriv φ x) = φ y-φ x-deriv φ x*(y-x) by ring,
    mul_assoc,← sq] at mv

variable {F : Family} {U : Uniform} {φ : Data ρ → ℝ → ℝ} {R H A d K η B W : ℝ}

/-- Raw endpoint, reverse branch, travel and both consistency estimates on the cutoff buffer. -/
def consistentCollarStep {n : ℕ} (table : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform)
    (w : Wing) (d ν h A M : ℝ) : Prop :=
  ∀ z ∈ chartRectangle U, ∀ v, |v| ≤ A+1 →
      let T := oriented table w
      let V := vector J ν (ν*z.2)
      let q := chartInput φ ν v z
      let p := chartOutput T J φ d ν (w.sign*h) v z
      (∀ dest, branch T V U.stageRegion w.sign h q dest ↔ dest = p) ∧
      (∀ src, branch (inverseTable T) V U.stageRegion (-w.sign) h p src ↔ src = q) ∧
      |p.1-z.1| ≤ M*h*ν ∧
      |dividedHeight φ ν p-v-h*criticalNormal J φ w z v| ≤ M*h*(h+ν) ∧
      |p.1-z.1-(w.sign*h)*ν*criticalFast J φ z v| ≤ M*h*ν*(h+ν)

/-- Uniform expansion of the actual positive-radius numerical normal output on
the full cutoff buffer. The second branch is the contained complementary step. -/
theorem uniform_normal_consistency (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (geo : CollarChartBounds Ω G F U φ R H A d K η B W)
    (valid : U.valid) (d8 : U.δ ≤ 1/8) (a1 : 1 ≤ A) :
    ∃ M > (0:ℝ), ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Icc 0 H, ∀ w,
      consistentCollarStep (F.atParam θ) J (φ J) U w d (r^2) h A M := by
  have box := geo.field
  have dp := box.radius_pos
  have kp : 0 ≤ K := by linarith [box.bound_one]
  have bp : 0 ≤ B := by linarith [geo.budget]
  have δp := valid.1
  obtain ⟨D,d1,jets⟩ := uniform_rate_derivative hΩ hn box
  have Dp : 0 ≤ D := by linarith
  obtain ⟨C,cp,cells⟩ := uniform_base_cells hΩ hn geo valid d8 a1
  let Q := A+W+2
  have Q1 : 1 ≤ Q := by dsimp [Q]; linarith [geo.width]
  have Qp : 0 ≤ Q := zero_le_one.trans Q1
  let E := 2*B^2*K*(K*Q)
  let M := 1+C+2*E+2*D*C^2+K*Q+D*Q^2
  have Ep : 0 ≤ E := by dsimp [E]; positivity
  have Mpos : 0 < M := by dsimp [M]; positivity
  refine ⟨M,Mpos,?_⟩
  intro J hJ θ r hr h hh w z hz v hv
  let ν := r^2
  let τ := w.sign*h
  let T := oriented (F.atParam θ) w
  let V := vector J ν (ν*z.2)
  let q := chartInput (φ J) ν v z
  let p := chartOutput T J (φ J) d ν τ v z
  let c := criticalPoint (φ J) z.1
  let a : Plane × Plane := ((0,v),(1,z.2))
  let args : Plane × Plane := (q,chartParams ν z)
  let f := physicalRates J
  have νp : 0 < ν := sq_pos_of_pos hr.1
  have hp := hh.1
  have hs : |w.sign| = 1 := by cases w <;> norm_num [Wing.sign]
  have ht : |τ| = h := by simp [τ,abs_mul,hs,abs_of_nonneg hp]
  obtain ⟨ν1,vr,lr⟩ := geo.radii r hr
  change ν ≤ 1 at ν1
  have heightBudget : ν*(A+2) ≤ d/8 := vr
  have detuneBudget : ν*W ≤ d/8 := lr
  have hx := abs_le.mpr hz.1
  have xroom : |z.1| < 3*U.δ := by linarith only [hx,δp]
  have graph := geo.graph J hJ
  obtain ⟨yb,zero,_,_⟩ := graph z.1 xroom.le
  obtain ⟨reg,_,lip⟩ := jets J hJ
  obtain ⟨tangent,curve⟩ := critical_tangent_bounds box geo.tolerance hJ δp d8 geo.room graph reg Dp lip
  have slope : |deriv (φ J) z.1| ≤ 1 := (norm_snd_le _).trans (tangent _ xroom).1
  have cn : ‖c‖ ≤ d/2 := norm_prod_le_iff.mpr
    ⟨norm_prod_le_iff.mpr ⟨xroom.le.trans geo.room.le,yb.trans (by linarith)⟩,
      by change ‖(0:Plane)‖ ≤ d/2; rw [norm_zero]; positivity⟩
  have an : ‖a‖ ≤ Q := norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr
    ⟨by simpa [a] using Qp,hv.trans (by dsimp [Q]; linarith [geo.width])⟩,
    norm_prod_le_iff.mpr ⟨by simpa [a] using Q1,(geo.detuning _ hz.2).trans (by dsimp [Q]; linarith)⟩⟩
  have arg_eq : args-c = ν • a := by ext <;> simp [args,c,a,q,chartInput,liftHeight,chartParams,criticalPoint]
  have arg_dist : ‖args-c‖ ≤ ν*Q := by rw [arg_eq,norm_smul,Real.norm_eq_abs,abs_of_pos νp]; gcongr
  have room : ν*Q ≤ d/4 := by dsimp [Q]; linarith only [heightBudget,detuneBudget]
  have inBox (b : Plane × Plane) (hb : b ∈ closedBall c (ν*Q)) : ‖b‖ ≤ 3*d/4 := by
    rw [mem_closedBall,dist_eq_norm] at hb
    linarith only [norm_le_norm_sub_add b c,hb,cn,room]
  have start : c ∈ closedBall c (ν*Q) := mem_closedBall_self (mul_nonneg νp.le Qp)
  have finish : args ∈ closedBall c (ν*Q) := by simpa [mem_closedBall,dist_eq_norm] using arg_dist
  have rates := rates_secant box hJ ((inBox args finish).trans (by linarith)) (cn.trans (by linarith))
  have first := (norm_fst_le _).trans (rates.trans (mul_le_mul_of_nonneg_left arg_dist kp))
  change |(parts J ν (ν*z.2) q).1-(parts J 0 0 (z.1,φ J z.1)).1| ≤ _ at first
  rw [zero,sub_zero] at first
  have slow := (norm_snd_le _).trans (rates.trans (mul_le_mul_of_nonneg_left arg_dist kp))
  change |(parts J ν (ν*z.2) q).2-(parts J 0 0 (z.1,φ J z.1)).2| ≤ K*(ν*Q) at slow
  have tay := (convex_closedBall c (ν*Q)).norm_image_sub_le_of_norm_fderiv_le'
    (𝕜 := ℝ) (f := f) (φ := fderiv ℝ f c)
    (fun b hb => (reg b ((inBox b hb).trans (by linarith))).differentiableAt (by decide))
    (fun b hb => (lip b c (inBox b hb) (cn.trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left (show ‖b-c‖ ≤ ν*Q by simpa [mem_closedBall,dist_eq_norm] using hb) Dp))
    start finish
  have fast := (norm_fst_le _).trans (tay.trans (mul_le_mul_of_nonneg_left arg_dist (by positivity)))
  rw [arg_eq,map_smul] at fast
  change |(parts J ν (ν*z.2) q).1-(parts J 0 0 (z.1,φ J z.1)).1-ν*criticalFast J (φ J) z v| ≤ _ at fast
  rw [zero,sub_zero] at fast
  have pars : ‖chartParams ν z‖ ≤ d/8 := norm_prod_le_iff.mpr
    ⟨(abs_of_pos νp).trans_le ((le_mul_of_one_le_right νp.le geo.width).trans detuneBudget),by
      change |ν*z.2| ≤ _; rw [abs_mul,abs_of_pos νp]
      exact (mul_le_mul_of_nonneg_left (geo.detuning _ hz.2) νp.le).trans detuneBudget⟩
  have cnq : ‖q‖ ≤ 5*d/12 := by
    apply norm_prod_le_iff.mpr
    refine ⟨by change |z.1| ≤ _; linarith only [hx,geo.room],?_⟩
    change |φ J z.1+ν*v| ≤ _
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos νp]
    linarith only [yb,mul_le_mul_of_nonneg_left (show |v| ≤ A+2 by linarith) νp.le,heightBudget,dp]
  have parν : |ν| ≤ d/8 := (norm_fst_le _).trans pars
  have parL : |ν*z.2| ≤ d/8 := (norm_snd_le _).trans pars
  have slice := field_slice hΩ hn box geo.tolerance.1 hJ ⟨νp.le,ν1⟩
    ((le_abs_self ν).trans (parν.trans (by linarith))) (parL.trans (by linarith))
  have speed : ‖V q‖ ≤ K*Q*ν := by
    refine norm_prod_le_iff.mpr ⟨first.trans_eq (by ring),?_⟩
    change |ν*(parts J ν (ν*z.2) q).2| ≤ _
    rw [abs_mul,abs_of_pos νp,mul_comm]
    have b := box.bounded J hJ q ν (ν*z.2) (coords_le (cnq.trans (by linarith))
      (parν.trans (by linarith)) (parL.trans (by linarith)))
    exact mul_le_mul_of_nonneg_right (((norm_snd_le _).trans b).trans (le_mul_of_one_le_right kp Q1)) νp.le
  obtain ⟨row,wt⟩ := geo.tables θ w
  have step := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.2 bp) kp).trans geo.steps
  have solve (T' : Table (F.stages θ.1)) (rows : A06.RowBound T'.1 B) (y : Plane) (hy : ‖y‖ ≤ d/2) :=
    stage_path T' V dp hp geo.budget box.bound_one rows (by linarith only [step,d8])
      (by linarith only [step,geo.room,dp]) slice.bounded slice.lip y hy
  obtain ⟨path⟩ := solve T row q (cnq.trans (by linarith))
  have out : p = path.out τ := by
    change stepOutput _ _ _ _ (boxStages _ _ _ _ _) = _
    rw [boxStages_path path ht.le]; rfl
  have coarse := path.output_bound ht.le kp wt slice.bounded
  rw [← out,ht] at coarse
  have invRow : A06.RowBound (inverseTable T).1 B := by
    cases w with
    | attracting => exact (geo.tables θ .repelling).1
    | repelling => simpa only [T,oriented,twice_inverse] using (geo.tables θ .attracting).1
  obtain ⟨back⟩ := solve _ invRow (path.out τ) (by
    rw [← out]; linarith only [norm_le_norm_sub_add p q,cnq,coarse,step,geo.room,dp])
  have reverse := path.reverse hs hp le_rfl back
  have reverseEnd := (back.branch_iff (by simpa using hs : |-w.sign| = 1) hp le_rfl q).mp reverse
  have sum_one : ∑ i, T.2.1 i = 1 := by
    cases w with
    | attracting => exact (F.order θ.1 θ.2).2.1
    | repelling => exact (Cubic.inverse_coordinates (F.order θ.1 θ.2)).1.2.1
  have rem := path.output_error ht.le (cnq.trans (by linarith)) kp bp wt sum_one slice.lip
  rw [← out,show τ^2 = h^2 by rw [← sq_abs τ,ht]] at rem
  have err : ‖p-q-τ • V q‖ ≤ E*h^2*ν := rem.trans
    ((mul_le_mul_of_nonneg_left speed (by positivity)).trans_eq (by dsimp [E]; ring))
  have xerr : |p.1-z.1-τ*(parts J ν (ν*z.2) q).1| ≤ E*h^2*ν := (norm_fst_le _).trans err
  have yerr : |p.2-(φ J z.1+ν*v)-τ*(ν*(parts J ν (ν*z.2) q).2)| ≤ E*h^2*ν := (norm_snd_le _).trans err
  have travel : |p.1-z.1| ≤ C*h*ν := (cells J hJ θ r hr h hh w z hx hz.2 v hv).travel
  have xout : |p.1| < 3*U.δ := by
    have b : |p.1-z.1| ≤ h*(B*K) := (norm_fst_le _).trans coarse
    have tri : |p.1| ≤ |p.1-z.1| + |z.1| := norm_le_norm_sub_add p.1 z.1
    linarith only [tri,b,step,hx,δp]
  have chord := critical_chord xroom xout (fun t b => (graph t b.le).2.2.1.differentiableAt (by decide))
    (by positivity : 0 ≤ 2*D) (fun t b => curve _ _ xroom b)
  have chordBound : |φ J p.1-φ J z.1-deriv (φ J) z.1*(p.1-z.1)| ≤ 2*D*C^2*h^2*ν := by
    apply chord.trans
    calc
      _ ≤ 2*D*(C*h*ν)^2 := by gcongr
      _ = (2*D*C^2*h^2*ν)*ν := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ν1
  let f₀ := criticalFast J (φ J) z v
  let g₀ := (parts J 0 0 (z.1,φ J z.1)).2
  let s := deriv (φ J) z.1
  let fq := (parts J ν (ν*z.2) q).1
  let gq := (parts J ν (ν*z.2) q).2
  have lossX : |s*(p.1-z.1-τ*fq)| ≤ E*h^2*ν := by
    rw [abs_mul]; exact (mul_le_mul slope xerr (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have lossF : |s*(τ*(fq-ν*f₀))| ≤ h*(D*(ν*Q)*(ν*Q)) := by
    rw [abs_mul,abs_mul,ht]
    exact (mul_le_mul slope (mul_le_mul_of_nonneg_left fast hp) (by positivity) zero_le_one).trans_eq (one_mul _)
  have lossG : |τ*ν*(gq-g₀)| ≤ h*ν*(K*(ν*Q)) := by
    rw [abs_mul,abs_mul,ht,abs_of_pos νp]
    exact mul_le_mul_of_nonneg_left slow (by positivity)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro dest
    change branch T V U.stageRegion w.sign h q dest ↔ dest = p
    rw [geo.region,out]
    exact path.branch_iff hs hp le_rfl dest
  · intro src
    change branch (inverseTable T) V U.stageRegion (-w.sign) h p src ↔ src = q
    rw [geo.region,out]
    exact (back.branch_iff (by simpa using hs : |-w.sign| = 1) hp le_rfl src).trans (by rw [← reverseEnd])
  · apply travel.trans
    have : C ≤ M := by dsimp [M]; linarith only [Ep, mul_nonneg kp Qp, show 0 ≤ 2*D*C^2 by positivity,
      show 0 ≤ D*Q^2 by positivity]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hp) νp.le
  · change |(p.2-φ J p.1)/ν-v-h*(w.sign*(g₀-s*f₀))| ≤ M*h*(h+ν)
    have split : ((p.2-φ J p.1)/ν-v-h*(w.sign*(g₀-s*f₀)))*ν =
      (p.2-(φ J z.1+ν*v)-τ*(ν*gq)) + τ*ν*(gq-g₀) -
      (φ J p.1-φ J z.1-s*(p.1-z.1)) - s*(p.1-z.1-τ*fq) - s*(τ*(fq-ν*f₀)) := by
      dsimp only [τ]; field_simp; ring
    apply le_of_mul_le_mul_right _ νp
    rw [show |(p.2-φ J p.1)/ν-v-h*(w.sign*(g₀-s*f₀))| *ν =
      |((p.2-φ J p.1)/ν-v-h*(w.sign*(g₀-s*f₀)))*ν| by rw [abs_mul,abs_of_pos νp],split]
    apply (abs_sub ..).trans
    apply (add_le_add ((abs_sub ..).trans (add_le_add ((abs_sub ..).trans
      (add_le_add ((abs_add_le ..).trans (add_le_add yerr lossG)) chordBound)) lossX)) lossF).trans
    dsimp only [M]
    nlinarith only [mul_nonneg (mul_nonneg (add_nonneg zero_le_one cp.le) hp)
      (mul_nonneg (add_nonneg hp νp.le) νp.le),
      mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) Ep)
        (by positivity : 0 ≤ 2*D*C^2)) hp) (sq_nonneg ν),
      mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg kp Qp) (by positivity : 0 ≤ D*Q^2)) (sq_nonneg h)) νp.le]
  · change |p.1-z.1-τ*ν*f₀| ≤ M*h*ν*(h+ν)
    rw [show p.1-z.1-τ*ν*f₀ = (p.1-z.1-τ*fq)+τ*(fq-ν*f₀) by ring]
    have fastErr : |τ*(fq-ν*f₀)| ≤ h*(D*(ν*Q)*(ν*Q)) := by
      rw [abs_mul,ht]
      exact mul_le_mul_of_nonneg_left fast hp
    apply ((abs_add_le ..).trans (add_le_add xerr fastErr)).trans
    have Ebound : E ≤ M := by
      dsimp [M]; linarith only [Ep,cp.le,show 0 ≤ 2*D*C^2+K*Q+D*Q^2 by positivity]
    have Dbound : D*Q^2 ≤ M := by
      dsimp [M]; linarith only [cp.le,show 0 ≤ 2*E+2*D*C^2+K*Q by positivity]
    nlinarith only [mul_le_mul_of_nonneg_right Ebound (mul_nonneg (sq_nonneg h) νp.le),
      mul_le_mul_of_nonneg_right Dbound (mul_nonneg hp (sq_nonneg ν))]

end
end RKPilot.SmallStep.CompactFold
