module
public import RKPilot.GeneralTableau.InnerReference
public import RKPilot.GeneralTableau.ActualTangent
import all RKPilot.GeneralTableau.ActualTangent
import all RKPilot.GeneralTableau.BaseChart
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.NormalConsistency

/-! A physical step on the bridge, at a general divided height. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit
open scoped ContDiff Topology
noncomputable section
namespace ActualInnerTube

variable {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ} {φ : ℝ → ℝ} {n : ℕ}

/-- The leading fast and slow rates at a general divided source height. -/
def leadingRate (J : Data ρ) (φ : ℝ → ℝ) (z : Plane) (v : ℝ) : Plane :=
  (criticalFast J φ z v,(parts J 0 0 (z.1,φ z.1)).2)

/-- The un-oriented normal rate, before multiplication by the signed time. -/
def imbalance (J : Data ρ) (φ : ℝ → ℝ) (z : Plane) (v : ℝ) :=
  (leadingRate J φ z v).2-deriv φ z.1*(leadingRate J φ z v).1

private theorem quadratic_remainder {a D : ℝ} {p c : Plane × Plane} (Dp : 0 ≤ D)
    (reg : ∀ b, ‖b‖ ≤ a → ContDiffAt ℝ ω (physicalRates J) b)
    (lip : ∀ b u, ‖b‖ ≤ 3*a/4 → ‖u‖ ≤ 3*a/4 →
      ‖fderiv ℝ (physicalRates J) b-fderiv ℝ (physicalRates J) u‖ ≤ D*‖b-u‖)
    (room : ‖c‖+‖p-c‖ ≤ 3*a/4) (ap : 0 ≤ a) :
    ‖physicalRates J p-physicalRates J c-fderiv ℝ (physicalRates J) c (p-c)‖ ≤ D*‖p-c‖^2 := by
  let I := closedBall c ‖p-c‖
  have inside {u} (hu : u ∈ I) : ‖u-c‖ ≤ ‖p-c‖ := by simpa [I,mem_closedBall,dist_eq_norm] using hu
  have domain {u} (hu : u ∈ I) : ‖u‖ ≤ 3*a/4 := by linarith only [inside hu,norm_le_norm_sub_add u c,room]
  have start : c ∈ I := mem_closedBall_self (norm_nonneg _)
  have finish : p ∈ I := by simp [I,mem_closedBall,dist_eq_norm]
  have t := (convex_closedBall c ‖p-c‖).norm_image_sub_le_of_norm_fderiv_le'
    (𝕜 := ℝ) (f := physicalRates J) (φ := fderiv ℝ (physicalRates J) c)
    (fun u hu => (reg u ((domain hu).trans (by linarith))).differentiableAt (by decide))
    (fun u hu => (lip u c (domain hu) (domain start)).trans (mul_le_mul_of_nonneg_left (inside hu) Dp))
    start finish
  exact t.trans_eq (by ring)

/-- Tangential cancellation leaves the transverse component of the fast derivative.
The corresponding trial error is proportional to the source imbalance. -/
private theorem trial {a d K η D N ν v t : ℝ} {z : Plane}
    (box : FieldBox Ω ρ G a K η) (hJ : J ∈ G) (dp : 0 < d) (da : d ≤ a)
    (vp : 0 < ν) (Np : 1 ≤ N) (Dp : 0 ≤ D) (room : ν*(2*N) ≤ d/8)
    (row : |t| *K ≤ 1) (cn : ‖criticalPoint φ z.1‖ ≤ d/2)
    (an : ‖(((0,v),(1,z.2)) : Plane × Plane)‖ ≤ N)
    (reg : ∀ p, ‖p‖ ≤ a → ContDiffAt ℝ ω (physicalRates J) p)
    (db : ‖fderiv ℝ (physicalRates J) (criticalPoint φ z.1)‖ ≤ K)
    (lip : ∀ p q, ‖p‖ ≤ 3*a/4 → ‖q‖ ≤ 3*a/4 →
      ‖fderiv ℝ (physicalRates J) p-fderiv ℝ (physicalRates J) q‖ ≤ D*‖p-q‖)
    (zero : (parts J 0 0 (z.1,φ z.1)).1 = 0)
    (tan : (fderiv ℝ (physicalRates J) (criticalPoint φ z.1) (criticalTangent φ z.1,0)).1 = 0) :
    let V := leadingRate J φ z v
    let p := chartInput φ ν v z+t • (ν • V)
    ‖V‖ ≤ K*N ∧ p ∈ ball 0 d ∧
    ‖vector J ν (ν*z.2) p-ν • V‖ ≤
      (D*(2*N)^2+K*(2*N))*ν^2 + ν*|t| *K*|imbalance J φ z v| := by
  let c := criticalPoint φ z.1
  let a₀ : Plane × Plane := ((0,v),(1,z.2))
  let V := leadingRate J φ z v
  let p := chartInput φ ν v z+t • (ν • V)
  let b := (p,chartParams ν z)
  let df := fderiv ℝ (physicalRates J) c
  let m := imbalance J φ z v
  have Kp := zero_le_one.trans box.bound_one
  have np := zero_le_one.trans Np
  have cs : ‖((z.1,φ z.1) : Plane)‖ ≤ a := (norm_fst_le c).trans (cn.trans (by linarith))
  have speed : ‖V‖ ≤ K*N := norm_prod_le_iff.mpr ⟨(norm_fst_le (df a₀)).trans
    ((df.le_of_opNorm_le db _).trans (mul_le_mul_of_nonneg_left an Kp)),
    (norm_snd_le (parts J 0 0 (z.1,φ z.1))).trans ((box.bounded J hJ _ 0 0 (coords_le cs (by simpa using box.radius_pos.le)
      (by simpa using box.radius_pos.le))).trans (le_mul_of_one_le_right Kp Np))⟩
  have shift : ‖t • (V,(0:Plane))‖ ≤ N := by
    rw [norm_smul,Real.norm_eq_abs,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact (mul_le_mul_of_nonneg_left speed (abs_nonneg t)).trans
      ((mul_assoc ..).symm.trans_le (mul_le_of_le_one_left np row))
  have diff : b-c = ν • (a₀+t • (V,(0:Plane))) := by
    ext <;> simp [b,c,p,a₀,chartParams,chartInput,liftHeight,criticalPoint] <;> ring
  have dist : ‖b-c‖ ≤ ν*(2*N) := by
    rw [diff,norm_smul,Real.norm_eq_abs,abs_of_pos vp]
    exact mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (by linarith only [an,shift])) vp.le
  have br : ‖b‖ ≤ 3*d/4 := by linarith only [dist,cn,room,norm_le_norm_sub_add b c,dp]
  have vert := (norm_fst_le (df (((0,1),0) : Plane × Plane))).trans (df.le_of_opNorm_le db _)
  have coeff : |(df (((0,1),0) : Plane × Plane)).1| ≤ K := by
    simpa [Prod.norm_def] using vert
  have split : (V,(0:Plane)) = V.1 • (criticalTangent φ z.1,(0:Plane))+m • (((0,1),0) : Plane × Plane) := by
    ext <;> simp [m,imbalance,V,criticalTangent]; ring
  have linear : (df (b-c)).1-ν*V.1 = ν*t*m*(df (((0,1),0) : Plane × Plane)).1 := by
    rw [diff,split]
    simp only [map_smul,map_add,Prod.smul_fst,Prod.fst_add,smul_eq_mul]
    change ν*(V.1+t*(V.1*(fderiv ℝ (physicalRates J) (criticalPoint φ z.1)
      (criticalTangent φ z.1,0)).1+m*_))-ν*V.1 = _
    rw [tan]
    ring
  have tay := (norm_fst_le _).trans (quadratic_remainder (J := J) (c := c) (p := b) Dp reg lip
    (by linarith only [cn,dist,room,da,dp]) box.radius_pos.le)
  change |(parts J ν (ν*z.2) p).1-(parts J 0 0 (z.1,φ z.1)).1-(df (b-c)).1| ≤ _ at tay
  rw [zero,sub_zero] at tay
  have sqdist := sq_le_sq' (by linarith only [norm_nonneg (b-c),dist]) dist
  have slow := (norm_snd_le _).trans ((rates_secant box hJ (br.trans (by linarith)) (cn.trans (by linarith))).trans
    (mul_le_mul_of_nonneg_left dist Kp))
  change |(parts J ν (ν*z.2) p).2-V.2| ≤ _ at slow
  refine ⟨speed,mem_ball_zero_iff.mpr ((norm_fst_le b).trans_lt (br.trans_lt (by linarith))),norm_prod_le_iff.mpr ⟨?_,?_⟩⟩
  · change |(parts J ν (ν*z.2) p).1-ν*V.1| ≤ _
    have tri := abs_sub_le (parts J ν (ν*z.2) p).1 (df (b-c)).1 (ν*V.1)
    rw [linear,abs_mul,abs_mul,abs_mul,abs_of_pos vp] at tri
    nlinarith only [tri,tay,mul_le_mul_of_nonneg_left sqdist Dp,
      mul_le_mul_of_nonneg_left coeff (mul_nonneg (mul_nonneg vp.le (abs_nonneg t)) (abs_nonneg m)),
      mul_nonneg (mul_nonneg Kp (by positivity : 0 ≤ 2*N)) (sq_nonneg ν)]
  · change |ν*(parts J ν (ν*z.2) p).2-ν*V.2| ≤ _
    rw [← mul_sub,abs_mul,abs_of_pos vp]
    nlinarith only [mul_le_mul_of_nonneg_left slow vp.le,mul_nonneg (mul_nonneg Dp (sq_nonneg (2*N))) (sq_nonneg ν),
      mul_nonneg (mul_nonneg (mul_nonneg vp.le (abs_nonneg t)) Kp) (abs_nonneg (imbalance J φ z v))]

/-- The same constant controls the error in the divided fast speed and the
error per unit signed time in the divided normal displacement. -/
structure StepBounds (J : Data ρ) (φ : ℝ → ℝ) (z : Plane) (v ν h τ C : ℝ) (p : Plane) : Prop where
  fast : |(p.1-z.1)/(τ*ν)-(leadingRate J φ z v).1| ≤ C*(ν+h*|imbalance J φ z v|)
  normal : |dividedHeight φ ν p-v-τ*imbalance J φ z v| ≤ C*h*(ν+h*|imbalance J φ z v|)

private def stageError (B D K N : ℝ) := 2*B*(D*(2*N)^2+K*(2*N)+B*K)
private def stepConstant (B D K N : ℝ) :=
  let E := stageError B D K N
  2*E+2*D*(K*N+E*(1+2*(K*N)))^2

/-- The quadratic critical chord is subtracted at the actual output. -/
private theorem read_step {δ d D ν h τ v F E : ℝ} {z p : Plane}
    (geo : ActualTangent.StripGeometry J φ δ d D) (hx : |z.1| ≤ δ) (hy : |p.1| < 2*δ)
    (vp : ν ∈ Ioc 0 1) (hp : h ∈ Ioc 0 1) (time : |τ| = h) (Dp : 0 ≤ D) (Ep : 0 ≤ E)
    (speed : ‖leadingRate J φ z v‖ ≤ F)
    (err : ‖p-(chartInput φ ν v z+τ • (ν • leadingRate J φ z v))‖ ≤
      E*h*ν*(ν+h*|imbalance J φ z v|)) :
    StepBounds J φ z v ν h τ (2*E+2*D*(F+E*(1+2*F))^2) p := by
  let V := leadingRate J φ z v
  let m := deriv φ z.1
  let n₀ := imbalance J φ z v
  let b := ν+h*|n₀|
  let f := F+E*(1+2*F)
  let ex := p.1-(z.1+τ*(ν*V.1))
  let ey := p.2-(φ z.1+ν*v+τ*(ν*V.2))
  have xp : |ex| ≤ E*h*ν*b := (norm_fst_le _).trans err
  have yp : |ey| ≤ E*h*ν*b := (norm_snd_le _).trans err
  have size : |m| ≤ 1 := (norm_snd_le _).trans (geo.tangent _ hx).1
  have Fp := (norm_nonneg _).trans speed
  have Fx : |V.1| ≤ F := (norm_fst_le _).trans speed
  have Fy : |V.2| ≤ F := (norm_snd_le _).trans speed
  have np : |n₀| ≤ 2*F := by
    apply (abs_sub ..).trans
    rw [abs_mul]
    linarith only [Fy,(mul_le_of_le_one_left (abs_nonneg V.1) size).trans Fx]
  have hp₀ := hp.1
  have vp₀ := vp.1
  have bp : 0 ≤ b := add_nonneg vp.1.le (mul_nonneg hp.1.le (abs_nonneg n₀))
  have vb : ν ≤ b := by dsimp [b]; linarith only [mul_nonneg hp.1.le (abs_nonneg n₀)]
  have bh : b ≤ 1+2*F := add_le_add vp.2 ((mul_le_of_le_one_left (abs_nonneg _) hp.2).trans np)
  have travel : |p.1-z.1| ≤ f*h*ν := by
    rw [show p.1-z.1 = ex+τ*(ν*V.1) by dsimp [ex]; ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,time,abs_of_pos vp.1]
    dsimp [f]
    nlinarith only [xp,mul_le_mul_of_nonneg_left bh (mul_nonneg (mul_nonneg Ep hp.1.le) vp.1.le),
      mul_le_mul_of_nonneg_left Fx (mul_nonneg hp.1.le vp.1.le)]
  have gain : E ≤ 2*E+2*D*f^2 := by linarith only [Ep,mul_nonneg Dp (sq_nonneg f)]
  have tn : τ ≠ 0 := by intro t; rw [t,abs_zero] at time; linarith only [time,hp.1]
  constructor
  · rw [show (p.1-z.1)/(τ*ν)-(leadingRate J φ z v).1 = ex/(τ*ν) by
          dsimp [ex,V]; field_simp [tn,vp.1.ne']; ring,
        abs_div,abs_mul,time,abs_of_pos vp.1,div_le_iff₀ (mul_pos hp.1 vp.1)]
    change |ex| ≤ (2*E+2*D*f^2)*b*(h*ν)
    nlinarith only [xp,mul_le_mul_of_nonneg_right gain (mul_nonneg bp (mul_nonneg hp.1.le vp.1.le))]
  · let chord := φ p.1-φ z.1-m*(p.1-z.1)
    have rem : |chord| ≤ 2*D*f^2*h*ν*b := by
      apply (geo.chord _ _ hx hy).trans
      calc
        _ ≤ 2*D*(f*h*ν)^2 := by gcongr
        _ = (2*D*f^2*h*ν)*(h*ν) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_left vp.1.le hp.2).trans vb) (by positivity)
    have tilt : |m*ex| ≤ E*h*ν*b := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) size).trans xp
    have eq : (dividedHeight φ ν p-v-τ*n₀)*ν = ey-m*ex-chord := by
      dsimp [dividedHeight,ey,ex,chord,n₀,imbalance,m,V]; field_simp [vp.1.ne']; ring
    apply le_of_mul_le_mul_right _ vp.1
    change |dividedHeight φ ν p-v-τ*n₀| *ν ≤ (2*E+2*D*f^2)*h*b*ν
    rw [show |dividedHeight φ ν p-v-τ*n₀| *ν = |(dividedHeight φ ν p-v-τ*n₀)*ν| by rw [abs_mul,abs_of_pos vp.1],eq]
    exact (abs_sub ..).trans ((add_le_add ((abs_sub ..).trans (add_le_add yp tilt)) rem).trans_eq (by ring))

private theorem physical_step {T : Table n} {U : Uniform} {w : Wing} {z : Plane}
    {a d K η D B N h ν v : ℝ}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (box : FieldBox Ω ρ G a K η) (ηp : 0 ≤ η) (hJ : J ∈ G)
    (dp : 0 < d) (da : d ≤ a) (region : U.stageRegion = ball 0 d)
    (geo : ActualTangent.StripGeometry J φ U.δ d D) (δp : 0 < U.δ)
    (hx : |z.1| ≤ U.δ) (size : ‖(((0,v),(1,z.2)) : Plane × Plane)‖ ≤ N)
    (Np : 1 ≤ N) (Dp : 0 ≤ D) (b1 : 1 ≤ B) (hν : ν ∈ Ioc 0 1) (hh : h ∈ Ioc 0 1)
    (room : ν*(2*N) ≤ d/8) (small : h*B*K ≤ 1/2) (stay : h*B*K ≤ U.δ/2)
    (reg : ∀ p, ‖p‖ ≤ a → ContDiffAt ℝ ω (physicalRates J) p)
    (db : ∀ p, ‖p‖ < a → ‖fderiv ℝ (physicalRates J) p‖ ≤ K)
    (lip : ∀ p q, ‖p‖ ≤ 3*a/4 → ‖q‖ ≤ 3*a/4 →
      ‖fderiv ℝ (physicalRates J) p-fderiv ℝ (physicalRates J) q‖ ≤ D*‖p-q‖)
    (rows : A06.RowBound T.1 B) (weights : ∑ j, |T.2.1 j| ≤ B) (one : ∑ j, T.2.1 j = 1) :
    let p := chartOutput T J φ d ν (w.sign*h) v z
    (∀ dest, branch T (vector J ν (ν*z.2)) U.stageRegion w.sign h (chartInput φ ν v z) dest ↔ dest = p) ∧
      StepBounds J φ z v ν h (w.sign*h) (stepConstant B D K N) p := by
  let q := chartInput φ ν v z
  let field := vector J ν (ν*z.2)
  let τ := w.sign*h
  let V := leadingRate J φ z v
  let m := imbalance J φ z v
  let A := D*(2*N)^2+K*(2*N)
  have vp := hν.1
  have hp := hh.1
  have kp := zero_le_one.trans box.bound_one
  have bp := zero_le_one.trans b1
  have np := zero_le_one.trans Np
  have hs : |w.sign| = 1 := by cases w <;> norm_num [Wing.sign]
  have time : |τ| = h := by simp [τ,abs_mul,hs,abs_of_pos hp]
  have δd := geo.room
  have cn : ‖criticalPoint φ z.1‖ ≤ d/2 := norm_prod_le_iff.mpr
    ⟨norm_prod_le_iff.mpr ⟨by change |z.1| ≤ d/2; linarith,
      (geo.height _ hx).trans (by linarith)⟩,by change ‖(0:Plane)‖ ≤ d/2; rw [norm_zero]; positivity⟩
  have vn : |v| ≤ N := (norm_snd_le _).trans ((norm_fst_le _).trans size)
  have Ln : |z.2| ≤ N := (norm_snd_le _).trans ((norm_snd_le _).trans size)
  have qn : ‖q‖ ≤ d/2 := by
    refine norm_prod_le_iff.mpr ⟨by change |z.1| ≤ d/2; linarith,?_⟩
    change |φ z.1+ν*v| ≤ d/2
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos vp]
    linarith only [geo.height _ hx,mul_le_mul_of_nonneg_left vn vp.le,room]
  have slice := field_slice hΩ hn box ηp hJ ⟨vp.le,hν.2⟩
    (by nlinarith only [room,da,dp,le_mul_of_one_le_right vp.le Np] : ν ≤ a)
    (by rw [abs_mul,abs_of_pos vp]; linarith only [room,da,dp,mul_le_mul_of_nonneg_left Ln vp.le] : |ν*z.2| ≤ a)
  obtain ⟨path⟩ := stage_path T field dp hp.le b1 box.bound_one rows small
    (by linarith only [stay,δd]) (fun y hy => slice.bounded _ (hy.trans da))
    (fun y u hy hu => slice.lip y u (hy.trans da) (hu.trans da)) q qn
  have test {t : ℝ} (ht : |t| *K ≤ 1) := trial (z := z) (v := v) (t := t) box hJ dp da vp Np Dp room ht cn size
    reg (db _ (cn.trans_lt (by linarith))) lip (geo.fast_zero _ hx) (geo.tangent _ hx).2
  let ti := fun i => τ*(∑ j, T.1 i j)
  have times (i) : |ti i| ≤ h*B := by
    rw [show |ti i| = h*|∑ j, T.1 i j| by simp [ti,abs_mul,time]]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs ..).trans (rows i)) hp.le
  have tested (i) := test (t := ti i) ((mul_le_mul_of_nonneg_right (times i) kp).trans (small.trans (by norm_num)))
  let P := fun i => q+ti i • (ν • V)
  have Ap : 0 ≤ A := by dsimp [A]; positivity
  let ε := A*ν^2+ν*(h*B)*K*|m|
  have epos : 0 ≤ ε := by dsimp [ε]; positivity
  have err := tangent_output path time.le bp kp epos (time ▸ small) rows weights one P
    (fun i => by simp only [P,ti,V,smul_smul,mul_assoc])
    (fun i => (tested i).2.2.trans (by change A*ν^2+ν*|ti i| *K*|m| ≤ ε; dsimp [ε]; gcongr; apply times))
    (fun i => slice.lip _ _ (((norm_le_pi_norm _ i).trans (path.inside τ time.le).le).trans da)
      ((mem_ball_zero_iff.mp (tested i).2.1).le.trans da))
  rw [time] at err
  let p := path.out τ
  have ident : chartOutput T J φ d ν τ v z = p := by
    change stepOutput _ _ _ _ (boxStages _ _ _ _ _) = _; rw [boxStages_path path time.le]; rfl
  have coarse := (norm_fst_le (p-q)).trans
    (path.output_bound time.le kp weights (fun y hy => slice.bounded y (hy.trans da)))
  rw [time] at coarse
  have xt : |p.1| < 2*U.δ := by
    change |p.1-z.1| ≤ h*(B*K) at coarse
    have tri : |p.1| ≤ |p.1-z.1| + |z.1| := norm_le_norm_sub_add p.1 z.1
    linarith only [tri,coarse,stay,hx,δp]
  have speed := (test (t := 0) (by simp)).1
  rw [ident]
  refine ⟨fun dest => region ▸ path.branch_iff hs hp.le le_rfl dest,?_⟩
  apply read_step geo hx xt hν hh time Dp (show 0 ≤ stageError B D K N by dsimp [stageError]; positivity) speed
  apply err.trans
  change 2*h*B*(A*ν^2+ν*(h*B)*K*|m|) ≤ (2*B*(A+B*K))*h*ν*(ν+h*|m|)
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg bp Ap) hp.le) hp.le) vp.le) (abs_nonneg m),
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg B) kp) hp.le) (sq_nonneg ν)]

/-- Centered divided height of a physical point, evaluated at its own abscissa. -/
def excess (J : Data ρ) (φ : ℝ → ℝ) (ν L : ℝ) (p : Plane) :=
  dividedHeight φ ν p-collarGamma J φ (p.1,L)

/-- Launch the continued rows directly from the current physical point. -/
def advance (T : Table n) (J : Data ρ) (d ν h L : ℝ) (w : Wing) (p : Plane) :=
  stepOutput (oriented T w).2.1 (vector J ν (ν*L)) (w.sign*h) p
    (boxStages (oriented T w) (vector J ν (ν*L)) d (w.sign*h) p)

/-- One continued step on the physical tube. The centered normal inequality
uses Γ at the target and is needed only while that target is on this wing. -/
structure InwardCell (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (ν h L F : ℝ) (p y : Plane) : Prop where
  physical : ∀ dest, branch (oriented T w) (vector J ν (ν*L)) U.stageRegion w.sign h p dest ↔ dest = y
  drift : radius w p-radius w y ∈ Icc (h*ν/8) (3*(h*ν))
  damped : 0 < radius w y → |excess J φ ν L y| ≤ (1-h*radius w p/4)*|excess J φ ν L p|+F*h*ν

private theorem radius_abs (w : Wing) (p : Plane) (pos : 0 ≤ radius w p) : |p.1| = radius w p := by
  calc
    |p.1| = |radius w p| := by
      rw [OverlapOrbit.radius,abs_mul,show |outward w| = 1 by cases w <;> norm_num [outward],one_mul]
    _ = _ := abs_of_nonneg pos

private theorem center_step {T : Table n} {U : Uniform} {w : Wing} {ν h L C M F : ℝ} {p y : Plane}
    (ref : InnerReference.Bounds J φ U.δ M) (vp : 0 < ν) (hp : 0 < h)
    (d1 : U.δ ≤ 1) (Cp : 0 ≤ C) (Mp : 0 ≤ M)
    (capν : C*ν ≤ 1/32) (caph : C*h ≤ 1/32) (small : h ≤ 1/6)
    (force : C+3*(M*(1+|L|)) ≤ F)
    (src : radius w p ∈ Ioc 0 U.δ) (tube : |excess J φ ν L p| ≤ 1/64)
    (actual : ∀ dest, branch (oriented T w) (vector J ν (ν*L)) U.stageRegion w.sign h p dest ↔ dest = y)
    (step : StepBounds J φ (p.1,L) (dividedHeight φ ν p) ν h (w.sign*h) C y) :
    InwardCell T J φ U w ν h L F p y := by
  let u := radius w p
  let t := radius w y
  let x := p.1
  let v := dividedHeight φ ν p
  let W := excess J φ ν L p
  let Q := collarReducedSpeed J φ x
  let c := InnerReference.transverse J φ x
  let m := deriv φ x
  let k := (m/x)*(-c)
  have up : 0 < u := src.1
  have hx : |x| = u := radius_abs w p up.le
  have nx : x ≠ 0 := by intro e; rw [e,abs_zero] at hx; linarith
  have domain := hx.trans_le src.2
  obtain ⟨Qlo,Qhi⟩ := ref.speed x domain nx
  obtain ⟨mlo,mhi⟩ := ref.slope x domain nx
  obtain ⟨clo,chi⟩ := ref.vertical x domain
  change 1 ≤ m/x at mlo
  change m/x ≤ 3 at mhi
  change -2 ≤ c at clo
  change c ≤ -(1/2) at chi
  have klo : 1/2 ≤ k := by
    dsimp [k]; nlinarith only [chi,mul_le_mul_of_nonneg_right mlo (by linarith : 0 ≤ -c)]
  have khi : k ≤ 6 := by
    dsimp [k]; nlinarith only [chi,clo,mul_le_mul_of_nonneg_right mhi (by linarith : 0 ≤ -c)]
  have kp : 0 ≤ k := by linarith
  have ca : |c| ≤ 2 := abs_le.mpr ⟨clo,by linarith⟩
  have wc : |c*W| ≤ 2*(1/64) := by
    rw [abs_mul]; exact mul_le_mul ca tube (abs_nonneg _) (by norm_num)
  have speed : (leadingRate J φ (x,L) v).1 = Q+c*W := by
    have vbase : collarGamma J φ (x,L)+W = v := by dsimp [W,v,excess,x]; ring
    exact vbase ▸ ref.fast x L W domain nx
  have mn : m ≠ 0 := by intro e; rw [e,zero_div] at mlo; norm_num at mlo
  have gz : (parts J 0 0 (x,φ x)).2 = m*Q := by
    change (parts J 0 0 (x,φ x)).2 = m*((parts J 0 0 (x,φ x)).2/m); field_simp [mn]
  let n₀ := imbalance J φ (x,L) v
  have neq : n₀ = -m*c*W := by
    change (parts J 0 0 (x,φ x)).2-m*(leadingRate J φ (x,L) v).1 = _
    rw [gz,speed]; ring
  have kg : w.sign*(m*c) = k*u := by
    dsimp only [k,u,OverlapOrbit.radius,x]
    have nz : p.1 ≠ 0 := nx
    cases w <;> simp only [Wing.sign,outward] <;> field_simp [nz]
  have sig : |w.sign| = 1 := by cases w <;> norm_num [Wing.sign]
  have mass : |n₀| = (k*u)*|W| := by
    have e : w.sign*n₀ = -(k*u)*W := by rw [neq,← kg]; ring
    have b := congrArg abs e
    simpa only [abs_mul,sig,one_mul,abs_neg,abs_of_nonneg kp,abs_of_nonneg up.le] using b
  have kcap : k*u ≤ 6 := by nlinarith only [mul_le_mul khi (src.2.trans d1) up.le (by norm_num : (0:ℝ) ≤ 6)]
  have ncap : |n₀| ≤ 1 := by
    rw [mass]; exact (mul_le_mul kcap tube (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have efast := step.fast
  change |(y.1-x)/(w.sign*h*ν)-(leadingRate J φ (x,L) v).1| ≤ C*(ν+h*|n₀|) at efast
  have orient : (y.1-x)/(w.sign*h*ν) = (u-t)/(h*ν) := by
    cases w <;> simp [Wing.sign,u,t,OverlapOrbit.radius,outward,x] <;> ring
  rw [orient,speed] at efast
  have e := efast.trans (show C*(ν+h*|n₀|) ≤ 1/16 by
    nlinarith only [capν,caph,mul_le_of_le_one_right (mul_nonneg Cp hp.le) ncap])
  have div : (u-t)/(h*ν) ∈ Icc (1/8) 3 := by
    constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2,(abs_le.mp wc).1,(abs_le.mp wc).2,Qlo,Qhi]
  have hv := mul_pos hp vp
  have drift : u-t ∈ Icc (h*ν/8) (3*(h*ν)) :=
    ⟨by linarith only [(le_div_iff₀ hv).mp div.1],(div_le_iff₀ hv).mp div.2⟩
  refine ⟨actual,drift,?_⟩
  intro tp
  have tu : t ≤ u := by linarith only [drift.1,hv]
  have hy := radius_abs w y tp.le
  have ny : y.1 ≠ 0 := by intro he; rw [he,abs_zero] at hy; linarith only [hy,tp]
  have dx : |y.1-x| = u-t := by
    have id : |y.1-x| = |u-t| := by
      change |y.1-p.1| = |outward w*p.1-outward w*y.1|
      rw [← mul_sub,abs_mul,show |outward w| = 1 by cases w <;> norm_num [outward],one_mul,abs_sub_comm]
    rw [id,abs_of_nonneg (sub_nonneg.mpr tu)]
  have move := ref.change x y.1 L domain (hy.trans_le (tu.trans src.2)) nx ny
  rw [dx] at move
  let Γ := collarGamma J φ (x,L)
  let Γ' := collarGamma J φ (y.1,L)
  have gbound : |Γ'-Γ| ≤ M*(1+|L|)*(3*(h*ν)) :=
    move.trans (mul_le_mul_of_nonneg_left drift.2 (by positivity))
  let res := dividedHeight φ ν y-v-(w.sign*h)*n₀
  have rb : |res| ≤ C*h*(ν+h*((k*u)*|W|)) := mass ▸ step.normal
  have id : excess J φ ν L y = (1-h*(k*u))*W + res - (Γ'-Γ) := by
    have e : (w.sign*h)*n₀ = -(h*(k*u))*W := by rw [neq,← kg]; ring
    dsimp only [res]; rw [e]; dsimp [Γ,Γ',W,excess,v,x]; ring
  have pos : 0 ≤ 1-h*(k*u) := by
    nlinarith only [mul_le_mul small kcap (mul_nonneg kp up.le) (by norm_num : (0:ℝ) ≤ 1/6)]
  rw [id]
  apply (abs_sub ..).trans
  apply (add_le_add ((abs_add_le ..).trans (add_le_add (le_refl _) rb)) gbound).trans
  rw [abs_mul,abs_of_nonneg pos]
  change _ ≤ (1-h*u/4)*|W|+F*h*ν
  nlinarith only [mul_le_mul_of_nonneg_right (show C*h ≤ 1/2 by linarith only [caph])
      (mul_nonneg (mul_nonneg hp.le (mul_nonneg kp up.le)) (abs_nonneg W)),
    mul_le_mul_of_nonneg_right klo (mul_nonneg (mul_nonneg hp.le up.le) (abs_nonneg W)),
    mul_le_mul_of_nonneg_right force hv.le]

/-- Iterates in physical coordinates. Only the finite segment certified below is used. -/
def orbit (T : Table n) (J : Data ρ) (d r h L : ℝ) (w : Wing) (p : Plane) (i : ℕ) :=
  (advance T J d (r^2) h L w)^[i] p

def innerRadius (w : Wing) (r : ℝ) (p : Plane) := radius w p/r

/-- N is the last strictly positive source. The height is read at every
positive vertex and the last physical edge brackets the section. -/
structure Retained (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (d r h L K : ℝ) (p : Plane) (N : ℕ) : Prop where
  terminal : innerRadius w r (orbit T J d r h L w p N) ∈ Ioc 0 (3*(h*r))
  crossing : innerRadius w r (orbit T J d r h L w p (N+1)) ∈ Ioc (-(3*(h*r))) 0
  positive : ∀ i ≤ N, 0 < innerRadius w r (orbit T J d r h L w p i)
  height : ∀ i ≤ N, |excess J φ (r^2) L (orbit T J d r h L w p i)| ≤ min (1/64) (K*r)
  edge : ∀ i ≤ N,
    let s := orbit T J d r h L w p i
    let y := orbit T J d r h L w p (i+1)
    (∀ dest, branch (oriented T w) (vector J (r^2) (r^2*L)) U.stageRegion w.sign h s dest ↔ dest = y) ∧
      innerRadius w r s-innerRadius w r y ∈ Icc (h*r/8) (3*(h*r))

private def barrier (B F r u : ℝ) := B*r+8*F*max (r-u) 0

private theorem barrier_bound {B F r u : ℝ} (Fp : 0 ≤ F) (rp : 0 ≤ r) (up : 0 ≤ u) :
    barrier B F r u ≤ (B+8*F)*r := by
  have mx : max (r-u) 0 ≤ r := max_le (by linarith) rp
  dsimp [barrier]; nlinarith only [mul_le_mul_of_nonneg_left mx Fp]

private theorem barrier_step {B F r h u t v v' : ℝ} (Fp : 0 ≤ F) (rp : 0 < r) (hp : 0 < h)
    (cap : 4*F ≤ B) (gain : 0 ≤ 1-h*u/4) (up : 0 ≤ u)
    (drift : h*r^2/8 ≤ u-t) (source : |v| ≤ barrier B F r u)
    (normal : |v'| ≤ (1-h*u/4)*|v|+F*h*r^2) : |v'| ≤ barrier B F r t := by
  by_cases outer : r ≤ u
  · rw [barrier,max_eq_right (sub_nonpos.mpr outer),mul_zero,add_zero] at source
    have budget := mul_le_mul_of_nonneg_right cap (mul_nonneg hp.le (sq_nonneg r))
    have Bp : 0 ≤ B := by linarith only [cap,Fp]
    have more := mul_le_mul_of_nonneg_right outer (mul_nonneg (mul_nonneg Bp hp.le) rp.le)
    dsimp [barrier]
    nlinarith only [normal,mul_le_mul_of_nonneg_left source gain,budget,more,
      mul_nonneg Fp (le_max_right (r-t) 0)]
  · have src := lt_of_not_ge outer
    have tu : t ≤ u := by nlinarith only [drift,mul_nonneg hp.le (sq_nonneg r)]
    rw [barrier,max_eq_left (sub_nonneg.mpr src.le)] at source
    rw [barrier,max_eq_left (sub_nonneg.mpr (tu.trans src.le))]
    nlinarith only [normal,source,mul_nonneg (mul_nonneg hp.le up) (abs_nonneg v),
      mul_le_mul_of_nonneg_left drift Fp]

/-- The outer damping pays for each step while u ≥ r. Inside u < r the
remaining physical distance pays for the accumulated forcing. -/
private theorem retain {T : Table n} {U : Uniform} {w : Wing} {p : Plane}
    {d r h L B F : ℝ} (rp : 0 < r) (hp : 0 < h) (Fp : 0 ≤ F) (cap : 4*F ≤ B)
    (small : (B+8*F)*r ≤ 1/64) (hs : h ≤ 1/6) (δ1 : U.δ ≤ 1)
    (start : radius w p ∈ Ioc 0 U.δ) (entry : |excess J φ (r^2) L p| ≤ B*r)
    (cell : ∀ y, radius w y ∈ Ioc 0 U.δ → |excess J φ (r^2) L y| ≤ 1/64 →
      InwardCell T J φ U w (r^2) h L F y (advance T J d (r^2) h L w y)) :
    ∃ N, Retained T J φ U w d r h L (B+8*F) p N := by
  let y := orbit T J d r h L w p
  let u := fun i => radius w (y i)
  let W := fun i => excess J φ (r^2) L (y i)
  let v := h*r^2
  have vp : 0 < v := mul_pos hp (sq_pos_of_pos rp)
  have total (i) : y (i+1) = advance T J d (r^2) h L w (y i) := Function.iterate_succ_apply' ..
  let ok := fun i => u (i+1) ≤ 0
  have inductionBound (i : ℕ) (before : ∀ k < i, ¬ok k) :
      u i ∈ Ioc 0 U.δ ∧ |W i| ≤ barrier B F r (u i) ∧ u i ≤ u 0-i*v/8 := by
    induction i with
    | zero =>
      refine ⟨start,entry.trans ?_,by simp⟩
      dsimp only [barrier]; linarith only [mul_nonneg Fp (le_max_right (r-u 0) 0)]
    | succ i ih =>
      obtain ⟨inside,b,far⟩ := ih (fun k hk => before k (Nat.lt_succ_of_lt hk))
      have a := cell (y i) inside (b.trans ((barrier_bound Fp rp.le inside.1.le).trans small))
      have drift := a.drift
      rw [← total] at drift
      change u i-u (i+1) ∈ Icc (v/8) (3*v) at drift
      have atNext : u (i+1) ∈ Ioc 0 U.δ :=
        ⟨lt_of_not_ge (before i (Nat.lt_succ_self _)),by linarith only [drift.1,inside.2,vp]⟩
      have gain : 0 ≤ 1-h*u i/4 := by
        nlinarith only [mul_le_mul hs (inside.2.trans δ1) inside.1.le (by norm_num : (0:ℝ) ≤ 1/6)]
      have step := a.damped (total i ▸ atNext.1)
      rw [← total] at step
      refine ⟨atNext,barrier_step Fp rp hp cap gain inside.1.le drift.1 b step,?_⟩
      push_cast; linarith only [drift.1,far]
  have hit : ∃ i, ok i := by
    by_contra! all
    obtain ⟨i,hi⟩ := exists_nat_gt (8*(u 0)/v)
    have cond := inductionBound i (fun k _ => all k)
    have d := (div_lt_iff₀ vp).mp hi
    linarith only [cond.1.1,cond.2.2,d]
  classical
  let N := Nat.find hit
  have before (i) (hi : i < N) : ¬ok i := Nat.find_min hit hi
  have bounds (i) (hi : i ≤ N) := inductionBound i (fun k hk => before k (hk.trans_le hi))
  have stop : u (N+1) ≤ 0 := Nat.find_spec hit
  have realCell (i) (hi : i ≤ N) := cell (y i) (bounds i hi).1
    ((bounds i hi).2.1.trans ((barrier_bound Fp rp.le (bounds i hi).1.1.le).trans small))
  have finalDrift := (realCell N le_rfl).drift
  rw [← total] at finalDrift
  change u N-u (N+1) ∈ Icc (v/8) (3*v) at finalDrift
  have near : u N ≤ 3*v := by linarith only [finalDrift.2,stop]
  have cross : -(3*v) < u (N+1) := by linarith only [finalDrift.2,(bounds N le_rfl).1.1]
  have height (i) (hi : i ≤ N) := (bounds i hi).2.1.trans (barrier_bound Fp rp.le (bounds i hi).1.1.le)
  refine ⟨N,⟨⟨div_pos (bounds N le_rfl).1.1 rp,(div_le_iff₀ rp).mpr (near.trans_eq (by dsimp [v]; ring))⟩,
    ⟨(lt_div_iff₀ rp).mpr ((show -(3*(h*r))*r = -(3*v) by dsimp [v]; ring).trans_lt cross),
      div_nonpos_of_nonpos_of_nonneg stop rp.le⟩,fun i hi => div_pos (bounds i hi).1.1 rp,
      fun i hi => le_min ((height i hi).trans small) (height i hi),?_⟩⟩
  intro i hi
  have a := realCell i hi
  refine ⟨fun dest => (a.physical dest).trans (by rw [← total]),?_⟩
  have drift := a.drift
  rw [← total] at drift
  change u i-u (i+1) ∈ Icc (v/8) (3*v) at drift
  change u i/r-u (i+1)/r ∈ Icc _ _
  rw [← sub_div]
  exact ⟨(le_div_iff₀ rp).mpr ((show h*r/8*r = v/8 by dsimp [v]; ring).trans_le drift.1),
    (div_le_iff₀ rp).mpr (drift.2.trans_eq (by dsimp [v]; ring))⟩

/-- The initial points run over the closed fundamental arc of the same selected graph. -/
def ArcRetention (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (d r h L K : ℝ) (S : Plane → ℝ) (e : Plane ≃ₜ Plane) : Prop :=
  ∃ a ∈ Icc (3*U.δ/4+h*r^2/64) (3*U.δ/4+3*(h*r^2)), inward w e L a = 3*U.δ/4 ∧
    ∀ u ∈ Icc (3*U.δ/4) a, let p := collarGraphPoint φ (r^2) S (base w L u)
      ∃ N > 0, Retained T J φ U w d r h L K p N ∧ radius w (orbit T J d r h L w p N) ≤ U.δ/8

def PhysicalTube (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (d r h L F : ℝ) : Prop :=
  ∀ p, radius w p ∈ Ioc 0 U.δ → |excess J φ (r^2) L p| ≤ 1/64 →
    InwardCell T J φ U w (r^2) h L F p (advance T J d (r^2) h L w p)

/-- Apply the physical tube estimate to any supplied overlap and entrance on the same chart. -/
theorem from_arc {T : Table n} {U : Uniform} {w : Wing} {S e}
    {d r h σ L Kstep Kentry B F : ℝ}
    (δp : 0 < U.δ) (rp : 0 < r) (hp : 0 < h) (σp : 0 < σ) (δ1 : U.δ ≤ 1)
    (Fp : 0 ≤ F) (cap : 4*F ≤ B) (entryB : Kentry ≤ B) (r1 : r^2 ≤ r)
    (small : (B+8*F)*r ≤ 1/64) (hs : h ≤ 1/6) (stop : 3*(h*r^2) ≤ U.δ/8)
    (patch : PhysicalOverlap T J φ U w (r^2) h σ L S e)
    (entrance : ActualTangent.EntranceBounds T J φ U w d (r^2) h σ L Kstep Kentry S)
    (tube : PhysicalTube T J φ U w d r h L F) : ArcRetention T J φ U w d r h L (B+8*F) S e := by
  obtain ⟨a,ha,edge,_⟩ := patch.stop
  refine ⟨a,ha,edge,?_⟩
  intro u hu
  let z := base w L u
  let p := collarGraphPoint φ (r^2) S z
  have up : 0 < u := by linarith only [hu.1,δp]
  have ud : u ≤ U.δ := by linarith only [hu.2,ha.2,stop,δp]
  have rad : radius w p = u := radius_base w L u
  have en := (entrance u ⟨by linarith only [hu.1,δp,σp],ud⟩).2.2
  have eh : excess J φ (r^2) L p = S z-collarGamma J φ z := by
    change (φ z.1+r^2*S z-φ z.1)/r^2-collarGamma J φ z = _
    field_simp [rp.ne']; ring
  have Bp : 0 ≤ B := by linarith only [cap,Fp]
  obtain ⟨N,kept⟩ := retain rp hp Fp cap small hs δ1 (p := p) (rad ▸ (show u ∈ Ioc 0 U.δ from ⟨up,ud⟩))
    (by rw [eh]; exact en.trans (mul_le_mul entryB r1 (sq_nonneg _) Bp)) tube
  have near := (div_le_iff₀ rp).mp kept.terminal.2
  have last : radius w (orbit T J d r h L w p N) ≤ U.δ/8 := by
    nlinarith only [near,stop]
  have nz : 0 < N := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    change radius w p ≤ U.δ/8 at last
    linarith only [last,rad,hu.1,δp]
  exact ⟨N,nz,kept,last⟩

end ActualInnerTube
open ActualInnerTube ActualTangent

/-- Compact-family retention and inward mesh of the actual orbit from every
point of the selected incoming arc, through the last positive source
and its physical edge across the section. -/
theorem uniform_actual_inner_tube (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀, ∃ M > (0:ℝ),
      ∃ B > (0:ℝ), ∃ B₂ > (0:ℝ), ∃ A : ℝ, ∃ ap : max 1 A₀ < A, ∃ U : Uniform,
      ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ), ∃ χ : Wing → Plane → ℝ, ∃ K > (0:ℝ),
      ∃ σ > (0:ℝ), ∃ Kstep > (0:ℝ), ∃ Kforce > (0:ℝ), ∃ Kheight > (0:ℝ),
      σ ≤ U.δ/128 ∧ U.valid ∧ U.stageRegion = ball 0 d ∧ U.driftLo = 1/16 ∧ U.driftHi = 1 ∧
      (∀ J ∈ G, critical J U (φ J)) ∧ (∀ w, ChartCutoff U w (χ w) K) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ w, ∃ Q : Plane → ℝ, (∀ z, cutoffCriticalRate J (φ J) w κ (χ w) z (Q z) = 0) ∧
        graphSlope ℓ Q ∧ (∀ z, |Q z| ≤ A) ∧ (∀ z ∈ normalBase U w, Q z = collarGamma J (φ J) z) ∧
        ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∃ E P D S e,
          actualNumericalCollar (F.atParam θ) J (φ J) U w d (r^2) h A κ C ℓ M B B₂
            ((le_max_left 1 A₀).trans ap.le) (χ w) Q E P D S e ∧
          ∀ L ∈ Icc U.Llo U.Lhi, PhysicalOverlap (F.atParam θ) J (φ J) U w (r^2) h σ L S e ∧
            EntranceBounds (F.atParam θ) J (φ J) U w d (r^2) h σ L Kstep ((Kstep+3*ℓ)/κ) S ∧
            PhysicalTube (F.atParam θ) J (φ J) U w d r h L Kforce ∧
            ArcRetention (F.atParam θ) J (φ J) U w d r h L Kheight S e := by
  obtain ⟨a,Kf,box⟩ := field_box hΩ hn (show (0:ℝ) < 1/128 by norm_num)
  obtain ⟨D,D1,jets⟩ := uniform_rate_derivative hΩ hn box
  obtain ⟨δ,δp,margin,d8,ψ,Mγ,Mp,outer⟩ := InnerReference.uniform hΩ hn box
  obtain ⟨B,B1,tables⟩ := A06.family_bounds F
  let Ω' : Radii := fun i => min (Ω i) δ
  have inner (i) : 0 < Ω' i ∧ Ω' i < ρ i :=
    ⟨lt_min (hΩ i).1 δp,(min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨R,Rp,H,Hp,κ,κp,C,Cp,ℓ,ℓbig,M,mp,Bc,Bcp,B₂,B₂p,A,ap,U,φ,d,dp,χ,K,Kp,σ,σp,
    Kstep,stepPos,narrow,valid,region,flo,fhi,crit,cut,win,dom,selection⟩ :=
    uniform_actual_tangent_entrance inner hn F CW A₀ ℓ₀
  have uδ := valid.1
  have probe : ((d/2,0) : Plane) ∈ U.stageRegion := by
    rw [region,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨by change |d/2| < d; rw [abs_of_pos (half_pos dp)]; linarith,by simpa using dp⟩
  have coord := dom R ⟨Rp,le_rfl⟩ U.Llo ⟨le_rfl,valid.2.1.le⟩ _ probe 0
  have half : d/2 < δ := by
    simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] using
      (coord.trans_le (min_le_right ..) : ‖coords (d/2,0) (R^2) (R^2*U.Llo) 0‖ < δ)
  have da : d ≤ a := by linarith
  let width := |U.Llo|+|U.Lhi|
  have lp : 0 ≤ width := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let N := 2+width+Mγ*(1+width)
  have N1 : 1 ≤ N := by dsimp [N]; nlinarith only [lp,Mp.le,mul_nonneg Mp.le lp]
  have np := zero_lt_one.trans_le N1
  have dfp := zero_lt_one.trans_le D1
  have kfp := zero_lt_one.trans_le box.bound_one
  have bp := zero_lt_one.trans_le B1
  let E := stepConstant B D Kf N
  have ep : 0 < E := by dsimp [E,stepConstant,stageError]; positivity
  let force := E+3*(Mγ*(1+width))
  have fp : 0 < force := by dsimp [force]; positivity
  let entry := (Kstep+3*ℓ)/κ
  have ell : 0 < ℓ := zero_lt_one.trans_le ((le_max_left 1 ℓ₀).trans ℓbig.le)
  have entryPos : 0 < entry := by dsimp [entry]; positivity
  let b := entry+4*force
  let height := b+8*force
  have heightPos : 0 < height := by dsimp [height,b]; positivity
  obtain ⟨R₀,rpos,H₀,hpos,rR,hH,radii,steps⟩ :=
    ActualTangent.parameter_rectangle Rp Hp dp uδ bp kfp np
  let R' := min R₀ (min (1/(32*E)) (1/(64*height)))
  let H' := min H₀ (min (1/(32*E)) (min (1/6) (U.δ/24)))
  have rpos' : 0 < R' := lt_min rpos (lt_min (by positivity) (by positivity))
  have hpos' : 0 < H' := lt_min hpos (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))
  have rOld {r} (hr : r ∈ Ioc 0 R') : r ∈ Ioc 0 R := ⟨hr.1,(hr.2.trans (min_le_left ..)).trans rR⟩
  refine ⟨R',rpos',H',hpos',κ,κp,C,Cp,ℓ,ℓbig,M,mp,Bc,Bcp,B₂,B₂p,A,ap,U,φ,d,dp,χ,K,Kp,σ,σp,Kstep,stepPos,
    force,fp,height,heightPos,narrow,valid,region,flo,fhi,crit,cut,fun J hJ r hr => win J hJ r (rOld hr),
    fun r hr L hL p hin i => (dom r (rOld hr) L hL p hin i).trans_le (min_le_left ..),?_⟩
  intro J hJ w
  obtain ⟨Q,root,slope,bound,plateau,selected⟩ := selection J hJ w
  obtain ⟨reg,db,lip⟩ := jets J hJ
  obtain ⟨⟨origin,graph⟩,reference⟩ := outer J hJ
  have geo := ActualTangent.strip_geometry box hJ valid region (crit J hJ) (by linarith : d < 3*δ)
    δp margin d8 origin graph dfp.le reg lip
  have actualRef := InnerReference.on_selected box hJ valid region (crit J hJ) geo.room da
    (by linarith : d ≤ 2*δ) margin δp graph reference
  have δ1 : U.δ ≤ 1 := by linarith only [geo.room,da,box.radius_le_one]
  refine ⟨Q,root,slope,bound,plateau,?_⟩
  intro θ r hr h hh
  have oldh : h ∈ Ioc 0 H₀ := ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  obtain ⟨baseMap,fiber,mapD,S,e,collar,overlap⟩ := selected θ r (rOld hr) h ⟨hh.1,oldh.2.trans hH⟩
  obtain ⟨v1,room⟩ := radii r ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  obtain ⟨h1,small,stay⟩ := steps h oldh
  obtain ⟨rows,inv,wt⟩ := tables θ
  obtain ⟨row,_,weight,ord⟩ := oriented_bounds (F.atParam θ) w (F.order θ.1 θ.2) rows inv wt
  have rc := hr.2.trans (min_le_right .. : R' ≤ min (1/(32*E)) (1/(64*height)))
  have hc := hh.2.trans (min_le_right .. : H' ≤ min (1/(32*E)) (min (1/6) (U.δ/24)))
  have hs := (hc.trans (min_le_right ..)).trans (min_le_left .. : min (1/6) (U.δ/24) ≤ _)
  have δs := (hc.trans (min_le_right ..)).trans (min_le_right .. : min (1/6) (U.δ/24) ≤ _)
  have rv : r ≤ 1 := by nlinarith only [v1.2,sq_nonneg (r-1)]
  have rr : r^2 ≤ r := by nlinarith only [mul_le_mul_of_nonneg_right rv hr.1.le]
  have vcap : E*r^2 ≤ 1/32 := by
    nlinarith only [mul_le_mul_of_nonneg_left rr ep.le,(le_div_iff₀ (by positivity : 0 < 32*E)).mp (rc.trans (min_le_left ..))]
  have hcap : E*h ≤ 1/32 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0 < 32*E)).mp (hc.trans (min_le_left ..))]
  have size : height*r ≤ 1/64 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0 < 64*height)).mp (rc.trans (min_le_right ..))]
  have stop : 3*(h*r^2) ≤ U.δ/8 := by linarith only [δs,mul_le_of_le_one_right hh.1.le v1.2]
  refine ⟨baseMap,fiber,mapD,S,e,collar,?_⟩
  intro L hL
  obtain ⟨patch,entrance⟩ := overlap L hL
  have LN : |L| ≤ width := by
    dsimp [width]; exact abs_le.mpr ⟨by linarith only [neg_abs_le U.Llo,hL.1,abs_nonneg U.Lhi],
      by linarith only [le_abs_self U.Lhi,hL.2,abs_nonneg U.Llo]⟩
  have tube : PhysicalTube (F.atParam θ) J (φ J) U w d r h L force := by
    intro p loc inside
    have xa := radius_abs w p loc.1.le
    have hx := xa.trans_le loc.2
    have nx : p.1 ≠ 0 := by intro e; rw [e,abs_zero] at xa; linarith only [xa,loc.1]
    let v := dividedHeight (φ J) (r^2) p
    let z := (p.1,L)
    have vn : |v| ≤ N := by
      have tri : |v| ≤ |excess J (φ J) (r^2) L p|+|collarGamma J (φ J) z| := norm_le_norm_sub_add v (collarGamma J (φ J) z)
      have lin := (actualRef.height p.1 L hx nx).trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) LN) Mp.le)
      dsimp only [N]
      linarith only [tri,inside,lin,lp]
    have dir : ‖(((0,v),(1,L)) : Plane × Plane)‖ ≤ N := norm_prod_le_iff.mpr
      ⟨norm_prod_le_iff.mpr ⟨by simpa using np.le,vn⟩,
        norm_prod_le_iff.mpr ⟨by simpa using N1,LN.trans (by dsimp [N]; nlinarith only [Mp.le,mul_nonneg Mp.le lp])⟩⟩
    obtain ⟨unique,est⟩ := physical_step (w := w) (z := z) hΩ hn box (by norm_num) hJ dp da region geo uδ hx
      dir N1 dfp.le B1 v1 h1 room small stay reg db lip row weight ord.2.1
    have src : chartInput (φ J) (r^2) v z = p := by
      refine Prod.ext rfl ?_
      change φ J p.1+r^2*((p.2-φ J p.1)/r^2) = p.2
      field_simp [hr.1.ne']; ring
    have dest : chartOutput (oriented (F.atParam θ) w) J (φ J) d (r^2) (w.sign*h) v z =
        advance (F.atParam θ) J d (r^2) h L w p := by
      simp only [chartOutput,chartStages,advance,src]; rfl
    rw [dest] at est unique
    rw [src] at unique
    exact center_step actualRef v1.1 hh.1 δ1 ep.le Mp.le vcap hcap hs
      (by dsimp [force]; gcongr) loc inside unique est
  refine ⟨patch,entrance,tube,?_⟩
  exact from_arc uδ hr.1 hh.1 σp δ1 fp.le (by dsimp [b]; linarith only [entryPos])
    (by change entry ≤ b; dsimp [b]; linarith only [fp]) rr size hs stop patch entrance tube

end
end RKPilot.SmallStep.CompactFold
