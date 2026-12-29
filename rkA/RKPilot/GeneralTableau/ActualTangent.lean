module
public import RKPilot.GeneralTableau.OverlapOrbit
import all RKPilot.GeneralTableau.OverlapOrbit
import all RKPilot.GeneralTableau.BaseChart
import all RKPilot.GeneralTableau.NormalConsistency
import all RKPilot.GeneralTableau.Collar

/-! The value estimate at the numerical entrance in the proof after (S2.21). -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit
open scoped ContDiff Topology
noncomputable section
namespace ActualTangent

variable {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ} {φ : ℝ → ℝ}

/-- The unscaled physical tangent rate at the source. At the normal root its slow
component is the actual critical slow rate. -/
def tangentRate (J : Data ρ) (φ : ℝ → ℝ) (z : Plane) (γ : ℝ) : Plane :=
  criticalFast J φ z γ • criticalTangent φ z.1

private abbrev normalDirection (z : Plane) (γ : ℝ) : Plane × Plane := ((0,γ),(1,z.2))

/-- Taylor expansion in state and parameters at the critical point. The signed
row multiplier is t = τ cᵢ. The trial itself is inside the physical stage ball. -/
theorem trial_rate {a d K η D N ν t γ : ℝ} {z : Plane}
    (box : FieldBox Ω ρ G a K η) (hJ : J ∈ G) (dp : 0 < d) (da : d ≤ a)
    (vp : 0 < ν) (Np : 0 ≤ N) (Dp : 0 ≤ D) (room : ν*(2*N) ≤ d/4)
    (row : |t| *K ≤ 1) (height : ‖criticalPoint φ z.1‖ ≤ d/2)
    (normal : ‖(((0,γ),(1,z.2)) : Plane × Plane)‖ ≤ N)
    (reg : ∀ p, ‖p‖ ≤ a → ContDiffAt ℝ ω (physicalRates J) p)
    (db : ‖fderiv ℝ (physicalRates J) (criticalPoint φ z.1)‖ ≤ K)
    (lip : ∀ p q, ‖p‖ ≤ 3*a/4 → ‖q‖ ≤ 3*a/4 →
      ‖fderiv ℝ (physicalRates J) p-fderiv ℝ (physicalRates J) q‖ ≤ D*‖p-q‖)
    (zero : (parts J 0 0 (z.1,φ z.1)).1 = 0)
    (root : (parts J 0 0 (z.1,φ z.1)).2 = deriv φ z.1 * criticalFast J φ z γ)
    (tn : ‖criticalTangent φ z.1‖ ≤ 1)
    (tan : (fderiv ℝ (physicalRates J) (criticalPoint φ z.1) (criticalTangent φ z.1,0)).1 = 0) :
    let v := ν • tangentRate J φ z γ
    let p := chartInput φ ν γ z + t • v
    p ∈ ball 0 d ∧ ‖vector J ν (ν*z.2) p-v‖ ≤ (D*(2*N)^2+K*(2*N))*ν^2 := by
  let c := criticalPoint φ z.1
  let df := fderiv ℝ (physicalRates J) c
  let s := criticalFast J φ z γ
  let T : Plane × Plane := (criticalTangent φ z.1,0)
  let v := ν • tangentRate J φ z γ
  let p := chartInput φ ν γ z + t • v
  let b : Plane × Plane := (p,chartParams ν z)
  let direction := normalDirection z γ + (t*s) • T
  have Kp : 0 ≤ K := zero_le_one.trans box.bound_one
  have sn : |s| ≤ K*N := (norm_fst_le _).trans
    ((df.le_of_opNorm_le db _).trans (mul_le_mul_of_nonneg_left normal Kp))
  have Tn : ‖T‖ ≤ 1 := norm_prod_le_iff.mpr ⟨tn,by simp [T]⟩
  have shift : |t*s| ≤ N := by
    rw [abs_mul]
    calc
      _ ≤ |t| *(K*N) := mul_le_mul_of_nonneg_left sn (abs_nonneg _)
      _ = (|t| *K)*N := (mul_assoc ..).symm
      _ ≤ N := mul_le_of_le_one_left Np row
  have dn : ‖direction‖ ≤ 2*N := by
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs]
    linarith only [normal,(mul_le_of_le_one_right (abs_nonneg _) Tn).trans shift]
  have delta : b-c = ν • direction := by
    ext <;> simp [b,c,p,v,direction,T,s,tangentRate,chartParams,chartInput,liftHeight,criticalPoint,
      criticalTangent] <;> ring
  have dist : ‖b-c‖ ≤ ν*(2*N) := by
    rw [delta,norm_smul,Real.norm_eq_abs,abs_of_pos vp]
    exact mul_le_mul_of_nonneg_left dn vp.le
  have inside (y : Plane × Plane) (hy : y ∈ closedBall c (ν*(2*N))) : ‖y‖ ≤ 3*d/4 := by
    rw [mem_closedBall,dist_eq_norm] at hy
    linarith only [norm_le_norm_sub_add y c,hy,room,height]
  have atC : c ∈ closedBall c (ν*(2*N)) := mem_closedBall_self (by positivity)
  have atB : b ∈ closedBall c (ν*(2*N)) := by simpa [mem_closedBall,dist_eq_norm] using dist
  have linear : (df (b-c)).1 = ν*s := by
    rw [delta,map_smul,Prod.smul_fst,smul_eq_mul]
    congr 1
    simp only [direction,map_add,map_smul,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    change s + (t*s)*(fderiv ℝ (physicalRates J) (criticalPoint φ z.1) (criticalTangent φ z.1,0)).1 = s
    rw [tan,mul_zero,add_zero]
  have tay := (convex_closedBall c (ν*(2*N))).norm_image_sub_le_of_norm_fderiv_le'
    (𝕜 := ℝ) (f := physicalRates J) (φ := df)
    (fun y hy => (reg y ((inside y hy).trans (by linarith))).differentiableAt (by decide))
    (fun y hy => (lip y c ((inside y hy).trans (by linarith)) (height.trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left (show ‖y-c‖ ≤ ν*(2*N) by simpa [mem_closedBall,dist_eq_norm] using hy) Dp))
    atC atB
  have fast := (norm_fst_le _).trans (tay.trans (mul_le_mul_of_nonneg_left dist (by positivity)))
  change |(parts J ν (ν*z.2) p).1-(parts J 0 0 (z.1,φ z.1)).1-(df (b-c)).1| ≤ _ at fast
  rw [linear,zero,sub_zero] at fast
  have slow := (norm_snd_le _).trans ((rates_secant box hJ ((inside b atB).trans (by linarith))
    (height.trans (by linarith))).trans (mul_le_mul_of_nonneg_left dist Kp))
  change |(parts J ν (ν*z.2) p).2-(parts J 0 0 (z.1,φ z.1)).2| ≤ _ at slow
  refine ⟨mem_ball_zero_iff.mpr ((norm_fst_le b).trans_lt ((inside b atB).trans_lt (by linarith))),?_⟩
  apply norm_prod_le_iff.mpr
  constructor
  · change |(parts J ν (ν*z.2) p).1-ν*(s*1)| ≤ _
    rw [mul_one]
    nlinarith only [fast,mul_nonneg (mul_nonneg Kp (by positivity : 0 ≤ 2*N)) (sq_nonneg ν)]
  · change |ν*(parts J ν (ν*z.2) p).2-ν*(s*deriv φ z.1)| ≤ _
    rw [← mul_sub,mul_comm s,← root,abs_mul,abs_of_pos vp]
    nlinarith only [mul_le_mul_of_nonneg_left slow vp.le,mul_nonneg (mul_nonneg Dp (sq_nonneg (2*N))) (sq_nonneg ν)]

/-- The selected critical curve is determined by its fast zero in the common
field box. This recovers its derivatives while using the parent's overlap as-is. -/
private theorem critical_eq {a K η : ℝ} (box : FieldBox Ω ρ G a K η) (half : η ≤ 1/2)
    (hJ : J ∈ G) {x y y' : ℝ} (p : ‖((x,y) : Plane)‖ ≤ a) (q : ‖((x,y') : Plane)‖ ≤ a)
    (fy : (parts J 0 0 (x,y)).1 = 0) (fy' : (parts J 0 0 (x,y')).1 = 0) : y = y' := by
  have z : |(0:ℝ)| ≤ a := by simpa using box.radius_pos.le
  have bound := box.transverse J hJ (x,y) (x,y') 0 0 0 0 rfl (coords_le p z z) (coords_le q z z)
  rw [fy,fy',add_zero,add_zero] at bound
  have dist : ‖coords (x,y) 0 0-coords (x,y') 0 0‖ ≤ |y-y'| :=
    (coords_fixed ..).trans (norm_prod_le_iff.mpr ⟨by simp,le_rfl⟩)
  have small := bound.trans (mul_le_mul half dist (norm_nonneg _) (by norm_num))
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith only [small]) (abs_nonneg _)))

private structure StripGeometry (J : Data ρ) (φ : ℝ → ℝ) (δ d D : ℝ) : Prop where
  room : 2*δ < d
  height : ∀ x, |x| ≤ δ → |φ x| ≤ 7*d/16
  fast_zero : ∀ x, |x| ≤ δ → (parts J 0 0 (x,φ x)).1 = 0
  tangent : ∀ x, |x| ≤ δ → ‖criticalTangent φ x‖ ≤ 1 ∧
    (fderiv ℝ (physicalRates J) (criticalPoint φ x) (criticalTangent φ x,0)).1 = 0
  chord : ∀ x y, |x| ≤ δ → |y| < 2*δ →
    |φ y-φ x-deriv φ x*(y-x)| ≤ 2*D*|y-x|^2

private theorem strip_geometry {U : Uniform} {a K d δ₀ D : ℝ} {ψ : ℝ → ℝ}
    (box : FieldBox Ω ρ G a K (1/128)) (hJ : J ∈ G)
    (valid : U.valid) (region : U.stageRegion = ball 0 d) (crit : critical J U φ)
    (within : d < 3*δ₀) (pos : 0 < δ₀) (margin : 3*δ₀ < a/2) (small : δ₀ ≤ 1/8)
    (origin : ψ 0 = 0)
    (graph : ∀ x, |x| ≤ 3*δ₀ → |ψ x| ≤ a/4 ∧ (parts J 0 0 (x,ψ x)).1 = 0 ∧
      ContDiffAt ℝ ω ψ x ∧ |deriv ψ x-2*x| ≤ δ₀/8)
    (Dp : 0 ≤ D) (reg : ∀ p, ‖p‖ ≤ a → ContDiffAt ℝ ω (physicalRates J) p)
    (lip : ∀ p q, ‖p‖ ≤ 3*a/4 → ‖q‖ ≤ 3*a/4 →
      ‖fderiv ℝ (physicalRates J) p-fderiv ℝ (physicalRates J) q‖ ≤ D*‖p-q‖) :
    StripGeometry J φ U.δ d D := by
  have δp := valid.1
  have ap := box.radius_pos
  have da : d < a := by linarith
  have here (x) (hx : |x| ≤ 2*U.δ) :
      (parts J 0 0 (x,φ x)).1 = 0 ∧ ‖((x,φ x) : Plane)‖ < d := by
    obtain ⟨f,pt⟩ := crit.2.2 x (by obtain ⟨l,u⟩ := abs_le.mp hx; exact ⟨by linarith,u⟩)
    exact ⟨f,mem_ball_zero_iff.mp (region ▸ valid.2.2.2.2.2.2.2 pt)⟩
  have room : 2*U.δ < d := by
    have pos₂ : 0 < 2*U.δ := by positivity
    exact (le_abs_self _).trans_lt ((norm_fst_le _).trans_lt
      (here (2*U.δ) (by rw [abs_of_pos pos₂])).2)
  have agree (x) (hx : |x| ≤ 2*U.δ) : φ x = ψ x := by
    have inside := hx.trans_lt (room.trans within)
    obtain ⟨yb,zero,_,_⟩ := graph x inside.le
    exact critical_eq box (by norm_num) hJ ((here x hx).2.le.trans da.le)
      (norm_prod_le_iff.mpr ⟨inside.le.trans (by linarith),yb.trans (by linarith)⟩)
      (here x hx).1 zero
  have derivative (x) (hx : |x| < 2*U.δ) : deriv φ x = deriv ψ x := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with t ht
    exact agree t ht.le
  obtain ⟨tan,curve⟩ := critical_tangent_bounds box (by constructor <;> norm_num) hJ
    pos small margin graph reg Dp lip
  have inner {x : ℝ} (hx : |x| ≤ U.δ) : |x| < 2*U.δ := by linarith
  refine ⟨room,?_,fun x hx => (here x (inner hx).le).1,?_,?_⟩
  · intro x hx
    have slope (t : ℝ) (ht : |t| ≤ 3*δ₀) : |deriv ψ t| ≤ 7/8 := by
      have tri := norm_le_norm_sub_add (deriv ψ t) (2*t)
      simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at tri
      linarith only [tri,(graph t ht).2.2.2,ht,small]
    have bv := (convex_Icc (-(3*δ₀)) (3*δ₀)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun t ht => (graph t (abs_le.mpr ht)).2.2.1.differentiableAt (by decide))
      (fun t ht => slope t (abs_le.mpr ht))
      (show (0:ℝ) ∈ Icc (-(3*δ₀)) (3*δ₀) by constructor <;> linarith)
      (abs_le.mp ((inner hx).trans (room.trans within)).le)
    have yb : |φ x| ≤ (7/8)*|x| := by simpa [agree x (inner hx).le,origin] using bv
    linarith only [yb,hx,room]
  · intro x hx
    have ht := inner hx
    simpa only [criticalTangent,criticalPoint,agree x ht.le,derivative x ht] using
      tan x (ht.trans (room.trans within))
  · intro x y hx hy
    have ht := inner hx
    rw [agree x ht.le,agree y hy.le,derivative x ht]
    exact critical_chord (ht.trans (room.trans within)) (hy.trans (room.trans within))
      (fun t b => (graph t b.le).2.2.1.differentiableAt (by decide)) (by positivity)
      (fun t b => curve x t (ht.trans (room.trans within)) b)

/-- Subtract the critical chord at the actual output. Both coordinate errors
are taken at the same endpoint of the tangent trial. -/
private theorem divided_chord {δ d D E F ν h τ γ s : ℝ} {z p : Plane}
    (geo : StripGeometry J φ δ d D) (hx : |z.1| ≤ δ) (hy : |p.1| < 2*δ)
    (vp : 0 < ν) (v1 : ν ≤ 1) (hp : 0 ≤ h) (h1 : h ≤ 1) (time : |τ| = h)
    (Ep : 0 ≤ E) (Dp : 0 ≤ D) (speed : |s| ≤ F)
    (err : ‖p-(chartInput φ ν γ z+τ • (ν • (s • criticalTangent φ z.1)))‖ ≤ E*h*ν^2) :
    |dividedHeight φ ν p-γ| ≤ (2*E+2*D*(E+F)^2)*h*ν := by
  let m := deriv φ z.1
  let ex := p.1-(z.1+τ*(ν*s))
  let ey := p.2-(φ z.1+ν*γ+τ*(ν*(s*m)))
  let chord := φ p.1-φ z.1-m*(p.1-z.1)
  have xb : |ex| ≤ E*h*ν^2 := by
    simpa only [ex,chartInput,liftHeight,Prod.fst_sub,Prod.fst_add,Prod.smul_fst,
      criticalTangent,smul_eq_mul,mul_one,Real.norm_eq_abs] using (norm_fst_le _).trans err
  have yb : |ey| ≤ E*h*ν^2 := (norm_snd_le _).trans err
  have slope : |m| ≤ 1 := (norm_snd_le _).trans (geo.tangent _ hx).1
  have tilt : |m*ex| ≤ E*h*ν^2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) slope).trans xb
  have travel : |p.1-z.1| ≤ (E+F)*h*ν := by
    rw [show p.1-z.1 = ex+τ*(ν*s) by dsimp [ex]; ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,time,abs_of_pos vp]
    nlinarith only [xb,mul_le_mul_of_nonneg_left speed (mul_nonneg hp vp.le),
      mul_le_mul_of_nonneg_left v1 (mul_nonneg (mul_nonneg Ep hp) vp.le)]
  have rem : |chord| ≤ 2*D*(E+F)^2*h*ν^2 := by
    apply (geo.chord _ _ hx hy).trans
    calc
      _ ≤ 2*D*((E+F)*h*ν)^2 := by gcongr
      _ = (2*D*(E+F)^2*h*ν^2)*h := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h1
  have cancel : (dividedHeight φ ν p-γ)*ν = ey-m*ex-chord := by
    dsimp [dividedHeight,ey,ex,chord]
    field_simp
    ring
  apply le_of_mul_le_mul_right _ vp
  rw [show |dividedHeight φ ν p-γ| *ν = |(dividedHeight φ ν p-γ)*ν| by rw [abs_mul,abs_of_pos vp],
    cancel]
  exact (abs_sub ..).trans ((add_le_add ((abs_sub ..).trans (add_le_add yb tilt)) rem).trans_eq (by ring))

private def outputConstant (B D K N : ℝ) := 2*B*(D*(2*N)^2+K*(2*N))
private def residualConstant (B D K N : ℝ) :=
  let E := outputConstant B D K N
  2*E+2*D*(E+K*N)^2

/-- Instantiate every signed row of the actual tableau and identify the result
with its continued physical output in the selected stage ball. -/
private theorem tangent_step {n : ℕ} {T : Table n} {U : Uniform} {w : Wing}
    {a d K η D B N ν h : ℝ} {z : Plane}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (box : FieldBox Ω ρ G a K η) (ηp : 0 ≤ η) (hJ : J ∈ G) (valid : U.valid)
    (dp : 0 < d) (da : d ≤ a) (region : U.stageRegion = ball 0 d)
    (geo : StripGeometry J φ U.δ d D) (hx : |z.1| ≤ U.δ)
    (size : ‖normalDirection z (collarGamma J φ z)‖ ≤ N)
    (root : criticalNormal J φ w z (collarGamma J φ z) = 0)
    (Np : 1 ≤ N) (Dp : 0 ≤ D) (b1 : 1 ≤ B) (hν : ν ∈ Ioc 0 1) (hh : h ∈ Ioc 0 1)
    (room : ν*(2*N) ≤ d/8) (small : h*B*K ≤ 1/2) (stay : h*B*K ≤ U.δ/2)
    (reg : ∀ p, ‖p‖ ≤ a → ContDiffAt ℝ ω (physicalRates J) p)
    (db : ∀ p, ‖p‖ < a → ‖fderiv ℝ (physicalRates J) p‖ ≤ K)
    (lip : ∀ p q, ‖p‖ ≤ 3*a/4 → ‖q‖ ≤ 3*a/4 →
      ‖fderiv ℝ (physicalRates J) p-fderiv ℝ (physicalRates J) q‖ ≤ D*‖p-q‖)
    (rows : A06.RowBound T.1 B) (weights : ∑ j, |T.2.1 j| ≤ B) (one : ∑ j, T.2.1 j = 1) :
    let γ := collarGamma J φ z
    let q := chartInput φ ν γ z
    let p := chartOutput T J φ d ν (w.sign*h) γ z
    (∀ dest, branch T (vector J ν (ν*z.2)) U.stageRegion w.sign h q dest ↔ dest = p) ∧
      |dividedHeight φ ν p-γ| ≤ residualConstant B D K N*h*ν := by
  let γ := collarGamma J φ z
  let q := chartInput φ ν γ z
  let V := vector J ν (ν*z.2)
  let τ := w.sign*h
  let v := ν • tangentRate J φ z γ
  let E := outputConstant B D K N
  let trial := fun i => q + (τ*(∑ j, T.1 i j)) • v
  have δp := valid.1
  have δd := geo.room
  have vp := hν.1
  have hp := hh.1
  have kp : 0 ≤ K := zero_le_one.trans box.bound_one
  have bp : 0 ≤ B := zero_le_one.trans b1
  have np : 0 ≤ N := zero_le_one.trans Np
  have hs : |w.sign| = 1 := by cases w <;> norm_num [Wing.sign]
  have time : |τ| = h := by simp [τ,abs_mul,hs,abs_of_pos hp]
  have zero := geo.fast_zero _ hx
  have tangent := geo.tangent _ hx
  have normal : (parts J 0 0 (z.1,φ z.1)).2 = deriv φ z.1*criticalFast J φ z γ :=
    sub_eq_zero.mp ((mul_eq_zero.mp root).resolve_left (by cases w <;> norm_num [Wing.sign]))
  have cn : ‖criticalPoint φ z.1‖ ≤ d/2 := norm_prod_le_iff.mpr
    ⟨norm_prod_le_iff.mpr ⟨by change |z.1| ≤ d/2; linarith only [hx,δd],
      by change |φ z.1| ≤ d/2; linarith only [geo.height _ hx,hx,δd,δp]⟩,
      by change ‖(0:Plane)‖ ≤ d/2; rw [norm_zero]; positivity⟩
  have derivative := db (criticalPoint φ z.1) (cn.trans_lt (by linarith))
  have speed : |criticalFast J φ z γ| ≤ K*N := (norm_fst_le _).trans
    (((fderiv ℝ (physicalRates J) _).le_of_opNorm_le derivative _).trans
      (mul_le_mul_of_nonneg_left size kp))
  have γn : |γ| ≤ N := (norm_snd_le _).trans ((norm_fst_le _).trans size)
  have Ln : |z.2| ≤ N := (norm_snd_le _).trans ((norm_snd_le _).trans size)
  have qn : ‖q‖ ≤ d/2 := by
    refine norm_prod_le_iff.mpr ⟨by change |z.1| ≤ d/2; linarith,?_⟩
    change |φ z.1+ν*γ| ≤ d/2
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos vp]
    linarith only [geo.height _ hx,hx,δd,mul_le_mul_of_nonneg_left γn vp.le,room]
  have slice := field_slice hΩ hn box ηp hJ ⟨vp.le,hν.2⟩
    (by nlinarith only [room,da,dp,le_mul_of_one_le_right vp.le Np] : ν ≤ a)
    (by rw [abs_mul,abs_of_pos vp]; linarith only [room,da,dp,mul_le_mul_of_nonneg_left Ln vp.le] : |ν*z.2| ≤ a)
  obtain ⟨path⟩ := stage_path T V dp hp.le b1 box.bound_one rows small
    (by linarith only [stay,δd]) (fun y hy => slice.bounded _ (hy.trans da))
    (fun y u hy hu => slice.lip y u (hy.trans da) (hu.trans da)) q qn
  have stage (i) := trial_rate (z := z) (ν := ν) (γ := γ) (t := τ*(∑ j, T.1 i j))
    box hJ dp da vp np Dp (by linarith only [dp,room])
    (by rw [abs_mul,time]; calc
          _ ≤ h*B*K := by gcongr; exact (Finset.abs_sum_le_sum_abs ..).trans (rows i)
          _ ≤ 1 := small.trans (by norm_num))
    cn size reg derivative lip zero normal tangent.1 tangent.2
  have err := tangent_output path time.le bp kp
    (by positivity : 0 ≤ (D*(2*N)^2+K*(2*N))*ν^2) (time ▸ small) rows weights one trial
    (fun i => by simp only [trial,v,smul_smul,mul_assoc]) (fun i => (stage i).2)
    (fun i => slice.lip _ _ (((norm_le_pi_norm _ i).trans (path.inside τ time.le).le).trans da)
      ((mem_ball_zero_iff.mp (stage i).1).le.trans da))
  rw [time] at err
  let p := path.out τ
  have ident : chartOutput T J φ d ν τ γ z = p := by
    change stepOutput _ _ _ _ (boxStages _ _ _ _ _) = _
    rw [boxStages_path path time.le]; rfl
  have coarse := (norm_fst_le (p-q)).trans
    (path.output_bound time.le kp weights (fun y hy => slice.bounded y (hy.trans da)))
  rw [time] at coarse
  have xt : |p.1| < 2*U.δ := by
    change |p.1-z.1| ≤ h*(B*K) at coarse
    have tri : |p.1| ≤ |p.1-z.1| + |z.1| := norm_le_norm_sub_add p.1 z.1
    linarith only [tri,coarse,stay,hx,δp]
  refine ⟨?_,?_⟩
  · intro dest
    rw [region,ident]
    exact path.branch_iff hs hp.le le_rfl dest
  · rw [ident]
    exact divided_chord geo hx xt vp hν.2 hp.le hh.2 time
      (by dsimp [E,outputConstant]; positivity : 0 ≤ E) Dp speed
      (err.trans_eq (by dsimp [E,outputConstant]; ring))

/-- The residual measures divided height relative to Γ at the source of the
oriented step. The entrance value belongs to the selected graph at that source. -/
def EntranceBounds {n : ℕ} (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (d ν h σ L Kstep Kentry : ℝ) (S : Plane → ℝ) : Prop :=
  ∀ u ∈ Icc (U.δ/2-σ) U.δ,
    let z := base w L u
    let γ := collarGamma J φ z
    let table := oriented T w
    let q := chartInput φ ν γ z
    let out := chartOutput table J φ d ν (w.sign*h) γ z
    (∀ y, branch table (vector J ν (ν*L)) U.stageRegion w.sign h q y ↔ y = out) ∧
      |dividedHeight φ ν out-γ| ≤ Kstep*h*ν ∧ |S z-γ| ≤ Kentry*ν

/-- Cut the old rectangle along its two independent upper faces. -/
private theorem parameter_rectangle {R H d δ B K N : ℝ} (Rp : 0 < R) (Hp : 0 < H)
    (dp : 0 < d) (δp : 0 < δ) (Bp : 0 < B) (Kp : 0 < K) (Np : 0 < N) :
    ∃ R' > (0:ℝ), ∃ H' > (0:ℝ), R' ≤ R ∧ H' ≤ H ∧
      (∀ r ∈ Ioc 0 R', r^2 ∈ Ioc 0 1 ∧ r^2*(2*N) ≤ d/8) ∧
      ∀ h ∈ Ioc 0 H', h ∈ Ioc 0 1 ∧ h*B*K ≤ 1/2 ∧ h*B*K ≤ δ/2 := by
  let R' := min R (min 1 (d/(16*N)))
  let H' := min H (min 1 ((min (1/2) (δ/2))/(B*K)))
  refine ⟨R',lt_min Rp (lt_min zero_lt_one (by positivity)),H',
    lt_min Hp (lt_min zero_lt_one (div_pos (lt_min (by norm_num) (half_pos δp)) (mul_pos Bp Kp))),
    min_le_left ..,min_le_left ..,?_,?_⟩
  · intro r hr
    have cap := hr.2.trans (min_le_right .. : R' ≤ min 1 (d/(16*N)))
    have r1 := cap.trans (min_le_left ..)
    have vr : r^2 ≤ r := by nlinarith only [mul_le_mul_of_nonneg_right r1 hr.1.le]
    have budget := (le_div_iff₀ (by positivity : 0 < 16*N)).mp (cap.trans (min_le_right ..))
    exact ⟨⟨sq_pos_of_pos hr.1,vr.trans r1⟩,by nlinarith only [budget,mul_le_mul_of_nonneg_right vr Np.le]⟩
  · intro h hh
    have cap := hh.2.trans (min_le_right .. : H' ≤ min 1 ((min (1/2) (δ/2))/(B*K)))
    have steps := (le_div_iff₀ (mul_pos Bp Kp)).mp (cap.trans (min_le_right ..))
    rw [← mul_assoc] at steps
    exact ⟨⟨hh.1,cap.trans (min_le_left ..)⟩,steps.trans (min_le_left ..),steps.trans (min_le_right ..)⟩

private theorem selected_bounds {n : ℕ} {T : Table n} {U : Uniform} {w : Wing}
    {a d K η D B N ν h A κ C ℓ M Bc B₂ Kχ σ L : ℝ} {a1 : 1 ≤ A}
    {χ Q E P Φ S e}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (box : FieldBox Ω ρ G a K η)
    (ηp : 0 ≤ η) (hJ : J ∈ G) (valid : U.valid) (dp : 0 < d) (da : d ≤ a)
    (region : U.stageRegion = ball 0 d) (geo : StripGeometry J φ U.δ d D)
    (Np : 1 ≤ N) (NA : A ≤ N) (NL : |L| ≤ N) (Dp : 0 ≤ D) (b1 : 1 ≤ B)
    (reg : ∀ p, ‖p‖ ≤ a → ContDiffAt ℝ ω (physicalRates J) p)
    (db : ∀ p, ‖p‖ < a → ‖fderiv ℝ (physicalRates J) p‖ ≤ K)
    (lip : ∀ p q, ‖p‖ ≤ 3*a/4 → ‖q‖ ≤ 3*a/4 →
      ‖fderiv ℝ (physicalRates J) p-fderiv ℝ (physicalRates J) q‖ ≤ D*‖p-q‖)
    (rows : A06.RowBound (oriented T w).1 B) (weights : ∑ j, |(oriented T w).2.1 j| ≤ B)
    (one : ∑ j, (oriented T w).2.1 j = 1)
    (hν : ν ∈ Ioc 0 1) (hh : h ∈ Ioc 0 1) (room : ν*(2*N) ≤ d/8)
    (small : h*B*K ≤ 1/2) (stay : h*B*K ≤ U.δ/2)
    (c : actualNumericalCollar T J φ U w d ν h A κ C ℓ M Bc B₂ a1 χ Q E P Φ S e)
    (patch : PhysicalOverlap T J φ U w ν h σ L S e)
    (narrow : σ ≤ U.δ/128) (hL : L ∈ Icc U.Llo U.Lhi) (κp : 0 < κ) (lp : 0 ≤ ℓ)
    (cut : ChartCutoff U w χ Kχ) (root : ∀ z, cutoffCriticalRate J φ w κ χ z (Q z) = 0)
    (bound : ∀ z, |Q z| ≤ A) (plateau : ∀ z ∈ normalBase U w, Q z = collarGamma J φ z) :
    let Kstep := residualConstant B D K N
    EntranceBounds T J φ U w d ν h σ L Kstep ((Kstep+3*ℓ)/κ) S := by
  let Kstep := residualConstant B D K N
  change EntranceBounds T J φ U w d ν h σ L Kstep ((Kstep+3*ℓ)/κ) S
  intro u hu
  let z := base w L u
  let γ := collarGamma J φ z
  have hz : z ∈ normalBase U w := band_inside valid narrow hL hu
  have hx : |z.1| ≤ U.δ := by
    change |outward w*u| ≤ U.δ
    rw [abs_mul,sign_abs,one_mul,abs_of_nonneg (by linarith only [hu.1,narrow,valid.1] : 0 ≤ u)]
    exact hu.2
  have rootHere : criticalNormal J φ w z γ = 0 := by
    simpa only [cutoffCriticalRate,cut.plateau z hz,plateau z hz,one_mul,sub_self,zero_mul,sub_zero,γ]
      using root z
  have height : |γ| ≤ N := by simpa only [plateau z hz,γ] using (bound z).trans NA
  have size : ‖normalDirection z γ‖ ≤ N := norm_prod_le_iff.mpr
    ⟨norm_prod_le_iff.mpr ⟨by simpa using zero_le_one.trans Np,height⟩,
      norm_prod_le_iff.mpr ⟨by simpa using Np,NL⟩⟩
  obtain ⟨physical,residual⟩ := tangent_step hΩ hn box ηp hJ valid dp da region geo hx size rootHere
    Np Dp b1 hν hh room small stay reg db lip rows weights one
  let out := chartOutput (oriented T w) J φ d ν (w.sign*h) γ z
  obtain ⟨y,atRoot,balance,_⟩ := entry_normal_balance c patch valid narrow hL hu hh.1 hν.1 κp lp bound plateau
  have ident : y = out := (physical y).mp ((atRoot y).mpr rfl)
  rw [ident] at balance
  refine ⟨physical,residual,?_⟩
  apply le_of_mul_le_mul_left _ (mul_pos κp hh.1)
  calc
    κ*h*|S z-γ| ≤ |dividedHeight φ ν out-γ|+3*ℓ*h*ν := balance
    _ ≤ Kstep*h*ν+3*ℓ*h*ν := add_le_add_left residual _
    _ = κ*h*(((Kstep+3*ℓ)/κ)*ν) := by field_simp

/-- For a previously fixed chart, the only changes needed are cuts to R and H.
Every selected collar and overlap with these same witnesses satisfies the value
bounds, with one constant preceding all data, wings, tables, graphs and L. -/
theorem uniform_on_fixed_chart {F : Family} {U : Uniform} {ψ : Data ρ → ℝ → ℝ}
    {R H A d K η B W : ℝ} (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (chart : CollarChartBounds Ω G F U ψ R H A d K η B W) (valid : U.valid)
    (d8 : U.δ ≤ 1/8) (Rp : 0 < R) (Hp : 0 < H) (a1 : 1 ≤ A) :
    ∃ R' > (0:ℝ), ∃ H' > (0:ℝ), R' ≤ R ∧ H' ≤ H ∧ ∃ Kstep > (0:ℝ),
      ∀ J ∈ G, ∀ w (θ : F.Param) r, r ∈ Ioc 0 R' → ∀ h ∈ Ioc 0 H',
      ∀ {κ C ℓ M Bc B₂ Kχ σ L : ℝ} {χ Q E P Φ S e},
        actualNumericalCollar (F.atParam θ) J (ψ J) U w d (r^2) h A κ C ℓ M Bc B₂ a1 χ Q E P Φ S e →
        PhysicalOverlap (F.atParam θ) J (ψ J) U w (r^2) h σ L S e →
        σ ≤ U.δ/128 → L ∈ Icc U.Llo U.Lhi → 0 < κ → 0 ≤ ℓ →
        ChartCutoff U w χ Kχ → (∀ z, cutoffCriticalRate J (ψ J) w κ χ z (Q z) = 0) →
        (∀ z, |Q z| ≤ A) → (∀ z ∈ normalBase U w, Q z = collarGamma J (ψ J) z) →
        EntranceBounds (F.atParam θ) J (ψ J) U w d (r^2) h σ L Kstep ((Kstep+3*ℓ)/κ) S := by
  have dp := chart.field.radius_pos
  have kp := zero_lt_one.trans_le chart.field.bound_one
  have bp := zero_lt_one.trans_le chart.budget
  obtain ⟨D,D1,jets⟩ := uniform_rate_derivative hΩ hn chart.field
  have Dp := zero_lt_one.trans_le D1
  let N := A+W
  have N1 : 1 ≤ N := by dsimp [N]; linarith only [a1,chart.width]
  have Np := zero_lt_one.trans_le N1
  obtain ⟨R',rp,H',hp,rR,hH,radii,steps⟩ := parameter_rectangle Rp Hp dp valid.1 bp kp Np
  refine ⟨R',rp,H',hp,rR,hH,residualConstant B D K N,by dsimp [residualConstant,outputConstant]; positivity,?_⟩
  intro J hJ w θ r hr h hh κ C ℓ M Bc B₂ Kχ σ L χ Q E P Φ S e c patch narrow hL κp lp cut root bound plateau
  obtain ⟨reg,db,lip⟩ := jets J hJ
  have graph := chart.graph J hJ
  obtain ⟨tan,curve⟩ := critical_tangent_bounds chart.field chart.tolerance hJ valid.1 d8 chart.room
    graph reg Dp.le lip
  have wide {x : ℝ} (hx : |x| ≤ U.δ) : |x| < 3*U.δ := by linarith only [hx,valid.1]
  have geo : StripGeometry J (ψ J) U.δ d D := {
    room := by linarith only [chart.room,valid.1,dp]
    height := fun x hx => (graph x (wide hx).le).1.trans (by linarith)
    fast_zero := fun x hx => (graph x (wide hx).le).2.1
    tangent := fun x hx => tan x (wide hx)
    chord := fun x y hx hy => critical_chord (wide hx) (by linarith only [hy,valid.1])
      (fun t b => (graph t b.le).2.2.1.differentiableAt (by decide)) (by positivity)
      (fun t b => curve x t (wide hx) b) }
  have LN := chart.detuning L ⟨by linarith only [hL.1],by linarith only [hL.2]⟩
  obtain ⟨v1,room⟩ := radii r hr
  obtain ⟨h1,small,stay⟩ := steps h hh
  obtain ⟨row,wt⟩ := chart.tables θ w
  have one : ∑ j, (oriented (F.atParam θ) w).2.1 j = 1 := by
    cases w <;> exact (F.order θ.1 θ.2).2.1
  exact selected_bounds hΩ hn chart.field chart.tolerance.1 hJ valid dp le_rfl chart.region geo
    N1 (by dsimp [N]; linarith only [chart.width]) (LN.trans (by dsimp [N]; linarith))
    Dp.le chart.budget reg db lip row wt one v1 h1 room small stay c patch narrow hL κp lp cut root bound plateau

end ActualTangent
open ActualTangent

/-- One compact-class bound for the actual step from Γ and the entrance of the
same invariant graph, throughout the parent's common overlap, including both
endpoints. The two positive upper faces are chosen before the datum or tableau. -/
theorem uniform_actual_tangent_entrance (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀, ∃ M > (0:ℝ),
      ∃ B > (0:ℝ), ∃ B₂ > (0:ℝ), ∃ A : ℝ, ∃ ap : max 1 A₀ < A, ∃ U : Uniform,
      ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ), ∃ χ : Wing → Plane → ℝ, ∃ K > (0:ℝ),
      ∃ σ > (0:ℝ), ∃ Kstep > (0:ℝ),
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
            EntranceBounds (F.atParam θ) J (φ J) U w d (r^2) h σ L Kstep ((Kstep+3*ℓ)/κ) S := by
  obtain ⟨a,Kf,box⟩ := field_box hΩ hn (show (0:ℝ) < 1/128 by norm_num)
  obtain ⟨D,D1,jets⟩ := uniform_rate_derivative hΩ hn box
  obtain ⟨δ₀,δ₀p,margin,d8,ψ,outer⟩ := uniform_critical_slope hΩ hn box (by norm_num) le_rfl
  obtain ⟨B,B1,tables⟩ := A06.family_bounds F
  -- Choose the field neighbourhood before calling the existing graph selection.
  let Ω' : Radii := fun i => min (Ω i) δ₀
  have inner (i) : 0 < Ω' i ∧ Ω' i < ρ i :=
    ⟨lt_min (hΩ i).1 δ₀p,(min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨R,Rp,H,Hp,κ,κp,C,Cp,ℓ,ℓbig,M,Mp,Bc,Bcp,B₂,B₂p,A,ap,U,φ,d,dp,χ,K,Kp,σ,σp,
    narrow,valid,region,flo,fhi,crit,cut,win,dom,selection⟩ :=
    uniform_actual_overlap inner hn F CW A₀ ℓ₀
  have δp := valid.1
  have a1 := (le_max_left 1 A₀).trans ap.le
  have lp : 0 ≤ ℓ := zero_le_one.trans ((le_max_left 1 ℓ₀).trans ℓbig.le)
  have probe : ((d/2,0) : Plane) ∈ U.stageRegion := by
    rw [region,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨by change |d/2| < d; rw [abs_of_pos (half_pos dp)]; linarith,by simpa using dp⟩
  have coord := dom R ⟨Rp,le_rfl⟩ U.Llo ⟨le_rfl,valid.2.1.le⟩ _ probe 0
  have half : d/2 < δ₀ := by
    simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] using
      (coord.trans_le (min_le_right ..) : ‖coords (d/2,0) (R^2) (R^2*U.Llo) 0‖ < δ₀)
  have within : d < 3*δ₀ := by linarith
  have da : d ≤ a := by linarith
  let N := A+|U.Llo|+|U.Lhi|+1
  have N1 : 1 ≤ N := by dsimp [N]; linarith only [a1,abs_nonneg U.Llo,abs_nonneg U.Lhi]
  have Np : 0 < N := zero_lt_one.trans_le N1
  have Kfp := zero_lt_one.trans_le box.bound_one
  have Bp := zero_lt_one.trans_le B1
  have Dp := zero_lt_one.trans_le D1
  let Kstep := residualConstant B D Kf N
  have stepPos : 0 < Kstep := by dsimp [Kstep,residualConstant,outputConstant]; positivity
  obtain ⟨R',rpos,H',hpos,rR,hH,radii,steps⟩ := parameter_rectangle Rp Hp dp δp Bp Kfp Np
  have inR {r} (hr : r ∈ Ioc 0 R') : r ∈ Ioc 0 R := ⟨hr.1,hr.2.trans rR⟩
  refine ⟨R',rpos,H',hpos,κ,κp,C,Cp,ℓ,ℓbig,M,Mp,Bc,Bcp,B₂,B₂p,A,ap,U,φ,d,dp,χ,K,Kp,σ,σp,
    Kstep,stepPos,narrow,valid,region,flo,fhi,crit,cut,fun J hJ r hr => win J hJ r (inR hr),
    fun r hr L hL p hin i => (dom r (inR hr) L hL p hin i).trans_le (min_le_left ..),?_⟩
  intro J hJ w
  obtain ⟨Q,root,slope,bound,plateau,selected⟩ := selection J hJ w
  obtain ⟨reg,db,lip⟩ := jets J hJ
  have geo := strip_geometry box hJ valid region (crit J hJ) within δ₀p margin d8
    (outer J hJ).1 (outer J hJ).2 Dp.le reg lip
  refine ⟨Q,root,slope,bound,plateau,?_⟩
  intro θ r hr h hh
  obtain ⟨E,P,Φ,S,e,c,overlap⟩ := selected θ r (inR hr) h ⟨hh.1,hh.2.trans hH⟩
  obtain ⟨v1,room⟩ := radii r hr
  obtain ⟨h1,small,stay⟩ := steps h hh
  obtain ⟨rows,inv,wt⟩ := tables θ
  obtain ⟨row,_,weight,ord⟩ := oriented_bounds (F.atParam θ) w (F.order θ.1 θ.2) rows inv wt
  refine ⟨E,P,Φ,S,e,c,?_⟩
  intro L hL
  have LN : |L| ≤ N := by
    apply abs_le.mpr
    dsimp [N]
    exact ⟨by linarith only [neg_abs_le U.Llo,hL.1,a1,abs_nonneg U.Lhi],
      by linarith only [le_abs_self U.Lhi,hL.2,a1,abs_nonneg U.Llo]⟩
  have patch := overlap L hL
  exact ⟨patch,selected_bounds hΩ hn box (by norm_num) hJ valid dp da region geo N1
    (by dsimp [N]; linarith only [abs_nonneg U.Llo,abs_nonneg U.Lhi]) LN
    Dp.le B1 reg db lip row weight ord.2.1 v1 h1 room small stay c patch narrow hL κp lp
    (cut w) root bound plateau⟩

end
end RKPilot.SmallStep.CompactFold
