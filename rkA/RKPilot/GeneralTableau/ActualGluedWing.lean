module
public import RKPilot.GeneralTableau.BridgeGlueMesh
import all RKPilot.GeneralTableau.BridgeGlueMesh
import all RKPilot.GeneralTableau.ActualInnerTube
import all RKPilot.GeneralTableau.ActualTangent
import all RKPilot.GeneralTableau.OverlapOrbit
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.ActualCollar
import all RKPilot.GeneralTableau.CollarDetuningStages

/-! The actual paper collars and bridges, in the original physical section
coordinates. This is the C² fixed-target part of the admission interface;
it does not assert admission in the still unproved higher mixed norms. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Metric Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback CollarDetuning
open scoped Topology ContDiff
noncomputable section

/-- A single glued numerical wing with the full centered-Hessian witness
retained. The height is defined by the original collar and actual images,
and not by an additional graph selection. -/
structure GluedWing {n : ℕ} {ρ : Radii} (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform)
    (w : Wing) (d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ : ℝ) (S : Plane → ℝ) (e : Plane ≃ₜ Plane)
    (a : ℝ → ℝ) (N : ℝ → ℕ) (y : ℝ → ℝ) : Prop where
  hessian : HessianWing T J φ U w d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ S e a N y
  launch_band : ∀ L ∈ Icc U.Llo U.Lhi, a L ∈ Ioo (3*U.δ/4) (7*U.δ/8)
  mesh : ArcMesh T J φ U w d r h S a N
  branches : ∀ L ∈ Icc U.Llo U.Lhi, ∀ u ∈ Icc 0 (2*U.δ),
    let p : Plane := (outward w*u,gluedHeight T J φ U w d r h S a N (u,L))
    p ∈ U.stageRegion ∧
      (∃! q, branch T (vector J (r^2) (r^2*L)) U.stageRegion 1 h p q) ∧
      (∃! q, branch (inverseTable T) (vector J (r^2) (r^2*L)) U.stageRegion (-1) h p q)
  regular : ContDiffOn ℝ 2 (gluedHeight T J φ U w d r h S a N) (Icc 0 U.δ ×ˢ Icc U.Llo U.Lhi)
  readings : ∀ L ∈ Icc U.Llo U.Lhi, ∀ i ≤ N L+1, ∀ t ∈ Icc (3*U.δ/4) (a L),
    let p := point T J φ w d r h S i (t,L)
    p = (outward w*radius w p,gluedHeight T J φ U w d r h S a N (radius w p,L))
  section_eq : ∀ L ∈ Icc U.Llo U.Lhi, gluedHeight T J φ U w d r h S a N (0,L) = y L
  chain : ∀ L ∈ Icc U.Llo U.Lhi, ∀ u ∈ Icc 0 (U.δ/2),
    ∃ k ≤ N L+1, ∃ t ∈ Icc (3*U.δ/4) (a L),
      ActualStoppedChain T J U w r h L u (gluedHeight T J φ U w d r h S a N) k
        (fun i => (phaseImage T J φ w d r h S i (t,L)).1)
  centered : ∀ L ∈ Icc U.Llo U.Lhi, ∀ z ∈ Icc 0 (U.δ/(2*r)),
    let D := Icc 0 (U.δ/r) ×ˢ Icc U.Llo U.Lhi
    let W := fun p : Plane => innerExcess J φ w r (gluedHeight T J φ U w d r h S a N) p.1 p.2
    ContDiffWithinAt ℝ 2 W D (z,L) ∧
      |iteratedFDerivWithin ℝ 2 W D (z,L) ![(1,0),(1,0)]| ≤ Bᵥ*r+KΓ*r^2 ∧
      |iteratedFDerivWithin ℝ 2 W D (z,L) ![(0,1),(0,1)]| ≤ Bₗₗ*r ∧
      |iteratedFDerivWithin ℝ 2 W D (z,L) ![(1,0),(0,1)]| ≤ Bₘ*r ∧
      |iteratedFDerivWithin ℝ 2 W D (z,L) ![(0,1),(1,0)]| ≤ Bₘ*r ∧
      ‖iteratedFDerivWithin ℝ 2 W D (z,L)‖ ≤ Bᵥ*r+KΓ*r^2+Bₗₗ*r+2*(Bₘ*r)

/-- Put the two glued wings in the existing Definition 3.3 Selection type.
The physical abscissa is reflected only on the attracting wing. -/
def gluedSelection {n : ℕ} {ρ : Radii} (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform)
    (d r h : ℝ) (S : Wing → Plane → ℝ) (a : Wing → ℝ → ℝ) (N : Wing → ℝ → ℕ) : Selection where
  m w x L := φ x+r^2*S w (x,L)
  u w x L := gluedHeight T J φ U w d r h (S w) (a w) (N w) (outward w*x,L)

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
  {d r h : ℝ} {S : Wing → Plane → ℝ} {a : Wing → ℝ → ℝ} {N : Wing → ℝ → ℕ}

theorem gluedSelection_agrees (w : Wing) {x L : ℝ} (hx : x ∈ collar U.δ w) :
    (gluedSelection T J φ U d r h S a N).u w x L =
      (gluedSelection T J φ U d r h S a N).m w x L := by
  have band : U.δ/2 ≤ outward w*x := by
    cases w <;> simp only [collar,mem_Icc,outward] at hx ⊢ <;> linarith [hx.1,hx.2]
  have sx : outward w*(outward w*x) = x := by cases w <;> simp [outward]
  simp only [gluedSelection,gluedHeight,ite_eq_right (not_lt_of_ge band),collarHeight,base,sx]

/-- The paste operation of the frozen StatementA, not a replacement for it. -/
theorem gluedSelection_paste (w : Wing) (x L : ℝ) :
    (gluedSelection T J φ U d r h S a N).paste U.δ w x L =
      gluedHeight T J φ U w d r h (S w) (a w) (N w) (outward w*x,L) := by
  classical
  unfold Selection.paste
  split_ifs with inside
  · exact (gluedSelection_agrees (T := T) (J := J) (φ := φ) (U := U) (d := d) (r := r) (h := h)
      (S := S) (a := a) (N := N) w (L := L) inside).symm
  · rfl

theorem gluedSelection_regular (w : Wing)
    (reg : ContDiffOn ℝ 2 (gluedHeight T J φ U w d r h (S w) (a w) (N w))
      (Icc 0 U.δ ×ˢ Icc U.Llo U.Lhi)) :
    ContDiffOn ℝ 2 (Function.uncurry ((gluedSelection T J φ U d r h S a N).u w))
      (bridge U.δ w ×ˢ Icc U.Llo U.Lhi) := by
  change ContDiffOn ℝ 2 ((gluedHeight T J φ U w d r h (S w) (a w) (N w)) ∘ fun p : Plane => (outward w*p.1,p.2)) _
  refine ContDiffOn.comp reg
    (show ContDiffOn ℝ 2 (fun p : Plane => (outward w*p.1,p.2)) (bridge U.δ w ×ˢ Icc U.Llo U.Lhi) by fun_prop) ?_
  intro p hp
  refine ⟨?_,hp.2⟩
  have hx := hp.1
  cases w
  · change outward Wing.attracting*p.1 ∈ Icc 0 U.δ
    change -U.δ ≤ p.1 ∧ p.1 ≤ 0 at hx
    constructor <;> simp [outward] <;> linarith [hx.1,hx.2]
  · simpa [outward,bridge] using hx

set_option maxHeartbeats 2400000 in
/-- Uniform fixed-target gluing for both actual wings on the independent
radius and step rectangle, strengthening the parent centered Hessian
theorem. The only further reductions are independent box and step margins
for the physical stage germs and for the launch band. -/
theorem uniform_actual_glued_wings {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∃ Bₗₗ > (0:ℝ), ∃ Bₘ > (0:ℝ), ∃ Bᵥ > (0:ℝ),
      ∃ KΓ ≥ (1:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H,
        ∃ (S : Wing → Plane → ℝ) (e : Wing → Plane ≃ₜ Plane) (a : Wing → ℝ → ℝ)
          (N : Wing → ℝ → ℕ) (y : Wing → ℝ → ℝ),
          let M := gluedSelection (F.atParam θ) J (φ J) U d r h S a N
          ∀ w, GluedWing (F.atParam θ) J (φ J) U w d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ (S w) (e w) (a w) (N w) (y w) ∧
            (∀ x ∈ collar U.δ w ∩ bridge U.δ w, ∀ L ∈ Icc U.Llo U.Lhi, M.m w x L = M.u w x L) ∧
            ContDiffOn ℝ 2 (Function.uncurry (M.u w)) (bridge U.δ w ×ˢ Icc U.Llo U.Lhi) ∧
            ∀ L ∈ Icc U.Llo U.Lhi, M.u w 0 L = y w L := by
  classical
  obtain ⟨a₀,Kf,box⟩ := field_box hΩ hn (show (0:ℝ) < 1/128 by norm_num)
  obtain ⟨δ,δp,room,d8,ψ,Mref,mpref,curves⟩ := InnerReference.uniform hΩ hn box
  let Ω' : Radii := fun i => min (Ω i) (δ/4)
  have inner (i) : 0 < Ω' i ∧ Ω' i < ρ i :=
    ⟨lt_min (hΩ i).1 (by positivity),(min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨R,Rp,H,Hp,B,bp,Bₗₗ,bl,Bₘ,bm,Bᵥ,bv,KΓ,kg,C,cp,ℓ,lp,U,φ,d,dp,valid,region,crit,win,dom,sel⟩ :=
    uniform_actual_centered_hessian inner hn F CW A₀ ℓ₀
  obtain ⟨D,D1,rates⟩ := uniform_rate_derivative hΩ hn box
  obtain ⟨T₀,t1,tables⟩ := A06.family_bounds F
  have tp := zero_lt_one.trans_le t1
  have kfp := zero_lt_one.trans_le box.bound_one
  have dp' := valid.1
  have dhp := valid.2.2.2.2.1
  let W := |U.Llo|+|U.Lhi|
  have Wp : 0 ≤ W := by dsimp [W]; positivity
  let A := max (4*U.driftHi+2*Kf+2*(1+W)) (2+W+Mref*(1+W))
  have Mbudget : Mref*(1+W)+1 ≤ A := by
    dsimp [A]; linarith only [le_max_right (4*U.driftHi+2*Kf+2*(1+W)) (2+W+Mref*(1+W)),Wp]
  have A1 : 1 ≤ A := by linarith only [Mbudget,mul_nonneg mpref.le (by positivity : 0 ≤ 1+W)]
  have Ap : 0 < A := zero_lt_one.trans_le A1
  have Adet : W ≤ A := by
    dsimp [A]; linarith only [le_max_right (4*U.driftHi+2*Kf+2*(1+W)) (2+W+Mref*(1+W)),
      mul_nonneg mpref.le (by positivity : 0 ≤ 1+W)]
  have ℓp : 0 < ℓ := zero_lt_one.trans_le ((le_max_left ..).trans lp.le)
  have Dp : 0 < D := zero_lt_one.trans_le D1
  let E := stepConstant T₀ D Kf A
  have Ep : 0 < E := by dsimp [E,stepConstant,stageError]; positivity
  let force := E+3*(Mref*(1+W))
  have Fp : 0 < force := by dsimp [force]; positivity
  let K₀ := 8*(ℓ*U.driftHi+E)/U.δ
  have Kp : 0 < K₀ := by dsimp [K₀]; positivity
  let Kt := K₀+12*force
  have Ktp : 0 < Kt := by dsimp [Kt]; positivity
  let R' := min R (min 1 (min (d/(32*A)) (min (1/(32*E)) (1/(64*Kt)))))
  let H' := min H (min 1 (min (U.δ/(16*U.driftHi)) (min (1/(2*T₀*Kf))
    (min (U.δ/(2*T₀*Kf)) (min (d/(32*T₀*Kf)) (min (1/(4*T₀^2*Kf)) (min (1/(32*E)) (1/6))))))))
  have rp' : 0 < R' := by dsimp [R']; positivity
  have hp' : 0 < H' := by dsimp [H']; positivity
  have radius {r} (hr : r ∈ Ioc 0 R') : r ∈ Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  have probe : ((d/2,0):Plane) ∈ U.stageRegion := by
    rw [region,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨by change |d/2| < d; rw [abs_of_pos (half_pos dp)]; linarith,by simpa using dp⟩
  have half : d/2 < δ/4 := by
    have co := dom R ⟨Rp,le_rfl⟩ U.Llo ⟨le_rfl,valid.2.1.le⟩ _ probe 0
    simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] using
      (co.trans_le (min_le_right ..) : ‖coords (d/2,0) (R^2) (R^2*U.Llo) 0‖ < δ/4)
  have da : d ≤ a₀ := by linarith only [half,room,δp]
  refine ⟨R',rp',H',hp',B,bp,Bₗₗ,bl,Bₘ,bm,Bᵥ,bv,KΓ,kg,C,cp,ℓ,lp,U,φ,d,dp,valid,region,crit,
    fun J hj r hr L => win J hj r (radius hr) L,
    fun r hr L hl p hp i => (dom r (radius hr) L hl p hp i).trans_le (min_le_left ..),?_⟩
  intro J hj θ r hr h hh
  obtain ⟨_,r1,rA,rE,rKt⟩ := (by simpa only [R',le_min_iff] using hr.2 :
    r ≤ R ∧ r ≤ 1 ∧ r ≤ d/(32*A) ∧ r ≤ 1/(32*E) ∧ r ≤ 1/(64*Kt))
  obtain ⟨hH,h1,hs,ht,hδ,hd,he,hE,h6⟩ := (by simpa only [H',le_min_iff] using hh.2 :
    h ≤ H ∧ h ≤ 1 ∧ h ≤ U.δ/(16*U.driftHi) ∧ h ≤ 1/(2*T₀*Kf) ∧
      h ≤ U.δ/(2*T₀*Kf) ∧ h ≤ d/(32*T₀*Kf) ∧ h ≤ 1/(4*T₀^2*Kf) ∧ h ≤ 1/(32*E) ∧ h ≤ 1/6)
  have rv : r^2 ≤ r := by nlinarith only [mul_le_mul_of_nonneg_right r1 hr.1.le]
  have ν1 : r^2 ≤ 1 := rv.trans r1
  have rroom : r^2*A ≤ d/32 := by
    nlinarith only [mul_le_mul_of_nonneg_right rv Ap.le,(le_div_iff₀ (by positivity : 0 < 32*A)).mp rA]
  have room' : r^2*(2*A) ≤ d/8 := by linarith only [rroom,dp]
  have capν : E*r^2 ≤ 1/32 := by
    nlinarith only [mul_le_mul_of_nonneg_left rv Ep.le,(le_div_iff₀ (by positivity : 0 < 32*E)).mp rE]
  have caph : E*h ≤ 1/32 := by nlinarith only [(le_div_iff₀ (by positivity : 0 < 32*E)).mp hE]
  have capKt : Kt*r ≤ 1/64 := by nlinarith only [(le_div_iff₀ (by positivity : 0 < 64*Kt)).mp rKt]
  have bSmall : h*T₀*Kf ≤ 1/2 := by nlinarith only [(le_div_iff₀ (by positivity : 0 < 2*T₀*Kf)).mp ht]
  have bStay : h*T₀*Kf ≤ U.δ/2 := by nlinarith only [(le_div_iff₀ (by positivity : 0 < 2*T₀*Kf)).mp hδ]
  have bTravel : h*T₀*Kf ≤ d/32 := by nlinarith only [(le_div_iff₀ (by positivity : 0 < 32*T₀*Kf)).mp hd]
  have bError : 2*T₀^2*Kf*h ≤ 1/2 := by nlinarith only [(le_div_iff₀ (by positivity : 0 < 4*T₀^2*Kf)).mp he]
  have small : U.driftHi*h*r^2 < U.δ/8 := by
    have b := (le_div_iff₀ (by positivity : 0 < 16*U.driftHi)).mp hs
    have v := mul_le_of_le_one_right (mul_nonneg dhp.le hh.1.le) ν1
    nlinarith only [b,v,dp']
  obtain ⟨δU,agree⟩ := critical_agreement box hj valid region (crit J hj) room half
    (fun x hx => ⟨((curves J hj).1.2 x hx).1,((curves J hj).1.2 x hx).2.1⟩)
  have curve (x) (hx : |x| < 2*U.δ) : ContDiffAt ℝ 2 (φ J) x := by
    have germ : φ J =ᶠ[𝓝 x] ψ J := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy using agree y hy
    exact (((curves J hj).1.2 x (by linarith only [hx,δU,δp])).2.2.1.of_le (by decide)).congr_of_eventuallyEq germ
  obtain ⟨S,e,a,N,y,parent⟩ := sel J hj θ r (radius hr) h ⟨hh.1,hH⟩
  obtain ⟨regRate,db,lip⟩ := rates J hj
  obtain ⟨⟨origin,graph⟩,reference⟩ := curves J hj
  have geo := ActualTangent.strip_geometry box hj valid region (crit J hj)
    (by linarith only [half,δp] : d < 3*δ) δp room d8 origin graph Dp.le regRate lip
  have ref := InnerReference.on_selected box hj valid region (crit J hj) geo.room da
    (by linarith only [half,δp] : d ≤ 2*δ) room δp graph reference
  have δ1 : U.δ ≤ 1 := by linarith only [geo.room,da,box.radius_le_one]
  have νpos : r^2 ∈ Ioc (0:ℝ) 1 := ⟨sq_pos_of_pos hr.1,ν1⟩
  have hpos : h ∈ Ioc (0:ℝ) 1 := ⟨hh.1,h1⟩
  have det (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) : |L| ≤ W := by
    dsimp [W]; apply abs_le.mpr
    constructor <;> linarith only [hl.1,hl.2,neg_abs_le U.Llo,le_abs_self U.Lhi,abs_nonneg U.Llo,abs_nonneg U.Lhi]
  obtain ⟨rows,inv,weights⟩ := tables θ
  let T := F.atParam θ
  have fieldRoom (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) : r^2 ≤ a₀ ∧ |r^2*L| < a₀ := by
    have co := dom r (radius hr) L hl _ probe
    have vsmall : r^2 ≤ a₀ := by
      have b := (co 2).trans_le (min_le_right ..)
      change ‖((r^2:ℝ):ℂ)‖ < δ/4 at b
      rw [Complex.norm_real,Real.norm_eq_abs] at b
      rw [abs_of_nonneg (sq_nonneg r)] at b
      linarith only [b,room,δp]
    have la : |r^2*L| < a₀ := by
      have b := (co 3).trans_le (min_le_right ..)
      change ‖((r^2*L:ℝ):ℂ)‖ < δ/4 at b
      rw [Complex.norm_real,Real.norm_eq_abs] at b
      linarith only [b,room,δp]
    exact ⟨vsmall,la⟩
  have stages (w : Wing) (L) (hl : L ∈ Icc U.Llo U.Lhi) :
      ∀ᶠ l in 𝓝 L, BranchRegular T J U w d (r^2) h l := by
    obtain ⟨vsmall,la⟩ := fieldRoom L hl
    obtain ⟨row,_,_,_⟩ := oriented_bounds T w (F.order θ.1 θ.2) rows inv weights
    have budget : |w.sign*h| *T₀*Kf ≤ 1/2 := by
      rw [show |w.sign*h| = h by cases w <;> simp [Wing.sign,abs_of_pos hh.1]]
      nlinarith only [(le_div_iff₀ (by positivity : 0 < 2*T₀*Kf)).mp ht]
    have near : ∀ᶠ l in 𝓝 L, |r^2*l| < a₀ :=
      (show Continuous (fun l : ℝ => |r^2*l|) by fun_prop).continuousAt.eventually_lt continuousAt_const la
    filter_upwards [near] with l hl
    exact branch_regular hΩ hn box hj regRate region dp da ⟨sq_nonneg r,ν1⟩ vsmall hl hh.1.le row budget
  refine ⟨S,e,a,N,y,?_⟩
  dsimp only
  intro w
  let g := (parent w).mixed
  have reg := g.glued_regular hr.1 valid small (stages w) curve
  have zero := fun L hl => g.family.glued_section g.collar valid hr.1 small (L := L) hl
  have mesh : ArcMesh T J (φ J) U w d r h (S w) (a w) (N w) := by
    constructor
    intro L hl t ⟨tl,th⟩ i hi
    have ht : t ∈ Icc (3*U.δ/4) (a w L) := ⟨tl,th⟩
    have band := g.family.launch_band g.collar valid small hl
    have detL := det L hl
    have fields := fieldRoom L hl
    obtain ⟨row,back,wt,ord⟩ := oriented_bounds T w (F.order θ.1 θ.2) rows inv weights
    have raw : BoundedActualStep T J (φ J) U w d r h L A E :=
      bounded_actual_step hΩ hn box hj dp da region geo valid νpos hpos A1 (detL.trans Adet) Dp.le t1
        room' bSmall bStay regRate db lip row wt ord.2.1
    have coll := in_collar (U := U) w dp' (u := t) ⟨by linarith only [tl,dp'],by linarith only [th,band.2,dp']⟩ hl
    have vbd : |S w (base w L t)| ≤ A :=
      (collar_choice_height box hΩ hn hj g.collar valid (crit J hj) region da νpos hh.1 fields.1 fields.2.le
        detL rows weights (F.order θ.1 θ.2).2.1 bSmall bError coll.1 hl).trans (le_max_left ..)
    obtain ⟨m,live,kept⟩ := retained_mesh g.family g.collar valid hr.1 rv hh.1 Ep.le ℓp.le mpref.le
      small δ1 capν caph h6 Mbudget detL ref raw (show E+3*(Mref*(1+W)) ≤ force from le_rfl) Fp.le
      (show 8*(ℓ*U.driftHi+E)/U.δ ≤ K₀ from le_rfl) (show K₀+12*force ≤ Kt from le_rfl) capKt hl ht vbd
    have slice := field_slice hΩ hn box (by norm_num) hj ⟨νpos.1.le,νpos.2⟩ fields.1 fields.2.le
    exact arc_edge_mesh g.family valid geo ref hr.1 hh.1 dp region band.2.le rroom detL mpref.le Mbudget
      t1 box.bound_one row back wt bSmall bTravel
      (fun u hu => slice.bounded u (hu.trans da)) (fun u v hu hv => slice.lip u v (hu.trans da) (hv.trans da)) hl ht live kept hi
  have branches (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) (u : ℝ) (hu : u ∈ Icc (0:ℝ) (2*U.δ)) :
      let p : Plane := (outward w*u,gluedHeight T J (φ J) U w d r h (S w) (a w) (N w) (u,L))
      p ∈ U.stageRegion ∧
        (∃! q, branch T (vector J (r^2) (r^2*L)) U.stageRegion 1 h p q) ∧
        (∃! q, branch (inverseTable T) (vector J (r^2) (r^2*L)) U.stageRegion (-1) h p q) := by
    let p : Plane := (outward w*u,gluedHeight T J (φ J) U w d r h (S w) (a w) (N w) (u,L))
    let V := vector J (r^2) (r^2*L)
    change p ∈ _ ∧ (∃! q, branch T V _ 1 h p q) ∧ (∃! q, branch (inverseTable T) V _ (-1) h p q)
    by_cases outer : U.δ/2 ≤ u
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,sel⟩ := g.collar
      let z := base w L u
      have hz : z ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi := by
        refine ⟨?_,hl⟩
        cases w <;> simp only [z,base,outward,collar,neg_one_mul,one_mul,mem_Icc] <;>
          constructor <;> linarith only [outer,hu.2]
      have eq : p = collarGraphPoint (φ J) (r^2) (S w) z := by
        unfold p gluedHeight
        rw [ite_eq_right (not_lt_of_ge outer)]
        rfl
      rw [eq]
      have law := sel.location.physical_branches hz
      exact ⟨valid.2.2.2.2.2.2.2 (sel.region z hz),
        ⟨_,(law.2.2.2.2.1 _).mpr rfl,fun q hq => (law.2.2.2.2.1 q).mp hq⟩,
        ⟨_,(law.2.2.2.2.2 _).mpr rfl,fun q hq => (law.2.2.2.2.2 q).mp hq⟩⟩
    · obtain ⟨i,hi,t,tt,hit⟩ := g.reads hr.1 (b := (u,L)) hl
        ⟨hu.1,by linarith only [outer,g.family.length_pos L hl,dp']⟩
      change i ≤ N w L+1 at hi
      change t ∈ Icc (3*U.δ/4) (a w L) at tt
      change (phaseImage T J (φ J) w d r h (S w) i (t,L)).1 = u at hit
      have same := g.family.glued_point g.collar valid hr.1 small hl hi tt
      change point T J (φ J) w d r h (S w) i (t,L) =
        (outward w*(phaseImage T J (φ J) w d r h (S w) i (t,L)).1,
          gluedHeight T J (φ J) U w d r h (S w) (a w) (N w)
            ((phaseImage T J (φ J) w d r h (S w) i (t,L)).1,L)) at same
      rw [hit] at same
      have safe : ‖point T J (φ J) w d r h (S w) i (t,L)‖ ≤ d/2 := by
        by_cases ii : i ≤ N w L
        · exact (mesh.edges L hl t tt i ii).2.1
        · have eq : i = N w L+1 := by omega
          rw [eq]; exact (mesh.edges L hl t tt (N w L) le_rfl).2.2.1
      change point T J (φ J) w d r h (S w) i (t,L) = p at same
      have pn : ‖p‖ ≤ d/2 := same ▸ safe
      have fields := fieldRoom L hl
      have slice := field_slice hΩ hn box (by norm_num) hj ⟨νpos.1.le,νpos.2⟩ fields.1 fields.2.le
      have rate (v : Plane) (hv : ‖v‖ ≤ d) : ‖V v‖ ≤ Kf := slice.bounded v (hv.trans da)
      have secant (v u : Plane) (hv : ‖v‖ ≤ d) (hu : ‖u‖ ≤ d) :
          ‖V v-V u‖ ≤ Kf*‖v-u‖ := slice.lip v u (hv.trans da) (hu.trans da)
      obtain ⟨fw⟩ := stage_path T V dp hh.1.le t1 box.bound_one rows bSmall
        (bTravel.trans (by linarith)) rate secant p pn
      obtain ⟨bw⟩ := stage_path (inverseTable T) V dp hh.1.le t1 box.bound_one inv bSmall
        (bTravel.trans (by linarith)) rate secant p pn
      rw [region]
      have a₁ := fw.branch_iff (σ := 1) (by norm_num) hh.1.le le_rfl
      have a₂ := bw.branch_iff (σ := -1) (by norm_num) hh.1.le le_rfl
      exact ⟨mem_ball_zero_iff.mpr (pn.trans_lt (by linarith)),
        ⟨_,(a₁ _).mpr rfl,fun q hq => (a₁ q).mp hq⟩,
        ⟨_,(a₂ _).mpr rfl,fun q hq => (a₂ q).mp hq⟩⟩
  have actual : GluedWing T J (φ J) U w d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ (S w) (e w) (a w) (N w) (y w) :=
    ⟨parent w,fun L hl => g.family.launch_band g.collar valid small hl,mesh,branches,reg,fun L hl i hi t ht => g.family.glued_point g.collar valid hr.1 small hl hi ht,
      zero,fun L hl u hu => g.stopped_chain valid hr.1 small hl hu,
      fun L hl z hz => (parent w).glued_hessian_at hr.1 valid small (stages w) curve hl hz⟩
  refine ⟨actual,fun x hx L _ => (gluedSelection_agrees (T := T) (J := J) (φ := φ J) (U := U) (d := d)
    (r := r) (h := h) (S := S) (a := a) (N := N) w (L := L) hx.1).symm,
    gluedSelection_regular w reg,?_⟩
  intro L hl
  change gluedHeight T J (φ J) U w d r h (S w) (a w) (N w) (outward w*0,L) = y w L
  rw [mul_zero]; exact zero L hl

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
