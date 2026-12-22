module
public import RKPilot.GeneralTableau.BridgeCenteredHessian
import all RKPilot.GeneralTableau.ActualCollar
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.OverlapOrbit
import all RKPilot.GeneralTableau.BaseCritical

/-! Full centered second-jet transport on the actual retained RK wings.
The selection construction is exactly the one used in ActualMixedTransport.
Here the additional estimates are proved before packaging the witnesses,
so the mixed, pure detuning and spatial estimates all use the same collars
and section family. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Metric Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback CollarDetuning ReferenceJets
open scoped Topology ContDiff
noncomputable section

/-- The mixed-transport selection with its uniform physical reference
curvature, uncentered spatial estimate, and full centered joint Hessian. -/
structure HessianWing {n : ℕ} {ρ : Radii} (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform)
    (w : Wing) (d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ : ℝ) (S : Plane → ℝ) (e : Plane ≃ₜ Plane)
    (a : ℝ → ℝ) (N : ℝ → ℕ) (y : ℝ → ℝ) : Prop where
  mixed : MixedWing T J φ U w d r h C ℓ B Bₗₗ Bₘ S e a N y
  radius_le_one : r ≤ 1
  reference : ∀ L ∈ Icc U.Llo U.Lhi, ∀ x, |x| < 2*U.δ →
    JetBound (𝕜 := ℝ) 2 KΓ (fun s => continuedReference J φ s L) x
  divided_spatial : ∀ L ∈ Icc U.Llo U.Lhi, ∀ t ∈ Icc (3*U.δ/4) (a L), ∀ i ≤ N L+1,
    let q := phaseImage T J φ w d r h S i
    ∀ g : TargetChart q (t,L),
      |secondVariation (fun s => dividedSlice φ w r L g.height (r*s)) ((q (t,L)).1/r) 1 1| ≤ Bᵥ*r
  hessian : ∀ L ∈ Icc U.Llo U.Lhi, ∀ t ∈ Icc (3*U.δ/4) (a L), ∀ i ≤ N L+1,
    let q := phaseImage T J φ w d r h S i
    ∀ g : TargetChart q (t,L),
      CenteredHessian (fun p : Plane => innerExcess J φ w r g.height p.1 p.2)
        ((q (t,L)).1/r,L) (Bᵥ*r+KΓ*r^2) (Bₗₗ*r) (Bₘ*r)

set_option maxHeartbeats 3200000 in
/-- The full Hessian in (S2.26), on both actual RK wings of the uniform
construction with independent h and r. The spatial contribution of the
reference is quadratic in r, even at zero and at a last crossed target.
All derivatives are read at the same fixed targets as the mixed estimate. -/
theorem uniform_actual_centered_hessian {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∃ Bₗₗ > (0:ℝ), ∃ Bₘ > (0:ℝ), ∃ Bᵥ > (0:ℝ), ∃ KΓ ≥ (1:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H,
        ∃ (S : Wing → Plane → ℝ) (e : Wing → Plane ≃ₜ Plane) (a : Wing → ℝ → ℝ)
          (N : Wing → ℝ → ℕ) (y : Wing → ℝ → ℝ), ∀ w,
          HessianWing (F.atParam θ) J (φ J) U w d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ (S w) (e w) (a w) (N w) (y w) := by
  classical
  obtain ⟨a₀,Kf,box⟩ := field_box hΩ hn (show (0:ℝ) < 1/128 by norm_num)
  obtain ⟨δ,δp,room,d8,ψ,Mref,mpref,curves⟩ := InnerReference.uniform hΩ hn box
  let Ω' : Radii := fun i => min (Ω i) (δ/4)
  have inner (i) : 0 < Ω' i ∧ Ω' i < ρ i := ⟨lt_min (hΩ i).1 (by positivity),(min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨R,Rp,H,Hp,K,kp,C,cp,F₁,fp,P,pp,M,mp,Kt,kt,E₂,ep₂,B₂,bp₂,ℓ,lp,U,φ,d,dp,valid,region,crit,win,dom,sel⟩ :=
    uniform_transport_data inner hn F CW A₀ ℓ₀
  let Lsize := 2+|U.Llo|+|U.Lhi|
  obtain ⟨KΓ,kΓ1,refCurv⟩ := uniform_reference_curvature hΩ hn box δp room mpref.le curves Lsize
  obtain ⟨D,d1,rates⟩ := uniform_rate_derivative hΩ hn box
  obtain ⟨T₀,t1,tables⟩ := A06.family_bounds F
  have tp := zero_lt_one.trans_le t1
  have kd := zero_lt_one.trans_le box.bound_one
  have Dp := zero_lt_one.trans_le d1
  have ud := valid.1
  let V := 2*T₀*Kf
  let E := 8*T₀*D
  let B := 144*(K+forcingCost C M F₁ Kt)
  let Q := F₁*(1+U.δ*Kt)+B*V
  let A := 4096*(1+Q)
  let Bₗₗ := 144*hessianBudget A (1+C) (B+M*U.δ) E (2*D) B₂ K
  let Bₘ := 144*mixedBudget U.δ C B M F₁ Kt V E (2*D) E₂ B₂+M
  let Bᵥ := spatialCost C E₂ B₂
  have bvp : 0 < Bᵥ := by dsimp [Bᵥ,spatialCost]; positivity
  let D₀ := P*(1+C)+20*C
  let R' := min R (min 1 (1/(4096*D₀)))
  let H' := min H (min 1 (min (U.δ/3) (1/(2*T₀*Kf))))
  have vp : 0 < V := by dsimp [V]; positivity
  have ep : 0 < E := by dsimp [E]; positivity
  have bp : 0 < B := by dsimp [B,forcingCost]; positivity
  have qp : 0 < Q := by dsimp [Q]; positivity
  have ap : 0 < A := by dsimp [A]; positivity
  have bp' : 0 < Bₗₗ := by dsimp [Bₗₗ,hessianBudget]; positivity
  have bmp : 0 < Bₘ := by dsimp [Bₘ,mixedBudget,spatialCost]; positivity
  have D₀p : 0 < D₀ := by dsimp [D₀]; positivity
  have rr : 0 < R' := by dsimp [R']; positivity
  have hh : 0 < H' := by dsimp [H']; positivity
  have radius {r} (hr : r ∈ Ioc 0 R') : r ∈ Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  have probe : ((d/2,0):Plane) ∈ U.stageRegion := by
    rw [region,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨by change |d/2| < d; rw [abs_of_pos (half_pos dp)]; linarith,by simpa using dp⟩
  have half : d/2 < δ/4 := by
    have co := dom R ⟨Rp,le_rfl⟩ U.Llo ⟨le_rfl,valid.2.1.le⟩ _ probe 0
    simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] using
      (co.trans_le (min_le_right ..) : ‖coords (d/2,0) (R^2) (R^2*U.Llo) 0‖ < δ/4)
  refine ⟨R',rr,H',hh,B,bp,Bₗₗ,bp',Bₘ,bmp,Bᵥ,bvp,KΓ,kΓ1,C,cp,ℓ,lp,U,φ,d,dp,valid,region,crit,
    fun J hj r hr => win J hj r (radius hr),fun r hr L hl p hx i => (dom r (radius hr) L hl p hx i).trans_le
      (min_le_left ..),?_⟩
  intro J hj θ r hr h ht
  obtain ⟨_,r1,rs⟩ := (by simpa only [R',le_min_iff] using hr.2 : r ≤ R ∧ r ≤ 1 ∧ r ≤ 1/(4096*D₀))
  obtain ⟨hH,h1,hδ,hT⟩ := (by simpa only [H',le_min_iff] using ht.2 :
    h ≤ H ∧ h ≤ 1 ∧ h ≤ U.δ/3 ∧ h ≤ 1/(2*T₀*Kf))
  have budget : D₀*r ≤ 1/4096 := by nlinarith only [(le_div_iff₀ (by positivity : 0 < 4096*D₀)).mp rs]
  have smallD : C*r ≤ 1/4096 := by
    dsimp only [D₀] at budget; nlinarith only [budget,mul_nonneg (by positivity : 0 ≤ P*(1+C)) hr.1.le,
      mul_nonneg cp.le hr.1.le]
  have smallM : P*(1+C)*r ≤ 1/4096 := by dsimp only [D₀] at budget; nlinarith only [budget,mul_nonneg cp.le hr.1.le]
  have ν1 : r^2 ≤ 1 := by nlinarith only [mul_le_mul r1 r1 hr.1.le zero_le_one]
  have travel : 3*(h*r^2) ≤ U.δ := by linarith only [hδ,mul_le_of_le_one_right ht.1.le ν1]
  let I := Icc U.Llo U.Lhi
  let lo := 3*U.δ/4
  let T := F.atParam θ
  obtain ⟨δU,agree⟩ := critical_agreement box hj valid region (crit J hj) room half
    (fun x hx => ⟨((curves J hj).1.2 x hx).1,((curves J hj).1.2 x hx).2.1⟩)
  obtain ⟨regRate,db,df⟩ := rates J hj
  obtain ⟨tan,curv⟩ := critical_tangent_bounds box (by norm_num) hj δp d8 room (curves J hj).1.2 regRate Dp.le df
  have germAt (x) (hx : |x| < 2*U.δ) : φ J =ᶠ[𝓝 x] ψ J := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy using agree y hy
  have analyticCurve (x) (hx : |x| < 2*U.δ) : ContDiffAt ℝ ω (φ J) x :=
    (((curves J hj).1.2 x (by linarith only [hx,δU,δp])).2.2.1).congr_of_eventuallyEq (germAt x hx)
  have curve (x) (hx : |x| < 2*U.δ) : ContDiffAt ℝ 2 (φ J) x ∧ |deriv (φ J) x| ≤ 1 ∧
      ‖iteratedFDeriv ℝ 2 (φ J) x‖ ≤ 2*D := by
    have germ := germAt x hx
    have x3 : |x| < 3*δ := by linarith only [hx,δU,δp]
    refine ⟨(analyticCurve x hx).of_le (by decide),?_,?_⟩
    · rw [germ.deriv_eq]; exact (norm_snd_le (criticalTangent (ψ J) x)).trans (tan x x3).1
    · rw [(germ.iteratedFDeriv ℝ 2).eq_of_nhds,norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ,iteratedDeriv_one]
      apply norm_deriv_le_of_lip' (by positivity)
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds x3] with y hy
      exact curv _ _ x3 hy
  have slopeBand (s) (hs : |s| < 2*U.δ) (nz : s ≠ 0) : deriv (φ J) s/s ∈ Icc 1 3 := by
    rw [(germAt s hs).deriv_eq]
    exact (curves J hj).2.slope s (by linarith only [hs,δU]) nz
  have linear (x) (hx : |x| < 2*U.δ) : |deriv (φ J) x| ≤ 3*|x| := by
    have away (s) (hs : |s| < 2*U.δ) (nz : s ≠ 0) : |deriv (φ J) s| ≤ 3*|s| := by
      have band := slopeBand s hs nz
      rw [← div_mul_cancel₀ (deriv (φ J) s) nz,abs_mul,abs_of_nonneg (by linarith only [band.1] : 0 ≤ deriv (φ J) s/s)]
      exact mul_le_mul_of_nonneg_right band.2 (abs_nonneg _)
    by_cases nx : x = 0
    · subst x
      have dc := (((curve 0 hx).1.derivWithin (m := 1) (by norm_num)).continuousAt).abs
      have rc : ContinuousAt (fun x : ℝ => 3*|x|) 0 := continuousAt_const.mul continuous_abs.continuousAt
      apply le_of_tendsto_of_tendsto (b := 𝓝[≠] (0:ℝ)) (dc.tendsto.mono_left nhdsWithin_le_nhds)
        (rc.tendsto.mono_left nhdsWithin_le_nhds)
      have near : ∀ᶠ s : ℝ in 𝓝 0, |s| < 2*U.δ := continuous_abs.continuousAt.eventually_lt continuousAt_const hx
      filter_upwards [self_mem_nhdsWithin,near.filter_mono nhdsWithin_le_nhds]
        with s nz hs using away s hs nz
    · exact away x hx nx
  have criticalField (x) (hx : |x| < 2*U.δ) : ContDiffAt ℝ ω (physicalRates J) (criticalPoint (φ J) x) := by
    have graph := (crit J hj).2.2 x (by simpa only [Set.mem_Icc,neg_mul] using abs_le.mp hx.le : x ∈ Icc (-2*U.δ) (2*U.δ))
    have nb : ‖((x,φ J x):Plane)‖ < d := mem_ball_zero_iff.mp (region ▸ valid.2.2.2.2.2.2.2 graph.2)
    have nr : ‖criticalPoint (φ J) x‖ ≤ a₀ := norm_prod_le_iff.mpr
      ⟨nb.le.trans (by linarith only [half,room,δp]),by change ‖(0:Plane)‖ ≤ _; simpa using box.radius_pos.le⟩
    exact regRate _ nr
  have transverse (x) (hx : |x| < 2*U.δ) : InnerReference.transverse J (φ J) x ≠ 0 := by
    have vert := ((curves J hj).2.vertical x (by linarith only [hx,δU])).2
    unfold InnerReference.transverse at vert ⊢
    rw [agree x hx]; linarith only [vert]
  have refReg (x) (hx : |x| < 2*U.δ) : DifferentiableAt ℝ (referenceSlope J (φ J)) x :=
    referenceSlope_differentiable ((curve x hx).1.differentiableAt (by decide))
      ((criticalField x hx).of_le (by decide)) (transverse x hx)
  have q0 : (parts J 0 0 (0,φ J 0)).2 = 0 := by
    rw [(crit J hj).1]
    exact (slow_axis_jet hn hj (fun i => by simpa using (hΩ i).1.trans (hΩ i).2)
      ((regRate 0 (by simpa using box.radius_pos.le)).differentiableAt (by decide))).1
  have m0 : deriv (φ J) 0 = 0 := by simpa using linear 0 (by simpa using (show 0 < 2*U.δ by positivity))
  suffices both : ∀ w, ∃ S e a N y, HessianWing T J (φ J) U w d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ S e a N y by
    choose S e a N y wing using both
    exact ⟨S,e,a,N,y,wing⟩
  intro w
  obtain ⟨S,e,c,hessS,ref,allL⟩ := sel J hj w θ r (radius hr) h ⟨ht.1,hH⟩
  have refSmooth (x l : ℝ) (hx : |x| < 2*U.δ) :=
    continued_reference_regular (L := l) hx analyticCurve criticalField q0 m0
      (fun s hs nz => (slopeBand s hs nz).1) transverse ref.2.1
  have physicalRef (x l : ℝ) (hx : |x| < 2*U.δ) (hl : l ∈ I) :
      JetBound (𝕜 := ℝ) 2 KΓ (fun s => continuedReference J (φ J) s l) x := by
    have lb : |l| ≤ Lsize := by
      dsimp [Lsize]
      apply abs_le.mpr
      constructor <;> linarith only [hl.1,hl.2,neg_abs_le U.Llo,le_abs_self U.Lhi,abs_nonneg U.Llo,abs_nonneg U.Lhi]
    exact ((refCurv J hj).2 x l (by linarith only [hx,δU]) lb).congr
      (continued_reference_germ (by positivity) hx agree (ref.2.1 l) ((refCurv J hj).1 l))
  have regS : ContDiff ℝ 2 S := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,selected⟩ := c
    exact selected.smooth
  have alpha (x) (hx : |x| < 2*U.δ) (nx : x ≠ 0) : |referenceSlope J (φ J) x| ≤ M*|x| := by
    simpa only [ref.1,sub_zero] using ref.2.2 x 0 hx (by simpa using (show 0 < 2*U.δ by positivity)) nx
  let q := phaseImage T J (φ J) w d r h S
  have data (L : ℝ) : ∃ a N y, L ∈ I →
      a ∈ Ioc lo (7*U.δ/8) ∧ inward w e L a = lo ∧ base w L a ∈ normalBase U w ∧
      (∀ t ∈ Icc lo a, EntranceJet J (φ J) S (outward w*t) L (r^2) K ∧ ContDiffAt ℝ 2 (φ J) (outward w*t)) ∧
      SectionArc T J (φ J) U w d r h L C S a N ∧
      (∃ j ≤ N+1, ∃ t ∈ Icc lo a, point T J (φ J) w d r h S j (t,L) = (0,y)) ∧
      ∀ i ≤ N, ∀ t ∈ Icc lo a, EdgeDomain J (φ J) U w (r^2) L
        (point T J (φ J) w d r h S i (t,L)) (point T J (φ J) w d r h S (i+1) (t,L)) ∧
        SpatialSecond (image T J (φ J) w d (r^2) h L) (arcCoordinates T J (φ J) w d r h L S i t) r h E₂ := by
    by_cases hl : L ∈ I
    · obtain ⟨_,_,_,_,_,_,a,ha,ea,inside,seed,N,_,arc,edges⟩ := allL L hl
      obtain ⟨y,hit,_⟩ := arc.sectionValue
      exact ⟨a,N,y,fun _ => ⟨ha,ea,inside,seed,arc,hit,edges⟩⟩
    · exact ⟨0,0,0,fun hin => (hl hin).elim⟩
  choose a N y spec using data
  have family : SectionFamily T J (φ J) U w d r h C S e a N y :=
    ⟨fun L hl => (spec L hl).2.1,fun L hl => (spec L hl).1.1,fun L hl => (allL L hl).2.2.1,
     fun L hl => (spec L hl).2.2.2.2.1,fun L hl => (spec L hl).2.2.2.2.2.1⟩
  have reg {L t i} (hl : L ∈ I) (hs : t ∈ Icc lo (a L)) (hi : i ≤ N L+1) :
      ContDiffAt ℝ 2 (q i) (t,L) := image_regular (allL L hl).1.self_of_nhds c
        ((spec L hl).2.2.2.1 t hs).2 (family.arc L hl) hi hs
  have bounds {L t} (hl : L ∈ I) (hs : t ∈ Icc lo (a L)) :
      ArcTransport T J (φ J) w d r h S (t,L) (N L) B ∧
      ∀ i ≤ N L+1, ∀ g : TargetChart (q i) (t,L),
        |secondVariation g.height (target (q i) (t,L)) (0,1) (0,1)| ≤ Bₗₗ*r^3 ∧
        MixedReading J (φ J) w r I g.height ((q i (t,L)).1) L Bₘ ∧
        CenteredMixedHessian (fun p : Plane => innerExcess J (φ J) w r g.height p.1 p.2) ((q i (t,L)).1/r,L) (Bₘ*r) ∧
        |secondVariation (fun s => dividedSlice (φ J) w r L g.height (r*s)) ((q i (t,L)).1/r) 1 1| ≤ Bᵥ*r ∧
        CenteredHessian (fun p : Plane => innerExcess J (φ J) w r g.height p.1 p.2)
          ((q i (t,L)).1/r,L) (Bᵥ*r+KΓ*r^2) (Bₗₗ*r) (Bₘ*r) := by
    obtain ⟨st,force,ord,ret,kr,jets,_⟩ := allL L hl
    obtain ⟨range,ea,_,seed,arc,_,edges⟩ := spec L hl
    have first := retained_arc_transport hr.1 r1 ht.1 h1 valid hl cp.le mp.le fp.le kt.le kp.le
      (budget.trans (by norm_num)) travel c st.self_of_nhds ref.2.2 force ord ea range hs ret kr jets arc
      (fun i hi => (edges i hi t hs).1) (seed t hs).1 (seed t hs).2
    refine ⟨first,?_⟩
    have par := dom r (radius hr) L hl _ probe
    have coordBound (j : Fin 4) := (par j).trans_le (min_le_right ..)
    have νd : r^2 < δ/4 := by
      simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)] using coordBound 2
    have ld : |r^2*L| < δ/4 := by simpa [coords,Complex.norm_real,Real.norm_eq_abs] using coordBound 3
    have pars : ‖((r^2,r^2*L):Plane)‖ ≤ a₀/2 := norm_prod_le_iff.mpr
      ⟨(abs_of_nonneg (sq_nonneg r)).trans_le (by linarith),by change |r^2*L| ≤ _; linarith⟩
    obtain ⟨row,inv,wt⟩ := tables θ
    obtain ⟨rows,_,weights,_⟩ := oriented_bounds T w (F.order θ.1 θ.2) row inv wt
    have small : |w.sign*h| *T₀*Kf ≤ 1/2 := by
      rw [show |w.sign*h| = h by cases w <;> simp [Wing.sign,abs_of_pos ht.1]]
      nlinarith only [(le_div_iff₀ (by positivity : 0 < 2*T₀*Kf)).mp hT]
    have raw (i) (hi : i ≤ N L) := physical_cell_hessian hΩ hn box hj regRate db Dp.le df region dp
      (by linarith only [half,room,δp]) ⟨sq_nonneg r,ν1⟩ pars ht.1.le tp.le rows weights small
      ((arc.edge i hi t hs _).mpr rfl)
    have hv : |(((0,1):Plane)).1| ≤ A*r^2 := by simp; positivity
    have vertical (i) (hi : i ≤ N L) :
        |(fderiv ℝ (cell T J w d (r^2) h) (q i (t,L),L) ((0,1),0)).1| ≤ V*h := by
      have rawV := (raw i hi (((0,1),0):Plane × ℝ)).1
      change |(fderiv ℝ (cell T J w d (r^2) h) (q i (t,L),L) ((0,1),0)).1-0| ≤
        V*h*max ‖((0,1):Plane)‖ |r^2*0| at rawV
      simpa [Prod.norm_def] using rawV
    have mixedRaw (i) (hi : i ≤ N L) := physical_cell_mixed hΩ hn box hj regRate db Dp.le df region dp
      (by linarith only [half,room,δp]) ⟨sq_nonneg r,ν1⟩ pars ht.1.le tp.le rows weights small
      ((arc.edge i hi t hs _).mpr rfl)
    have mixed (j) (hj : j ≤ N L+1) := retained_mixed_height hr.1 r1 ht.1 h1 valid hl cp.le bp.le mp.le fp.le kt.le vp.le
      ep.le (by positivity : 0 ≤ 2*D) ep₂.le bp₂.le travel c regS hessS
      (fun x hx => ⟨(curve x hx).1,linear x hx,(curve x hx).2.2⟩) alpha st.self_of_nhds ord ea ret force
      arc range hs first (fun i hi => edges i hi t hs) (fun i hi => ⟨vertical i hi,mixedRaw i hi⟩) j hj
    have physicalCurve (j) (hj : j ≤ N L+1) : ContDiffAt ℝ 2 (φ J) (point T J (φ J) w d r h S j (t,L)).1 :=
      (signed_distance w (point T J (φ J) w d r h S j (t,L))) ▸ (curve _ (mixed j hj).1).1
    have uncentered := retained_spatial_curvature hr.1 r1 ht.1.le ep₂.le cp.le bp₂.le regS hessS
      arc range.1 hs st.self_of_nhds (fun j hj => reg hl hs hj) physicalCurve
      (fun j hj => (edges j hj t hs).2) first
    intro i hi g
    have sm := reg hl hs hi
    have pure := retained_detuning_hessian hr.1 r1 ht.1 h1 valid hl cp.le fp.le kp.le mp.le bp.le
      ep.le (by positivity : 0 ≤ 2*D) bp₂.le ap smallD smallM (by dsimp [A]; linarith : Q ≤ A/4096) travel
      c regS hessS curve alpha st.self_of_nhds ord ea ret kr jets force arc range hs (seed t hs).1 first
      (fun i hi => ⟨vertical i hi,fun v => (raw i hi v).2⟩) i hi g (0,1) hv (by norm_num)
    have inside := (mixed i hi).1
    have reading := mixed_reading_of_height hr.1 mp.le (g.height_smooth sm) valid.2.1 hl ((mixed i hi).2 g)
      (refReg _ inside) (referenceSlope_deriv_bound mp.le inside ref.2.2)
    have mixedHess := centered_mixed_hessian hr.1 (g.height_smooth sm) (curve _ inside).1
      (refSmooth _ L inside) valid.2.1 hl reading
    have dividedReg := (inner_spatial_curvature hr.1 g sm (physicalCurve i hi)
      (projection_positive arc hi hs sm)).2.2.2
    have xr : r*((q i (t,L)).1/r) = (q i (t,L)).1 := by field_simp [ne_of_gt hr.1]
    have refJet : JetBound (𝕜 := ℝ) 2 KΓ (fun x => continuedReference J (φ J) x L)
        (outward w*(r*((q i (t,L)).1/r))) := by
      rw [xr]
      exact physicalRef _ L inside hl
    have zz := centered_spatial_component mixedHess.regular dividedReg (uncentered i hi g) refJet
    have ll : |derivWithin (derivWithin (innerExcess J (φ J) w r g.height ((q i (t,L)).1/r)) I) I L| ≤ Bₗₗ*r := by
      rw [fixed_target_excess_hessian hr.1 (g.height_smooth sm) valid.2.1 hl,abs_div,
        abs_of_pos (sq_pos_of_pos hr.1),div_le_iff₀ (sq_pos_of_pos hr.1)]
      exact pure.trans_eq (by ring)
    exact ⟨pure,reading,mixedHess,uncentered i hi g,
      centered_full_hessian mixedHess zz ll valid.2.1 hl⟩
  have sectionAt (L) (hl : L ∈ I) : ContDiffWithinAt ℝ 2 y I L ∧
      |derivWithin y I L| ≤ B*r^3 ∧ |derivWithin (derivWithin y I) I L| ≤ Bₗₗ*r^3 := by
    obtain ⟨t,⟨hs,hit⟩,_⟩ := (family.arc L hl).phase
    obtain ⟨g,germ⟩ := selected_section_germ hr.1 hl c family (allL L hl).1
      (fun s hs => ((spec L hl).2.2.2.1 s hs).2) (spec L hl).2.2.1 hs hit
    let j := N L+1
    have sm := reg hl hs (le_refl j)
    have pos := projection_positive (family.arc L hl) (le_refl j) hs sm
    have zero : (q j (t,L)).1 = 0 := by change outward w*_ = 0; rw [hit,mul_zero]
    have sec := section_derivatives g sm pos zero valid.2.1 hl germ
    obtain ⟨first,second⟩ := bounds hl hs
    have est := first.1 j le_rfl
    change |(_-phaseSlope (q j) (t,L)*_)/r^2-referenceSlope J (φ J) (outward w*(q j (t,L)).1)| ≤ B*r at est
    rw [zero,mul_zero,ref.1,sub_zero,abs_div,abs_of_pos (sq_pos_of_pos hr.1),div_le_iff₀ (sq_pos_of_pos hr.1)] at est
    have atZero : target (q j) (t,L) = (0,L) := Prod.ext zero rfl
    refine ⟨sec.1,?_,?_⟩
    · rw [sec.2.1]; exact est.trans_eq (by ring)
    · rw [closed_slice_hessian (atZero ▸ g.height_smooth sm) valid.2.1 hl germ,← atZero]
      exact (second j le_rfl g).1
  have wing : MixedWing T J (φ J) U w d r h C ℓ B Bₗₗ Bₘ S e a N y := by
    refine ⟨c,family,ref.2.1,fun L hl => (sectionAt L hl).1,?_,?_,?_,?_,?_,?_⟩
    · exact fun L hl => inner_target_cover (family.arc L hl) (family.length_pos L hl).le fun i hi t hs => reg hl hs hi
    · intro L hl
      obtain ⟨_,one,two⟩ := sectionAt L hl
      exact ⟨one,two,(ActualTransportBoundsReadback.zero_second_scale I hr.1 ref.1).mpr two⟩
    · exact fun L hl i _ g k => seam_target_jet c (allL L hl).1 (spec L hl).2.2.1 (family.endpoint L hl) i g k
    · intro L hl
      let j := N L+1
      have slopeAt (t) (hs : t ∈ Icc lo (a L)) (hit : (arcPoint T J (φ J) w d r h L S j t).1 = 0)
          (g : TargetChart (q j) (t,L)) :
          HasDerivWithinAt family.zeroSlope (secondVariation g.height (0,L) (1,0) (0,1)) I L ∧
          |secondVariation g.height (0,L) (1,0) (0,1)| ≤ Bₘ*r^2 := by
        have zero : (q j (t,L)).1 = 0 := by change outward w*_ = 0; rw [hit,mul_zero]
        have p0 : target (q j) (t,L) = (0,L) := Prod.ext zero rfl
        have germ := selected_zero_slope_germ hr.1 hl c family (fun l hI => (allL l hI).1)
          (fun l hI s hs => ((spec l hI).2.2.2.1 s hs).2) (spec L hl).2.2.1 hs hit g
        have read := ((bounds hl hs).2 j le_rfl g).2.1
        rw [zero] at read
        exact ⟨mixed_section_derivative (p0 ▸ g.height_smooth (reg hl hs le_rfl)) hl germ,read.physical_bound⟩
      obtain ⟨t,⟨hs,hit⟩,_⟩ := (family.arc L hl).phase
      obtain ⟨g⟩ := target_chart (reg hl hs (le_refl j)) (projection_positive (family.arc L hl) (le_refl j) hs (reg hl hs le_rfl))
      obtain ⟨dh,bound⟩ := slopeAt t hs hit g
      exact ⟨dh.derivWithin (uniqueDiffOn_Icc valid.2.1 L hl) ▸ bound,fun t hs hit g => (slopeAt t hs hit g).1⟩
    · intro L hl t hs i hi
      have sm := reg hl hs hi
      have pos := projection_positive (family.arc L hl) hi hs sm
      obtain ⟨first,jet⟩ := bounds hl hs
      refine ⟨target_chart sm pos,fun g => ⟨?_,?_,(jet i hi g).2.1⟩⟩
      · have hd := (innerExcess_derivative (J := J) (φ := φ J) (w := w) hr.1 g sm).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc valid.2.1 L hl)
        rw [hd,← phaseDetuning_eq g sm pos]; exact first.1 i hi
      · rw [fixed_target_excess_hessian hr.1 (g.height_smooth sm) valid.2.1 hl,abs_div,
          abs_of_pos (sq_pos_of_pos hr.1),div_le_iff₀ (sq_pos_of_pos hr.1)]
        exact (jet i hi g).1.trans_eq (by ring)
    · exact fun L hl t hs i hi g => ((bounds hl hs).2 i hi g).2.2.1
  refine ⟨S,e,a,N,y,wing,r1,?_,?_,?_⟩
  · exact fun L hl x hx => physicalRef x L hx hl
  · exact fun L hl t hs i hi g => ((bounds hl hs).2 i hi g).2.2.2.1
  · exact fun L hl t hs i hi g => ((bounds hl hs).2 i hi g).2.2.2.2

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
