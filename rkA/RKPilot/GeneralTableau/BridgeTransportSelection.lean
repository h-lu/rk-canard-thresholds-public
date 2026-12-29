module
public import RKPilot.GeneralTableau.BridgeReferenceSlope
public import RKPilot.GeneralTableau.BridgeSpatialStages
import all RKPilot.GeneralTableau.BridgeDetuningSelection
import all RKPilot.GeneralTableau.InnerProjectionBounds
import all RKPilot.GeneralTableau.ActualZeroSection
import all RKPilot.GeneralTableau.ActualTangent
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.OverlapOrbit

/-! Retain the mesh, normal column and reference coefficient on the same
selected graph as the sharp entrance and centered forcing. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Metric Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open CollarDetuning
open scoped Topology ContDiff
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {F : Family}

/-- The constants precede the datum, wing and tableau. The graph and its
base are selected once for the whole closed detuning interval. -/
theorem uniform_transport_data (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ K > (0:ℝ), ∃ C > (0:ℝ), ∃ F₁ > (0:ℝ), ∃ P > (0:ℝ), ∃ M₁ > (0:ℝ), ∃ Kt > (0:ℝ),
      ∃ E₂ > (0:ℝ), ∃ B₂ > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ w (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∃ S e,
        CollarChoice (F.atParam θ) J (φ J) U w d r h ℓ S e ∧
        (∀ z, ‖iteratedFDeriv ℝ 2 S z‖ ≤ B₂) ∧
        (referenceSlope J (φ J) 0 = 0 ∧
          (∀ l, Tendsto (fun x => collarGamma J (φ J) (x,l)) (𝓝[≠] (0:ℝ)) (𝓝 (continuedReference J (φ J) 0 l))) ∧
          ∀ x y, |x| < 2*U.δ → |y| < 2*U.δ → x ≠ 0 →
          |referenceSlope J (φ J) x-referenceSlope J (φ J) y| ≤ M₁*|x-y|) ∧
        ∀ L ∈ Icc U.Llo U.Lhi,
          (∀ᶠ l in 𝓝 L, BranchRegular (F.atParam θ) J U w d (r^2) h l) ∧
          ForcingOnTube (F.atParam θ) J (φ J) U w d r h L F₁ ∧ StrictMono (inward w e L) ∧
          ArcRetention (F.atParam θ) J (φ J) U w d r h L Kt S e ∧ Kt*r ≤ 1/128 ∧
          JetTube (F.atParam θ) J (φ J) U w d r h L Kt P ∧
          ∃ a ∈ Ioc (3*U.δ/4) (7*U.δ/8), inward w e L a = 3*U.δ/4 ∧ base w L a ∈ normalBase U w ∧
            (∀ t ∈ Icc (3*U.δ/4) a, EntranceJet J (φ J) S (outward w*t) L (r^2) K ∧
              ContDiffAt ℝ 2 (φ J) (outward w*t)) ∧
            ∃ N > 0, SectionArc (F.atParam θ) J (φ J) U w d r h L C S a N ∧
              ∀ i ≤ N, ∀ t ∈ Icc (3*U.δ/4) a,
                let p := point (F.atParam θ) J (φ J) w d r h S i (t,L)
                let dest := point (F.atParam θ) J (φ J) w d r h S (i+1) (t,L)
                EdgeDomain J (φ J) U w (r^2) L p dest ∧
                SpatialSecond (image (F.atParam θ) J (φ J) w d (r^2) h L) (coordinates (φ J) w r p) r h E₂ := by
  obtain ⟨a,Kf,box⟩ := field_box hΩ hn (show (0:ℝ) < 1/128 by norm_num)
  obtain ⟨δ,δp,margin,d8,ψ,M,Mp,curves⟩ := InnerReference.uniform hΩ hn box
  let Ω' : Radii := fun i => min (Ω i) (δ/4)
  have inner (i) : 0 < Ω' i ∧ Ω' i < ρ i :=
    ⟨lt_min (hΩ i).1 (by positivity),(min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨R,Rp,H,Hp,κ,κp,C₀,cp₀,ℓ,lp,M₀,_,Bc,_,B₂,Bp₂,A,ap,U,φ,d,dp,χ,Kχ,_,σ,sp,
    Ks,ks,_,_,Kt,kt,_,valid,region,_,_,crit,cut,win,dom,selection⟩ := uniform_actual_inner_tube inner hn F CW A₀ ℓ₀
  have ud := valid.1
  have probe : ((d/2,0) : Plane) ∈ U.stageRegion := by
    rw [region,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨by change |d/2| < d; rw [abs_of_pos (half_pos dp)]; linarith,by simpa using dp⟩
  have co := dom R ⟨Rp,le_rfl⟩ U.Llo ⟨le_rfl,valid.2.1.le⟩ _ probe 0
  have half : d/2 < δ/4 := by
    simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] using
      (co.trans_le (min_le_right ..) : ‖coords (d/2,0) (R^2) (R^2*U.Llo) 0‖ < δ/4)
  have da : d ≤ a := by linarith
  have a1 := (le_max_left 1 A₀).trans ap.le
  let W := 2+|U.Llo|+|U.Lhi|
  let A' := max A (2+M*(1+W))
  obtain ⟨R₁,rp₁,H₁,hp₁,E,ep,raw⟩ := reference_raw hΩ hn F box δp margin d8
    (fun J hJ => (curves J hJ).1.2) valid (a1.trans (le_max_left _ (2+M*(1+W))))
  let P := projectionConstant E (M*(1+W)) Kt
  let B := 8*P+4+ℓ
  let gain := 16*(2*P+1)
  let Z := P*(1+B+gain)+B+3*gain+P
  let k := C₀*(1+ℓ)
  let K₀ := (Ks+3*ℓ)/κ
  let K₂ := curvatureCost κ C₀ ℓ B₂ E
  let K := max K₀ (max K₂ (2*K₀/(U.Lhi-U.Llo)+K₂*(U.Lhi-U.Llo)))
  have wp : 0 ≤ W := by dsimp [W]; positivity
  have ep' := zero_lt_one.trans_le ep
  have pp : 0 < P := by dsimp [P,projectionConstant]; positivity
  have ℓp := zero_lt_one.trans_le ((le_max_left ..).trans lp.le)
  have bp : 0 < B := by dsimp [B]; positivity
  have gp : 0 < gain := by dsimp [gain]; positivity
  have zp : 0 < Z := by dsimp [Z]; positivity
  have kp : 0 < k := by dsimp [k]; positivity
  have p₀ : 0 < K₀ := by dsimp [K₀]; positivity
  have p₂ : 0 ≤ K₂ := by dsimp [K₂,curvatureCost,forcingCost]; positivity
  obtain ⟨D,D1,jets⟩ := uniform_rate_derivative hΩ hn box
  obtain ⟨Bt,bt,tables⟩ := A06.family_bounds F
  have btp := zero_lt_one.trans_le bt
  have kfp := zero_lt_one.trans_le box.bound_one
  let R' := min R (min R₁ (min 1 (min (δ/4) (min (1/(P*(1+B+gain)^2)) (1/(128*Kt))))))
  let H' := min H (min H₁ (min (1/6) (min (U.δ/24) (min (1/(72*E))
      (min (1/κ) (min (1/k) (1/(2*Bt*Kf))))))))
  have rr : 0 < R' := by dsimp [R']; positivity
  have hh : 0 < H' := by dsimp [H']; positivity
  have rR {r : ℝ} (hr : r ∈ Ioc 0 R') : r ∈ Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  have width := sub_pos.mpr valid.2.1
  have fp : 0 < forcingConstant E M (U.Lhi-U.Llo) := by unfold forcingConstant; positivity
  refine ⟨R',rr,H',hh,K,p₀.trans_le (le_max_left ..),Z,zp,_,fp,P,pp,3*M,by positivity,Kt,kt,E,ep',B₂,Bp₂,ℓ,lp,U,φ,d,dp,valid,region,crit,
    fun J hJ r hr => win J hJ r (rR hr),fun r hr L hL p hx i => (dom r (rR hr) L hL p hx i).trans_le (min_le_left ..),?_⟩
  intro J hJ w θ r hr h ht
  obtain ⟨_,rraw,r1,rs,rj,rk⟩ := (by simpa only [R',le_min_iff] using hr.2 :
      r ≤ R ∧ r ≤ R₁ ∧ r ≤ 1 ∧ r ≤ δ/4 ∧ r ≤ 1/(P*(1+B+gain)^2) ∧ r ≤ 1/(128*Kt))
  obtain ⟨hH,hraw,hs,hδ,hE,hκ,hk,hstage⟩ := (by simpa only [H',le_min_iff] using ht.2 :
    h ≤ H ∧ h ≤ H₁ ∧ h ≤ 1/6 ∧ h ≤ U.δ/24 ∧ h ≤ 1/(72*E) ∧ h ≤ 1/κ ∧ h ≤ 1/k ∧ h ≤ 1/(2*Bt*Kf))
  have ν1 : r^2 ≤ 1 := by nlinarith only [mul_le_mul r1 r1 hr.1.le zero_le_one]
  have travel : 3*(h*r^2) ≤ U.δ/8 := by linarith only [hδ,mul_le_of_le_one_right ht.1.le ν1]
  have mesh : h*r ≤ 1/2 := (mul_le_of_le_one_right ht.1.le r1).trans (by linarith only [hs])
  have sm : P*r*(1+B+gain)^2 ≤ 1 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0 < P*(1+B+gain)^2)).mp rj]
  have kr : Kt*r ≤ 1/128 := by nlinarith only [(le_div_iff₀ (by positivity : 0 < 128*Kt)).mp rk]
  have raw' := raw J hJ θ w r ⟨hr.1,rraw⟩ h ⟨ht.1,hraw⟩
  have transv : rawSecondOnBox (F.atParam θ) J (ψ J) (referenceBox U δ a) w a (r^2) h A E := by
    intro z hz v hv
    have vb : |v| ≤ A'+1 := hv.trans (add_le_add (le_max_left ..) le_rfl)
    exact ⟨raw'.physical z hz v vb,raw'.transverse z hz v vb⟩
  obtain ⟨Q,_,_,_,_,sel⟩ := selection J hJ w
  obtain ⟨E₀,P₀,D₀,S,e,c,laws⟩ := sel θ r (rR hr) h ⟨ht.1,hH⟩
  have collar : CollarChoice (F.atParam θ) J (φ J) U w d r h ℓ S e :=
    ⟨A,κ,C₀,M₀,Bc,B₂,_,χ w,Q,E₀,P₀,D₀,c⟩
  obtain ⟨roomU,agree⟩ := critical_agreement box hJ valid region (crit J hJ) margin half
    (fun x hx => ⟨((curves J hJ).1.2 x hx).1,((curves J hJ).1.2 x hx).2.1⟩)
  have uD : 2*U.δ < d := by
    have pt := (crit J hJ).2.2 (2*U.δ) ⟨by linarith only [ud],le_rfl⟩
    have bound := mem_ball_zero_iff.mp (region ▸ valid.2.2.2.2.2.2.2 pt.2)
    exact (le_abs_self _).trans_lt ((norm_fst_le _).trans_lt bound)
  have small : C₀*h*r^2*(1+ℓ) ≤ 1 := by
    have b := (le_div_iff₀ kp).mp hk
    have m := mul_le_of_le_one_right (mul_nonneg ht.1.le kp.le) ν1
    dsimp only [k] at b m; nlinarith only [b,m]
  have curvature {t u : ℝ} (hl : t ∈ Icc U.Llo U.Lhi) (hu : u ∈ Icc (5*U.δ/8) (7*U.δ/8)) :
      |secondVariation S (base w t u) detuning detuning| ≤ K₂*r^2 := by
    apply interior_curvature c (cut w) ud ⟨sq_nonneg _,ν1⟩ ht.1 κp cp₀.le ep'.le _ small _ hu
    · linarith only [(le_div_iff₀ κp).mp hκ]
    · intro v hv
      exact selected_transverse c (cut w) (laws t hl).1 transv region da valid roomU agree sp.le
        (mul_nonneg ht.1.le (sq_nonneg r)) travel hl hv
  refine ⟨S,e,collar,c.second,⟨referenceSlope_zero hn hJ (fun i => by simpa using (hΩ i).1.trans (hΩ i).2)
    (crit J hJ).1,?_,?_⟩,?_⟩
  · have ref := InnerReference.on_selected box hJ valid region (crit J hJ) uD da
        (by linarith only [half,δp]) margin δp (curves J hJ).1.2 (curves J hJ).2
    have germ : φ J =ᶠ[𝓝 0] ψ J := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (by simpa using (show 0 < 2*U.δ by positivity) : |(0:ℝ)| < 2*U.δ)] with x hx using agree x hx
    have zreg := ((curves J hJ).1.2 0 (by simpa using (show 0 ≤ 3*δ by positivity))).2.2.1
    apply continuedReference_limit ref ud Mp.le (zreg.continuousAt.congr_of_eventuallyEq germ)
    rw [show criticalPoint (φ J) 0 = 0 by simp [criticalPoint,(crit J hJ).1]]
    exact ((jets J hJ).1 0 (by simpa using box.radius_pos.le)).of_le (by decide)
  · intro x y hx hy nx
    have coeff (s) (hs : |s| < 2*U.δ) : referenceSlope J (φ J) s = referenceSlope J (ψ J) s := by
      simp only [referenceSlope_eq,InnerReference.transverse,agree s hs]
    rw [coeff x hx, coeff y hy]
    have atZero : criticalPoint (ψ J) 0 = 0 := by simp [criticalPoint,(curves J hJ).1.1]
    apply referenceSlope_change (curves J hJ).2 (by positivity)
      (((curves J hJ).1.2 0 (by simpa using (show 0 ≤ 3*δ by positivity))).2.2.1.continuousAt) _ _ _ nx
    · rw [atZero]
      exact ((jets J hJ).1 0 (by simpa using box.radius_pos.le)).of_le (by decide)
    · linarith only [hx,uD,half,δp]
    · linarith only [hy,uD,half,δp]
  intro L hL
  obtain ⟨patch,_,tube,arc⟩ := laws L hL
  have lw : |L| ≤ W := by dsimp [W]; apply abs_le.mpr; constructor <;>
    linarith only [hL.1,hL.2,neg_abs_le U.Llo,le_abs_self U.Lhi,abs_nonneg U.Llo,abs_nonneg U.Lhi]
  have ext := (curves J hJ).2
  have ref : InnerReference.Bounds J (ψ J) δ M := {
    speed := fun x hx => ext.speed x (by linarith)
    slope := fun x hx => ext.slope x (by linarith)
    vertical := fun x hx => ext.vertical x (by linarith)
    fast := fun x l b hx => ext.fast x l b (by linarith)
    height := fun x l hx => ext.height x l (by linarith)
    change := fun x y l hx hy => ext.change x y l (by linarith) (by linarith) }
  obtain ⟨center,cells⟩ := transfer_projection raw' ref tube agree region da ud (by linarith)
    (by linarith) (le_max_right ..) lw Mp.le kt.le ep hr.1 ht.1 hs
    (by linarith only [(le_div_iff₀ (by positivity : 0 < 72*E)).mp hE]) (by linarith only [travel,ud]) hL
  obtain ⟨b,hb,eb,N,nz,sec⟩ := section_of_interval hr.1 ht.1 ud sp pp.le (by dsimp [B]; linarith : 1 ≤ B)
    (by dsimp [B]; linarith) (le_refl gain) (by dsimp [B]; linarith) sm mesh kr travel collar patch arc center cells
  have bmax : b ≤ 7*U.δ/8 := by linarith only [hb.2,travel]
  have smooth (x) (hx : |x| < 2*U.δ) : ContDiffAt ℝ 2 (φ J) x := by
    have reg := ((curves J hJ).1.2 x (by linarith only [hx,uD,half,δp])).2.2.1
    apply (reg.of_le (by decide)).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy using agree y hy
  have par := dom r (rR hr) L hL _ probe
  have νa : r^2 ≤ a := by
    have b := (par 2).trans_le (min_le_right ..)
    change ‖((r^2:ℝ):ℂ)‖ < δ/4 at b
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at b; linarith
  have la : |r^2*L| < a := by
    have b := (par 3).trans_le (min_le_right ..)
    change ‖((r^2*L:ℝ):ℂ)‖ < δ/4 at b
    rw [Complex.norm_real,Real.norm_eq_abs] at b; linarith
  obtain ⟨rw0,inv,wt⟩ := tables θ
  have row := (oriented_bounds (F.atParam θ) w (F.order θ.1 θ.2) rw0 inv wt).1
  have time : |w.sign*h| = h := by cases w <;> simp [Wing.sign,abs_of_pos ht.1]

  refine ⟨?_,?_,patch.ordered,arc,kr,cells,b,⟨by linarith only [hb.1,mul_pos ht.1 (sq_pos_of_pos hr.1)],bmax⟩,eb,
    band_inside valid (σ := 0) (by linarith only [ud]) hL ⟨by linarith only [hb.1,ud,mul_nonneg ht.1.le (sq_nonneg r)],
      by linarith only [bmax,ud]⟩,?_,N,nz,sec,
    ?_⟩
  · filter_upwards [(show Continuous (fun l : ℝ => |r^2*l|) by fun_prop).continuousAt.eventually_lt continuousAt_const la]
      with l hl
    exact branch_regular hΩ hn box hJ (jets J hJ).1 region dp da ⟨sq_nonneg _,ν1⟩ νa hl ht.1.le row
      (by rw [time]; nlinarith only [(le_div_iff₀ (by positivity : 0 < 2*Bt*Kf)).mp hstage])
  · intro u hu W₀ hw
    apply actual_centered_forcing raw' ref valid region da roomU agree (fun l hl => (laws l hl).2.2.1)
      hr.1 ht.1 ep'.le Mp.le (by linarith only [travel,ud]) hu hw hL
    intro l hl
    have xabs : |outward w*u| = u := by rw [abs_mul,sign_abs,one_mul,abs_of_pos hu.1]
    have xn : outward w*u ≠ 0 := fun h => by rw [h,abs_zero] at xabs; linarith only [hu.1,xabs]
    have det : |l| ≤ W := by dsimp [W]; apply abs_le.mpr; constructor <;>
      linarith only [hl.1,hl.2,neg_abs_le U.Llo,le_abs_self U.Lhi,abs_nonneg U.Llo,abs_nonneg U.Lhi]
    have gb := (ref.height _ l (xabs.trans_le (hu.2.trans roomU)) xn).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) det) Mp.le)
    exact (abs_add_le ..).trans (by linarith only [gb,hw,le_max_right A (2+M*(1+W))])
  · intro t ht'
    have band : t ∈ Icc (5*U.δ/8) (7*U.δ/8) := ⟨by linarith only [ud,ht'.1],ht'.2.trans bmax⟩
    constructor
    · apply jet_from_curvature (K₀ := K₀) (K₂ := K₂) valid c.smooth _ (sq_nonneg _) p₂ _ _ hL
      · intro l hl
        exact ((laws l hl).2.1 t ⟨by linarith only [band.1,ud,sp],by linarith only [band.2,ud]⟩).2.2
      · exact fun l hl => curvature hl band
    · have tx : |outward w*t| < 2*U.δ := by
        rw [abs_mul,sign_abs,one_mul,abs_of_pos (by linarith only [band.1,ud])]; linarith only [band.2,ud]
      exact smooth _ tx
  · intro i hi t ht'
    let p := point (F.atParam θ) J (φ J) w d r h S i (t,L)
    let dest := point (F.atParam θ) J (φ J) w d r h S (i+1) (t,L)
    have ed := retained_domains hr.1 ht.1 ud (by linarith only [travel,ud]) smooth patch.ordered eb bmax arc sec i hi t ht'
    have step := tube p ed.source ed.tube
    have drift := step.drift
    have next : dest = advance (F.atParam θ) J d (r^2) h L w p := point_succ i (t,L)
    rw [← next] at drift
    have absrad (v : Plane) : |radius w v| = |v.1| := by simp [OverlapOrbit.radius,abs_mul,sign_abs]
    have sx : |p.1| = radius w p := (absrad p).symm.trans (abs_of_pos ed.source.1)
    have xx : |p.1| < 2*U.δ := sx.trans_lt (by linarith only [ed.source.2,ud])
    have yy : |dest.1| < 2*U.δ := by
      rw [← absrad]; apply abs_lt.mpr
      constructor <;> linarith only [ed.source.1,ed.source.2,travel,ud,drift.1,drift.2,mul_pos ht.1 (sq_pos_of_pos hr.1)]
    have rect : (p.1,L) ∈ chartRectangle (referenceBox U δ a) :=
      ⟨abs_le.mp (sx.trans_le (show radius w p ≤ 5*δ/2 by linarith only [ed.source.2,roomU,ud])),
       ⟨by change U.Llo-1 ≤ L; linarith only [hL.1],by change L ≤ U.Lhi+1; linarith only [hL.2]⟩⟩
    have gam : collarGamma J (φ J) (p.1,L) = collarGamma J (ψ J) (p.1,L) := by
      have germ : φ J =ᶠ[𝓝 p.1] ψ J := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds xx] with x hx using agree x hx
      simp only [collarGamma,agree _ xx,germ.deriv_eq]
    have xn : p.1 ≠ 0 := fun hz => by rw [hz,abs_zero] at sx; linarith only [sx,ed.source.1]
    have gb := (ref.height p.1 L (sx.trans_le (ed.source.2.trans roomU)) xn).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl lw) Mp.le)
    rw [← gam] at gb
    have val : |dividedHeight (φ J) (r^2) p| ≤ A'+1 := by
      have tri := norm_le_norm_sub_add (dividedHeight (φ J) (r^2) p) (collarGamma J (φ J) (p.1,L))
      change |dividedHeight (φ J) (r^2) p| ≤ |excess J (φ J) (r^2) L p|+|collarGamma J (φ J) (p.1,L)| at tri
      change _ ≤ max A (2+M*(1+W))+1
      linarith only [tri,ed.tube,gb,le_max_right A (2+M*(1+W))]
    have slice := field_slice hΩ hn box (by norm_num) hJ ⟨sq_nonneg _,ν1⟩ νa la.le
    refine ⟨ed,selected_spatial_second hr.1 ht.1.le raw' region dp da agree xx yy
      ((sec.edge i hi t ht' _).mpr rfl) rect val kfp.le row ?_ ?_ slice.lip ?_⟩
    · rw [time]; nlinarith only [(le_div_iff₀ (by positivity : 0 < 2*Bt*Kf)).mp hstage]
    · intro u hu
      exact vector_analytic hn hJ (fun j => (box.contained _ (coords_le hu
        ((abs_of_nonneg (sq_nonneg r)).trans_le νa) la.le) j).trans (hΩ j).2)
    · exact ((curves J hJ).1.2 p.1 (by linarith only [xx,uD,half,δp])).2.2.1.continuousAt

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
