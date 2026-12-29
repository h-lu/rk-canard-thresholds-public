module
public import RKPilot.GeneralTableau.BridgeDetuningForcing
import all RKPilot.GeneralTableau.InnerProjectionBounds
import all RKPilot.GeneralTableau.ActualZeroSection
import all RKPilot.GeneralTableau.ActualTangent
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.OverlapOrbit

/-! Common selection for the sharp entrance jets and the transverse zero
phase. Both estimates use one invariant graph from the inner-tube theorem. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Metric Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open CollarDetuning
open scoped Topology ContDiff
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {F : Family}

/-- Raw projection and transverse jets on one reference box, with room for
both the selected strip and the physical bridge. -/
private theorem reference_raw {U : Uniform} {ψ : Data ρ → ℝ → ℝ} {δ a K A : ℝ}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family)
    (box : FieldBox Ω ρ G a K (1/128)) (δp : 0 < δ) (room : 3*δ < a/2) (d8 : δ ≤ 1/8)
    (curve : ∀ J ∈ G, ∀ x, |x| ≤ 3*δ → |ψ J x| ≤ a/4 ∧ (parts J 0 0 (x,ψ J x)).1 = 0 ∧
      ContDiffAt ℝ ω (ψ J) x ∧ |deriv (ψ J) x-2*x| ≤ δ/8) (valid : U.valid) (a1 : 1 ≤ A) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ E ≥ (1:ℝ),
      ∀ J ∈ G, ∀ (θ : F.Param) w r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H,
        RawJets (F.atParam θ) J (ψ J) (referenceBox U δ a) w a r h A E := by
  let V := referenceBox U δ a
  let W := 2+|U.Llo|+|U.Lhi|
  have w1 : 1 ≤ W := by dsimp [W]; linarith [abs_nonneg U.Llo,abs_nonneg U.Lhi]
  have ap := box.radius_pos
  have kp := zero_lt_one.trans_le box.bound_one
  obtain ⟨B,b1,tbl⟩ := A06.family_bounds F
  have bp := zero_lt_one.trans_le b1
  let N := A+W+2
  have Np : 0 < N := by dsimp [N]; linarith
  obtain ⟨R,rp,_,_,_,_,radii,_⟩ := ActualTangent.parameter_rectangle zero_lt_one zero_lt_one
    ap δp bp kp Np
  let H := δ/(16*B*K)
  have hp : 0 < H := by dsimp [H]; positivity
  have v : V.valid := ⟨δp,valid.2.1,valid.2.2.1,by norm_num [V,referenceBox],by norm_num [V,referenceBox],
    isOpen_ball,isOpen_ball,ball_subset_ball (by linarith)⟩
  have geo : CollarChartBounds Ω G F V ψ R H A a K (1/128) B W := {
    field := box, tolerance := ⟨by norm_num,le_rfl⟩, budget := b1, width := w1, region := rfl
    room := room, graph := curve
    tables := fun θ w => by
      obtain ⟨row,inv,wt⟩ := tbl θ
      obtain ⟨rows,_,weights,_⟩ := oriented_bounds (F.atParam θ) w (F.order θ.1 θ.2) row inv wt
      exact ⟨rows,weights⟩
    detuning := fun L hL => by
      change L ∈ Icc (U.Llo-1) (U.Lhi+1) at hL
      dsimp [W]; apply abs_le.mpr; constructor <;>
        linarith only [hL.1,hL.2,neg_abs_le U.Llo,le_abs_self U.Lhi,abs_nonneg U.Llo,abs_nonneg U.Lhi]
    radii := fun r hr => by
      obtain ⟨p,cap⟩ := radii r hr
      refine ⟨p.2,?_,?_⟩ <;> apply le_trans _ cap <;> apply mul_le_mul_of_nonneg_left _ (sq_nonneg r) <;>
        dsimp [N] <;> linarith only [a1,w1]
    steps := by change H*B*K ≤ δ/16; exact le_of_eq (by dsimp [H]; field_simp)
    physical := ⟨rfl,rfl,rfl⟩ }
  exact uniform_raw_jets hΩ hn geo v d8 a1 rp hp

private theorem transfer_projection {n : ℕ} {T : Table n} {J : Data ρ} {φ ψ : ℝ → ℝ}
    {U : Uniform} {w : Wing} {d a δ r h A E K M W L force : ℝ}
    (raw : RawJets T J ψ (referenceBox U δ a) w a r h A E)
    (ref : InnerReference.Bounds J ψ δ M)
    (tube : PhysicalTube T J φ U w d r h L force)
    (agree : ∀ x, |x| < 2*U.δ → φ x = ψ x) (region : U.stageRegion = ball 0 d) (da : d ≤ a)
    (δp : 0 < U.δ) (room : U.δ+r ≤ δ) (d1 : U.δ ≤ 1)
    (cap : 2+M*(1+W) ≤ A) (wp : |L| ≤ W) (Mp : 0 ≤ M) (kp : 0 ≤ K) (ep : 1 ≤ E)
    (rp : 0 < r) (hp : 0 < h) (hs : h ≤ 1/6) (small : 18*E*h ≤ 1/4)
    (travel : 3*(h*r^2) ≤ U.δ) (hL : L ∈ Icc U.Llo U.Lhi) :
    let C := projectionConstant E (M*(1+W)) K
    CenterChange J φ U w L C ∧ JetTube T J φ U w d r h L K C := by
  let C := projectionConstant E (M*(1+W)) K
  have mL := mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) wp) Mp
  have cc : projectionConstant E (M*(1+|L|)) K ≤ C := by dsimp [C,projectionConstant]; gcongr
  have δ₀ : 0 < δ := by linarith
  constructor
  · intro u hu t ht
    have sx {z : ℝ} (hz : 0 < z) : |(base w L z).1| = z := by cases w <;> simp [base,outward,abs_of_pos hz]
    have nz {z : ℝ} (hz : 0 < z) : (base w L z).1 ≠ 0 := by
      intro eq; have b := sx hz; rw [eq,abs_zero] at b; linarith
    have eq {z : ℝ} (hz : z ∈ Ioc 0 U.δ) : collarGamma J φ (base w L z) = collarGamma J ψ (base w L z) := by
      have b : |(base w L z).1| < 2*U.δ := (sx hz.1).trans_lt (by linarith only [hz.2,δp])
      have eφ : φ =ᶠ[𝓝 (base w L z).1] ψ := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds b] with x hx using agree x hx
      simp only [collarGamma,eφ.deriv_eq,agree _ b]
    rw [eq ht,eq hu]
    have diff := ref.change (base w L u).1 (base w L t).1 L
      ((sx hu.1).trans_le (by linarith only [hu.2,room,rp,δ₀]))
      ((sx ht.1).trans_le (by linarith only [ht.2,room,rp,δ₀])) (nz hu.1) (nz ht.1)
    have coef : M*(1+W) ≤ C := by
      have nn := mul_nonneg Mp (show 0 ≤ 1+W by linarith only [wp,abs_nonneg L])
      dsimp [C,projectionConstant]; nlinarith only [ep,kp,nn,mul_nonneg (sub_nonneg.mpr ep) (add_nonneg kp nn)]
    exact (by simpa [base,← mul_sub,abs_mul,sign_abs] using diff :
      _ ≤ M*(1+|L|)*|t-u|).trans (mul_le_mul_of_nonneg_right (mL.trans coef) (abs_nonneg _))
  · intro q loc val
    have jet := selected_jet raw ref tube agree (region ▸ ball_subset_ball da) hL Mp kp ep rp hp
      hs small d1 room travel (by linarith only [mL,cap]) loc val
    refine ⟨jet.regular,fun b => (jet.projection b).trans ?_,jet.forcing.trans ?_,jet.normal.trans ?_⟩
    · gcongr
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cc hp.le) (add_nonneg loc.1.le rp.le)
    · gcongr

/-- The source lies in the true tube and the target lies in the smooth part
of the critical graph. This includes the crossing edge. -/
structure EdgeDomain (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing) (ν L : ℝ) (p dest : Plane) : Prop where
  source : radius w p ∈ Ioc 0 U.δ
  tube : |excess J φ ν L p| ≤ 1/64
  target_curve : ContDiffAt ℝ 2 φ dest.1

private theorem retained_domains {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
    {d r h L K C b : ℝ} {N : ℕ} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}
    (rp : 0 < r) (hp : 0 < h) (δp : 0 < U.δ) (travel : 3*(h*r^2) ≤ U.δ)
    (curve : ∀ x, |x| < 2*U.δ → ContDiffAt ℝ 2 φ x)
    (mono : StrictMono (inward w e L)) (eb : inward w e L b = 3*U.δ/4) (cap : b ≤ 7*U.δ/8)
    (ret : ArcRetention T J φ U w d r h L K S e) (arc : SectionArc T J φ U w d r h L C S b N) :
    ∀ i ≤ N, ∀ t ∈ Icc (3*U.δ/4) b,
      EdgeDomain J φ U w (r^2) L (point T J φ w d r h S i (t,L)) (point T J φ w d r h S (i+1) (t,L)) := by
  obtain ⟨a,_,ea,retain⟩ := ret
  have same : a = b := mono.injective (ea.trans eb.symm)
  subst a
  intro i hi t ht
  obtain ⟨M,_,kept,_⟩ := retain t ht
  let p := fun j => point T J φ w d r h S j (t,L)
  let u := fun j => radius w (p j)
  have live : N ≤ M := by
    by_contra! fail
    have pos := arc.positive (M+1) (by omega) t ht
    exact (not_lt_of_ge kept.crossing.2) (div_pos pos rp)
  have drift (j) (hj : j ≤ N) : u j-u (j+1) ∈ Icc (h*r^2/8) (3*(h*r^2)) := by
    have diff := (kept.edge j (hj.trans live)).2
    change u j/r-u (j+1)/r ∈ _ at diff
    rw [← sub_div] at diff
    exact ⟨by linarith only [(le_div_iff₀ rp).mp diff.1],by linarith only [(div_le_iff₀ rp).mp diff.2]⟩
  have upper (j) (hj : j ≤ N+1) : u j < U.δ := by
    induction j with
    | zero =>
      have init : u 0 = t := radius_base w L t
      linarith only [init,ht.2,cap,δp]
    | succ j ih => linarith only [ih (by omega),(drift j (by omega)).1,mul_pos hp (sq_pos_of_pos rp)]
  have up : 0 < u i := arc.positive i hi t ht
  refine ⟨⟨up,(upper i (by omega)).le⟩,(kept.height i (hi.trans live)).trans (min_le_left ..),curve _ ?_⟩
  have size : |(p (i+1)).1| = |u (i+1)| := by simp [u,OverlapOrbit.radius,abs_mul,sign_abs]
  rw [show (point T J φ w d r h S (i+1) (t,L)).1 = (p (i+1)).1 from rfl,size]
  exact abs_lt.mpr ⟨by linarith only [travel,up,(drift i hi).2,δp],by linarith only [upper (i+1) (by omega),δp]⟩

/-- The constants precede the datum, wing and tableau. The graph and its
base are selected once for the whole closed detuning interval. -/
theorem uniform_bridge_data (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ K > (0:ℝ), ∃ C > (0:ℝ), ∃ F₁ > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ w (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∃ S e,
        CollarChoice (F.atParam θ) J (φ J) U w d r h ℓ S e ∧
        ∀ L ∈ Icc U.Llo U.Lhi,
          (∀ᶠ l in 𝓝 L, BranchRegular (F.atParam θ) J U w d (r^2) h l) ∧
          ForcingOnTube (F.atParam θ) J (φ J) U w d r h L F₁ ∧ StrictMono (inward w e L) ∧
          ∃ a ∈ Ioc (3*U.δ/4) (7*U.δ/8), inward w e L a = 3*U.δ/4 ∧ base w L a ∈ normalBase U w ∧
            (∀ t ∈ Icc (3*U.δ/4) a, EntranceJet J (φ J) S (outward w*t) L (r^2) K ∧
              ContDiffAt ℝ 2 (φ J) (outward w*t)) ∧
            ∃ N > 0, SectionArc (F.atParam θ) J (φ J) U w d r h L C S a N ∧
              ∀ i ≤ N, ∀ t ∈ Icc (3*U.δ/4) a, EdgeDomain J (φ J) U w (r^2) L
                (point (F.atParam θ) J (φ J) w d r h S i (t,L)) (point (F.atParam θ) J (φ J) w d r h S (i+1) (t,L)) := by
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
  refine ⟨R',rr,H',hh,K,p₀.trans_le (le_max_left ..),Z,zp,_,fp,ℓ,lp,U,φ,d,dp,valid,region,crit,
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
  refine ⟨S,e,collar,?_⟩
  intro L hL
  obtain ⟨patch,_,tube,arc⟩ := laws L hL
  have lw : |L| ≤ W := by dsimp [W]; apply abs_le.mpr; constructor <;>
    linarith only [hL.1,hL.2,neg_abs_le U.Llo,le_abs_self U.Lhi,abs_nonneg U.Llo,abs_nonneg U.Lhi]
  have uD : 2*U.δ < d := by
    have pt := (crit J hJ).2.2 (2*U.δ) ⟨by linarith only [ud],le_rfl⟩
    have m := mem_ball_zero_iff.mp (region ▸ valid.2.2.2.2.2.2.2 pt.2)
    exact (le_abs_self _).trans_lt ((norm_fst_le _).trans_lt m)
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
  refine ⟨?_,?_,patch.ordered,b,⟨by linarith only [hb.1,mul_pos ht.1 (sq_pos_of_pos hr.1)],bmax⟩,eb,
    band_inside valid (σ := 0) (by linarith only [ud]) hL ⟨by linarith only [hb.1,ud,mul_nonneg ht.1.le (sq_nonneg r)],
      by linarith only [bmax,ud]⟩,?_,N,nz,sec,
    retained_domains hr.1 ht.1 ud (by linarith only [travel,ud]) smooth patch.ordered eb bmax arc sec⟩
  · have par := dom r (rR hr) L hL _ probe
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
    filter_upwards [(show Continuous (fun l : ℝ => |r^2*l|) by fun_prop).continuousAt.eventually_lt continuousAt_const la]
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

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
