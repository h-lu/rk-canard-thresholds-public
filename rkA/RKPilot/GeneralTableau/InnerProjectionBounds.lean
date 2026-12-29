module
public import RKPilot.GeneralTableau.InnerProjectionJet
import all RKPilot.GeneralTableau.ActualInnerTube
import all RKPilot.GeneralTableau.ActualTangent
import all RKPilot.GeneralTableau.BaseChart
import all RKPilot.StoppedSelectedWing
import all RKPilot.GeneralTableau.Collar

/-! Compact bounds for the raw stage variations on a fixed physical field box. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.InnerProjection
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube
open scoped ContDiff Topology
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {F : Family}

private theorem grow_buffer {U : Uniform} {A k c : ℝ} {f : Plane × ℝ → ℝ}
    (buf : bufferedIncrement U A f k) (kc : k ≤ c) : bufferedIncrement U A f c := by
  intro z hz v hv
  obtain ⟨reg,size,col,sec⟩ := buf z hz v hv
  exact ⟨reg,size.trans kc,col.trans kc,sec.trans kc⟩

theorem uniform_raw_jets {U : Uniform} {φ : Data ρ → ℝ → ℝ} {R H A d K η B W : ℝ}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (geo : CollarChartBounds Ω G F U φ R H A d K η B W) (valid : U.valid)
    (d8 : U.δ ≤ 1/8) (a1 : 1 ≤ A) (Rp : 0 < R) (Hp : 0 < H) :
    ∃ R' > (0:ℝ), ∃ H' > (0:ℝ), ∃ E ≥ (1:ℝ), ∀ J ∈ G, ∀ (θ : F.Param) w r,
      r ∈ Ioc 0 R' → ∀ h ∈ Ioc 0 H', RawJets (F.atParam θ) J (φ J) U w d r h A E := by
  obtain ⟨C,cp,buff⟩ := uniform_buffered_increments (κ := 0) hΩ hn geo valid d8 a1 le_rfl
  obtain ⟨V,vp,transverse⟩ := uniform_divided_transverse_second hΩ hn geo valid d8
  obtain ⟨D,D1,jets⟩ := uniform_rate_derivative hΩ hn geo.field
  let N := A+W+2
  have np : 1 ≤ N := by dsimp [N]; linarith only [geo.width,a1]
  have Dp := zero_le_one.trans D1
  have kp := zero_lt_one.trans_le geo.field.bound_one
  have bp := zero_lt_one.trans_le geo.budget
  obtain ⟨R',rp,H',hp,rR,hH,radii,steps⟩ := ActualTangent.parameter_rectangle Rp Hp
    geo.field.radius_pos valid.1 bp kp (zero_lt_one.trans_le np)
  let E := max 1 (max C (max V (stepConstant B D K N)))
  have ep : 1 ≤ E := le_max_left ..
  have cE : C ≤ E := (le_max_left ..).trans (le_max_right ..)
  have vE : V ≤ E := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have eE : stepConstant B D K N ≤ E := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  refine ⟨R',rp,H',hp,E,ep,?_⟩
  intro J hJ θ w r hr h hh
  have r₀ : r ∈ Ioc 0 R := ⟨hr.1,hr.2.trans rR⟩
  have h₀ : h ∈ Icc 0 H := ⟨hh.1.le,hh.2.trans hH⟩
  obtain ⟨bufX,bufN⟩ := buff J hJ θ r r₀ h h₀ w
  have ch := mul_le_mul_of_nonneg_right cE hh.1.le
  refine ⟨fun z hz v hv => (transverse J hJ θ r r₀ h h₀ w z hz v hv).1,grow_buffer bufX (mul_le_mul_of_nonneg_right ch (sq_nonneg r)),?_,?_,?_⟩
  · simpa only [zero_mul,sub_zero,one_mul,rawOutput] using grow_buffer bufN ch
  · dsimp only
    intro z hz v hv
    have raw := (transverse J hJ θ r r₀ h h₀ w z hz v hv).2
    refine ⟨raw.base_regular,raw.normal_regular,?_⟩
    intro a b ha hb bx
    obtain ⟨x,y⟩ := raw.bounds a b ha hb bx
    have factor : 0 ≤ |a.1.1|+r^2 := by positivity
    have vh := mul_le_mul_of_nonneg_right vE hh.1.le
    exact ⟨x.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right vh (sq_nonneg r)) factor),
      y.trans (mul_le_mul_of_nonneg_right vh factor)⟩
  · intro z hx hL v hv
    have graph := geo.graph J hJ
    obtain ⟨reg,db,lip⟩ := jets J hJ
    obtain ⟨tan,curve⟩ := critical_tangent_bounds geo.field geo.tolerance hJ valid.1 d8 geo.room
      graph reg Dp lip
    have wide {x} (b : |x| ≤ U.δ) : |x| < 3*U.δ := by linarith only [b,valid.1]
    have geom : ActualTangent.StripGeometry J (φ J) U.δ d D := {
      room := by linarith only [geo.room,valid.1,geo.field.radius_pos]
      height := fun x b => (graph x (wide b).le).1.trans (by linarith [geo.field.radius_pos])
      fast_zero := fun x b => (graph x (wide b).le).2.1
      tangent := fun x b => tan x (wide b)
      chord := fun x y b hy => critical_chord (wide b) (by linarith only [hy,valid.1])
        (fun t b => (graph t b.le).2.2.1.differentiableAt (by decide)) (by positivity)
        (fun t b => curve x t (wide ‹|x| ≤ U.δ›) b) }
    obtain ⟨νb,room⟩ := radii r hr
    obtain ⟨hb,small,stay⟩ := steps h hh
    obtain ⟨rows,weight⟩ := geo.tables θ w
    have one : ∑ j, (oriented (F.atParam θ) w).2.1 j = 1 := by cases w <;> exact (F.order θ.1 θ.2).2.1
    have ln := geo.detuning z.2 ⟨by linarith only [hL.1],by linarith only [hL.2]⟩
    have dir : ‖(((0,v),(1,z.2)) : Plane × Plane)‖ ≤ N :=
      norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨by simpa using zero_le_one.trans np,
        hv.trans (by dsimp [N]; linarith only [geo.width])⟩,norm_prod_le_iff.mpr ⟨by simpa using np,
        ln.trans (by dsimp [N]; linarith only [a1])⟩⟩
    have step := (physical_step (w := w) hΩ hn geo.field geo.tolerance.1 hJ geo.field.radius_pos
      le_rfl geo.region geom valid.1 hx dir np Dp geo.budget νb hb room small stay reg db lip rows weight one).2
    have b : 0 ≤ r^2+h*|imbalance J (φ J) z v| := add_nonneg (sq_nonneg _) (mul_nonneg hh.1.le (abs_nonneg _))
    exact ⟨step.fast.trans (mul_le_mul_of_nonneg_right eE b),
      step.normal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right eE hh.1.le) b)⟩

/-- The tests in physical distance apply to an open set of sources of the
parent's selector. Both images in this germ are continued in the smaller
physical stage region. -/
private theorem selected_jet {n : ℕ} {T : Table n} {J : Data ρ} {φ ψ : ℝ → ℝ} {w : Wing}
    {U V : Uniform} {d a A E h r L K M F : ℝ} {q : Plane}
    (raw : RawJets T J ψ V w a r h A E) (ref : InnerReference.Bounds J ψ V.δ M)
    (tube : PhysicalTube T J φ U w d r h L F)
    (agree : ∀ x, |x| < 2*U.δ → φ x = ψ x) (sub : U.stageRegion ⊆ V.stageRegion)
    (hL : L ∈ Icc V.Llo V.Lhi) (Mp : 0 ≤ M) (Kp : 0 ≤ K) (Ep : 1 ≤ E)
    (rp : 0 < r) (hp : 0 < h) (hs : h ≤ 1/6) (small : 18*E*h ≤ 1/4)
    (d1 : U.δ ≤ 1) (room : U.δ+r ≤ V.δ) (travel : 3*(h*r^2) ≤ U.δ)
    (budget : 2+M*(1+|L|) ≤ A) (src : q.1 ∈ Ioo 0 U.δ)
    (height : |q.2-collarGamma J φ (base w L q.1)| ≤ min (1/128) (K*r)) :
    CellJet (image T J φ w d (r^2) h L) q r h (projectionConstant E (M*(1+|L|)) K) := by
  let γ := fun u => collarGamma J ψ (base w L u)
  let m := M*(1+|L|)
  have sign : |outward w| = 1 := by cases w <;> norm_num [outward]
  have absx (u : ℝ) (up : 0 < u) : |(base w L u).1| = u := by simp [base,abs_mul,sign,abs_of_pos up]
  have delta := src.1.trans src.2
  have dv : U.δ ≤ V.δ := by linarith
  have nz (u : ℝ) (pos : 0 < u) : (base w L u).1 ≠ 0 := by
    intro zero; have b := absx u pos; rw [zero,abs_zero] at b; linarith
  have geq (u : ℝ) (hu : u ∈ Ioo 0 U.δ) : collarGamma J φ (base w L u) = γ u := by
    have xx : |(base w L u).1| < 2*U.δ := (absx u hu.1).trans_lt (by linarith only [hu.2,delta])
    have der : deriv φ (base w L u).1 = deriv ψ (base w L u).1 := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds xx] with x hx using agree x hx
    simp only [γ,collarGamma,agree _ xx,der]
  rw [geq _ src] at height
  have bound {u : ℝ} (hu : u ∈ Ioo 0 U.δ) : |γ u| ≤ m :=
    ref.height _ L ((absx _ hu.1).trans_le (hu.2.le.trans dv)) (nz _ hu.1)
  have vsize : |q.2| ≤ A := by
    have diff := norm_le_norm_sub_add q.2 (γ q.1)
    change |q.2| ≤ |q.2-γ q.1|+|γ q.1| at diff
    linarith only [diff,bound src,height.trans (min_le_left ..),budget]
  have aux := physical_jet raw ref Mp Kp Ep rp hp hs small hL src.1 (src.2.le.trans d1)
    (by linarith only [src.2,room]) vsize (height.trans (min_le_right ..))
    ((height.trans (min_le_left ..)).trans (by norm_num))
  have eq (b : Plane) (hb : b.1 ∈ Ioo 0 U.δ) (inside : |b.2-γ b.1| ≤ 1/64) :
      image T J φ w d (r^2) h L b = image T J ψ w a (r^2) h L b := by
    let z := base w L b.1
    let p := chartInput φ (r^2) b.2 z
    let y := advance T J d (r^2) h L w p
    have rad : radius w p = b.1 := radius_base w L b.1
    have ex : excess J φ (r^2) L p = b.2-γ b.1 := by
      change (φ z.1+r^2*b.2-φ z.1)/r^2-collarGamma J φ z = _
      rw [show collarGamma J φ z = _ from geq _ hb]
      field_simp [rp.ne']; ring
    have c := tube p (rad ▸ ⟨hb.1,hb.2.le⟩) (ex ▸ inside)
    have px : |z.1| < 2*U.δ := (absx _ hb.1).trans_lt (by linarith only [hb.2,delta])
    have same : p = chartInput ψ (r^2) b.2 z := Prod.ext rfl (by simp [p,chartInput,liftHeight,agree _ px])
    have vb : |b.2| ≤ A+1 := by
      have tri := norm_le_norm_sub_add b.2 (γ b.1)
      change |b.2| ≤ |b.2-γ b.1|+|γ b.1| at tri
      linarith only [tri,inside,bound hb,budget]
    have rect : z ∈ chartRectangle V := ⟨abs_le.mp ((absx _ hb.1).trans_le (by linarith only [hb.1,hb.2,dv])),
      ⟨by change V.Llo-1 ≤ L; linarith only [hL.1],by change L ≤ V.Lhi+1; linarith only [hL.2]⟩⟩
    have br := branch_mono sub ((c.physical y).mpr rfl)
    rw [same] at br
    have ey := (raw.physical z rect b.2 vb y).mp br
    have fast : |y.1| < 2*U.δ := by
      have dr := c.drift
      rw [rad] at dr
      change b.1-radius w y ∈ Icc _ _ at dr
      have ae : |y.1| = |radius w y| := by simp [OverlapOrbit.radius,abs_mul,sign]
      rw [ae]
      apply abs_lt.mpr
      constructor <;> linarith only [dr.1,dr.2,hb.1,hb.2,travel,delta,mul_nonneg hp.le (sq_nonneg r)]
    change (radius w y,dividedHeight φ (r^2) y) = (radius w (rawOutput T J ψ w a (r^2) h (z,b.2)),
      dividedHeight ψ (r^2) (rawOutput T J ψ w a (r^2) h (z,b.2)))
    rw [← ey]
    simp [dividedHeight,agree _ fast]
  have near : image T J φ w d (r^2) h L =ᶠ[nhds q] image T J ψ w a (r^2) h L := by
    have Ux : ∀ᶠ b : Plane in nhds q, b.1 ∈ Ioo 0 U.δ :=
      continuous_fst.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds src)
    have cost : Continuous (fun b : Plane => |b.2-q.2|+m*|b.1-q.1|) := by fun_prop
    have small' : ∀ᶠ b : Plane in nhds q, |b.2-q.2|+m*|b.1-q.1| < 1/128 :=
      cost.continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [Ux,small'] with b hb bc
    apply eq b hb
    have gc := ref.change (base w L q.1).1 (base w L b.1).1 L
      ((absx _ src.1).trans_le (src.2.le.trans dv)) ((absx _ hb.1).trans_le (hb.2.le.trans dv))
      (nz _ src.1) (nz _ hb.1)
    have gc' : |γ b.1-γ q.1| ≤ m*|b.1-q.1| := by
      simpa [γ,m,base,← mul_sub,abs_mul,sign] using gc
    have tri := abs_sub_le b.2 q.2 (γ b.1)
    have tri' := abs_sub_le q.2 (γ q.1) (γ b.1)
    rw [abs_sub_comm (γ q.1)] at tri'
    linarith only [tri,tri',gc',height.trans (min_le_left ..),bc]
  change CellJet (image T J ψ w a (r^2) h L) q r h _ at aux
  exact ⟨aux.regular.congr_of_eventuallyEq near,(near.fderiv_eq (𝕜 := ℝ)).symm ▸ aux.projection,
    (near.fderiv_eq (𝕜 := ℝ)).symm ▸ aux.forcing,(near.fderiv_eq (𝕜 := ℝ)).symm ▸ aux.normal⟩

/-- Membership in the actual constructed numerical collar, retaining its
base map, fixed graph, and uniform bound on the first derivative. -/
def CollarChoice {n : ℕ} (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (d r h ℓ : ℝ) (S : Plane → ℝ) (e : Plane ≃ₜ Plane) : Prop :=
  ∃ A κ C M B B₂ : ℝ, ∃ a1 : 1 ≤ A, ∃ χ Q E P D,
    actualNumericalCollar T J φ U w d (r^2) h A κ C ℓ M B B₂ a1 χ Q E P D S e

def CenterChange (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing) (L C : ℝ) : Prop :=
  ∀ u ∈ Ioc 0 U.δ, ∀ t ∈ Ioc 0 U.δ,
    |collarGamma J φ (base w L t)-collarGamma J φ (base w L u)| ≤ C*|t-u|

def JetTube {n : ℕ} (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (d r h L K C : ℝ) : Prop :=
  ∀ q : Plane, q.1 ∈ Ioo 0 U.δ → |q.2-collarGamma J φ (base w L q.1)| ≤ min (1/128) (K*r) →
    CellJet (image T J φ w d (r^2) h L) q r h C

/-- Obtain the stage inequalities on the selected physical tube. All constants
and both parameter faces precede the datum, tableau and wing. -/
theorem uniform_selected_jets (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀, ∃ K > (0:ℝ), ∃ σ > (0:ℝ),
    ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ w (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∃ S e,
        CollarChoice (F.atParam θ) J (φ J) U w d r h ℓ S e ∧
        ∀ L ∈ Icc U.Llo U.Lhi, PhysicalOverlap (F.atParam θ) J (φ J) U w (r^2) h σ L S e ∧
          ArcRetention (F.atParam θ) J (φ J) U w d r h L K S e ∧ CenterChange J (φ J) U w L C ∧
            JetTube (F.atParam θ) J (φ J) U w d r h L K C := by
  obtain ⟨a,Kf,box⟩ := field_box hΩ hn (show (0:ℝ) < 1/128 by norm_num)
  obtain ⟨δ,δp,margin,d8,ψ,M,Mp,curves⟩ := InnerReference.uniform hΩ hn box
  let Ω' : Radii := fun i => min (Ω i) (δ/4)
  have inner (i) : 0 < Ω' i ∧ Ω' i < ρ i :=
    ⟨lt_min (hΩ i).1 (by positivity),(min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨R,Rp,H,Hp,κ,_,C₀,_,ℓ,lp,M₀,_,B₀,_,B₂,_,A₀',a0,U,φ,d,dp,χ,_,_,σ,σp,
    Ks,_,Kf',_,K,kp,_,valid,region,_,_,crit,_,win,dom,selection⟩ :=
    uniform_actual_inner_tube inner hn F CW A₀ ℓ₀
  have ud := valid.1
  have probe : ((d/2,0) : Plane) ∈ U.stageRegion := by
    rw [region,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨by change |d/2| < d; rw [abs_of_pos (half_pos dp)]; linarith,by simpa using dp⟩
  have coord := dom R ⟨Rp,le_rfl⟩ U.Llo ⟨le_rfl,valid.2.1.le⟩ _ probe 0
  have half : d/2 < δ/4 := by simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] using
    (coord.trans_le (min_le_right ..) : ‖coords (d/2,0) (R^2) (R^2*U.Llo) 0‖ < δ/4)
  have da : d ≤ a := by linarith
  let W := 3+|U.Llo|+|U.Lhi|
  let A := 3+M*(1+W)
  let V : Uniform := { U with
    δ := δ
    stageRegion := ball 0 a
    graphRegion := ball 0 (a/2)
    driftLo := 1/16
    driftHi := 1 }
  have validV : V.valid := ⟨δp,valid.2.1,valid.2.2.1,by norm_num [V],by norm_num [V],
    isOpen_ball,isOpen_ball,ball_subset_ball (by linarith only [box.radius_pos])⟩
  have w1 : 1 ≤ W := by dsimp [W]; linarith [abs_nonneg U.Llo,abs_nonneg U.Lhi]
  have a1 : 1 ≤ A := by dsimp [A]; nlinarith only [Mp.le,mul_nonneg Mp.le (zero_le_one.trans w1)]
  have width {L : ℝ} (b : L ∈ Icc (U.Llo-1) (U.Lhi+1)) : |L| ≤ W := by
    dsimp [W]; apply abs_le.mpr; constructor <;>
      linarith only [b.1,b.2,neg_abs_le U.Llo,le_abs_self U.Lhi,abs_nonneg U.Llo,abs_nonneg U.Lhi]
  obtain ⟨B,B1,tbl⟩ := A06.family_bounds F
  let N := A+W+2
  have Np : 0 < N := by dsimp [N]; linarith
  obtain ⟨R₁,rp₁,H₁,hp₁,_,_,radii,_⟩ := ActualTangent.parameter_rectangle Rp Hp
    box.radius_pos δp (zero_lt_one.trans_le B1) (zero_lt_one.trans_le box.bound_one) Np
  let H₂ := δ/(16*B*Kf)
  have Bpos := zero_lt_one.trans_le B1
  have kpos := zero_lt_one.trans_le box.bound_one
  have h₂ : 0 < H₂ := div_pos δp (mul_pos (mul_pos (by norm_num) Bpos) kpos)
  have geo : CollarChartBounds Ω G F V ψ R₁ H₂ A a Kf (1/128) B W := {
    field := box, tolerance := ⟨by norm_num,le_rfl⟩, budget := B1, width := w1, region := rfl, room := margin
    graph := fun J hJ => (curves J hJ).1.2
    tables := fun θ w => by
      obtain ⟨row,inv,wt⟩ := tbl θ
      obtain ⟨l,_,f,_⟩ := oriented_bounds (F.atParam θ) w (F.order θ.1 θ.2) row inv wt
      exact ⟨l,f⟩
    detuning := fun _ hl => width hl
    radii := fun r hr => by
      obtain ⟨b,sz⟩ := radii r hr
      refine ⟨b.2,?_,?_⟩ <;> apply le_trans _ sz <;> apply mul_le_mul_of_nonneg_left _ (sq_nonneg r) <;>
        dsimp [N] <;> linarith only [a1,w1]
    steps := by
      change H₂*B*Kf ≤ δ/16
      dsimp [H₂]
      exact le_of_eq (by field_simp)
    physical := ⟨rfl,rfl,rfl⟩ }
  obtain ⟨R₂,rp₂,H₃,hp₃,E,ep,raw⟩ := uniform_raw_jets hΩ hn geo validV d8 a1 rp₁ h₂
  let C := projectionConstant E (M*(1+W)) K
  have cp : 0 < C := by dsimp [C,projectionConstant]; positivity
  let rr := min (min R R₂) (δ/4)
  let hh := min (min H H₃) (min (U.δ/3) (min (1/6) (1/(72*E))))
  have Epos := zero_lt_one.trans_le ep
  have rp : 0 < rr := lt_min (lt_min Rp rp₂) (by positivity)
  have hp : 0 < hh := lt_min (lt_min Hp hp₃) (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))
  have rR : rr ≤ R := (min_le_left ..).trans (min_le_left ..)
  refine ⟨rr,rp,hh,hp,C,cp,ℓ,lp,K,kp,σ,σp,U,φ,d,dp,valid,region,crit,
    fun J hJ r hr => win J hJ r ⟨hr.1,hr.2.trans rR⟩,?_,?_⟩
  · intro r hr L hL p hmem i
    exact (dom r ⟨hr.1,hr.2.trans rR⟩ L hL p hmem i).trans_le (min_le_left ..)
  intro J hJ w θ r hr h ht
  have hR : r ∈ Ioc 0 R := ⟨hr.1,hr.2.trans rR⟩
  have hH : h ∈ Ioc 0 H := ⟨ht.1,ht.2.trans ((min_le_left ..).trans (min_le_left ..))⟩
  obtain ⟨Q,_,_,_,_,sel⟩ := selection J hJ w
  obtain ⟨baseMap,fiber,mapD,S,e,collar,laws⟩ := sel θ r hR h hH
  refine ⟨S,e,⟨A₀',κ,C₀,M₀,B₀,B₂,_,χ w,Q,baseMap,fiber,mapD,collar⟩,?_⟩
  intro L hL
  obtain ⟨patch,_,tube,arc⟩ := laws L hL
  refine ⟨patch,arc,?_⟩
  have g := (curves J hJ).1.2
  have innerpoint {x : ℝ} (hx : |x| ≤ 2*U.δ) :
      (parts J 0 0 (x,φ J x)).1 = 0 ∧ ‖((x,φ J x) : Plane)‖ < d := by
    have b := (crit J hJ).2.2 x (by obtain ⟨lo,hi⟩ := abs_le.mp hx; exact ⟨by linarith,hi⟩)
    exact ⟨b.1,mem_ball_zero_iff.mp (region ▸ valid.2.2.2.2.2.2.2 b.2)⟩
  have uD : 2*U.δ < d := (le_abs_self _).trans_lt ((norm_fst_le _).trans_lt
    (innerpoint (x := 2*U.δ) (by rw [abs_of_pos (by positivity)])).2)
  have agree (x : ℝ) (hx : |x| < 2*U.δ) : φ J x = ψ J x := by
    have wide : |x| ≤ 3*δ := by linarith
    exact ActualTangent.critical_eq box (by norm_num) hJ ((innerpoint hx.le).2.le.trans da)
      (norm_prod_le_iff.mpr ⟨wide.trans (by linarith), (g x wide).1.trans (by linarith)⟩)
      (innerpoint hx.le).1 (g x wide).2.1
  have ext := (curves J hJ).2
  have ref : InnerReference.Bounds J (ψ J) V.δ M := {
    speed := fun x hx => ext.speed x (by change |x| ≤ δ at hx; linarith)
    slope := fun x hx => ext.slope x (by change |x| ≤ δ at hx; linarith)
    vertical := fun x hx => ext.vertical x (by change |x| ≤ δ at hx; linarith)
    fast := fun x L b hx => ext.fast x L b (by change |x| ≤ δ at hx; linarith)
    height := fun x L hx => ext.height x L (by change |x| ≤ δ at hx; linarith)
    change := fun x y L hx hy => ext.change x y L (by change |x| ≤ δ at hx; linarith)
      (by change |y| ≤ δ at hy; linarith) }
  have smallR := hr.2.trans (min_le_right .. : rr ≤ δ/4)
  have hs := ht.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)) : hh ≤ 1/6)
  have he := (le_div_iff₀ (by positivity : 0 < 72*E)).mp
    (ht.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)) : hh ≤ 1/(72*E)))
  have stage := raw J hJ θ w r ⟨hr.1,hr.2.trans ((min_le_left ..).trans (min_le_right ..))⟩
    h ⟨ht.1,ht.2.trans ((min_le_left ..).trans (min_le_right ..))⟩
  have lw := width (L := L) ⟨by linarith only [hL.1],by linarith only [hL.2]⟩
  have mL : M*(1+|L|) ≤ M*(1+W) := mul_le_mul_of_nonneg_left (add_le_add le_rfl lw) Mp.le
  have cL : projectionConstant E (M*(1+|L|)) K ≤ C := by
    dsimp only [C,projectionConstant]; gcongr
  refine ⟨?_,?_⟩
  · have sref := InnerReference.on_selected box hJ valid region (crit J hJ) uD da
      (by linarith : d ≤ 2*δ) margin δp g ext
    intro u hu t ht
    have sx (z : ℝ) (hz : 0 < z) : |(base w L z).1| = z := by cases w <;> simp [base,outward,abs_of_pos hz]
    have nz (z : ℝ) (hz : 0 < z) : (base w L z).1 ≠ 0 := by
      intro e; have b := sx z hz; rw [e,abs_zero] at b; linarith
    have diff := sref.change _ _ L ((sx u hu.1).trans_le hu.2) ((sx t ht.1).trans_le ht.2) (nz _ hu.1) (nz _ ht.1)
    have sg : |outward w| = 1 := by cases w <;> norm_num [outward]
    have cc : M*(1+W) ≤ C := by
      dsimp only [C,projectionConstant]
      have nn : 0 ≤ M*(1+W) := mul_nonneg Mp.le (by linarith)
      nlinarith only [ep,kp.le,nn,mul_nonneg (zero_le_one.trans ep) (add_nonneg kp.le nn)]
    exact (by simpa [base,← mul_sub,abs_mul,sg] using diff : _ ≤ M*(1+|L|)*|t-u|).trans
      (mul_le_mul_of_nonneg_right (mL.trans cc) (abs_nonneg _))
  intro q loc val
  have hd := ht.2.trans ((min_le_right ..).trans (min_le_left ..) : hh ≤ U.δ/3)
  have r1 : r ≤ 1 := by linarith only [smallR,d8]
  have travel : 3*(h*r^2) ≤ U.δ := by
    have sq : r^2 ≤ 1 := by nlinarith only [mul_le_mul r1 r1 hr.1.le zero_le_one]
    linarith only [hd,mul_le_of_le_one_right ht.1.le sq]
  have hp₀ := ht.1.le
  have jet := selected_jet stage ref tube agree (region ▸ ball_subset_ball da) hL Mp.le kp.le ep hr.1 ht.1
    hs (by linarith only [he]) (by linarith only [uD,half,d8]) (by change _ ≤ δ; linarith only [uD,half,smallR,δp])
    travel (by dsimp [A]; linarith only [mL]) loc val
  refine ⟨jet.regular,fun b => (jet.projection b).trans ?_,jet.forcing.trans ?_,jet.normal.trans ?_⟩
  · gcongr
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cL ht.1.le) (add_nonneg loc.1.le hr.1.le)
  · gcongr

end
end RKPilot.SmallStep.CompactFold.InnerProjection
