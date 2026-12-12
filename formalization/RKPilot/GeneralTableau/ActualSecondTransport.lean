module
public import ActualTransportBoundsReadback
public import RKPilot.GeneralTableau.BridgePhysicalHessian
public import RKPilot.GeneralTableau.BridgeRetainedHessian
public import RKPilot.GeneralTableau.BridgeExcessHessian
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.OverlapOrbit
import all RKPilot.GeneralTableau.BaseCritical

/-! Second detuning derivative of the selected RK height at fixed targets. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Metric Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback CollarDetuning
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 2000000 in
/-- On every target of every retained image, the centered, divided height
has its first and second detuning derivatives bounded by constants times r.
At the fixed section both physical derivatives have scale r³. The selected
graph and section family precede L, including through changes of chart. -/
theorem uniform_actual_second_transport {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∃ Bₗₗ > (0:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ w (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∃ S e a N y,
        let T := F.atParam θ
        let I := Icc U.Llo U.Lhi
        let q := phaseImage T J (φ J) w d r h S
        let W₀ := fun l => (y l-φ J 0)/r^2-continuedReference J (φ J) 0 l
        CollarChoice T J (φ J) U w d r h ℓ S e ∧ SectionFamily T J (φ J) U w d r h C S e a N y ∧
        (∀ l, Tendsto (fun x => collarGamma J (φ J) (x,l)) (𝓝[≠] (0:ℝ)) (𝓝 (continuedReference J (φ J) 0 l))) ∧
        ContDiffOn ℝ 2 y I ∧
        (∀ L ∈ I, ∀ z ∈ Icc 0 (a L/r), ∃ i ≤ N L+1, ∃ t ∈ Icc (3*U.δ/4) (a L), (q i (t,L)).1/r = z) ∧
        ∀ L ∈ I, |derivWithin y I L| ≤ B*r^3 ∧ |derivWithin (derivWithin y I) I L| ≤ Bₗₗ*r^3 ∧
          |derivWithin (derivWithin W₀ I) I L| ≤ Bₗₗ*r ∧
          (∀ i ≤ N L, ∀ (g : TargetChart (q i) (3*U.δ/4,L)) (k : TargetChart (q (i+1)) (a L,L)), TargetSeam g k) ∧
          ∀ t ∈ Icc (3*U.δ/4) (a L), ∀ i ≤ N L+1, Nonempty (TargetChart (q i) (t,L)) ∧
            ∀ g : TargetChart (q i) (t,L), let W := innerExcess J (φ J) w r g.height ((q i (t,L)).1/r)
              |derivWithin W I L| ≤ B*r ∧ |derivWithin (derivWithin W I) I L| ≤ Bₗₗ*r := by
  classical
  obtain ⟨a₀,Kf,box⟩ := field_box hΩ hn (show (0:ℝ) < 1/128 by norm_num)
  obtain ⟨δ,δp,room,d8,ψ,_,_,curves⟩ := InnerReference.uniform hΩ hn box
  let Ω' : Radii := fun i => min (Ω i) (δ/4)
  have inner (i) : 0 < Ω' i ∧ Ω' i < ρ i := ⟨lt_min (hΩ i).1 (by positivity),(min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨R,Rp,H,Hp,K,kp,C,cp,F₁,fp,P,pp,M,mp,Kt,kt,_,_,B₂,bp₂,ℓ,lp,U,φ,d,dp,valid,region,crit,win,dom,sel⟩ :=
    uniform_transport_data inner hn F CW A₀ ℓ₀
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
  let D₀ := P*(1+C)+20*C
  let R' := min R (min 1 (1/(4096*D₀)))
  let H' := min H (min 1 (min (U.δ/3) (1/(2*T₀*Kf))))
  have vp : 0 < V := by dsimp [V]; positivity
  have ep : 0 < E := by dsimp [E]; positivity
  have bp : 0 < B := by dsimp [B,forcingCost]; positivity
  have qp : 0 < Q := by dsimp [Q]; positivity
  have ap : 0 < A := by dsimp [A]; positivity
  have bp' : 0 < Bₗₗ := by dsimp [Bₗₗ,hessianBudget]; positivity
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
  refine ⟨R',rr,H',hh,B,bp,Bₗₗ,bp',C,cp,ℓ,lp,U,φ,d,dp,valid,region,crit,
    fun J hj r hr => win J hj r (radius hr),fun r hr L hl p hx i => (dom r (radius hr) L hl p hx i).trans_le
      (min_le_left ..),?_⟩
  intro J hj w θ r hr h ht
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
  obtain ⟨S,e,c,hessS,ref,allL⟩ := sel J hj w θ r (radius hr) h ⟨ht.1,hH⟩
  have regS : ContDiff ℝ 2 S := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,selected⟩ := c
    exact selected.smooth
  obtain ⟨δU,agree⟩ := critical_agreement box hj valid region (crit J hj) room half
    (fun x hx => ⟨((curves J hj).1.2 x hx).1,((curves J hj).1.2 x hx).2.1⟩)
  obtain ⟨regRate,db,df⟩ := rates J hj
  obtain ⟨tan,curv⟩ := critical_tangent_bounds box (by norm_num) hj δp d8 room (curves J hj).1.2 regRate Dp.le df
  have curve (x) (hx : |x| < 2*U.δ) : ContDiffAt ℝ 2 (φ J) x ∧ |deriv (φ J) x| ≤ 1 ∧
      ‖iteratedFDeriv ℝ 2 (φ J) x‖ ≤ 2*D := by
    have germ : φ J =ᶠ[𝓝 x] ψ J := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy using agree y hy
    have x3 : |x| < 3*δ := by linarith only [hx,δU,δp]
    refine ⟨(((curves J hj).1.2 x x3.le).2.2.1.of_le (by decide)).congr_of_eventuallyEq germ,?_,?_⟩
    · rw [germ.deriv_eq]; exact (norm_snd_le (criticalTangent (ψ J) x)).trans (tan x x3).1
    · rw [(germ.iteratedFDeriv ℝ 2).eq_of_nhds,norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ,iteratedDeriv_one]
      apply norm_deriv_le_of_lip' (by positivity)
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds x3] with y hy
      exact curv _ _ x3 hy
  have alpha (x) (hx : |x| < 2*U.δ) (nx : x ≠ 0) : |referenceSlope J (φ J) x| ≤ M*|x| := by
    simpa only [ref.1,sub_zero] using ref.2.2 x 0 hx (by simpa using (show 0 < 2*U.δ by positivity)) nx
  let q := phaseImage T J (φ J) w d r h S
  have data (L : ℝ) : ∃ a N y, L ∈ I →
      a ∈ Ioc lo (7*U.δ/8) ∧ inward w e L a = lo ∧ base w L a ∈ normalBase U w ∧
      (∀ t ∈ Icc lo a, EntranceJet J (φ J) S (outward w*t) L (r^2) K ∧ ContDiffAt ℝ 2 (φ J) (outward w*t)) ∧
      SectionArc T J (φ J) U w d r h L C S a N ∧
      (∃ j ≤ N+1, ∃ t ∈ Icc lo a, point T J (φ J) w d r h S j (t,L) = (0,y)) ∧
      ∀ i ≤ N, ∀ t ∈ Icc lo a, EdgeDomain J (φ J) U w (r^2) L
        (point T J (φ J) w d r h S i (t,L)) (point T J (φ J) w d r h S (i+1) (t,L)) := by
    by_cases hl : L ∈ I
    · obtain ⟨_,_,_,_,_,_,a,ha,ea,inside,seed,N,_,arc,edges⟩ := allL L hl
      obtain ⟨y,hit,_⟩ := arc.sectionValue
      exact ⟨a,N,y,fun _ => ⟨ha,ea,inside,seed,arc,hit,fun i hi t hT => (edges i hi t hT).1⟩⟩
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
        |secondVariation g.height (target (q i) (t,L)) (0,1) (0,1)| ≤ Bₗₗ*r^3 := by
    obtain ⟨st,force,ord,ret,kr,jets,_⟩ := allL L hl
    obtain ⟨range,ea,_,seed,arc,_,edges⟩ := spec L hl
    have first := retained_arc_transport hr.1 r1 ht.1 h1 valid hl cp.le mp.le fp.le kt.le kp.le
      (budget.trans (by norm_num)) travel c st.self_of_nhds ref.2.2 force ord ea range hs ret kr jets arc
      (fun i hi => edges i hi t hs) (seed t hs).1 (seed t hs).2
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
    exact fun i hi g => retained_detuning_hessian hr.1 r1 ht.1 h1 valid hl cp.le fp.le kp.le mp.le bp.le
      ep.le (by positivity : 0 ≤ 2*D) bp₂.le ap smallD smallM (by dsimp [A]; linarith : Q ≤ A/4096) travel
      c regS hessS curve alpha st.self_of_nhds ord ea ret kr jets force arc range hs (seed t hs).1 first
      (fun i hi => ⟨vertical i hi,fun v => (raw i hi v).2⟩) i hi g (0,1) hv (by norm_num)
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
      exact second j le_rfl g
  refine ⟨S,e,a,N,y,c,family,ref.2.1,fun L hl => (sectionAt L hl).1,?_,?_⟩
  · exact fun L hl => inner_target_cover (family.arc L hl) (family.length_pos L hl).le fun i hi t hs => reg hl hs hi
  intro L hl
  obtain ⟨_,one,two⟩ := sectionAt L hl
  refine ⟨one,two,(ActualTransportBoundsReadback.zero_second_scale I hr.1 ref.1).mpr two,?_,?_⟩
  · exact fun i _ g k => seam_target_jet c (allL L hl).1 (spec L hl).2.2.1 (family.endpoint L hl) i g k
  intro t hs i hi
  have sm := reg hl hs hi
  have pos := projection_positive (family.arc L hl) hi hs sm
  refine ⟨target_chart sm pos,fun g => ⟨?_,?_⟩⟩
  · have hd := (innerExcess_derivative (J := J) (φ := φ J) (w := w) hr.1 g sm).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc valid.2.1 L hl)
    rw [hd,← phaseDetuning_eq g sm pos]; exact (bounds hl hs).1.1 i hi
  · rw [fixed_target_excess_hessian hr.1 (g.height_smooth sm) valid.2.1 hl,abs_div,
      abs_of_pos (sq_pos_of_pos hr.1),div_le_iff₀ (sq_pos_of_pos hr.1)]
    exact ((bounds hl hs).2 i hi g).trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
