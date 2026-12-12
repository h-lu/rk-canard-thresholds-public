module
public import RKPilot.GeneralTableau.AdmissionBridgeCollarChart
public import RKPilot.GeneralTableau.AdmissionBridgeScaledJets
public import RKPilot.GeneralTableau.ActualGluedWing
import all RKPilot.GeneralTableau.ActualTangent
import all RKPilot.GeneralTableau.ActualInnerTube
import all RKPilot.GeneralTableau.InnerReference
import all RKPilot.GeneralTableau.InnerProjectionBounds
import all RKPilot.GeneralTableau.ActualZeroSection
import all RKPilot.GeneralTableau.BridgeDetuningSelection
import all RKPilot.GeneralTableau.OverlapOrbit

/-! Launch the original high-jet collar, not a separately selected
low-order bridge. All phase points, stopping indices and section
values below use the exact S and e supplied by the high-jet selector. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning CollarDetuning
open scoped ContDiff Topology
noncomputable section

variable {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ}
  {U : Uniform} {w : Wing} {d r h A E M W L C K Q ℓ B : ℝ}

/-- The raw (original, not completed) step on the fixed height strip
satisfies the inward tube estimate. There is no graph premise here. -/
theorem physical_tube_from_raw (raw : RawJets T J φ U w d r h A E)
    (ref : InnerReference.Bounds J φ U.δ M)
    (valid : U.valid) (δ1 : U.δ≤1) (rp : 0<r) (hp : 0<h)
    (E0 : 0≤E) (M0 : 0≤M) (capν : E*r^2≤1/32) (caph : E*h≤1/32) (h6 : h≤1/6)
    (hl : L∈Icc U.Llo U.Lhi) (width : |L|≤W)
    (cap : M*(1+W)+1≤A) :
    PhysicalTube T J φ U w d r h L (E+3*(M*(1+W))) := by
  intro p loc tube
  have hx := (radius_abs w p loc.1.le).trans_le loc.2
  have nx : p.1≠0 := by intro z; have v := radius_abs w p loc.1.le; rw [z,abs_zero] at v; linarith only [v,loc.1]
  let v := dividedHeight φ (r^2) p
  let z := (p.1,L)
  have vb : |v|≤A := by
    have b := norm_le_norm_sub_add v (collarGamma J φ z)
    change |v|≤|excess J φ (r^2) L p|+|collarGamma J φ z| at b
    have refb := (ref.height p.1 L hx nx).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl width) M0)
    linarith only [b,refb,tube,cap]
  have src : chartInput φ (r^2) v z=p := by
    refine Prod.ext rfl ?_
    change φ p.1+r^2*((p.2-φ p.1)/r^2)=p.2
    field_simp [rp.ne']; ring
  have out : rawOutput T J φ w d (r^2) h (z,v)=advance T J d (r^2) h L w p := by
    simp only [rawOutput,chartOutput,chartStages,advance,src]; rfl
  have rect : z∈chartRectangle U :=
    ⟨abs_le.mp (hx.trans (by linarith only [valid.1])),
      ⟨by linarith only [hl.1],by linarith only [hl.2]⟩⟩
  have branch := raw.physical z rect v (vb.trans (by linarith))
  have step := raw.step z hx hl v (vb.trans (by linarith))
  rw [src,out] at branch
  rw [out] at step
  exact center_step ref (sq_pos_of_pos rp) hp δ1 E0 M0 capν caph h6
    (by gcongr) loc tube branch step

/-- The retained stack with the high-jet collar attached. The only
high jet at this point is the one at the entrance or of the ambient
step; no uniform high jet of a graph on the bridge is assumed. -/
structure HighBridgeSeed (T : Table n) (J : Data ρ) (φ : ℝ→ℝ) (U : Uniform) (w : Wing)
    (d r h A E M W C K Q ℓ B : ℝ) (S : Plane→ℝ) (e : Plane≃ₜ Plane)
    (a : ℝ→ℝ) (N : ℝ→ℕ) (y : ℝ→ℝ) : Prop where
  collarChoice : CollarChoice T J φ U w d r h ℓ S e
  joint : boundedJointJet 7 B S
  collar_mixed : jetBounds (fun x L => (φ x+r^2*S (x,L))-φ x) (collar U.δ w) (Icc U.Llo U.Lhi)
    4 2 (fun _ => B*r^2)
  collar_room : ∀ z∈collar U.δ w ×ˢ Icc U.Llo U.Lhi, ‖collarGraphPoint φ (r^2) S z‖≤3*d/8
  family : SectionFamily T J φ U w d r h C S e a N y
  launch : ∀ L∈Icc U.Llo U.Lhi, a L∈Ioc (3*U.δ/4) (7*U.δ/8)
  stage : ∀ L∈Icc U.Llo U.Lhi, ∀ᶠ l in 𝓝 L, BranchRegular T J U w d (r^2) h l
  retained : ∀ L∈Icc U.Llo U.Lhi, ∀ t∈Icc (3*U.δ/4) (a L),
    ∃ m, N L≤m ∧ Retained T J φ U w d r h L K (point T J φ w d r h S 0 (t,L)) m
  domain : ∀ L∈Icc U.Llo U.Lhi, ∀ i≤N L, ∀ t∈Icc (3*U.δ/4) (a L),
    EdgeDomain J φ U w (r^2) L (point T J φ w d r h S i (t,L)) (point T J φ w d r h S (i+1) (t,L))
  reference : InnerReference.Bounds J φ U.δ M
  raw : RawJets T J φ U w d r h A E
  ambient : ∀ q : BaseInput, (bridgeInput w r q).1∈chartRectangle U → |q.2|≤A+1 →
    BridgeAmbient T J φ w d r h Q 7 q

variable {Ω : Radii} {G : Set (Data ρ)}

set_option maxHeartbeats 3000000 in
/-- A common independent rectangle for the genuine high-jet entrances
and their entire retained physical phase stack. This is the original
collar S (including all its entrance jets) propagated by the actual
oriented tableau to the central section. -/
theorem uniform_high_collar_bridge_seed (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i)
    (hn : normalized G) (F : Family) (CW : ℝ) :
    ∃ R>0, ∃ H>0, ∃ A≥(1:ℝ), ∃ E≥(1:ℝ), ∃ M>0, ∃ W≥(1:ℝ),
      ∃ C>0, ∃ K>0, ∃ Q≥(1:ℝ), ∃ ℓ>0, ∃ B>0,
      ∃ U : Uniform, ∃ φ : Data ρ→ℝ→ℝ, ∃ d>0, ∃ P≥(1:ℝ),
      U.valid ∧ U.stageRegion=ball 0 d ∧ U.graphRegion=ball 0 (d/2) ∧
      U.driftLo=1/16 ∧ U.driftHi=1 ∧ U.δ≤1/8 ∧ R≤1/2 ∧ H≤1/6 ∧ R≤U.δ/8 ∧ H≤U.δ/24 ∧
      18*E*H≤1/4 ∧ K*R≤1/128 ∧ M*(1+W)+1≤A ∧
      (∀ J∈G, critical J U (φ J)) ∧
      (∀ J∈G, ∀ x, |x|≤2*U.δ → ‖(x,φ J x)‖≤d/3) ∧
      (∀ J∈G, ∀ x, |x|<3*U.δ → JetBound (𝕜 := ℝ) 7 P (φ J) x) ∧
      (∀ L∈Icc U.Llo U.Lhi, |L|≤W) ∧
      (∀ r∈Ioc 0 R, ∀ L∈Icc U.Llo U.Lhi, ∀ p∈U.stageRegion, coords p (r^2) (r^2*L)∈disc Ω) ∧
      (∀ J∈G, ∀ r∈Ioc 0 R, ∀ L, |L-center J|≤CW*r → L∈Icc U.Llo U.Lhi) ∧
      ∀ J∈G, ∀ θ : F.Param, ∀ r∈Ioc 0 R, ∀ h∈Ioc 0 H, ∀ w,
        ∃ S e a N y, HighBridgeSeed (F.atParam θ) J (φ J) U w d r h A E M W C K Q ℓ B S e a N y := by
  classical
  obtain ⟨b,Kf,box⟩ := field_box hΩ hn (show (0:ℝ)<1/128 by norm_num)
  obtain ⟨δ,δp,margin,d8,ψ,M,Mp,curves⟩ := InnerReference.uniform hΩ hn box
  let Ω' : Radii := fun i => min (Ω i) (δ/4)
  have hΩ' (i : Fin 4) : 0<Ω' i ∧ Ω' i<ρ i :=
    ⟨lt_min (hΩ i).1 (by positivity),(min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨R,Rp,H,Hp,κ,kp,C₀,cp,ℓ,lp,M₀,mp,B₀,bp,B,bp₂,A₀,ap,U,φ,d,dp,χ,Kχ,kχ,
    valid,region,graphRegion,lo,hi,crit,curve,cut,win,dom,δ8,⟨K₀,η,Bt,W,geo⟩,selected⟩ :=
    uniform_high_collar_with_chart hΩ' hn F CW 0 0
  have a01 : 1≤A₀ := (le_max_left 1 (0:ℝ)).trans ap.le
  have ℓp : 0<ℓ := zero_lt_one.trans_le ((le_max_left 1 (0:ℝ)).trans lp.le)
  have uδ := valid.1
  have δ1 : U.δ≤1 := δ8.trans (by norm_num)
  have kfp := zero_lt_one.trans_le box.bound_one
  have W1 := geo.width
  have W0 := zero_le_one.trans W1
  have probe : ((d/2,0):Plane)∈U.stageRegion := by
    rw [region,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨by change |d/2|<d; rw [abs_of_pos (half_pos dp)]; linarith only [dp],by simpa using dp⟩
  have half : d/2<δ/4 := by
    have c := dom R ⟨Rp,le_rfl⟩ U.Llo ⟨le_rfl,valid.2.1.le⟩ _ probe 0
    simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] using
      (c.trans_le (min_le_right ..) : ‖coords (d/2,0) (R^2) (R^2*U.Llo) 0‖<δ/4)
  have da : d≤b := by linarith only [half,margin,δp]
  have roomU : 2*U.δ<d := by linarith only [geo.room,uδ,dp]
  let A := max A₀ (2+W+M*(1+W))
  have A1 : 1≤A := a01.trans (le_max_left ..)
  have cap : M*(1+W)+1≤A := by dsimp [A]; linarith only [le_max_right A₀ (2+W+M*(1+W)),W0]
  have cap2 : 2+M*(1+W)≤A := by dsimp [A]; linarith only [le_max_right A₀ (2+W+M*(1+W)),W0]
  let Rb := min R (min 1 (d/(8*(A+2))))
  have Rbp : 0<Rb := lt_min Rp (by positivity)
  have rOld {r : ℝ} (hr : r∈Ioc 0 Rb) : r∈Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  have wideGeo : CollarChartBounds Ω' G F U φ Rb H A d K₀ η Bt W := {
    field := geo.field, tolerance := geo.tolerance,budget := geo.budget,width := W1,region := region,
    room := geo.room,graph := geo.graph,tables := geo.tables,detuning := geo.detuning,
    radii := fun r hr => by
      have old := geo.radii r (rOld hr)
      have r1 := (hr.2.trans (min_le_right .. : Rb≤_)).trans (min_le_left ..)
      have r2 : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 hr.1.le]
      have s := (hr.2.trans (min_le_right .. : Rb≤_)).trans (min_le_right .. : min 1 (d/(8*(A+2)))≤_)
      have z := (le_div_iff₀ (by positivity : 0<8*(A+2))).mp s
      exact ⟨old.1,by nlinarith only [z,mul_le_mul_of_nonneg_right r2 (show 0≤A+2 by linarith)],old.2.2⟩
    steps := geo.steps,physical := geo.physical }
  obtain ⟨Rs,rsp,Hs,hsp,Es,es1,steps⟩ := uniform_raw_jets hΩ' hn wideGeo valid δ8 A1 Rbp Hp
  obtain ⟨Q,q1,ambient⟩ := uniform_bridge_ambient_jets hΩ' hn wideGeo valid δ8 A1 Hp 7
  obtain ⟨P,p1,_,_,curvejets,_⟩ := uniform_critical_rate_jets hΩ' hn wideGeo 7
  obtain ⟨Re,rep,He,hep,reR,heH,Kstep,kstep,entry⟩ :=
    ActualTangent.uniform_on_fixed_chart hΩ' hn geo valid δ8 Rp Hp a01
  -- Only the auxiliary raw projection estimate uses the larger reference
  -- box. All selected trajectories, including the stopping count, use φ,d.
  obtain ⟨Rref,rrp,Href,hrp,Er,er1,refRaw⟩ :=
    reference_raw hΩ hn F box δp margin d8 (fun J hj => (curves J hj).1.2) valid A1
  obtain ⟨D,D1,rates⟩ := uniform_rate_derivative hΩ hn box
  obtain ⟨Bf,bf1,tables⟩ := A06.family_bounds F
  let E := max Es Er
  have E1 : 1≤E := es1.trans (le_max_left ..)
  have E0 := zero_le_one.trans E1
  let σ := min (U.δ/128) (1/(64*C₀*(1+ℓ)))
  have σp : 0<σ := lt_min (by positivity) (by positivity)
  have narrow : σ≤U.δ/128 := min_le_left ..
  have band : C₀*(1+ℓ)*σ≤1/64 := by
    have z := (le_div_iff₀ (by positivity : 0<64*C₀*(1+ℓ))).mp
      (show σ≤1/(64*C₀*(1+ℓ)) from min_le_right ..)
    nlinarith only [z]
  let F₁ := E+3*(M*(1+W))
  have fp : 0<F₁ := by dsimp [F₁]; positivity
  let Ken := (Kstep+3*ℓ)/κ
  have kenp : 0<Ken := by dsimp [Ken]; positivity
  let bstart := Ken+4*F₁
  let K := bstart+8*F₁
  have Kp : 0<K := by dsimp [K,bstart]; positivity
  let Z := projectionConstant Er (M*(1+W)) K
  let Btan := 8*Z+4+ℓ
  let gain := 16*(2*Z+1)
  let C := Z*(1+Btan+gain)+Btan+3*gain+Z
  have zp : 0<Z := by dsimp [Z,projectionConstant]; positivity
  have btp : 0<Btan := by dsimp [Btan]; positivity
  have gp : 0<gain := by dsimp [gain]; positivity
  have Cpos : 0<C := by dsimp [C]; positivity
  let R' := min Rb (min Rs (min Re (min Rref (min (1/2) (min (U.δ/8) (min (δ/4)
    (min (1/(Z*(1+Btan+gain)^2)) (min (1/(128*K)) (1/(32*E))))))))))
  let H' := min (H/2) (min Hs (min He (min Href (min (1/6) (min (U.δ/24)
    (min (1/(72*E)) (min (1/(32*E)) (min (1/(2*C₀*(1+ℓ))) (1/(2*Bf*Kf))))))))))
  have rp : 0<R' := by dsimp [R']; positivity
  have hp : 0<H' := by dsimp [H']; positivity
  have rC : R'≤Rb ∧ R'≤Rs ∧ R'≤Re ∧ R'≤Rref ∧ R'≤1/2 ∧ R'≤U.δ/8 ∧ R'≤δ/4 ∧
    R'≤1/(Z*(1+Btan+gain)^2) ∧ R'≤1/(128*K) ∧ R'≤1/(32*E) := by
    have t : R'≤R' := le_rfl
    simpa only [R',le_min_iff] using t
  obtain ⟨rRb,rRs,rRe,rRref,rhalf,rδ,rδref,rZ,rK,rE⟩ := rC
  have hC : H'≤H/2 ∧ H'≤Hs ∧ H'≤He ∧ H'≤Href ∧ H'≤1/6 ∧ H'≤U.δ/24 ∧
    H'≤1/(72*E) ∧ H'≤1/(32*E) ∧ H'≤1/(2*C₀*(1+ℓ)) ∧ H'≤1/(2*Bf*Kf) := by
    have t : H'≤H' := le_rfl
    simpa only [H',le_min_iff] using t
  obtain ⟨hH,hHs,hHe,hHref,h6,hδ,hEs,hE,hC₀,hstage⟩ := hC
  have kcap : K*R'≤1/128 := by nlinarith only [(le_div_iff₀ (by positivity : 0<128*K)).mp rK]
  have ecap : 18*E*H'≤1/4 := by nlinarith only [(le_div_iff₀ (by positivity : 0<72*E)).mp hEs]
  have wr {L : ℝ} (hl : L∈Icc U.Llo U.Lhi) : |L|≤W :=
    geo.detuning L ⟨by linarith only [hl.1],by linarith only [hl.2]⟩
  have rrOld {r} (hr : r∈Ioc 0 R') := rOld (show r∈Ioc 0 Rb from ⟨hr.1,hr.2.trans rRb⟩)
  have criticalRoom (J : Data ρ) (hj : J∈G) (x : ℝ) (hx : |x|≤2*U.δ) :
      ‖(x,φ J x)‖≤d/3 := by
    apply norm_prod_le_iff.mpr
    refine ⟨hx.trans (by linarith only [geo.room]),?_⟩
    exact (geo.graph J hj x (hx.trans (by linarith only [uδ]))).1.trans (by linarith only [dp])
  refine ⟨R',rp,H',hp,A,A1,E,E1,M,Mp,W,W1,C,Cpos,K,Kp,Q,q1,ℓ,ℓp,B,bp₂,U,φ,d,dp,P,p1,
    valid,region,graphRegion,lo,hi,δ8,rhalf,h6,rδ,hδ,ecap,kcap,cap,crit,criticalRoom,curvejets,fun _ hl => wr hl,
    (fun r hr L hl p hp i => (dom r (rrOld hr) L hl p hp i).trans_le (min_le_left ..)),
    (fun J hj r hr => win J hj r (rrOld hr)),?_⟩
  intro J hj θ r hr h hh w
  let T := F.atParam θ
  have rr := rrOld hr
  have hhOld : h∈Ioc 0 H := ⟨hh.1,hh.2.trans (hH.trans (by linarith only [Hp]))⟩
  have r1 : r≤1 := hr.2.trans (rhalf.trans (by norm_num))
  have rv : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 hr.1.le]
  have ν1 := rv.trans r1
  have rcap : E*r^2≤1/32 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0<32*E)).mp (hr.2.trans rE),mul_le_mul_of_nonneg_left rv E0]
  have hc : E*h≤1/32 := by nlinarith only [(le_div_iff₀ (by positivity : 0<32*E)).mp (hh.2.trans hE)]
  have stop : 3*(h*r^2)≤U.δ/8 := by linarith only [hh.2.trans hδ,mul_le_of_le_one_right hh.1.le ν1]
  have kh : K*r≤1/128 := (mul_le_mul_of_nonneg_left hr.2 Kp.le).trans kcap
  have kh' : K*r≤1/64 := kh.trans (by norm_num)
  have tiny : Z*r*(1+Btan+gain)^2≤1 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0<Z*(1+Btan+gain)^2)).mp (hr.2.trans rZ)]
  have mesh : h*r≤1/2 := (mul_le_of_le_one_right hh.1.le r1).trans (hh.2.trans (h6.trans (by norm_num)))
  have sml : C₀*(1+ℓ)*(h*r^2)≤1/2 := by
    have a := (le_div_iff₀ (by positivity : 0<2*C₀*(1+ℓ))).mp (hh.2.trans hC₀)
    have t := mul_le_of_le_one_right (show 0≤C₀*(1+ℓ)*h from mul_nonneg (by positivity) hh.1.le) ν1
    nlinarith only [a,t]
  have Bstep : h*Bf*Kf≤1/2 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0<2*Bf*Kf)).mp (hh.2.trans hstage)]
  have ⟨origin,shape⟩ := (curves J hj).1
  have ref : InnerReference.Bounds J (φ J) U.δ M :=
    InnerReference.on_selected box hj valid region (crit J hj) roomU da
      (by linarith only [half,δp]) margin δp shape (curves J hj).2
  obtain ⟨δU,agree⟩ := critical_agreement box hj valid region (crit J hj) margin half
    (fun x hx => ⟨(shape x hx).1,(shape x hx).2.1⟩)
  have ref' := (curves J hj).2
  have refSmall : InnerReference.Bounds J (ψ J) δ M := {
    speed := fun x hx => ref'.speed x (by linarith)
    slope := fun x hx => ref'.slope x (by linarith)
    vertical := fun x hx => ref'.vertical x (by linarith)
    fast := fun x l b hx => ref'.fast x l b (by linarith)
    height := fun x l hx => ref'.height x l (by linarith)
    change := fun x y l hx hy => ref'.change x y l (by linarith) (by linarith) }
  obtain ⟨root,rootEq,_,rootBound,rootOn,sel⟩ := selected J hj w
  obtain ⟨Ex,Px,Dx,S,e,sc,joint,mixed,room⟩ := sel θ r rr h hhOld
  have c : CollarChoice T J (φ J) U w d r h ℓ S e :=
    ⟨A₀,κ,C₀,M₀,B₀,B,a01,χ w,root,Ex,Px,Dx,sc⟩
  have raw0 := steps J hj θ w r ⟨hr.1,hr.2.trans rRs⟩ h ⟨hh.1,hh.2.trans hHs⟩
  have raw : RawJets T J (φ J) U w d r h A E := by
    refine ⟨raw0.physical,?_,?_,?_,?_⟩
    · exact grow_buffer raw0.horizontal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left Es Er) hh.1.le) (sq_nonneg r))
    · exact grow_buffer raw0.displacement (mul_le_mul_of_nonneg_right (le_max_left Es Er) hh.1.le)
    · dsimp only
      intro z hz v hv
      have s := raw0.transverse z hz v hv
      refine ⟨s.base_regular,s.normal_regular,?_⟩
      intro a b ha hb bx
      have bounds := s.bounds a b ha hb bx
      have t := mul_le_mul_of_nonneg_right (le_max_left Es Er) hh.1.le
      exact ⟨bounds.1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right t (sq_nonneg r)) (by positivity)),
        bounds.2.trans (mul_le_mul_of_nonneg_right t (by positivity))⟩
    · intro z hx hl v hv
      have s := raw0.step z hx hl v hv
      have b := add_nonneg (sq_nonneg r) (mul_nonneg hh.1.le (abs_nonneg (imbalance J (φ J) z v)))
      exact ⟨s.fast.trans (mul_le_mul_of_nonneg_right (le_max_left Es Er) b),
        s.normal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Es Er) hh.1.le) b)⟩
  have ax (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) :
      ArcRetention T J (φ J) U w d r h L K S e ∧
      PhysicalOverlap T J (φ J) U w (r^2) h σ L S e ∧
      PhysicalTube T J (φ J) U w d r h L F₁ := by
    have patch := physical_overlap sc valid lo hi (mul_pos hh.1 (sq_pos_of_pos hr.1))
      (show 0≤C₀*(1+ℓ) by positivity) sml σp narrow band (by linarith only [stop,uδ]) hl
    have ent := entry J hj w θ r ⟨hr.1,hr.2.trans rRe⟩ h ⟨hh.1,hh.2.trans hHe⟩
      sc patch narrow hl kp ℓp.le (cut w) rootEq rootBound rootOn
    have tube := physical_tube_from_raw raw ref valid δ1 hr.1 hh.1 E0 Mp.le rcap hc
      (hh.2.trans h6) hl (wr hl) cap
    refine ⟨from_arc uδ hr.1 hh.1 σp δ1 fp.le (by dsimp [bstart]; linarith only [kenp])
      (by dsimp [bstart]; linarith only [fp]) rv kh' (hh.2.trans h6) stop patch ent tube,patch,tube⟩
  have stage (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) :
      ∀ᶠ l in 𝓝 L, BranchRegular T J U w d (r^2) h l := by
    have rroom := geo.radii r rr
    have nu : r^2≤b := (le_mul_of_one_le_right (sq_nonneg r) W1).trans
      (rroom.2.2.trans (by linarith only [da,dp]))
    have ld : |r^2*L|<b := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_mul_of_nonneg_left (wr hl) (sq_nonneg r)).trans_lt
        (rroom.2.2.trans_lt (by linarith only [da,dp,box.radius_pos]))
    obtain ⟨row,inv,wt⟩ := tables θ
    have row' := (oriented_bounds T w (F.order θ.1 θ.2) row inv wt).1
    filter_upwards [(show Continuous (fun l : ℝ => |r^2*l|) by fun_prop).continuousAt.eventually_lt continuousAt_const ld]
      with l hl
    exact branch_regular hΩ hn box hj (rates J hj).1 region dp da ⟨sq_nonneg r,ν1⟩ nu hl hh.1.le row'
      (by rw [show |w.sign*h|=h by cases w <;> simp [Wing.sign,abs_of_pos hh.1]]; exact Bstep)
  have refraw := refRaw J hj θ w r ⟨hr.1,hr.2.trans rRref⟩ h ⟨hh.1,hh.2.trans hHref⟩
  have arcs (L : ℝ) (hL : L∈Icc U.Llo U.Lhi) :
      ∃ a N y, inward w e L a=3*U.δ/4 ∧ a∈Ioc (3*U.δ/4) (7*U.δ/8) ∧
        SectionArc T J (φ J) U w d r h L C S a N ∧
        (∃ i≤N+1, ∃ t∈Icc (3*U.δ/4) a, point T J (φ J) w d r h S i (t,L)=(0,y)) ∧
        (∀ t∈Icc (3*U.δ/4) a, ∃ m, N≤m ∧ Retained T J (φ J) U w d r h L K
          (point T J (φ J) w d r h S 0 (t,L)) m) ∧
        ∀ i≤N, ∀ t∈Icc (3*U.δ/4) a, EdgeDomain J (φ J) U w (r^2) L
          (point T J (φ J) w d r h S i (t,L)) (point T J (φ J) w d r h S (i+1) (t,L)) := by
    obtain ⟨ret,patch,tube⟩ := ax L hL
    have sm : 18*Er*h≤1/4 := by
      have t := mul_le_mul (le_max_right Es Er) hh.2 hh.1.le E0
      nlinarith only [t,ecap]
    obtain ⟨center,cells⟩ := transfer_projection refraw refSmall tube agree region da uδ
      (by linarith only [δU,hr.2.trans rδref,half,δp,roomU])
      δ1 cap2 (wr hL) Mp.le Kp.le er1 hr.1 hh.1 (hh.2.trans h6) sm
      (by linarith only [stop,uδ]) hL
    obtain ⟨b,hb,eb,N,nz,sec⟩ := section_of_interval hr.1 hh.1 uδ σp zp.le
      (by dsimp [Btan]; linarith only [zp,ℓp]) (by dsimp [Btan]; linarith only [ℓp])
      (le_refl gain) (by dsimp [Btan]; linarith only [zp])
      tiny mesh kh stop c patch ret center cells
    have bmax : b≤7*U.δ/8 := by linarith only [hb.2,stop]
    obtain ⟨y,hy,_⟩ := sec.sectionValue
    have regular (x : ℝ) (hx : |x|<2*U.δ) : ContDiffAt ℝ 2 (φ J) x :=
      (curve J hj x (by linarith only [hx,uδ])).of_le (by simp)
    have domains := retained_domains hr.1 hh.1 uδ (by linarith only [stop,uδ]) regular patch.ordered eb bmax ret sec
    refine ⟨b,N,y,eb,⟨by linarith only [hb.1,mul_pos hh.1 (sq_pos_of_pos hr.1)],bmax⟩,sec,hy,?_,domains⟩
    intro t ht
    obtain ⟨a,_,ea,cert⟩ := ret
    have eq := patch.ordered.injective (ea.trans eb.symm)
    subst a
    obtain ⟨m,_,kept,_⟩ := cert t ht
    refine ⟨m,?_,kept⟩
    by_contra! fail
    have pos := sec.positive (m+1) (by omega) t ht
    exact (not_lt_of_ge kept.crossing.2) (div_pos pos hr.1)
  have allArcs (L : ℝ) : ∃ a N y, L∈Icc U.Llo U.Lhi →
      inward w e L a=3*U.δ/4 ∧ a∈Ioc (3*U.δ/4) (7*U.δ/8) ∧
        SectionArc T J (φ J) U w d r h L C S a N ∧
        (∃ i≤N+1, ∃ t∈Icc (3*U.δ/4) a, point T J (φ J) w d r h S i (t,L)=(0,y)) ∧
        (∀ t∈Icc (3*U.δ/4) a, ∃ m, N≤m ∧ Retained T J (φ J) U w d r h L K
          (point T J (φ J) w d r h S 0 (t,L)) m) ∧
        ∀ i≤N, ∀ t∈Icc (3*U.δ/4) a, EdgeDomain J (φ J) U w (r^2) L
          (point T J (φ J) w d r h S i (t,L)) (point T J (φ J) w d r h S (i+1) (t,L)) := by
    by_cases hl : L∈Icc U.Llo U.Lhi
    · obtain ⟨a,N,y,s⟩ := arcs L hl
      exact ⟨a,N,y,fun _ => s⟩
    · exact ⟨0,0,0,fun h => (hl h).elim⟩
  choose a N y fam using allArcs
  have family : SectionFamily T J (φ J) U w d r h C S e a N y :=
    ⟨fun L hl => (fam L hl).1,fun L hl => (fam L hl).2.1.1,
      fun L hl => (ax L hl).2.1.ordered,fun L hl => (fam L hl).2.2.1,fun L hl => (fam L hl).2.2.2.1⟩
  exact ⟨S,e,a,N,y,c,joint,mixed,room,family,fun L hl => (fam L hl).2.1,stage,
    fun L hl => (fam L hl).2.2.2.2.1,fun L hl => (fam L hl).2.2.2.2.2,
    ref,raw,ambient J hj θ w r ⟨hr.1,hr.2.trans rRb⟩ (hr.2.trans rhalf) h ⟨hh.1.le,hh.2.trans hH⟩⟩

end
end RKPilot.SmallStep.CompactFold.AdmissionJets
