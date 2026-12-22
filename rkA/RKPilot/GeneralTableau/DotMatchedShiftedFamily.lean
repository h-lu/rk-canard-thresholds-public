module
public import RKPilot.GeneralTableau.DotMatchedShiftedPaste
public import RKPilot.GeneralTableau.DotMatchedHighReference
import all RKPilot.GeneralTableau.ActualCollar
import all RKPilot.GeneralTableau.Field
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open MatchedCollar AdmissionJets Filter GraphTangent OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)}

set_option maxHeartbeats 3300000 in
/-- The strip and the unshifted numerical step are fixed before choosing
the exterior correction. The original physical RK branches on the closed
collar, the mixed jets and the drift bounds hold for every such correction.
The entire entrance arc crosses the central section on the actual retained orbits.
The shift budget may depend on the geometry. Only its step face shrinks. -/
theorem uniform_shifted_collar (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
    ∃ Qb ≥ (0:ℝ), ∃ B₂ > (0:ℝ), ∃ A : ℝ, ∃ ap : max 1 A₀ < A, ∃ U : Uniform,
      ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ), ∃ χ : Wing → Plane → ℝ, ∃ K > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ U.graphRegion = ball 0 (d/2) ∧ U.driftLo = 1/16 ∧ U.driftHi = 1 ∧
      (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ x, |x| ≤ 3*U.δ → ContDiffAt ℝ ω (φ J) x) ∧ (∀ w, ChartCutoff U w (χ w) K) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      U.δ ≤ 1/8 ∧ (∃ K₀ η Bt W, CollarChartBounds Ω G F U φ R H A d K₀ η Bt W) ∧
      ∃ σ > (0:ℝ), ∃ E₁ ≥ (1:ℝ), ∃ Kr > (0:ℝ), ∃ Csec > (0:ℝ), ∃ Dsec ≥ (1:ℝ),
      ∀ D₀ > (0:ℝ), ∃ H₁ ∈ Ioc 0 H, ∀ J ∈ G, ∀ w, ∀ θ : F.Param, ∀ r ∈ Ioc 0 R,
        ∀ h ∈ Ioc 0 H₁, ∃ E P D S₀,
          coupledChart (F.atParam θ) J (φ J) U w d (r^2) h A κ C
            ((le_max_left 1 A₀).trans ap.le) (χ w) E P D ∧
          invariantStripGraph E P A S₀ ∧
          (∀ z v, |v| ≤ A → ∀ k, 2 ≤ k → k ≤ 7 →
            ‖iteratedFDeriv ℝ k (fun p : Plane × ℝ => E p.2 p.1) (z,v)‖ ≤ Qb*h*r^2 ∧
            ‖iteratedFDeriv ℝ k (fun p : Plane × ℝ => P p.1 p.2) (z,v)‖ ≤ Qb*h) ∧
          ∀ g, CollarShift U w D₀ h g → ∃ S e a N y,
            ShiftedGraph U E P g S₀ (r^2) h A κ C ℓ Qb D₀ S e ∧
            ShiftedPaste (F.atParam θ) J (φ J) U w d r h B₂ σ E₁ ((E₁+3*ℓ)/κ) Kr Csec Dsec S e a N y ∧
            (g=0 → boundedJointJet 13 B₂ S ∧ (∀ z, |S z| ≤ A-1/3) ∧ graphSlope (ℓ-1) S) := by
  obtain ⟨a,Kₐ,outer⟩ := field_box hΩ hn (show (0:ℝ) < 1 by norm_num)
  obtain ⟨Df,D1,jets⟩ := uniform_rate_derivative hΩ hn outer
  have ap₀ := outer.radius_pos
  have Dp : 0 ≤ Df := zero_le_one.trans D1
  have Kp : 0 ≤ Kₐ := zero_le_one.trans outer.bound_one
  -- Choose a smaller physical polydisc before obtaining any graph.
  obtain ⟨ε₀,ep₀,retention⟩ := shifted_retention_room hΩ hn
  let ε := min (min ε₀ (a/2)) (1/(8*(Df+7*Kₐ)))
  let Ω' : Radii := fun i => min (Ω i) ε
  have εp : 0 < ε := lt_min (lt_min ep₀ (by positivity)) (by positivity)
  have hΩ' (i) : 0 < Ω' i ∧ Ω' i < ρ i :=
    ⟨lt_min (hΩ i).1 εp, (min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨R,rp,H,hp,κ,kp,C,cp,ℓ,lp,M,mp,F₀,fp,A,ap,U,φ,d,dp,χ,K,Kχ,valid,region,crit,
    cut,win,dom,side,d8,⟨R₀,H₀,K₀,η,B₀,W,rR,hH,geo⟩,loc⟩ :=
    uniform_actual_collar_location_with_bounds hΩ' hn F CW A₀ ℓ₀
  have a1 := (le_max_left 1 A₀).trans ap.le
  have ℓp : 0 < ℓ := zero_lt_one.trans_le ((le_max_left ..).trans lp.le)
  have dε : d ≤ ε := by
    let z : C4 := fun _ => (d:ℂ)
    have zn : ‖z‖ ≤ d := (pi_norm_le_iff_of_nonneg dp.le).mpr
      (fun i => by simp [z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp])
    have sub : d < Ω' 0 := by
      simpa [z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] using geo.field.contained z zn 0
    exact sub.le.trans (min_le_right ..)
  have both := dε.trans (min_le_left .. : ε ≤ min ε₀ (a/2))
  have da := both.trans (min_le_right .. : min ε₀ (a/2) ≤ a/2)
  have small : (Df+7*Kₐ)*d ≤ 1/8 := by
    have b := (le_div_iff₀ (by positivity : 0 < 8*(Df+7*Kₐ))).mp (dε.trans (min_le_right ..))
    nlinarith only [b]
  have slow (J) (hJ : J ∈ G) (x) (hx : |x| ≤ 3*U.δ) :
      |(parts J 0 0 (x,φ J x)).2-x| ≤ |x|/8 :=
    critical_slow_margin hn hJ (fun i => by simpa using (hΩ i).1.trans (hΩ i).2)
      ap₀ dp valid.1 d8 geo.room da Dp Kp small (crit J hJ).1
      (fun t ht => ⟨(geo.graph J hJ t ht).1,(geo.graph J hJ t ht).2.2⟩)
      (jets J hJ).1 ((jets J hJ).2.1 0 (by simpa using ap₀)) (jets J hJ).2.2 x hx
  have H₀p : 0<H₀ := hp.trans_le hH
  obtain ⟨Mh,mh1,increments⟩ := uniform_divided_increment_jets hΩ' hn geo valid d8 a1 H₀p 13
  obtain ⟨Z,z1,cutoffJets⟩ := cutoff_higher_budget (A := A) cut 13
  let Qbudget := (2:ℝ)^13*Z*(Mh+κ*(A+1))
  have Q0 : 0≤Qbudget := by dsimp [Qbudget]; positivity
  let L := ℓ+1+2*(C+1)/κ
  have Lp : 0 < L := by unfold L; positivity
  have ℓL : ℓ ≤ L := (le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  have slack : 2*(C+1) ≤ κ*L := by
    unfold L
    rw [mul_add κ (ℓ+1),show κ*(2*(C+1)/κ)=2*(C+1) by field_simp]
    linarith only [mul_pos kp (show 0 < ℓ+1 by positivity)]
  let B₂ := max (graphJetBudget A L (C+1) (Qbudget+1) κ 7) (graphJetBudget A L (C+1) Qbudget κ 13)
  have B₂p : 0 < B₂ := zero_lt_one.trans_le ((graphJetBudget_one ..).trans (le_max_left ..))
  let B := F₀+Kₐ*(2*M/κ)+C*(1+ℓ)*F₀
  have Bp : 0 < B := by dsimp [B]; positivity
  obtain ⟨R₁,r₁,Hraw,hraw,Aw,wide,E₁,e₁,Kr,kr,Csec,csec,Dsec,dsec,bridge⟩ :=
    retention hΩ' geo valid d8 crit (rp.trans_le rR) H₀p a1 (both.trans (min_le_left ..)) kp Lp B₂p
  let σ := min (U.δ/256) (1/(64*(C+1)*(1+L)))
  have sp : 0 < σ := lt_min (by linarith only [valid.1]) (by positivity)
  have narrow : σ ≤ U.δ/256 := min_le_left ..
  have band : (C+1)*(1+L)*σ ≤ 1/64 := by
    have z := (le_div_iff₀ (by positivity : 0 < 64*(C+1)*(1+L))).mp
      (show σ ≤ 1/(64*(C+1)*(1+L)) from min_le_right ..)
    nlinarith only [z]
  let R' := min R (min (1/2) (min (1/(32*B)) (min (κ/(28*(C+1)*(1+L))) R₁)))
  let H' := min H (min (H₀/2) (min (1/3) (min (1/(32*B)) Hraw)))
  have R'p : 0 < R' := by dsimp [R']; positivity
  have H'p : 0 < H' := lt_min hp (by positivity)
  have inR {r} (hr : r ∈ Ioc 0 R') : r ∈ Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  have field' : FieldBox Ω ρ G d K₀ η := { geo.field with
    contained := fun z hz i => (geo.field.contained z hz i).trans_le (min_le_left ..) }
  have newGeo : CollarChartBounds Ω G F U φ R' H' A d K₀ η B₀ W := {
    field := field', tolerance := geo.tolerance, budget := geo.budget, width := geo.width,
    region := geo.region, room := geo.room, graph := geo.graph, tables := geo.tables,
    detuning := geo.detuning, radii := fun r hr => geo.radii r ⟨hr.1,(inR hr).2.trans rR⟩,
    steps := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((min_le_left H _).trans hH) (zero_le_one.trans geo.budget))
      (zero_le_one.trans geo.field.bound_one)).trans geo.steps,
    physical := geo.physical }
  refine ⟨R',R'p,H',H'p,κ,kp,C,cp,L,lp.trans_le ℓL,Qbudget,Q0,B₂,B₂p,A,ap,U,φ,d,dp,χ,K,Kχ,
    valid,region,geo.physical.1,geo.physical.2.1,geo.physical.2.2,crit,
    (fun J hj x hx => (geo.graph J hj x hx).2.2.1),cut,fun J hJ r hr => win J hJ r (inR hr),?_,
    d8,⟨K₀,η,B₀,W,newGeo⟩,σ,sp,E₁,e₁,Kr,kr,Csec,csec,Dsec,dsec,?_⟩
  · intro r hr L hL p hp
    exact fun i => ((dom r (inR hr) L hL p hp) i).trans_le (min_le_left ..)
  intro D₀ dp₀
  have margin (w : Wing) : ∃ t > (0:ℝ), thickening t (collar U.δ w ×ˢ Icc U.Llo U.Lhi) ⊆ collarCore U w := by
    have compact : IsCompact (collar U.δ w) := by cases w <;> exact isCompact_Icc
    exact (compact.prod isCompact_Icc).exists_thickening_subset_open (isOpen_ball.prod isOpen_ball) (collar_inside_core valid w)
  choose t tp nearW using margin
  let t₀ := min (t .attracting) (t .repelling)
  have tpos : 0 < t₀ := lt_min (tp _) (tp _)
  have tbound (w : Wing) : t₀ ≤ t w := by cases w <;> first | exact min_le_left .. | exact min_le_right ..
  let H₁ := min H' (min (t₀/(2*F₀)) (min (1/(2*D₀)) (1/(32*C*(2*D₀/κ)))))
  have H₁p : 0 < H₁ := by dsimp [H₁]; positivity
  refine ⟨H₁,⟨H₁p,min_le_left ..⟩,?_⟩
  intro J hJ w θ r hr h hh₁
  have hh : h ∈ Ioc 0 H' := ⟨hh₁.1,hh₁.2.trans (min_le_left ..)⟩
  have hb := hh₁.2
  simp only [H₁,le_min_iff] at hb
  obtain ⟨_,ht,hs,hc⟩ := hb
  obtain ⟨root,rootEq,_,rootBound,rootOn,selected⟩ := loc J hJ w
  have r₀ := inR hr
  have h₀ : h ∈ Ioc 0 H := ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  have rbox : r ∈ Ioc 0 R₀ := ⟨hr.1,r₀.2.trans rR⟩
  have htest := hh.2.trans (min_le_right .. : H' ≤ min (H₀/2) (min (1/3) (min (1/(32*B)) Hraw)))
  have hbox : h ∈ Icc 0 (H₀/2) := ⟨hh.1.le,htest.trans (min_le_left ..)⟩
  have h3 : h≤1/3 := (htest.trans (min_le_right ..)).trans (min_le_left ..)
  have h1 : h≤1 := by linarith only [h3]
  have rb := hr.2
  simp only [R',le_min_iff] at rb
  obtain ⟨_,rhalf,rb,rs,rsmall⟩ := rb
  obtain ⟨E,P,D,S₀,e₀,g,gap,raw⟩ := selected θ r r₀ h h₀
  let ν := r^2
  have vp : 0 < ν := sq_pos_of_pos hr.1
  have v1 : ν ≤ 1 := (geo.radii r rbox).1
  have near (z) (hz : z ∈ normalBase U w) :=
    ((cut w).support z (((cut w).plateau z hz) ▸ one_ne_zero)).1
  have inCritical (z) (hz : z ∈ normalBase U w) : |z.1| ≤ 3*U.δ := by
    linarith only [(near z hz).1,valid.1]
  have data (z) (hz : z ∈ normalBase U w) :
      DifferentiableAt ℝ (physicalRates J) (criticalPoint (φ J) z.1) ∧
      reducedNormalSlope J (φ J) w z.1 < 0 ∧
      ‖fderiv ℝ (physicalRates J) (criticalPoint (φ J) z.1)‖ ≤ Kₐ := by
    have yb := (geo.graph J hJ z.1 (inCritical z hz)).1
    have pn : ‖criticalPoint (φ J) z.1‖ ≤ d/2 :=
      norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr
        ⟨(inCritical z hz).trans geo.room.le,yb.trans (by linarith)⟩,by simp [criticalPoint]; positivity⟩
    obtain ⟨sg,reg⟩ := side J hJ w z.1 (near z hz)
    exact ⟨reg,sg.trans_lt (by linarith),(jets J hJ).2.1 _ (pn.trans_lt (by linarith))⟩
  have factor {z : Plane} (hz : z ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi) :=
    g.forward_factor (cut w) raw hh.1 vp v1 cp.le ℓp.le fp.le Kp data hz
  have νr : ν ≤ r := by
    dsimp [ν]; nlinarith only [mul_le_mul_of_nonneg_right (rhalf.trans (by norm_num : (1:ℝ)/2 ≤ 1)) hr.1.le]
  have cap : B*(h+ν) ≤ 1/16 := by
    have hn₁ := ((htest.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_left .. : min (1/(32*B)) Hraw ≤ 1/(32*B))
    have p : 0 < 32*B := by positivity
    nlinarith only [(le_div_iff₀ p).mp hn₁,(le_div_iff₀ p).mp (νr.trans rb)]
  have high := completed_strip_higher g.chart (cut w) (zero_le_one.trans mh1)
    hh.1.le vp.le kp.le (zero_le_one.trans z1) 13 (cutoffJets w)
    (increments J hJ θ w r rbox rhalf h hbox)
  have full : stripHigher (fun s => E s.2 s.1) (fun s => P s.1 s.2) A ν h Qbudget 7 :=
    fun z v hv k k2 k7 => high z v hv k k2 (by omega)
  refine ⟨E,P,D,S₀,g.chart,g.invariant,full,?_⟩
  intro f shift
  have small : D₀*h ≤ 1/2 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*D₀)).mp hs]
  have base : 28*(C+1)*(1+L)*ν ≤ κ := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 28*(C+1)*(1+L))).mp (νr.trans rs)]
  have sl : graphSlope L S₀ := fun z x => (g.slope z x).trans
    (mul_le_mul_of_nonneg_right ℓL (norm_nonneg _))
  obtain ⟨S,e,sh⟩ := shift.select g.chart (cut w) hh.1 h1 vp v1 cp.le kp dp₀.le Q0 Lp
    small slack base gap.gap_cap full g.invariant sl
  have short : F₀*h*ν < t w := by
    have b := (le_div_iff₀ (by positivity : 0 < 2*F₀)).mp ht
    linarith only [b,mul_le_of_le_one_right (mul_nonneg fp.le hh.1.le) v1,tpos,tbound w]
  have ph := fun z hz => sh.physical valid shift g.chart (cut w) raw vp hh.1 fp.le short (nearW w)
    (z:=z) hz
  have hsmall := ((htest.trans (min_le_right ..)).trans (min_le_right ..)).trans (min_le_right ..)
  obtain ⟨jetsRaw,stop,launch⟩ := bridge J hJ θ w r ⟨hr.1,rsmall⟩ h ⟨hh.1,hsmall⟩
  have gamma (z) (hz : z ∈ normalBase U w) :
      |collarGamma J (φ J) z| ≤ A ∧ criticalNormal J (φ J) w z (collarGamma J (φ J) z) = 0 := by
    rw [← rootOn z hz]
    exact ⟨rootBound z,by simpa [cutoffCriticalRate,(cut w).plateau z hz] using rootEq z⟩
  suffices num : NumericCollarData J (F.atParam θ) U (φ J) w d r h B₂ S (forwardCollarBase w e) by
    have edges := fun z hz => sh.endpoint valid shift g.chart (cut w) raw vp z hz
    have patch := fun L' hl => sh.overlap num edges valid geo.physical.2.1 geo.physical.2.2
      (mul_pos hh.1 vp) (by positivity) sp narrow band (by linarith only [stop,valid.1]) (L:=L') hl
    obtain ⟨incoming,a,N,y,sc,target⟩ := launch sp num patch fun L' hl =>
      sh.entrance g.chart (cut w) shift valid hh.1 kp Lp.le jetsRaw wide gamma (patch L' hl) narrow hl
    refine ⟨S,e,a,N,y,sh,⟨sc,incoming,sh.core_step g.chart shift (cut w) valid hr.1,target⟩,?_⟩
    intro zero
    obtain ⟨jet,bnd⟩ := zero_shift_jets sh zero g.chart high hh.1 h3 kp cp Q0 Lp ⟨vp.le,v1⟩
    refine ⟨⟨jet.1,fun z k hk => (jet.2 z k hk).trans (le_max_right ..)⟩,bnd,?_⟩
    have eq : translatedHeight P f = P := by rw [zero]; funext z v; exact add_zero _
    have iden : S₀=S := sh.unique _ (by rw [eq]; exact g.invariant)
    rw [← iden]
    have lim : ℓ ≤ L-1 := by unfold L; linarith only [show 0≤2*(C+1)/κ by positivity]
    exact fun z x => (g.slope z x).trans (mul_le_mul_of_nonneg_right lim (norm_nonneg _))
  have joint : boundedJointJet 7 B₂ S :=
    ⟨sh.joint.1,fun z k hk => (sh.joint.2 z k hk).trans (le_max_left ..)⟩
  refine ⟨joint,full_collar_mixed valid w joint,?_,?_,?_⟩
  · intro z hz
    have z₀ := (cut w).collar_base hz
    have yb := (geo.graph J hJ z.1 (inCritical z z₀)).1
    have budget := (geo.radii r rbox).2.1
    have xbd : |z.1| ≤ 2*U.δ := by
      have hx := hz.1
      cases w <;> simp only [collar,mem_Icc] at hx <;> apply abs_le.mpr <;>
        constructor <;> linarith only [valid.1,hx.1,hx.2]
    refine norm_prod_le_iff.mpr ⟨by change |z.1|≤_; linarith only [xbd,geo.room,dp],?_⟩
    change |φ J z.1+ν*S z| ≤ 3*d/8
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos vp]
    have strip := (mul_le_mul_of_nonneg_left
      ((sh.fixed.1 z).trans (by linarith : A ≤ A+2)) vp.le).trans budget
    linarith only [yb,strip]
  · intro z hz
    obtain ⟨z₂,_,go,_⟩ := ph z hz
    refine ⟨z₂,?_,?_,go⟩
    all_goals
      have delta : 2*C*(2*D₀/κ)*h ≤ 1/16 := by
        linarith only [(le_div_iff₀ (by positivity : 0 < 32*C*(2*D₀/κ))).mp hc]
      have sp := (sh.speed g.chart g.step hh.1 vp cp.le z).trans delta
      have b := (abs_sub_le _ _ _).trans (add_le_add sp ((factor hz).trans cap))
      have q := reduced_speed_margin valid.1 (near z ((cut w).collar_base hz))
        (geo.graph J hJ z.1 (inCritical z ((cut w).collar_base hz))).2.2.2
        (slow J hJ z.1 (inCritical z ((cut w).collar_base hz)))
      obtain ⟨lo,hi⟩ := abs_le.mp b
      let x := (forwardCollarBase w e z).1-z.1
      have hx : 1/16 ≤ x/(h*ν) ∧ x/(h*ν) ≤ 1 :=
        ⟨by linarith only [lo,q.1],by linarith only [hi,q.2]⟩
      have hpν : 0 < h*ν := mul_pos hh.1 vp
    · rw [geo.physical.2.1]
      linarith only [(le_div_iff₀ hpν).mp hx.1]
    · rw [geo.physical.2.2]
      linarith only [(div_le_iff₀ hpν).mp hx.2]
  · intro z hz
    exact ⟨(ph z hz).2.1,(ph z hz).2.2.2⟩

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
