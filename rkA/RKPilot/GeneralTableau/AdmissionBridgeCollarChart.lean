module
public import RKPilot.GeneralTableau.AdmissionActualCollar
import all RKPilot.GeneralTableau.ActualCollar
import all RKPilot.GeneralTableau.Field

/-! Retain the analytic chart from the high-jet collar construction.
The parent theorem hides this chart when returning its witnesses.
The proof below uses exactly its location selector, gap, cutoff and
higher graph argument, retaining the chart used by that argument.
There is no new choice of S or e from a second collar theorem. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Metric Physical
open scoped ContDiff
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)}

set_option maxHeartbeats 1800000 in
theorem uniform_high_collar_with_chart (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀, ∃ M > (0:ℝ),
      ∃ B > (0:ℝ), ∃ B₂ > (0:ℝ), ∃ A : ℝ, ∃ ap : max 1 A₀ < A, ∃ U : Uniform,
      ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ), ∃ χ : Wing → Plane → ℝ, ∃ K > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ U.graphRegion = ball 0 (d/2) ∧ U.driftLo = 1/16 ∧ U.driftHi = 1 ∧
      (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ x, |x| ≤ 3*U.δ → ContDiffAt ℝ ω (φ J) x) ∧ (∀ w, ChartCutoff U w (χ w) K) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      U.δ ≤ 1/8 ∧ (∃ K₀ η Bt W, CollarChartBounds Ω G F U φ R H A d K₀ η Bt W) ∧
      ∀ J ∈ G, ∀ w, ∃ Q : Plane → ℝ, (∀ z, cutoffCriticalRate J (φ J) w κ (χ w) z (Q z) = 0) ∧
        graphSlope ℓ Q ∧ (∀ z, |Q z| ≤ A) ∧ (∀ z ∈ normalBase U w, Q z = collarGamma J (φ J) z) ∧
        ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∃ E P D S e,
          actualNumericalCollar (F.atParam θ) J (φ J) U w d (r^2) h A κ C ℓ M B B₂
            ((le_max_left 1 A₀).trans ap.le) (χ w) Q E P D S e ∧
          boundedJointJet 7 B₂ S ∧
          jetBounds (fun x L => (φ J x+r^2*S (x,L))-φ J x)
            (collar U.δ w) (Icc U.Llo U.Lhi) 4 2 (fun _ => B₂*r^2) ∧
          ∀ z ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi, ‖collarGraphPoint (φ J) (r^2) S z‖ ≤ 3*d/8 := by
  obtain ⟨a,Kₐ,outer⟩ := field_box hΩ hn (show (0:ℝ) < 1 by norm_num)
  obtain ⟨Df,D1,jets⟩ := uniform_rate_derivative hΩ hn outer
  have ap₀ := outer.radius_pos
  have Dp : 0 ≤ Df := zero_le_one.trans D1
  have Kp : 0 ≤ Kₐ := zero_le_one.trans outer.bound_one
  -- Choose a smaller physical polydisc before obtaining any graph.
  let ε := min (a/2) (1/(8*(Df+7*Kₐ)))
  let Ω' : Radii := fun i => min (Ω i) ε
  have εp : 0 < ε := lt_min (by positivity) (by positivity)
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
  have da := dε.trans (min_le_left .. : ε ≤ a/2)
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
  obtain ⟨Mh,mh1,increments⟩ := uniform_divided_increment_jets hΩ' hn geo valid d8 a1 H₀p 7
  obtain ⟨Z,z1,cutoffJets⟩ := cutoff_higher_budget (A := A) cut 7
  let Qbudget := (2:ℝ)^7*Z*(Mh+κ*(A+1))
  have Q0 : 0≤Qbudget := by dsimp [Qbudget]; positivity
  let B₂ := graphJetBudget A ℓ C Qbudget κ 7
  have B₂p : 0 < B₂ := zero_lt_one.trans_le (graphJetBudget_one A ℓ C Qbudget κ 7)
  let B := F₀+Kₐ*(2*M/κ)+C*(1+ℓ)*F₀
  have Bp : 0 < B := by dsimp [B]; positivity
  let R' := min R (min (1/2) (1/(16*B)))
  let H' := min H (min (H₀/2) (min 1 (1/(16*B))))
  have R'p : 0 < R' := lt_min rp (lt_min (by norm_num) (by positivity))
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
  refine ⟨R',R'p,H',H'p,κ,kp,C,cp,ℓ,lp,M,mp,B,Bp,B₂,B₂p,A,ap,U,φ,d,dp,χ,K,Kχ,
    valid,region,geo.physical.1,geo.physical.2.1,geo.physical.2.2,crit,
    (fun J hj x hx => (geo.graph J hj x hx).2.2.1),cut,fun J hJ r hr => win J hJ r (inR hr),?_,
    d8,⟨K₀,η,B₀,W,newGeo⟩,?_⟩
  · intro r hr L hL p hp
    exact fun i => ((dom r (inR hr) L hL p hp) i).trans_le (min_le_left ..)
  intro J hJ w
  obtain ⟨Q,root,slope,strip,plateau,selected⟩ := loc J hJ w
  refine ⟨Q,root,slope,strip,plateau,?_⟩
  intro θ r hr h hh
  have r₀ := inR hr
  have h₀ : h ∈ Ioc 0 H := ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  have rbox : r ∈ Ioc 0 R₀ := ⟨hr.1,r₀.2.trans rR⟩
  have htest := hh.2.trans (min_le_right .. : H' ≤ min (H₀/2) (min 1 (1/(16*B))))
  have hbox : h ∈ Icc 0 (H₀/2) := ⟨hh.1.le,htest.trans (min_le_left ..)⟩
  have h1 : h≤1 := (htest.trans (min_le_right ..)).trans (min_le_left ..)
  have rhalf : r≤1/2 := (hr.2.trans (min_le_right .. : R' ≤ min (1/2) (1/(16*B)))).trans (min_le_left ..)
  obtain ⟨E,P,D,S,e,g,gap,raw⟩ := selected θ r r₀ h h₀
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
  have cap : B*(h+ν) ≤ 1/8 := by
    have rcap := hr.2.trans (min_le_right .. : R' ≤ min (1/2) (1/(16*B)))
    have νr : ν ≤ r := by
      dsimp [ν]; nlinarith only [mul_le_mul_of_nonneg_right (rhalf.trans (by norm_num : (1:ℝ)/2 ≤ 1)) hr.1.le]
    have hn₁ := (htest.trans (min_le_right ..)).trans (min_le_right .. : min 1 (1/(16*B)) ≤ 1/(16*B))
    have hn₂ := νr.trans (rcap.trans (min_le_right ..))
    have p : 0 < 16*B := by positivity
    nlinarith only [(le_div_iff₀ p).mp hn₁,(le_div_iff₀ p).mp hn₂]
  -- The location graph and its physical base inverse are unchanged.
  obtain ⟨c1,tangent,_,first⟩ := g.chart.invariant_graph_c1 gap g.step g.slope g.invariant
    hh.1 kp cp.le vp.le ℓp.le
  have firstBound (z) := (first z).trans (min_le_left ..)
  have c7 := GraphTangent.graph_c7 g.chart (cut w) gap g.step c1 tangent firstBound hh.1 kp cp.le vp.le ℓp
  have full := completed_strip_higher g.chart (cut w) (zero_le_one.trans mh1)
    hh.1.le vp.le kp.le (zero_le_one.trans z1) 7 (cutoffJets w)
    (increments J hJ θ w r rbox rhalf h hbox)
  have all := graph_all_jets g.chart (cut w) gap g.step g.invariant c7 firstBound full
    hh.1 h1 kp cp.le Q0 ⟨vp.le,v1⟩
  have joint : boundedJointJet 7 B₂ S := ⟨c7,all⟩
  refine ⟨E,P,D,S,e,⟨g,?_,fun _ hz => factor hz,?_,c7.of_le (by decide),
    firstBound,fun z => all z 2 (by decide)⟩,joint,full_collar_mixed valid w joint,?_⟩
  · intro z hz
    have z₀ := (cut w).collar_base hz
    have yb := (geo.graph J hJ z.1 (inCritical z z₀)).1
    have budget := (geo.radii r rbox).2.1
    rw [geo.physical.1,mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    refine ⟨(inCritical z z₀).trans_lt geo.room,?_⟩
    change |φ J z.1+ν*S z| < d/2
    apply (abs_add_le ..).trans_lt
    rw [abs_mul,abs_of_pos vp]
    have strip : ν*|S z| ≤ d/8 := (mul_le_mul_of_nonneg_left
      ((g.invariant.1 z).trans (by linarith : A ≤ A+2)) vp.le).trans budget
    linarith only [yb,strip,dp]
  · intro z hz
    have z₀ := (cut w).collar_base hz
    have q := reduced_speed_margin valid.1 (near z z₀)
      (geo.graph J hJ z.1 (inCritical z z₀)).2.2.2 (slow J hJ z.1 (inCritical z z₀))
    obtain ⟨lo,hi⟩ := abs_le.mp ((factor hz).trans cap)
    let x := (forwardCollarBase w e z).1-z.1
    have hx : 1/16 ≤ x/(h*ν) ∧ x/(h*ν) ≤ 1 :=
      ⟨by linarith only [lo,q.1],by linarith only [hi,q.2]⟩
    rw [geo.physical.2.1,geo.physical.2.2]
    have hpν : 0 < h*ν := mul_pos hh.1 vp
    exact ⟨by linarith only [(le_div_iff₀ hpν).mp hx.1],
      by linarith only [(div_le_iff₀ hpν).mp hx.2]⟩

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
      ((g.invariant.1 z).trans (by linarith : A ≤ A+2)) vp.le).trans budget
    linarith only [yb,strip]


end
end RKPilot.SmallStep.CompactFold.AdmissionJets
