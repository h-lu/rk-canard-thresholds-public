module
public import RKPilot.GeneralTableau.DotMatchedGeneralReduction
import all RKPilot.GeneralTableau.ActualTangent
import all RKPilot.GeneralTableau.Field
import all RKPilot.GeneralTableau.ActualCollar
import all RKPilot.GeneralTableau.NormalConsistency
import all RKPilot.GeneralTableau.Collar

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

/-- Margins on the actual stage neighbourhood, and the slow direction
on the selected critical curve. The stage set can be any open set. -/
structure PhysicalBox {ρ : Radii} (Ω : Radii) (G : Set (Data ρ)) (U : Uniform)
    (φ : Data ρ → ℝ → ℝ) (R b K : ℝ) : Prop where
  field : FieldBox Ω ρ G b K (1/128)
  valid : U.valid
  crit : ∀ J ∈ G, critical J U (φ J)
  stage : ∀ p ∈ U.stageRegion, ‖p‖ ≤ b/2
  params : ∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion,
    r^2 ≤ b/2 ∧ |r^2*L| ≤ b/2
  outward_slow : ∀ J ∈ G, ∀ w, ∀ u ∈ Icc 0 U.δ,
    let x := outward w*u
    u/4 ≤ outward w*(parts J 0 0 (x,φ J x)).2

set_option maxHeartbeats 600000 in
theorem physical_box_domain {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) :
    ∃ Ω' : Radii, (∀ i, 0 < Ω' i ∧ Ω' i < ρ i) ∧ (∀ z ∈ disc Ω', z ∈ disc Ω) ∧
    ∃ b K, ∀ (U : Uniform) (φ : Data ρ → ℝ → ℝ) (R : ℝ), 0 < R → U.valid →
      (∀ J ∈ G, critical J U (φ J)) →
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion,
        coords p (r^2) (r^2*L) ∈ disc Ω') → PhysicalBox Ω G U φ R b K := by
  obtain ⟨b,K,box⟩ := field_box hΩ hn (show (0:ℝ)<1/128 by norm_num)
  obtain ⟨δ,dp,room,_,ψ,M,_,ref⟩ := InnerReference.uniform hΩ hn box
  have bp := box.radius_pos
  let Ω' : Radii := fun i => min (Ω i) δ
  refine ⟨Ω',fun i => ⟨lt_min (hΩ i).1 dp,(min_le_left ..).trans_lt (hΩ i).2⟩,
    fun z hz i => (hz i).trans_le (min_le_left ..),b,K,?_⟩
  intro U φ R Rp valid crit dom
  have st (p : Plane) (hp : p ∈ U.stageRegion) : ‖p‖ ≤ δ := by
    have z := dom R ⟨Rp,le_rfl⟩ U.Llo ⟨le_rfl,valid.2.1.le⟩ p hp
    exact norm_prod_le_iff.mpr ⟨by
      simpa [coords] using ((z 0).trans_le (min_le_right _ δ)).le,by
      simpa [coords] using ((z 1).trans_le (min_le_right _ δ)).le⟩
  have small : δ ≤ b/2 := by linarith only [room,dp]
  refine ⟨box,valid,crit,fun p hp => (st p hp).trans small,?_,?_⟩
  · intro r hr L hl p hp
    have z := dom r hr L hl p hp
    constructor
    · apply le_trans _ small
      simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)]
        using ((z 2).trans_le (min_le_right _ δ)).le
    · apply le_trans _ small
      simpa [coords,Complex.norm_real,Real.norm_eq_abs] using ((z 3).trans_le (min_le_right _ δ)).le
  intro J hj w u hu
  let x := outward w*u
  have xn : |x| = u := by
    dsimp [x]; rw [abs_mul,show |outward w| = 1 by cases w <;> norm_num [outward],
      one_mul,abs_of_nonneg hu.1]
  have xs : outward w*x = u := by cases w <;> simp [x,outward]
  have xc : x ∈ Icc (-2*U.δ) (2*U.δ) := by
    obtain ⟨a,b'⟩ := abs_le.mp (xn.le.trans hu.2)
    exact ⟨by linarith only [a,valid.1],by linarith only [b',valid.1]⟩
  obtain ⟨zero,inside⟩ := (crit J hj).2.2 x xc
  have pn := st _ (valid.2.2.2.2.2.2.2 inside)
  have xd : |x| ≤ δ := (norm_fst_le _).trans pn
  by_cases ox : x = 0
  · have origin : (0:C4) ∈ disc ρ := fun i => by simpa using (hΩ i).1.trans (hΩ i).2
    have rr : DifferentiableAt ℝ (physicalRates J) 0 :=
      (physical_rates_regular hn hj (p := 0) (by
        have co : coords (0:Plane) 0 0 = (0:C4) := by ext i; fin_cases i <;> simp [coords]
        change coords (0:Plane) 0 0 ∈ disc ρ
        rw [co]; exact origin)).differentiableAt (by simp)
    have uz : u = 0 := by rw [← xn,ox,abs_zero]
    change u/4 ≤ outward w*(parts J 0 0 (x,φ J x)).2
    rw [ox,(crit J hj).1,(slow_axis_jet hn hj origin rr).1,uz]; simp
  obtain ⟨⟨_,graph⟩,reg⟩ := ref J hj
  have wide : |x| ≤ 2*δ := by linarith only [xd,dp]
  obtain ⟨ys,eq,_⟩ := graph x (by linarith only [xd,dp])
  have same := ActualTangent.critical_eq box (by norm_num) hj
    (pn.trans (by linarith only [small,bp] : δ ≤ b))
    (norm_prod_le_iff.mpr ⟨xd.trans (by linarith only [small,bp]),ys.trans (by linarith only [bp])⟩)
    zero eq
  have m := reg.slope x wide ox
  have s := reg.speed x wide ox
  have dφ : deriv (ψ J) x ≠ 0 := by
    intro e; rw [e,zero_div] at m; linarith only [m.1]
  let q := (parts J 0 0 (x,ψ J x)).2
  have e : q/x = collarReducedSpeed J (ψ J) x*(deriv (ψ J) x/x) := by
    unfold q collarReducedSpeed; field_simp
  have band : 1/4 ≤ q/x := by
    rw [e]; nlinarith only [mul_le_mul s.1 m.1 (by norm_num : 0 ≤ (1:ℝ)) (by linarith only [s.1])]
  change u/4 ≤ outward w*(parts J 0 0 (x,φ J x)).2
  rw [same,show outward w*q = q/x*u by rw [← xs]; field_simp]
  linarith only [mul_le_mul_of_nonneg_right band hu.1]


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
