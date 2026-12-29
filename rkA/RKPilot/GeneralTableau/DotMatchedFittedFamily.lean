module
public import RKPilot.GeneralTableau.DotMatchedFittedFlow
public import RKPilot.GeneralTableau.DotMatchedCollarSelection
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings AdmissionJets
open CommonCompletion ActualDetuningReadback ActualGluedWingReadback
open FlowLimit EnhancedFlow NumericRoot NumericRoot.Sharp MatchedCollar
open scoped ContDiff Topology
noncomputable section


/-- Fixed data for the *same* two physical selections. Only the map and
the trial may vary with the tableau and step. -/
structure FittedData (ρ : Radii) where
  base : Uniform
  d : ℝ
  A : ℝ
  κ : ℝ
  ℓ : ℝ
  B : ℝ
  M : ℝ
  H₀ : ℝ
  χ : Wing → Plane → ℝ
  Sf : Data ρ → ℝ → Wing → Plane → ℝ
  f : Data ρ → ℝ → Selection

/-- The trial test uses the original one-step formula and an h-independent
coefficient. Neither of the two invariant graphs occurs in its residuals
except for the selected flow reference. -/
def FittedData.test {ρ : Radii} {n : ℕ} (X : FittedData ρ) (J : Data ρ) (φ : ℝ→ℝ)
    (T : Table n) (r h b : ℝ) (V : Wing→Plane→ℝ) : Prop :=
  ∀ w, PhysicalTrial T J φ X.base w X.d r h X.A X.κ X.ℓ b (X.χ w)
    (fun z => X.Sf J r w z+h^2*r^2*V w z)

structure FittedFamily {ρ : Radii} (G : Set (Data ρ)) (F : Family)
    (U : Uniform) (φ : Data ρ → ℝ → ℝ) (R H Bf ℓf : ℝ) (X : FittedData ρ) : Prop where
  same : U = bridgeAdmissionGeometry X.base U.graphBound
  base : X.base.valid
  valid : U.valid
  small : X.base.δ ≤ 1/8
  sizes : 0<X.d ∧ 1<X.A ∧ 0<X.κ ∧ 1<X.ℓ ∧ 0<X.B ∧ 0<X.M ∧ H≤X.H₀
  chart : ∃ Ω : Radii, (∀ i, 0<Ω i ∧ Ω i<ρ i) ∧ ∃ R₀ H₀ K η Bt W,
    R≤R₀ ∧ X.H₀≤H₀ ∧ CollarChartBounds Ω G F X.base φ R₀ H₀ X.A X.d K η Bt W
  cut : ∃ K>0, ∀ w, ChartCutoff X.base w (X.χ w) K
  ref : ∀ J∈G, ∀ r ∈ Ioc 0 R, ∀ w,
    FittedReference F J (φ J) X.base w X.d r X.H₀ X.A X.κ X.ℓ X.B X.M (X.χ w) (X.Sf J r w)
  flow : ∀ J∈G, ∀ r ∈ Ioc 0 R,
    flowOK U (φ J) J r (X.f J r) ∧ enhanced U (φ J) J r Bf ℓf (X.f J r) ∧
    ∀ w x L, (X.f J r).m w x L = φ J x+r^2*X.Sf J r w (x,L)
  map : ∀ J∈G, ∀ θ : F.Param, ∀ r ∈ Ioc 0 R, ∀ h ∈ Ioc 0 H,
    ∃ m, mapOK U (φ J) J (F.atParam θ) r h m ∧
      ∀ w x L, |m.m w x L-(X.f J r).m w x L| ≤ r^2*((2*(X.M+1)/X.κ)*h)
  fit : ∀ b > (0:ℝ), ∃ H₁ ∈ Ioc 0 H, ∃ D > (0:ℝ),
    ∀ J∈G, ∀ θ : F.Param, ∀ r ∈ Ioc 0 R, ∀ h ∈ Ioc 0 H₁, ∀ V,
      X.test J (φ J) (F.atParam θ) r h b V → ∃ m, mapOK U (φ J) J (F.atParam θ) r h m ∧
        ∀ w, jetBounds (fun x L => m.m w x L-(X.f J r).m w x L-h^2*r^4*V w (x,L))
          (collar U.δ w) (Icc U.Llo U.Lhi) 3 1 (fun _ => D*h^3*r^4)

theorem FittedFamily.restrict {ρ : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform}
    {φ : Data ρ → ℝ → ℝ} {R H R' H' Bf ℓf : ℝ} {X : FittedData ρ}
    (s : FittedFamily G F U φ R H Bf ℓf X) (r' : R'≤R) (h' : H'∈Ioc 0 H) :
    FittedFamily G F U φ R' H' Bf ℓf X := by
  have rad : Ioc 0 R' ⊆ Ioc 0 R := Ioc_subset_Ioc_right r'
  obtain ⟨a,b,c,d,e,f,g⟩ := s.sizes
  obtain ⟨Ω,hΩ,R₀,H₀,K,η,Bt,W,rr,hh,geo⟩ := s.chart
  refine ⟨s.same,s.base,s.valid,s.small,⟨a,b,c,d,e,f,h'.2.trans g⟩,
    ⟨Ω,hΩ,R₀,H₀,K,η,Bt,W,r'.trans rr,hh,geo⟩,s.cut,
    fun J hj r hr => s.ref J hj r (rad hr),fun J hj r hr => s.flow J hj r (rad hr),
    fun J hj θ r hr h ht => s.map J hj θ r (rad hr) h ⟨ht.1,ht.2.trans h'.2⟩,?_⟩
  intro b bp
  obtain ⟨H₁,h₁,D,dp,fit⟩ := s.fit b bp
  exact ⟨min H' H₁,⟨lt_min h'.1 h₁.1,min_le_left ..⟩,D,dp,
    fun J hj θ r hr h ht => fit J hj θ r (rad hr) h ⟨ht.1,ht.2.trans (min_le_right ..)⟩⟩

set_option maxHeartbeats 2500000 in
theorem uniform_fitted_pair {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (CW : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ Bf > (0:ℝ), ∃ ℓf > (0:ℝ), ∃ U : Uniform,
      ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ), ∃ X : FittedData ρ,
      U.valid ∧ U.stageRegion = ball 0 d ∧ U.graphRegion = ball 0 (d/2) ∧ U.driftLo = 1/16 ∧ U.driftHi = 3 ∧
      (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      FittedFamily G F U φ R H Bf ℓf X := by
  classical
  let : Inhabited Selection := ⟨⟨fun _ _ _ => 0,fun _ _ _ => 0⟩⟩
  obtain ⟨R,rp,H,hp,κ,kp,ℓ,lp,B,bp,A,ap,U,φ,d,dp,χ,K,kp',valid,region,graph,lo,_,crit,_,
    cut,win,dom,d8,⟨K₀,η,Bt,W,geo⟩,⟨H₀,h₀,M,mp,refs⟩,σ,sp,E₁,_,Kr,_,Csec,_,Dsec,dsec,sel,fit⟩ :=
    uniform_fitted_collar hΩ hn F CW 0 0
  obtain ⟨P,p1,curves,R',r',H',h',maps⟩ := shifted_map_on_chart hΩ hn geo valid rp hp bp sp dsec
  obtain ⟨H₂,h₂,zero⟩ := sel 1 zero_lt_one
  obtain ⟨R₁,r₁,Bf,bf,ℓf,lf,flows⟩ := shifted_flow_on_chart hΩ hn geo valid bp sp dsec crit dom p1
    curves r' h'.1 h₀.1 h₂.1 mp maps zero
  let U' := bridgeAdmissionGeometry U (P+max B Dsec)
  have v : U'.valid := bridgeAdmissionGeometry_valid valid (by positivity)
  let Hf := min H' (min H₀ H₂)
  have rad : Ioc 0 R₁ ⊆ Ioc 0 R := Ioc_subset_Ioc_right (r₁.2.trans r'.2)
  choose! Sf ref using refs
  choose! f flow enh agree using fun J hj r hr => flows J hj r hr (Sf J r) (ref J hj r (rad hr))
  let X : FittedData ρ := ⟨U,d,A,κ,ℓ,B,M,H₀,χ,Sf,f⟩
  refine ⟨R₁,r₁.1,Hf,lt_min h'.1 (lt_min h₀.1 h₂.1),Bf,bf,ℓf,lf,U',φ,d,dp,X,v,region,graph,lo,rfl,
    crit,fun J hj r hr => win J hj r (rad hr),fun r hr => dom r (rad hr),rfl,valid,v,d8,
    ⟨dp,(le_max_left ..).trans_lt ap,kp,(le_max_left ..).trans_lt lp,bp,mp,(min_le_right ..).trans (min_le_left ..)⟩,
    ⟨Ω,hΩ,R,H,K₀,η,Bt,W,r₁.2.trans r'.2,h₀.2,geo⟩,⟨K,kp',cut⟩,
    fun J hj r hr => ref J hj r (rad hr),fun J hj r hr => ⟨flow J hj r hr,enh J hj r hr,agree J hj r hr⟩,?_,?_⟩
  · intro J hj θ r hr h hh
    have faces := hh.2
    simp only [Hf,le_min_iff] at faces
    choose S e a N y cert err using fun w =>
      zero J hj w θ r (rad hr) h ⟨hh.1,faces.2.2⟩ _ (zero_shift U w h)
    refine ⟨_,(maps J hj θ r ⟨hr.1,hr.2.trans r₁.2⟩ h ⟨hh.1,faces.1⟩ cert).2,?_⟩
    intro w x L
    change |φ J x+r^2*S w (x,L)-(f J r).m w x L| ≤ r^2*((2*(M+1)/κ)*h)
    rw [agree J hj r hr w x L,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left
      (err w H₀ M (Sf J r w) mp ⟨hh.1,faces.2.1⟩ (ref J hj r (rad hr) w) (x,L)) (sq_nonneg r)
  intro b bpos
  obtain ⟨Ha,ha,D,dpos,applyFit⟩ := fit b bpos
  refine ⟨min Hf Ha,⟨lt_min (lt_min h'.1 (lt_min h₀.1 h₂.1)) ha.1,min_le_left ..⟩,D,dpos,?_⟩
  intro J hj θ r hr h hh V tests
  let trial := fun w z => Sf J r w z+h^2*r^2*V w z
  choose S e a N y cert err using fun w =>
    applyFit J hj w θ r (rad hr) h ⟨hh.1,hh.2.trans (min_le_right ..)⟩ (trial w) (tests w)
  have hm := maps J hj θ r ⟨hr.1,hr.2.trans r₁.2⟩ h
    ⟨hh.1,hh.2.trans ((min_le_left ..).trans (min_le_left ..))⟩ cert
  refine ⟨_,hm.2,?_⟩
  intro w
  exact collar_mixed_of_trial (f:=(f J r).m w) (Sf:=Sf J r w) (V:=V w) valid w (φ J)
    (err w) (fun _ => rfl) (fun x _ L _ => agree J hj r hr w x L)


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
