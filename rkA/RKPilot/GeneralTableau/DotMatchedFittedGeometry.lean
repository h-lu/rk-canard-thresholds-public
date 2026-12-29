module
public import RKPilot.GeneralTableau.DotMatchedFittedSigned
import all RKPilot.GeneralTableau.DotMatchedActualWindow

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 1500000 in
/-- The fitted map and flow sit on a single SectionGeometry. The root and
trace laws apply to every admission or rule on this same geometry. -/
theorem fitted_section_geometry {ρ Ω₀ : Radii} {G : Set (Data ρ)}
    (hΩ₀ : ∀ i, 0 < Ω₀ i ∧ Ω₀ i < ρ i) (hn : normalized G) (F : Family) :
    ∃ U φ R H W c C A P Q B b K, SectionGeometry Ω₀ G F U φ R H W c C A P Q B b K ∧
      ∃ M > (0:ℝ), ∃ ℓ > (0:ℝ), ∃ X, FittedFamily G F U φ R H M ℓ X := by
  obtain ⟨Ω,hΩ,inc,b₀,K₀,make⟩ := physical_box_domain hΩ₀ hn
  obtain ⟨R,Rp,H,Hp,W,Wp,c₀,c₀p,κ,kp,M,Mp,ℓ,ℓp,U,φ,A,Ap,P,Pp,Q,Qp,D,Dp,
    ⟨X,fit⟩,valid,crit,dom,win,R1,width,H1,_,sel⟩ := uniform_fitted_signed_section hΩ hn F
  obtain ⟨B,Bp,coef⟩ := original_coefficient_uniform hn F
  let c := min c₀ κ
  have cp : 0 < c := lt_min c₀p kp
  let R' := min R (c/(4*A))
  have R'p : 0 < R' := by unfold R'; positivity
  have rr : R' ≤ R := min_le_left ..
  have rad {r : ℝ} (hr : r ∈ Ioc 0 R') : r ∈ Ioc 0 R := ⟨hr.1,hr.2.trans rr⟩
  have simple' {J : Data ρ} {s : Selection} {r l : ℝ} (rp : 0 < r) (h : simple J s r W c₀ l) :
      simple J s r W c (physicalZero J s r W) :=
    simple_readback ⟨l,simple_mono_slope h rp (min_le_left ..)⟩
  have g : SectionData G F U φ R' H W c c A P Q B := by
    refine ⟨valid,⟨R'p,rr.trans R1⟩,⟨Hp,H1⟩,cp,cp,⟨Ap,Pp,Qp,Bp⟩,
      by linarith only [width,rr],?_,fun J hj r hr => win J hj r (rad hr),coef,?_,?_⟩
    · rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    · intro J hj r hr f hf
      obtain ⟨l,sf,_,_,_,jets,_⟩ := (sel J hj r (rad hr)).2.2 f hf
      exact ⟨simple' hr.1 sf,fun L hL => (jets L hL).2⟩
    intro J hj r hr f hf θ h ht m hm
    obtain ⟨l,sf,_,_,_,_,pairs⟩ := (sel J hj r (rad hr)).2.2 f hf
    obtain ⟨⟨lm,sm⟩,_,_,err⟩ := pairs θ h ht m hm
    refine ⟨simple' hr.1 sm,?_⟩
    have same : physicalZero J f r W = l := sf.2.2 _ (simple' hr.1 sf).1
    unfold correctedHeight sectionSlope
    rw [same]
    intro E L hL
    obtain ⟨val,_,de,_,lip,_⟩ := err L hL
    have ge : Real.exp (-κ/r^2) ≤ Real.exp (-c/r^2) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (min_le_right ..)) (sq_nonneg r))
    exact ⟨val.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ge Qp.le)),de.differentiableAt,lip⟩
  have exits (J : Data ρ) (hj : J ∈ G) (r : ℝ) (hr : r ∈ Ioc 0 R') (θ : F.Param)
      (h : ℝ) (ht : h ∈ Ioc 0 H) (m : Selection) (hm : mapOK U (φ J) J (F.atParam θ) r h m)
      (w : Wing) (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) :
      ∃ k u, AdmittedExit J (F.atParam θ) U w r h L m k u := by
    obtain ⟨f,hf,_⟩ := (sel J hj r (rad hr)).1
    obtain ⟨_,_,_,_,_,_,pairs⟩ := (sel J hj r (rad hr)).2.2 f hf
    obtain ⟨k,u,e,_⟩ := (pairs θ h ht m hm).2.1 w L hl
    exact ⟨k,u,e⟩
  refine ⟨U,φ,R',H,W,c,2*(2*A*B+P+Q)/c,A,P,Q,B,b₀,K₀,
    ⟨g,make U φ R' R'p valid crit (fun r hr => dom r (rad hr)),
      fun r hr L hl z hz => inc _ (dom r (rad hr) L hl z hz),Wp,by positivity,?_,
      ⟨M,Mp,ℓ,ℓp,fun J hj r hr => (sel J hj r (rad hr)).1⟩,
      matched_exit_control hn H1 exits,exits⟩,M,Mp,ℓ,ℓp,X,fit.restrict rr ⟨Hp,le_rfl⟩⟩
  intro J hj θ r h ht
  obtain ⟨⟨f,hf,_⟩,maps,_⟩ := sel J hj r (rad ht.1)
  refine ⟨⟨f,hf⟩,maps θ h ht.2,?_⟩
  intro s hs m hm
  obtain ⟨sm,eq⟩ := g.pair J hj r ht.1 s hs θ h ht.2 m hm
  obtain ⟨_,_,b,low,gap,_,id⟩ := g.read hj ht.1 ht.2 hs hm
  exact ⟨_,_,(g.flow J hj r ht.1 s hs).1,sm,independent_cost ht.1.1 ht.2.1 cp (coef J hj θ)
    Ap Bp Pp Qp low gap (eq _ sm.1.1).1 id⟩

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
