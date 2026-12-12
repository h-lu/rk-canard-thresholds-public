module
public import RKPilot.GeneralTableau.DotMatchedWindow
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

def independentLaw {ρ : Radii} (G : Set (Data ρ)) (F : Family) (U : Uniform)
    (φ : Data ρ → ℝ → ℝ) (R H W c C : ℝ) : Prop :=
  ∀ J ∈ G, ∀ θ r h, rect R H r h →
    (∃ f, flowOK U (φ J) J r f) ∧ (∃ m, mapOK U (φ J) J (F.atParam θ) r h m) ∧
    ∀ f, flowOK U (φ J) J r f → ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
      ∃ lf lm, simple J f r W c lf ∧ simple J m r W c lm ∧
        |lm-lf-coefficient J (F.atParam θ)*h^2*r^4| ≤ C*(h^2*r^5+h^3*r^5+tail 1 c r)

private theorem independent_cost {K c A B P Q r h b n x e : ℝ}
    (rp : 0 < r) (hp : 0 < h) (cp : 0 < c) (kb : |K| ≤ B)
    (Ap : 0 < A) (Bp : 0 < B) (Pp : 0 < P) (Qp : 0 < Q)
    (low : c*r^3/2 ≤ b) (gap : |b-n| ≤ 2*A*r^4)
    (val : |e| ≤ P*h^2*r^6+Q*Real.exp (-c/r^2)) (id : b*x = n*K*h^2*r^4-r^2*e) :
    |x-K*h^2*r^4| ≤ (2*(2*A*B+P+Q)/c)*(h^2*r^5+h^3*r^5+tail 1 c r) := by
  let X := Real.exp (-c/r^2)
  have Xp : 0 < X := Real.exp_pos _
  let D := P+Q*X/(h^2*r^6)
  have eq : D*h^2*r^6=P*h^2*r^6+Q*X := by unfold D; field_simp
  have v : |e| ≤ D*h^2*r^6 := eq.symm ▸ val
  have est := matched_root_first rp cp kb low gap v id
  rw [tail,zpow_neg_one]
  refine est.trans ?_
  change _ ≤ 2*(2*A*B+P+Q)/c*(h^2*r^5+h^3*r^5+r⁻¹*X)
  rw [show 2*(2*A*B+D)/c*h^2*r^5=2*(2*A*B+P)/c*(h^2*r^5)+2*Q/c*(r⁻¹*X) by
    unfold D; field_simp; ring]
  let U₀ := 2*(2*A*B+P+Q)/c
  have a : 2*(2*A*B+P)/c ≤ U₀ := div_le_div_of_nonneg_right (by linarith only [Qp]) cp.le
  have b' : 2*Q/c ≤ U₀ := div_le_div_of_nonneg_right
    (by linarith only [Pp,mul_pos Ap Bp]) cp.le
  rw [mul_add _ (h^2*r^5+h^3*r^5) (r⁻¹*X), mul_add _ (h^2*r^5) (h^3*r^5)]
  exact add_le_add ((mul_le_mul_of_nonneg_right a (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))) (mul_le_mul_of_nonneg_right b' (by positivity))

set_option maxHeartbeats 1200000 in
/-- One geometry carrying the independent law, signed comparison data
and actual exits. Both faces are fixed before the rule or any prescribed
polynomial scale is specified. -/
theorem actual_section_data {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ W > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ A P Q B,
      SectionData G F U φ R H W c c A P Q B ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion,
        coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      (∀ J ∈ G, critical J U (φ J)) ∧ independentLaw G F U φ R H W c C ∧
      (∃ M > (0:ℝ), ∃ ℓ > (0:ℝ), ∀ J ∈ G, ∀ r ∈ Ioc 0 R,
        ∃ f, flowOK U (φ J) J r f ∧ enhanced U (φ J) J r M ℓ f) ∧
      MatchedExitControl G F U φ R H ∧
      ∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ θ : F.Param, ∀ h ∈ Ioc 0 H,
        ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
        ∀ w, ∀ L ∈ Icc U.Llo U.Lhi, ∃ k u, AdmittedExit J (F.atParam θ) U w r h L m k u := by
  obtain ⟨R,Rp,H,Hp,W,Wp,c₀,c₀p,κ,kp,M,Mp,ℓ,ℓp,U,φ,A,Ap,P,Pp,Q,Qp,D,Dp,
    valid,crit,dom,win,R1,width,H1,_,sel⟩ := uniform_signed_common_section hΩ hn F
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
  refine ⟨R',R'p,H,Hp,W,Wp,c,cp,2*(2*A*B+P+Q)/c,by positivity,U,φ,A,P,Q,B,g,
    fun r hr => dom r (rad hr),crit,?_,⟨M,Mp,ℓ,ℓp,fun J hj r hr => (sel J hj r (rad hr)).1⟩,
    matched_exit_control hn H1 exits,exits⟩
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
