module
public import RKPilot.GeneralTableau.DotMatchedFittedOverlap
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings AdmissionJets
open CommonCompletion ActualDetuningReadback ActualGluedWingReadback
open FlowLimit EnhancedFlow NumericRoot NumericRoot.Sharp MatchedCollar
open scoped ContDiff Topology
noncomputable section


def dividedTrial (S V : Plane→ℝ) (r h : ℝ) : Plane→ℝ :=
  fun z => S z + h^2*r^2*V z

set_option maxHeartbeats 1600000 in
/-- Zero-th order of the physical residual on the full closed collar.
In particular the readback includes the first output below δ/2. -/
theorem FittedFamily.read_value {ρ : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform}
    {φ : Data ρ → ℝ → ℝ} {R H Bf ℓf B : ℝ} {X : FittedData ρ}
    (fit : FittedFamily G F U φ R H Bf ℓf X) (hn : normalized G)
    (hp : 0<H) (bp : 0<B) :
    ∃ H₁ ∈ Ioc 0 H, ∀ J∈G, ∀ θ : F.Param, ∀ r∈Ioc 0 R, r≤1 →
      ∀ w V, FittedTransport J (F.atParam θ) (φ J) X w r B V →
      ∀ h∈Ioc 0 H₁, ∀ C, pastedTrialBound J (F.atParam θ) U X w r h C V →
        ∀ z ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi,
          |physicalTrialDefect (F.atParam θ) J (φ J) w X.d r h
            (dividedTrial (X.Sf J r w) V r h) z| ≤ C*h^4*r^2 := by
  obtain ⟨Ω,hΩ,R₀,H₀,Kf,η,Bt₀,W,rR,_,geo⟩ := fit.chart
  obtain ⟨Bt,bt1,tables⟩ := A06.family_bounds F
  have k1 := geo.field.bound_one
  have dp := geo.field.radius_pos
  have uδ : U.δ=X.base.δ := (congrArg Uniform.δ fit.same).trans rfl
  have lL : U.Llo=X.base.Llo := (congrArg Uniform.Llo fit.same).trans rfl
  have lH : U.Lhi=X.base.Lhi := (congrArg Uniform.Lhi fit.same).trans rfl
  have stage : U.stageRegion=ball 0 X.d := (congrArg Uniform.stageRegion fit.same).trans geo.region
  have δp := fit.valid.1
  let H₁ := min H (min 1 (min (X.d/(8*B)) (min (1/(2*Bt*Kf)) (U.δ/(128*Bt*Kf)))))
  refine ⟨H₁,⟨by unfold H₁; positivity,min_le_left ..⟩,?_⟩
  intro J hj θ r hr r1 w V t h hh C pasted z hz
  obtain ⟨x,L⟩ := z
  obtain ⟨hx,hl⟩ := hz
  change x ∈ collar U.δ w at hx
  change L∈Icc U.Llo U.Lhi at hl
  have inC : (x,L)∈collar X.base.δ w ×ˢ Icc X.base.Llo X.base.Lhi := by
    rw [← uδ,← lL,← lH]
    exact ⟨hx,hl⟩
  have old := hh.2
  simp only [H₁,le_min_iff] at old
  obtain ⟨_,h1,hm,hc,hb⟩ := old
  have small : h*Bt*Kf ≤ 1/2 := by
    linarith only [(le_div_iff₀ (by positivity : 0<2*Bt*Kf)).mp hc]
  have buffer : h*Bt*Kf ≤ U.δ/128 := by
    linarith only [(le_div_iff₀ (by positivity : 0<128*Bt*Kf)).mp hb]
  have stepMargin : h*Bt*Kf ≤ X.d/4 := by
    linarith only [buffer,uδ,geo.room,δp]
  have rr : r ∈ Ioc 0 R₀ := ⟨hr.1,hr.2.trans rR⟩
  have l0 : L∈Icc X.base.Llo X.base.Lhi := inC.2
  let field := vector J (r^2) (r^2*L)
  let T := F.atParam θ
  have slice : SliceBounds field (r^2) X.d Kf η := by
    have m := (geo.radii r rr).2.2
    have ll := geo.detuning L ⟨by linarith only [l0.1],by linarith only [l0.2]⟩
    apply field_slice hΩ hn geo.field geo.tolerance.1 hj ⟨sq_nonneg _,(geo.radii r rr).1⟩
    · linarith only [le_mul_of_one_le_right (sq_nonneg r) geo.width,m,dp]
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    linarith only [mul_le_mul_of_nonneg_left ll (sq_nonneg r),m,dp]
  obtain ⟨row,inv,wt⟩ := tables θ
  have box : AdmissionStageBox T field X.d h Bt Kf :=
    ⟨dp,hh.1.le,bt1,k1,row,inv,wt,small,stepMargin,slice.bounded,slice.lip⟩
  let Sf := X.Sf J r w
  let trial := dividedTrial Sf V r h
  let q := chartInput (φ J) (r^2) (trial (x,L)) (x,L)
  let m := fun u => (X.f J r).paste U.δ w u L+h^2*r^4*V (u,L)
  have corr : |h^2*r^4*V (x,L)| ≤ X.d/8 := by
    have v0 : |V (x,L)| ≤ B := by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using t.joint.2 (x,L) 0 (by decide)
    have h2 : h^2≤h := by nlinarith only [mul_le_mul_of_nonneg_right h1 hh.1.le]
    have h4 := pow_le_one₀ hr.1.le r1 (n:=4)
    rw [abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg h) (by positivity : 0≤r^4))]
    exact (mul_le_mul ((mul_le_of_le_one_right (sq_nonneg h) h4).trans h2) v0
      (abs_nonneg _) hh.1.le).trans (by linarith only [(le_div_iff₀ (by positivity : 0<8*B)).mp hm])
  have room : ‖q‖≤X.d/2 := by
    have b := norm_prod_le_iff.mp ((fit.ref J hj r hr w).flow.room (x,L) inC).1
    have a : |x|≤3*X.d/8 := b.1
    have c : |φ J x+r^2*Sf (x,L)|≤3*X.d/8 := b.2
    refine norm_prod_le_iff.mpr ⟨a.trans (by linarith only [dp]),?_⟩
    change |φ J x+r^2*(Sf (x,L)+h^2*r^2*V (x,L))|≤_
    rw [show φ J x+r^2*(Sf (x,L)+h^2*r^2*V (x,L)) =
      φ J x+r^2*Sf (x,L)+h^2*r^4*V (x,L) by ring]
    exact (abs_add_le ..).trans (by linarith only [c,corr])
  have read (u) (hu : outward w*u∈Icc (63*U.δ/128) (2*U.δ)) :
      m u=φ J u+r^2*trial (u,L) := by
    unfold m trial dividedTrial Sf
    rw [fit.overlap hn hj hr w hl u hu]
    ring
  have xc := (collar_radius_iff w).mp hx
  have same : q=(x,m x) := Prod.ext rfl
    (read x ⟨by linarith only [xc.1,δp],xc.2⟩).symm
  let out := chartOutput (oriented T w) J (φ J) X.d (r^2) (w.sign*h) (trial (x,L)) (x,L)
  have sign : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have br : branch (oriented T w) field (ball 0 X.d) w.sign h q out := by
    obtain ⟨s⟩ := (box.orient w).path room
    apply (s.branch_iff sign hh.1.le le_rfl _).mpr
    change stepOutput (oriented T w).2.1 field (w.sign*h) q
      (boxStages (oriented T w) field X.d (w.sign*h) q)=_
    rw [boxStages_path s ((box.orient w).time_bound sign).le]
    rfl
  have diff : |out.1-x| ≤ U.δ/128 :=
    (norm_fst_le (out-q)).trans (((box.orient w).travel room sign br).trans buffer)
  rw [same,← stage] at br
  obtain ⟨inside,err⟩ := (pasted x hx L hl).2 out br
  have outx := (outward_mem_paste δp w).mp inside
  have lo : 63*U.δ/128≤outward w*out.1 := by
    have v : |outward w*out.1-outward w*x| ≤ U.δ/128 := by
      rw [← mul_sub,abs_mul,outward_abs,one_mul]
      exact diff
    linarith only [xc.1,(abs_le.mp v).1]
  change |out.2-m out.1| ≤ C*h^4*r^4 at err
  rw [read _ ⟨lo,outx.2⟩] at err
  change |(out.2-φ J out.1)/r^2-trial (out.1,L)| ≤ _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr.1)
  conv_lhs => lhs; rw [← abs_of_pos (sq_pos_of_pos hr.1)]
  rw [← abs_mul,
    mul_sub,mul_div_cancel₀ _ (sq_pos_of_pos hr.1).ne',sub_sub]
  exact err.trans_eq (by ring)


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
