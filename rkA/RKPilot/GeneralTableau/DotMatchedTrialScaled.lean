module
public import RKPilot.GeneralTableau.DotMatchedTrialContact
import all RKPilot.GeneralTableau.BaseField
import all RKPilot.GeneralTableau.NormalConsistency
import all RKPilot.GeneralTableau.MatchedCollarCoefficient
import all RKPilot.GeneralTableau.AdmissionDividedJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical AdmissionJets MatchedCollar EnhancedFlow
open ReferenceJets FlowLimit ActualDetuningReadback
open scoped ContDiff Topology
noncomputable section


variable {ρ : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform}
    {φ : Data ρ → ℝ → ℝ} {R H Bf ℓf B : ℝ} {X : FittedData ρ}
    {J : Data ρ} {r h : ℝ} {θ : F.Param} {w : Wing} {V : Plane → ℝ}

set_option maxHeartbeats 1500000 in
theorem FittedFamily.trial_flat (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hn : normalized G) (hj : J∈G) (hr : r ∈ Ioc 0 R)
    (sol : FittedTransport J (F.atParam θ) (φ J) X w r B V)
    (points : ∀ z ∈ normalBase X.base w, FittedPoint J (F.atParam θ) (φ J) X w r V z)
    {z : Plane} (hz : z∈normalBase X.base w) (j : ℕ) (hj4 : j<4) :
    iteratedDeriv j (fun t => (r^2)⁻¹ • timedTrial (F.atParam θ) J (φ J) w X.d r X.κ
      (X.χ w) (X.Sf J r w) V (z,t)) 0 = 0 := by
  obtain ⟨Ω,hΩ,R₀,H₀,K,η,Bt,W,rR,_,geo⟩ := fit.chart
  obtain ⟨rect,_,xroom⟩ := fit.critical_region hz
  have ref := fit.ref J hj r hr w
  let S := X.Sf J r w
  let T := oriented (F.atParam θ) w
  let v := vector J (r^2) (r^2*z.2)
  let g := fun x => φ J x+r^2*S (x,z.2)
  let u := fun x => r^4*V (x,z.2)
  let q := (z.1,g z.1)
  have bound := geo.radii r ⟨hr.1,hr.2.trans rR⟩
  have dp := geo.field.radius_pos
  have slice : SliceBounds v (r^2) X.d K η := by
    apply field_slice hΩ hn geo.field geo.tolerance.1 hj ⟨sq_nonneg _,bound.1⟩
    · linarith only [le_mul_of_one_le_right (sq_nonneg r) geo.width,bound.2.2,dp]
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    linarith only [mul_le_mul_of_nonneg_left (geo.detuning _ rect.2) (sq_nonneg r),bound.2.2,dp]
  have hq : ‖q‖ < X.d := by
    rw [Prod.norm_def,max_lt_iff]
    have h : |r^2*S z| ≤ X.d/8 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_mul_of_nonneg_left ((ref.band z).trans (by linarith)) (sq_nonneg _)).trans bound.2.1
    exact ⟨xroom.trans (geo.room.trans (by linarith)),(abs_add_le ..).trans_lt
      (by linarith only [(geo.graph J hj _ xroom.le).1,h,dp])⟩
  have sr : ContDiff ℝ 3 (fun x => S (x,z.2)) :=
    (ref.high.1.of_le (by decide : 3 ≤ (12:ℕ∞ω))).comp (contDiff_id.prodMk contDiff_const)
  have vr : ContDiff ℝ 3 (fun x => V (x,z.2)) :=
    (sol.high.1.of_le (by decide : 3 ≤ (10:ℕ∞ω))).comp (contDiff_id.prodMk contDiff_const)
  have gg : ContDiffAt ℝ 3 g z.1 := ((geo.graph J hj _ xroom.le).2.2.1.of_le (by decide)).add
    (contDiffAt_const.mul sr.contDiffAt)
  have uu : ContDiffAt ℝ 3 u z.1 := contDiffAt_const.mul vr.contDiffAt
  have dg (x : ℝ) (hx : (x,z.2)∈normalBase X.base w) :
      deriv g x=collarGraphSlope (φ J) S r (x,z.2) := by
    have a := (geo.graph J hj x (fit.critical_region hx).2.2.le).2.2.1.differentiableAt (by decide)
    have b := sr.differentiable (by decide) x
    unfold g
    rw [deriv_fun_add a (b.const_mul _),deriv_const_mul _ b]
    exact congrArg (fun d => deriv (φ J) x+r^2*d)
      (slice_deriv_eq (ref.high.1.differentiable (by decide) (x,z.2)))
  have du : deriv u z.1=r^4*fderiv ℝ V z (1,0) := by
    unfold u
    rw [deriv_const_mul _ (vr.differentiable (by decide) _),
      slice_deriv_eq (sol.high.1.differentiable (by decide) z)]
  have tan : ∀ᶠ x in 𝓝 z.1, (v (x,g x)).2=(v (x,g x)).1*deriv g x := by
    have op : IsOpen (normalBase X.base w) := isOpen_ball.prod isOpen_ball
    have h : ContinuousAt (fun x => (x,z.2)) z.1 := continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [h (op.mem_nhds hz)] with x hx
    rw [dg x hx]
    exact (points _ hx).slope
  obtain ⟨_,_,tabs⟩ := family_cubic_bounds F
  have tb := tabs θ
  have ord : orderTwo T := by cases w; exact tb.1; exact tb.2.2.2.1
  have ea : Cubic.alpha T=Cubic.alpha (F.atParam θ) := by cases w; rfl; exact tb.2.2.2.2.2.2.1
  have eb : Cubic.beta T=Cubic.beta (F.atParam θ) := by cases w; rfl; exact tb.2.2.2.2.2.2.2.1
  have contact : CubicContact (movedGraphError T v g u z.1 X.d) (fun _ => 0) 0 := by
    refine moved_graph_contact hq (zero_le_one.trans geo.field.bound_one) geo.budget (geo.tables θ w).1
      ord slice.lip (slice.regular q hq.le) gg uu tan ?_
    have h := (points z hz).signed
    unfold physicalTransport at h
    rw [(fit.flow J hj r hr).2.2 w z.1 z.2] at h
    let D := Cubic.defect (Cubic.alpha (F.atParam θ)) (Cubic.beta (F.atParam θ)) v q
    let sl := collarGraphSlope (φ J) S r z
    let Y := fderiv ℝ v q (0,1)
    change r^4*(w.sign*(v q).1*fderiv ℝ V z (1,0)+w.sign*(sl*Y.1-Y.2)*V z) =
      w.sign^3*(D.2-sl*D.1) at h
    have law : r^4*((v q).1*fderiv ℝ V z (1,0)+(sl*Y.1-Y.2)*V z)=D.2-sl*D.1 := by
      have sn : w.sign ≠ 0 := by cases w <;> simp [Wing.sign]
      have s3 : w.sign^3=w.sign := by cases w <;> norm_num [Wing.sign]
      rw [s3] at h
      apply mul_left_cancel₀ sn
      linear_combination h
    dsimp only
    rw [ea,eb,dg z.1 hz,du,show (0,u z.1)=(r^4*V z) • ((0,1):Plane) by simp [u,Prod.smul_mk],
      map_smul]
    change (D+(r^4*V z) • Y).2-sl*(D+(r^4*V z) • Y).1 = r^4*fderiv ℝ V z (1,0)*(v q).1
    simp only [Prod.snd_add,Prod.fst_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination -law
  simp_rw [fit.timed_physical J θ hr.1 V hz,trial_error_identity _ _ _ _ _ _ _ _ _ _ hr.1]
  exact contact.flat _ _ j hj4

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
