module
public import RKPilot.GeneralTableau.DotMatchedFittedCancellation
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


private theorem reverse_zero {a b C : ℝ} {f g : ℝ → ℝ} (_ab : a≤b)
    (df : ∀ t∈Icc a b, HasDerivAt f (g t) t)
    (bound : ∀ t∈Icc a b, |g t| ≤ C*|f t|) (fb : f b=0) :
    ∀ t∈Icc a b, f t = 0 := by
  let q := fun x => f (-x)
  have mem {x} (hx : x∈Icc (-b) (-a)) : -x∈Icc a b :=
    ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  have hq (x) (hx : x∈Icc (-b) (-a)) : HasDerivAt q (-(g (-x))) x := by
    simpa only [Function.comp_def,mul_neg_one] using
      (df _ (mem hx)).comp x (hasDerivAt_id' x).neg
  have zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f:=q)
    (f':=fun x => -(g (-x))) (K:=C) (a:=-b) (b:=-a)
    (fun x hx => (hq x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hq x (Ico_subset_Icc_self hx)).hasDerivWithinAt) (by simp [q,fb])
    (fun x hx => by simpa only [norm_neg,Real.norm_eq_abs,q] using bound _ (mem (Ico_subset_Icc_self hx)))
  intro t ht
  simpa only [q,neg_neg] using zero (-t) ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩

private theorem difference_slope {u v : Plane} {a b k c d s : ℝ}
    (cp : 0<c) (lo : c ≤ u.1) (ta : s*u.2=a*u.1) (tb : s*v.2=b*v.1)
    (ss : |s|=1) (bd : |b|≤k) (lip : ‖u-v‖≤d) :
    |a-b| ≤ ((1+k)*d)/c := by
  have x : |u.1-v.1|≤d := (norm_fst_le (u-v)).trans lip
  have y : |u.2-v.2|≤d := (norm_snd_le (u-v)).trans lip
  apply (le_div_iff₀ cp).mpr
  calc
    _ ≤ |a-b| *u.1 := mul_le_mul_of_nonneg_left lo (abs_nonneg _)
    _ = |s*(u.2-v.2)-b*(u.1-v.1)| := by
      rw [← abs_of_pos (cp.trans_le lo),← abs_mul]
      congr 1
      rw [abs_of_pos (cp.trans_le lo)]
      linarith only [ta,tb]
    _ ≤ (1+k)*d := by
      refine (abs_sub ..).trans ?_
      rw [abs_mul,abs_mul,ss,one_mul,add_mul,one_mul]
      exact add_le_add y (mul_le_mul bd x (abs_nonneg _) ((abs_nonneg _).trans bd))

set_option maxHeartbeats 1400000 in
/-- The fitted reference extends the actual flow across the inner face
of the closed collar. The normal equation is compared against the lower
speed of the flow itself. No continuation of a numerical orbit is assumed. -/
theorem FittedFamily.overlap {ρ : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform}
    {φ : Data ρ → ℝ → ℝ} {R H Bf ℓf r L : ℝ} {X : FittedData ρ} {J : Data ρ}
    (fit : FittedFamily G F U φ R H Bf ℓf X) (hn : normalized G) (hj : J∈G)
    (hr : r ∈ Ioc 0 R) (w : Wing) (hl : L∈Icc U.Llo U.Lhi) :
    ∀ x, outward w*x ∈ Icc (63*U.δ/128) (2*U.δ) →
      (X.f J r).paste U.δ w x L = φ J x+r^2*X.Sf J r w (x,L) := by
  obtain ⟨Ω,hΩ,R₀,H₀,K,η,Bt,W,rR,_,geo⟩ := fit.chart
  obtain ⟨_,_,cut⟩ := fit.cut
  have valid := fit.valid
  have vp := sq_pos_of_pos hr.1
  have dp := valid.1
  have uδ : U.δ=X.base.δ := (congrArg Uniform.δ fit.same).trans rfl
  have lL : U.Llo=X.base.Llo := (congrArg Uniform.Llo fit.same).trans rfl
  have lH : U.Lhi=X.base.Lhi := (congrArg Uniform.Lhi fit.same).trans rfl
  have l0 : L∈Icc X.base.Llo X.base.Lhi := by rwa [← lL,← lH]
  have gReg : U.graphRegion=ball 0 (X.d/2) := (congrArg Uniform.graphRegion fit.same).trans geo.physical.1
  let f := X.f J r
  have hf := (fit.flow J hj r hr).1
  have same := (fit.flow J hj r hr).2.2
  let a := 63*U.δ/128
  let b := U.δ/2
  let S := X.Sf J r w
  let m := fun t => φ J (outward w*t)+r^2*S (outward w*t,L)
  let slope := fun t => collarGraphSlope (φ J) S r (outward w*t,L)*outward w
  let p := traceY f w L
  let q := traceSlope U f w L
  let k := 4*U.δ+r^2*X.ℓ
  let c := U.driftLo*r^2
  have cp : 0<c := mul_pos valid.2.2.2.1 vp
  have ab : a≤b := by unfold a b; linarith only [dp]
  have mem (t) (ht : t∈Icc a b) : t∈Ioo 0 U.δ :=
    ⟨lt_of_lt_of_le (by unfold a; positivity) ht.1,ht.2.trans_lt (by unfold b; linarith only [dp])⟩
  have face (t) (ht : t∈Icc a b) : (outward w*t,L) ∈ normalBase X.base w := by
    have l := ht.1
    have u := ht.2
    unfold a at l
    unfold b at u
    unfold normalBase
    rw [← uδ]
    refine ⟨?_,?_⟩
    · cases w <;> simp only [mem_ball,Real.dist_eq,abs_lt,outward,Wing.sign] <;>
        constructor <;> linarith only [l,u,dp]
    · rw [mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith only [l0.1,l0.2]
  have xlim (t) (ht : t∈Icc a b) : |outward w*t|≤U.δ := by
    rw [abs_mul,outward_abs,one_mul,abs_of_pos (mem t ht).1]
    exact (mem t ht).2.le
  have curve (t) (ht : t∈Icc a b) := geo.graph J hj (outward w*t)
    (by rw [← uδ]; linarith only [xlim t ht,dp])
  have ref := fit.ref J hj r hr w
  have dm (t) (ht : t∈Icc a b) : HasDerivAt m (slope t) t := by
    let z : Plane := (outward w*t,L)
    have der := ((curve t ht).2.2.1.differentiableAt (by decide)).hasDerivAt
    have ds := (ref.flow.joint.1.differentiable (by decide) z).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 L))
    have v := (der.add (ds.const_mul (r^2))).comp t ((hasDerivAt_id' t).const_mul (outward w))
    rw [mul_one] at v
    change HasDerivAt (fun x => φ J (outward w*x)+r^2*X.Sf J r w (outward w*x,L))
      ((deriv (φ J) (outward w*t)+r^2*fderiv ℝ (X.Sf J r w) z (1,0))*outward w) t
    exact v
  have dt (t) (ht : t∈Icc a b) : HasDerivAt p (q t) t := by
    have hh := Ioo_subset_Icc_self (mem t ht)
    have der := traceJet_deriv hf.1 w hl 0 (by decide) hh
    rw [traceJet_slope valid hf.1 w hl hh] at der
    have e : traceJet U (X.f J r) w L 0=p := by
      funext v
      simp [traceJet,mixed,p,traceY,f]
    rw [e] at der
    exact der.hasDerivAt (Icc_mem_nhds (mem t ht).1 (mem t ht).2)
  have est (t) (ht : t∈Icc a b) :
      |q t-slope t| ≤ ((1+k)*K/c)*|p t-m t| := by
    let z : Plane := (outward w*t,L)
    let V := vector J (r^2) (r^2*L)
    have memz := face t ht
    have refTan := plateau_tangent vp (cut w) memz (ref.tangent z)
    dsimp only at refTan
    rw [slice_deriv_eq (ref.flow.joint.1.differentiable (by decide) z)] at refTan
    have tm : outward w*(V (z.1,m t)).2 = slope t*(V (z.1,m t)).1 := by
      change (V (z.1,m t)).2=collarGraphSlope (φ J) S r z*(V (z.1,m t)).1 at refTan
      rw [refTan]
      unfold slope
      change outward w * (_ * _) = (collarGraphSlope (φ J) S r z*outward w)*_
      ring
    have sl : |slope t|≤k := by
      have bd := (ref.slope z)
      have le : |fderiv ℝ S z (1,0)|≤X.ℓ :=
        ((fderiv ℝ S z).le_opNorm _).trans (by simpa [Prod.norm_def] using bd)
      have xs : |deriv (φ J) z.1| ≤ 4*U.δ := by
        have dv := (curve t ht).2.2.2
        rw [← uδ] at dv
        change |deriv (φ J) (outward w*t)| ≤ _
        exact abs_le.mpr ⟨by linarith only [(abs_le.mp dv).1,(abs_le.mp (xlim t ht)).1,dp],
          by linarith only [(abs_le.mp dv).2,(abs_le.mp (xlim t ht)).2,dp]⟩
      unfold slope collarGraphSlope k
      rw [abs_mul,outward_abs,mul_one]
      exact (abs_add_le ..).trans (add_le_add xs (by rw [abs_mul,abs_of_nonneg vp.le]; exact mul_le_mul_of_nonneg_left le vp.le))
    have nz : X.χ w z ≠ 0 := by rw [(cut w).plateau _ memz]; exact one_ne_zero
    obtain ⟨room,field⟩ := transition_chart_room hΩ hn geo fit.base hj
      ⟨hr.1,hr.2.trans rR⟩ (cut w) nz (ref.band z)
    have rm := (hf.1 w).2.1 _ (Or.inr (outward_bridge w (Ioo_subset_Icc_self (mem t ht)))) L hl
    rw [paste_on_bridge hf.1 w (outward_bridge w (Ioo_subset_Icc_self (mem t ht))) hl,
      gReg,mem_ball_zero_iff] at rm
    have dh : X.d/2≤X.d := half_le_self geo.field.radius_pos.le
    have lip : ‖traceRate J w r L f t - V (z.1,m t)‖ ≤ K*|p t-m t| := by
      have l := field.lip (z.1,p t) (z.1,m t) (rm.le.trans dh) (room.trans dh)
      exact l.trans_eq (by simp [Prod.norm_def,Real.norm_eq_abs])
    have tan := trace_tangent valid hf w hl (Ioo_subset_Ico_self (mem t ht))
    exact (difference_slope cp tan.2.1 tan.1 tm (outward_abs w) sl lip).trans_eq (by ring)
  have reflect (t) : outward w*(outward w*t)=t := by cases w <;> simp [outward]
  have init : p b-m b=0 := by
    have hc : outward w*b ∈ collar U.δ w := (collar_radius_iff w).mpr (by rw [reflect]; unfold b; constructor <;> linarith only [dp])
    have eq := (hf.1 w).1 _ ⟨hc,outward_bridge w (Ioo_subset_Icc_self (mem b ⟨ab,le_rfl⟩))⟩ L hl
    exact sub_eq_zero.mpr (eq.symm.trans (same w _ _))
  have zero := reverse_zero ab (fun t ht => (dt t ht).sub (dm t ht)) est init
  intro x hx
  by_cases hc : U.δ/2 ≤ outward w*x
  · have inC := (collar_radius_iff w).mpr ⟨hc,hx.2⟩
    simp [Selection.paste,inC,same]
  have h : outward w*x∈Icc a b := ⟨hx.1,(not_le.mp hc).le⟩
  have hb := (bridge_radius_iff w).mpr (Ioo_subset_Icc_self (mem _ h))
  rw [paste_on_bridge hf.1 w hb hl]
  have eq := sub_eq_zero.mp (zero _ h)
  unfold p traceY m at eq
  rw [reflect] at eq
  exact eq


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
