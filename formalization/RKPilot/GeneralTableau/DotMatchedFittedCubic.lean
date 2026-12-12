module
public import RKPilot.GeneralTableau.DotMatchedFittedTransport
import all RKPilot.GeneralTableau.MatchedCollarCoefficient
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings AdmissionJets
open CommonCompletion ActualDetuningReadback ActualGluedWingReadback
open FlowLimit EnhancedFlow NumericRoot NumericRoot.Sharp MatchedCollar
open scoped ContDiff Topology
noncomputable section


/-- The literal signed order-three normal response on the fitted reference.
The first coordinate of the *physical* vector field transports V. -/
def physicalTransport {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n)
    (φ : ℝ → ℝ) (X : FittedData ρ) (w : Wing) (r : ℝ) (V : Plane → ℝ) (z : Plane) :=
  let q : Plane := (z.1,(X.f J r).m w z.1 z.2)
  let v := vector J (r^2) (r^2*z.2)
  let sl := collarGraphSlope φ (X.Sf J r w) r z
  let D := Cubic.defect (Cubic.alpha T) (Cubic.beta T) v q
  r^4 * (w.sign * (v q).1 * fderiv ℝ V z (1,0) +
    w.sign * (sl * (fderiv ℝ v q (0,1)).1 - (fderiv ℝ v q (0,1)).2) * V z) =
    w.sign^3 * (D.2-sl*D.1)

structure FittedPoint {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n)
    (φ : ℝ → ℝ) (X : FittedData ρ) (w : Wing) (r : ℝ) (V : Plane → ℝ) (z : Plane) : Prop where
  critical_near : ∀ᶠ x in 𝓝 z.1, (parts J 0 0 (x,φ x)).1=0
  path : ∀ᶠ x in 𝓝 z.1, ∀ a ∈ Icc (0:ℝ) 1,
    ContDiffAt ℝ 2 (physicalRates J) (collarPathArg φ (X.Sf J r w) r (x,z.2) a)
  reg : ContDiffAt ℝ 2 (Vamb J r) ((z.1,φ z.1+r^2*X.Sf J r w z),r^2*z.2)
  slope :
    let q : Plane := (z.1,φ z.1+r^2*X.Sf J r w z)
    let v := vector J (r^2) (r^2*z.2)
    (v q).2=(v q).1*collarGraphSlope φ (X.Sf J r w) r z
  divided :
    let q : Plane := (z.1,(X.f J r).m w z.1 z.2)
    let v := vector J (r^2) (r^2*z.2)
    w.sign * (v q).1 * fderiv ℝ V z (1,0) +
      w.sign * (collarGraphSlope φ (X.Sf J r w) r z * (fderiv ℝ v q (0,1)).1 -
        (fderiv ℝ v q (0,1)).2) * V z = collarDefectCoeff J T φ (X.Sf J r w) w r z.1 z.2
  signed : physicalTransport J T φ X w r V z

set_option maxHeartbeats 1400000 in
theorem FittedTransport.physical {ρ : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform}
    {φ : Data ρ → ℝ → ℝ} {R H Bf ℓf r B : ℝ} {X : FittedData ρ} {J : Data ρ}
    {θ : F.Param} {w : Wing} {V : Plane→ℝ}
    (t : FittedTransport J (F.atParam θ) (φ J) X w r B V)
    (fit : FittedFamily G F U φ R H Bf ℓf X) (hn : normalized G) (hj : J∈G)
    (hr : r ∈ Ioc 0 R) (z : Plane) (hz : z ∈ normalBase X.base w) :
    FittedPoint J (F.atParam θ) (φ J) X w r V z := by
  obtain ⟨Ω,hΩ,R₀,H₀,K,η,Bt,W,rR,_,geo⟩ := fit.chart
  obtain ⟨_,_,_,_,_,physical⟩ := uniform_critical_rate_jets hΩ hn geo 7
  obtain ⟨_,_,cut⟩ := fit.cut
  have valid := fit.base
  have ref := fit.ref J hj r hr w
  have nz : X.χ w z ≠ 0 := by rw [(cut w).plateau _ hz]; exact one_ne_zero
  obtain ⟨near,hl⟩ := (cut w).support z nz
  have rectZ : z ∈ chartRectangle X.base := ⟨abs_le.mp near.1,hl⟩
  have xroom : |z.1| < 3*X.base.δ := by linarith only [near.1,valid.1]
  have nearx : ∀ᶠ x in 𝓝 z.1, |x|<3*X.base.δ :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds xroom))
  have crit : ∀ᶠ x in 𝓝 z.1, (parts J 0 0 (x,φ J x)).1=0 :=
    nearx.mono fun x hx => (geo.graph J hj x hx.le).2.1
  let Sf := X.Sf J r w
  let q : Plane := (z.1,φ J z.1+r^2*Sf z)
  let v := vector J (r^2) (r^2*z.2)
  have bound := geo.radii r ⟨hr.1,hr.2.trans rR⟩
  have dp := geo.field.radius_pos
  have rb : r^2 ≤ X.d/8 := (le_mul_of_one_le_right (sq_nonneg r) geo.width).trans bound.2.2
  have rL : |r^2*z.2| ≤ X.d/8 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left (geo.detuning z.2 hl) (sq_nonneg _)).trans bound.2.2
  have path (x : ℝ) (hx : |x| < 3*X.base.δ) (a : ℝ) (ha : a∈Icc 0 1) :
      ContDiffAt ℝ ω (physicalRates J) (collarPathArg (φ J) Sf r (x,z.2) a) := by
    apply (physical J hj _ ?_).regular
    have ss : |a*r^2*Sf (x,z.2)|≤X.d/8 := by
      rw [mul_assoc,abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg (sq_nonneg r)]
      apply (mul_le_of_le_one_left (by positivity) ha.2).trans
      exact (mul_le_mul_of_nonneg_left ((ref.band _).trans (by linarith)) (sq_nonneg _)).trans bound.2.1
    have aa : |a*r^2| ≤ X.d/8 := by
      rw [abs_mul,abs_of_nonneg ha.1,abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_of_le_one_left (sq_nonneg r) ha.2).trans rb
    have al : |a*r^2*z.2| ≤ X.d/8 := by
      rw [mul_assoc,abs_mul,abs_of_nonneg ha.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans rL
    exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr
      ⟨hx.le.trans geo.room.le,(abs_add_le _ _).trans (by linarith only [(geo.graph J hj x hx.le).1,ss,dp])⟩,
      norm_prod_le_iff.mpr ⟨aa.trans (by linarith only [dp]),al.trans (by linarith only [dp])⟩⟩
  have line (x : ℝ) (hx : |x|<3*X.base.δ) (a : ℝ) (ha : a∈Icc 0 1) :
      ContDiffAt ℝ 2 (physicalRates J) (collarPathArg (φ J) Sf r (x,z.2) a) :=
    (path x hx a ha).of_le (by decide)
  have pr : ContDiffAt ℝ ω (physicalRates J) (q,(r^2,r^2*z.2)) := by
    simpa only [q,collarPathArg,one_mul,Prod.mk.eta] using path z.1 xroom 1 ⟨zero_le_one,le_rfl⟩
  have amb := Vamb_contDiffAt_of_phys pr
  have vert : collarVerticalDeriv J (φ J) Sf r z = fderiv ℝ v q (0,1) := by
    have df := (amb.differentiableAt (by decide)).hasFDerivAt
    have ins : HasFDerivAt (fun p : Plane => (p, r^2*z.2))
        (ContinuousLinearMap.inl ℝ Plane ℝ) q :=
      (hasFDerivAt_id q).prodMk (hasFDerivAt_const (r^2*z.2) q)
    have eq : v = (Vamb J r) ∘ (fun p => (p,r^2*z.2)) := rfl
    rw [eq,(df.comp q ins).fderiv]
    rfl
  have base : r^2*dividedFastRate J (φ J) Sf r z=(v q).1 :=
    sq_mul_dividedFastRate_eq J crit.self_of_nhds (line _ xroom)
  have slope : (v q).2=(v q).1*collarGraphSlope (φ J) Sf r z := by
    have eq := plateau_tangent (sq_pos_of_pos hr.1) (cut w) hz (ref.tangent z)
    dsimp only at eq
    rw [slice_deriv_eq (ref.flow.joint.1.differentiable (by decide) z),mul_comm _ (vector _ _ _ _).1] at eq
    exact eq
  have defect := collarDefectCoeff_eq_cubic_defect (T:=F.atParam θ) (w:=w) (p:=z) (r:=r)
    crit ((geo.graph J hj z.1 xroom.le).2.2.1.of_le (by decide))
    (ref.flow.joint.1.contDiffAt.of_le (by decide)) (amb.of_le (by decide))
    (nearx.mono fun x hx => line x hx) (t.reg z rectZ) slope
  have eq := t.law z hz
  unfold collarDampingCoeff at eq
  rw [vert,mul_assoc w.sign (r^2),base] at eq
  refine ⟨crit,nearx.mono (fun x hx => line x hx),amb.of_le (by decide),slope,?_,?_⟩
  · dsimp only
    rw [(fit.flow J hj r hr).2.2 w z.1 z.2]
    exact eq
  unfold physicalTransport
  rw [(fit.flow J hj r hr).2.2 w z.1 z.2]
  exact (congrArg (fun u => r^4*u) eq).trans defect


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
