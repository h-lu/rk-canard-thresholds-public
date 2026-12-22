module
public import RKPilot.GeneralTableau.DotMatchedTrialBudget
public import RKPilot.GeneralTableau.DotMatchedJetDifference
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

structure CriticalSample (G : Set (Data ρ)) (F : Family) (φ : Data ρ → ℝ → ℝ)
    (X : FittedData ρ) (R B : ℝ) where
  J : Data ρ
  mem : J ∈ G
  θ : F.Param
  r : ℝ
  rad : r ∈ Ioc 0 R
  half : r ≤ 1/2
  w : Wing
  V : Plane → ℝ
  sol : FittedTransport J (F.atParam θ) (φ J) X w r B V
  z : Plane
  pos : z ∈ normalBase X.base w

def radialRate (J : Data ρ) (φ : ℝ → ℝ) (S : Plane → ℝ) (p : Plane × ℝ) :=
  physicalRates J ((p.1.1,φ p.1.1 + p.2*S p.1),(p.2,p.2*p.1.2))

theorem radialRate_column {ψ : ℝ→ℝ} {S : Plane → ℝ} {z : Plane}
    (reg : DifferentiableAt ℝ (physicalRates J) (criticalPoint ψ z.1))
    (dj : DifferentiableAt ℝ (radialRate J ψ S) (z,0)) :
    (timeColumn (radialRate J ψ S) (z,0)).1 = criticalFast J ψ z (S z) := by
  have e : HasDerivAt (fun q : ℝ => ((z.1,ψ z.1 + q*S z),(q,q*z.2)))
      ((0,S z),(1,z.2)) 0 := by
    simpa using ((hasDerivAt_const (0:ℝ) z.1).prodMk
      (((hasDerivAt_id' (0:ℝ)).mul_const (S z)).const_add (ψ z.1))).prodMk
        ((hasDerivAt_id' (0:ℝ)).prodMk ((hasDerivAt_id' (0:ℝ)).mul_const z.2))
  have df := reg.hasFDerivAt.comp_hasDerivAt_of_eq 0 e (by ext <;> simp [criticalPoint])
  exact congrArg Prod.fst ((timeColumn_deriv dj).unique df)

theorem critical_vertical {ψ : ℝ→ℝ} {z : Plane}
    (reg : DifferentiableAt ℝ (physicalRates J) (criticalPoint ψ z.1)) :
    HasDerivAt (fun y => (parts J 0 0 (z.1,y)).1)
      (fderiv ℝ (physicalRates J) (criticalPoint ψ z.1) ((0,1),0)).1 (ψ z.1) := by
  have vert := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (ψ z.1)
    (reg.hasFDerivAt.comp_hasDerivAt (ψ z.1)
      (((hasDerivAt_const (ψ z.1) z.1).prodMk (hasDerivAt_id (ψ z.1))).prodMk
        (hasDerivAt_const (ψ z.1) (0 : Plane))))
  exact vert

theorem FittedFamily.critical_region (fit : FittedFamily G F U φ R H Bf ℓf X)
    {z : Plane} (hz : z∈normalBase X.base w) :
    z∈chartRectangle X.base ∧ nearCollar X.base.δ w z.1 ∧ |z.1|<3*X.base.δ := by
  obtain ⟨_,_,c⟩ := fit.cut
  have nz : X.χ w z ≠ 0 := by rw [(c w).plateau _ hz]; exact one_ne_zero
  have near := ((c w).support z nz).1
  exact ⟨fit.cut_region w z nz,near,by linarith only [near.1,fit.base.1]⟩

theorem FittedFamily.critical_rate (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hn : normalized G) (hj : J ∈ G) {z : Plane} (hz : z ∈ normalBase X.base w) :
    DifferentiableAt ℝ (physicalRates J) (criticalPoint (φ J) z.1) ∧
    (parts J 0 0 (z.1,φ J z.1)).1=0 ∧
    reducedNormalSlope J (φ J) w z.1 ≤ -(X.base.δ/2) := by
  obtain ⟨Ω,hΩ,R₀,H₀,K,η,Bt,W,_,_,geo⟩ := fit.chart
  obtain ⟨_,near,x⟩ := fit.critical_region hz
  obtain ⟨y,eq,_,df⟩ := geo.graph J hj _ x.le
  have dp := geo.field.radius_pos
  have bd : ‖(z.1,φ J z.1)‖ < X.d/2 :=
    by rw [Prod.norm_def]; exact max_lt (x.trans geo.room) (y.trans_lt (by linarith))
  obtain ⟨_,_,_,_,_,jet⟩ := uniform_critical_rate_jets hΩ hn geo 1
  have reg := (jet J hj (criticalPoint (φ J) z.1) (norm_prod_le_iff.mpr
    ⟨bd.le,by change ‖(0:Plane)‖ ≤ _; rw [norm_zero]; positivity⟩)).regular.differentiableAt (by decide)
  refine ⟨reg,eq,?_⟩
  have vert := fast_vertical geo.field geo.tolerance.1 hj (z:=(z.1,φ J z.1))
    (bd.trans (by linarith)) (by simpa using dp.le : |(0:ℝ)|≤X.d) (by simpa using dp.le : |(0:ℝ)|≤X.d)
    (critical_vertical (z:=z) (ψ:=φ J) reg).differentiableAt
  have s : |w.sign|=1 := by cases w <;> simp [Wing.sign]
  have d : w.sign * deriv (φ J) z.1 ≤ -(3/4) * X.base.δ := by
    have h : |w.sign * (deriv (φ J) z.1-2*z.1)| ≤ X.base.δ/8 := by rwa [abs_mul,s,one_mul]
    linarith only [(abs_le.mp h).2,near.2]
  let a := deriv (fun y => (parts J 0 0 (z.1,y)).1) (φ J z.1)
  have va : 127/128 ≤ -a := by
    change |1+a| ≤ η at vert
    linarith only [(abs_le.mp vert).2,geo.tolerance.2]
  change w.sign * deriv (φ J) z.1 * -a ≤ _
  nlinarith only [mul_le_mul_of_nonpos_left va (d.trans (by linarith only [fit.base.1])),d,fit.base.1]

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
