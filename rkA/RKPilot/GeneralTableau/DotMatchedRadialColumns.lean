module
public import RKPilot.GeneralTableau.DotMatchedCriticalVariation
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.AdmissionStageJets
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

variable {ψ : ℝ → ℝ} {z : Plane} {n : ℕ} {T : Table n} {d τ : ℝ}

def radialVelocity (J : Data ρ) (ψ : ℝ → ℝ) (z : Plane) (u : Plane) : Plane :=
  ((fderiv ℝ (physicalRates J) (criticalPoint ψ z.1) (u,(1,z.2))).1,
    (parts J 0 0 (z.1,ψ z.1)).2)

theorem radial_velocity_deriv
    (reg : DifferentiableAt ℝ (physicalRates J) (criticalPoint ψ z.1))
    {s : ℝ → Plane} (base : s 0=(z.1,ψ z.1)) {u : Plane} (ds : HasDerivAt s u 0) :
    HasDerivAt (fun t => vector J t (t*z.2) (s t)) (radialVelocity J ψ z u) 0 := by
  have eq : HasDerivAt (fun t => (s t,(t,t*z.2))) (u,(1,z.2)) 0 :=
    ds.prodMk ((hasDerivAt_id' _).prodMk (by simpa using (hasDerivAt_id' (0:ℝ)).mul_const z.2))
  have r := reg.hasFDerivAt.comp_hasDerivAt_of_eq 0 eq (by ext <;> simp [criticalPoint,base])
  have a := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) r
  have b := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) r
  have e := (hasDerivAt_id' (0:ℝ)).mul b
  rw [one_mul,zero_mul,add_zero] at e
  simp only [Function.comp_apply,base,zero_mul] at e
  exact a.prodMk e

theorem radial_velocity_tangent
    (reg : DifferentiableAt ℝ (physicalRates J) (criticalPoint ψ z.1))
    (dφ : DifferentiableAt ℝ ψ z.1)
    (critical : ∀ᶠ x in 𝓝 z.1, (parts J 0 0 (x,ψ x)).1=0) (a : ℝ) :
    radialVelocity J ψ z ((0,collarGamma J ψ z) + a • ((1,deriv ψ z.1):Plane)) =
      radialVelocity J ψ z (0,collarGamma J ψ z) := by
  let p := criticalPoint ψ z.1
  let D := fderiv ℝ (physicalRates J) p
  have e := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z.1
    (reg.hasFDerivAt.comp_hasDerivAt z.1 (((hasDerivAt_id z.1).prodMk dφ.hasDerivAt).prodMk
      (hasDerivAt_const z.1 (0:Plane))))
  change HasDerivAt (fun x => (parts J 0 0 (x,ψ x)).1) (D ((1,deriv ψ z.1),0)).1 z.1 at e
  have zero : (D ((1,deriv ψ z.1),0)).1 = 0 :=
    e.unique ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq critical)
  refine Prod.ext ?_ rfl
  change (D ((0,collarGamma J ψ z)+a • ((1,deriv ψ z.1):Plane),(1,z.2))).1 =
    (D ((0,collarGamma J ψ z),(1,z.2))).1
  rw [show (((0,collarGamma J ψ z)+a • ((1,deriv ψ z.1):Plane),(1,z.2)):Plane × Plane) =
    ((0,collarGamma J ψ z),(1,z.2))+a • (((1,deriv ψ z.1),0):Plane × Plane) by ext <;> simp]
  simp only [map_add,map_smul,Prod.fst_add,Prod.smul_fst,zero,smul_zero,add_zero]

theorem radial_velocity_lip
    (reg : DifferentiableAt ℝ (physicalRates J) (criticalPoint ψ z.1))
    {K : ℝ} (kp : 0≤K) (bd : ‖(z.1,ψ z.1)‖ < d)
    (lip : ∀ x y, ‖x‖≤d → ‖y‖≤d →
      ‖vector J 0 0 x-vector J 0 0 y‖ ≤ K*‖x-y‖) (a b : Plane) :
    ‖radialVelocity J ψ z a - radialVelocity J ψ z b‖ ≤ K * ‖a-b‖ := by
  let p : Plane := (z.1,ψ z.1)
  let L := fderiv ℝ (physicalRates J) (criticalPoint ψ z.1)
  have v : ‖fderiv ℝ (vector J 0 0) p‖ ≤ K := by
    apply norm_fderiv_le_of_lip' ℝ kp
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr bd)] with y hy
    exact lip y p (mem_ball_zero_iff.mp hy).le bd.le
  have g := reg.hasFDerivAt.comp p
    ((hasFDerivAt_id p).prodMk (hasFDerivAt_const (0:Plane) p (𝕜:=ℝ)))
  have g1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p g
  have dg : HasFDerivAt (vector J 0 0)
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (L.comp (ContinuousLinearMap.inl ℝ Plane Plane))).prod 0) p := by
    have eq : vector J 0 0 = fun y => ((physicalRates J (y,0)).1,(0:ℝ)) := by funext y; simp [vector,physicalRates]
    rw [eq]
    exact g1.prodMk (hasFDerivAt_const _ _)
  have e : radialVelocity J ψ z a - radialVelocity J ψ z b = fderiv ℝ (vector J 0 0) p (a-b) := by
    rw [dg.fderiv]
    change ((L (a,(1,z.2))).1,(parts J 0 0 p).2) - ((L (b,(1,z.2))).1,(parts J 0 0 p).2) =
      ((L (a-b,0)).1,(0:ℝ))
    rw [show ((a-b,0):Plane × Plane)=(a,(1,z.2))-(b,(1,z.2)) by ext <;> simp,map_sub]
    ext <;> simp
  rw [e]
  exact ContinuousLinearMap.le_of_opNorm_le _ v _

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
