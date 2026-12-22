module
public import RKPilot.GeneralTableau.DotMatchedTrialOrbit
import all RKPilot.GeneralTableau.BaseStage
import all RKPilot.GeneralTableau.BaseField
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.AdmissionStageJets
import all RKPilot.GeneralTableau.NormalConsistency
import all RKPilot.GeneralTableau.MatchedCollarCoefficient
import all RKPilot.GeneralTableau.AdmissionDividedJets
import all RKPilot.FoldCubic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical AdmissionJets MatchedCollar EnhancedFlow
open ReferenceJets FlowLimit ActualDetuningReadback
open scoped ContDiff Topology
noncomputable section


/-- Jets at time zero, with the cubic coefficient in Taylor normalization. -/
structure CubicContact (f g : ℝ → ℝ) (a : ℝ) : Prop where
  left : ContDiffAt ℝ 3 f 0
  right : ContDiffAt ℝ 3 g 0
  value : f 0 = g 0
  velocity : deriv f 0 = deriv g 0
  accel : iteratedDeriv 2 f 0 = iteratedDeriv 2 g 0
  third : iteratedDeriv 3 f 0 - iteratedDeriv 3 g 0 = 6*a

theorem cubic_components {f g : ℝ → Plane} {D : Plane}
    (rf : ContDiffAt ℝ 3 f 0) (rg : ContDiffAt ℝ 3 g 0)
    (val : f 0 - g 0=0) (vel : deriv (fun t => f t-g t) 0 = 0)
    (acc : iteratedDeriv 2 (fun t => f t-g t) 0 = 0)
    (third : iteratedDeriv 3 (fun t => f t-g t) 0 = (6:ℝ) • D)
    (L : Plane →L[ℝ] ℝ) :
    CubicContact (L ∘ f) (L ∘ g) (L D) := by
  rw [deriv_fun_sub (rf.differentiableAt (by decide)) (rg.differentiableAt (by decide))] at vel
  rw [iteratedDeriv_fun_sub (rf.of_le (by decide)) (rg.of_le (by decide))] at acc
  rw [iteratedDeriv_fun_sub rf rg] at third
  have linear (j : ℕ) (hj : j≤3) (u : ℝ → Plane) (ru : ContDiffAt ℝ 3 u 0) :
      iteratedDeriv j (L ∘ u) 0 = L (iteratedDeriv j u 0) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left ru (by exact_mod_cast hj),
      iteratedDeriv_eq_iteratedFDeriv]
    rfl
  refine ⟨L.contDiff.contDiffAt.comp 0 rf,L.contDiff.contDiffAt.comp 0 rg,
    congrArg L (sub_eq_zero.mp val),?_,?_,?_⟩
  · rw [← iteratedDeriv_one,← iteratedDeriv_one (f:=L ∘ g),linear 1 (by decide) f rf,
      linear 1 (by decide) g rg,iteratedDeriv_one,iteratedDeriv_one,sub_eq_zero.mp vel]
  · rw [linear 2 (by decide) f rf,linear 2 (by decide) g rg,sub_eq_zero.mp acc]
  · rw [linear 3 le_rfl f rf,linear 3 le_rfl g rg,← map_sub,third,map_smul,smul_eq_mul]

variable {f g u : ℝ → ℝ} {a b : ℝ}

theorem CubicContact.comp (c : CubicContact f g a) (r : ContDiffAt ℝ 3 u (g 0)) :
    CubicContact (u ∘ f) (u ∘ g) (deriv u (g 0)*a) := by
  have l : ContDiffAt ℝ 3 u (f 0) := c.value.symm ▸ r
  refine ⟨l.comp _ c.left,r.comp _ c.right,congrArg u c.value,?_,?_,?_⟩
  · rw [deriv_comp 0 (l.differentiableAt (by decide)) (c.left.differentiableAt (by decide)),
      deriv_comp 0 (r.differentiableAt (by decide)) (c.right.differentiableAt (by decide)),c.value,c.velocity]
  · rw [iteratedDeriv_comp_two (l.of_le (by decide)) (c.left.of_le (by decide)),
      iteratedDeriv_comp_two (r.of_le (by decide)) (c.right.of_le (by decide)),
      c.value,c.velocity,c.accel]
  · rw [iteratedDeriv_comp_three l c.left,iteratedDeriv_comp_three r c.right,
      c.value,c.velocity,c.accel]
    linear_combination deriv u (g 0)*c.third

theorem CubicContact.sub (c : CubicContact f g a) {v : ℝ → ℝ} (d : CubicContact u v b) :
    CubicContact (fun t => f t-u t) (fun t => g t-v t) (a-b) := by
  refine ⟨c.left.sub d.left,c.right.sub d.right,by rw [c.value,d.value],?_,?_,?_⟩
  · rw [deriv_fun_sub (c.left.differentiableAt (by decide)) (d.left.differentiableAt (by decide)),
      deriv_fun_sub (c.right.differentiableAt (by decide)) (d.right.differentiableAt (by decide)),
      c.velocity,d.velocity]
  · rw [iteratedDeriv_fun_sub (c.left.of_le (by decide)) (d.left.of_le (by decide)),
      iteratedDeriv_fun_sub (c.right.of_le (by decide)) (d.right.of_le (by decide)),
      c.accel,d.accel]
  · rw [iteratedDeriv_fun_sub c.left d.left,iteratedDeriv_fun_sub c.right d.right]
    linear_combination c.third-d.third

theorem cubic_motion (r : ContDiffAt ℝ 3 f 0) :
    CubicContact (fun t => t^2*(f t-f 0)) (fun _ => 0) (deriv f 0) := by
  have reg : ContDiffAt ℝ 3 (fun t => f t-f 0) 0 := r.sub contDiffAt_const
  have p : ContDiffAt ℝ 3 (fun t : ℝ => t^2) 0 := by fun_prop
  refine ⟨p.mul reg,contDiffAt_const,by simp,?_,?_,?_⟩
  · rw [deriv_fun_mul (p.differentiableAt (by decide)) (reg.differentiableAt (by decide))]
    simp
  · rw [iteratedDeriv_fun_mul (p.of_le (by decide)) (reg.of_le (by decide))]
    norm_num [Finset.sum_range_succ,iteratedDeriv_const,iteratedDeriv_fun_pow_zero]
  · rw [iteratedDeriv_fun_mul p reg]
    norm_num [Finset.sum_range_succ,iteratedDeriv_const,iteratedDeriv_fun_pow_zero, Nat.choose]


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
