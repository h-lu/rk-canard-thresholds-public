module
public import RKPilot.GeneralTableau.DotMatchedRawTime
public import RKPilot.GeneralTableau.DotMatchedFittedValue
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


/-- Lift the quadratic trial parameter to an independent variable. -/
def liftedTrial {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ)
    (φ : ℝ → ℝ) (w : Wing) (d r κ : ℝ) (χ S V : Plane → ℝ) (z p : Plane) :=
  let v := S z+p.2*r^2*V z
  let D := scaledIncrement (oriented T w) J φ d (r^2) ((z,v),w.sign*p.1)
  let dest := (z.1+χ z*(r^2*D.1),z.2)
  χ z*(v + D.2)+(1-χ z)*(1-κ*p.1)*v-(S dest+p.2*r^2*V dest)

theorem lifted_trial_eq {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ)
    (φ : ℝ → ℝ) (w : Wing) (d r κ : ℝ) (χ S V : Plane → ℝ) (z p : Plane) (rp : 0<r) :
    liftedTrial T J φ w d r κ χ S V z p =
      completedGraphResidual T J φ w d (r^2) κ χ
        (fun y => S y+p.2*r^2*V y) z p.1 := by
  let v := S z+p.2*r^2*V z
  let out := chartOutput (oriented T w) J φ d (r^2) (w.sign*p.1) v z
  let D := scaledIncrement (oriented T w) J φ d (r^2) ((z,v),w.sign*p.1)
  have fst : r^2*D.1 = out.1-z.1 := by
    change r^2*((r^2)⁻¹*(out.1-z.1))=_
    field_simp
  have snd : v+D.2 = dividedHeight φ (r^2) out := by
    change v+(r^2)⁻¹*(out.2-φ out.1-r^2*v)=(out.2-φ out.1)/r^2
    field_simp
    ring
  unfold liftedTrial completedGraphResidual
  dsimp only
  rw [fst,snd]

theorem lifted_trial_flat {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ)
    (φ : ℝ → ℝ) (w : Wing) (d r κ : ℝ) (χ S V : Plane → ℝ) (z : Plane)
    (rp : 0<r) (sj : Differentiable ℝ S) (vj : Differentiable ℝ V)
    (dj : DifferentiableAt ℝ (scaledIncrement (oriented T w) J φ d (r^2)) ((z,S z),0))
    {a : ℝ} (jet : TimeJet2 (completedGraphResidual T J φ w d (r^2) κ χ S z) 0 0 a) :
    ∀ j < 2, iteratedDeriv j (fun t => liftedTrial T J φ w d r κ χ S V z (t,t^2)) 0 = 0 := by
  let f := liftedTrial T J φ w d r κ χ S V z
  have inp : DifferentiableAt ℝ (fun p : Plane =>
      ((z,S z+p.2*r^2*V z),w.sign*p.1)) 0 := by fun_prop
  have inc := DifferentiableAt.comp (0:Plane) (f:=fun p : Plane =>
    ((z,S z+p.2*r^2*V z),w.sign*p.1))
    (g:=scaledIncrement (oriented T w) J φ d (r^2)) (by simpa using dj) inp
  have reg : DifferentiableAt ℝ f 0 := by
    unfold f liftedTrial
    dsimp only
    fun_prop
  have eq : (fun t => f (t,0)) = completedGraphResidual T J φ w d (r^2) κ χ S z := by
    funext t
    unfold f
    rw [lifted_trial_eq _ _ _ _ _ _ _ _ _ _ _ _ rp]
    simp
  have d0 : HasDerivAt (fun t => f (t,0)) (fderiv ℝ f 0 (1,0)) 0 :=
    reg.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ (0:ℝ))) rfl
  have sqd : HasDerivAt (fun t : ℝ => t^2) 0 0 := by
    simpa [sq,Pi.mul_def] using (hasDerivAt_id' (0:ℝ)).mul (hasDerivAt_id' (0:ℝ))
  have d2 : HasDerivAt (fun t => f (t,t^2)) (fderiv ℝ f 0 (1,0)) 0 := by
    exact reg.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' _).prodMk sqd) (by ext <;> simp)
  intro j hj
  change iteratedDeriv j (fun t => f (t,t^2)) 0 = _
  interval_cases j
  · rw [iteratedDeriv_zero,zero_pow (by decide : 2 ≠ 0)]
    exact (congrFun eq 0).trans jet.value
  · rw [iteratedDeriv_one,d2.deriv,← d0.deriv,eq,jet.first]

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
