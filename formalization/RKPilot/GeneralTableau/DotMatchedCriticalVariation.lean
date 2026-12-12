module
public import RKPilot.GeneralTableau.DotMatchedCriticalRates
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

def equilibriumQuotient (J : Data ρ) (ψ : ℝ → ℝ) (S : Plane → ℝ) (r : ℝ) (z : Plane) :=
  (S z-collarGamma J ψ z)/r^2

theorem FittedFamily.rate_regular (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hn : normalized G) (hj : J ∈ G) (hr : r ∈ Ioc 0 R) {z : Plane} (hz : z ∈ normalBase X.base w) :
    DifferentiableAt ℝ (radialRate J (φ J) (X.Sf J r w)) (z,0) := by
  have reg := (fit.critical_rate hn hj hz).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,geo⟩ := fit.chart
  have x := (fit.critical_region hz).2.2
  have dp := (geo.graph J hj _ x.le).2.2.1.differentiableAt (by decide)
  have dS := (fit.ref J hj r hr w).high.1.differentiable (by decide)
  have pr : DifferentiableAt ℝ (fun p : Plane × ℝ => φ J p.1.1) (z,0) :=
    dp.comp (f:=fun p : Plane × ℝ => p.1.1) (z,0) (by fun_prop : DifferentiableAt ℝ (fun p : Plane × ℝ => p.1.1) (z,0))
  unfold radialRate
  apply DifferentiableAt.comp (g:=physicalRates J)
    (f:=fun p : Plane × ℝ => ((p.1.1,φ J p.1.1+p.2*X.Sf J r w p.1),(p.2,p.2*p.1.2)))
  · simpa [criticalPoint,show (0:Plane)=(0,0) from rfl] using reg
  fun_prop

set_option maxHeartbeats 1100000 in
theorem FittedFamily.equilibrium_formula (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hn : normalized G) (hj : J ∈ G) (hr : r ∈ Ioc 0 R)
    (sol : FittedTransport J (F.atParam θ) (φ J) X w r B V)
    {z : Plane} (hz : z ∈ normalBase X.base w) :
    let S := X.Sf J r w
    let f := radialRate J (φ J) S
    let Q := (r^2)⁻¹ • (f (z,r^2)-f (z,0))
    let M := quadraticQuotient f (r^2) z
    equilibriumQuotient J (φ J) S r z =
      w.sign*(fderiv ℝ S z (1,0)*Q.1+deriv (φ J) z.1*M.1-Q.2)*
        (reducedNormalSlope J (φ J) w z.1)⁻¹ := by
  intro S f Q M
  obtain ⟨reg,eq,neg⟩ := fit.critical_rate hn hj hz
  have sn := neg.trans_lt (neg_lt_zero.mpr (half_pos fit.base.1))
  have root := collarGamma_root reg sn
  have affine := criticalNormal_affine (J:=J) (φ:=φ J) (z:=z) w reg
  rw [affine] at root
  have law : reducedNormalSlope J (φ J) w z.1*(S z-collarGamma J (φ J) z) =
      criticalNormal J (φ J) w z (S z) := by rw [affine]; linarith only [root]
  have first := radialRate_column (J:=J) (ψ:=φ J) (S:=S) (z:=z) reg (fit.rate_regular hn hj hr hz)
  have e : f (z,0) = physicalRates J (criticalPoint (φ J) z.1) := by
    simp [f,radialRate,criticalPoint,show (0:Plane)=(0,0) from rfl]
  have zero : (f (z,0)).1=0 := by rw [e]; exact eq
  have tang := (sol.physical fit hn hj hr z hz).slope
  change r^2*(f (z,r^2)).2 =
    (f (z,r^2)).1*(deriv (φ J) z.1+r^2*fderiv ℝ S z (1,0)) at tang
  have nr := (sq_pos_of_pos hr.1).ne'
  have eff : criticalNormal J (φ J) w z (S z) =
      r^2*(w.sign*(fderiv ℝ S z (1,0)*Q.1+deriv (φ J) z.1*M.1-Q.2)) := by
    unfold criticalNormal
    rw [show (parts J 0 0 (z.1,φ J z.1)).2 = (f (z,0)).2 by rw [e]; rfl]
    dsimp only [Q,M,quadraticQuotient,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
    rw [zero,first]
    have rp := hr.1
    field_simp
    linear_combination w.sign*tang
  unfold equilibriumQuotient
  apply (div_eq_iff nr).mpr
  have nz := sn.ne
  rw [show _ * (reducedNormalSlope J (φ J) w z.1)⁻¹ =
    (w.sign*(fderiv ℝ S z (1,0)*Q.1+deriv (φ J) z.1*M.1-Q.2)) /
      reducedNormalSlope J (φ J) w z.1 from (div_eq_mul_inv _ _).symm]
  field_simp
  linarith only [law,eff]

/-- Uniform in the original data, both orientations and the admissible
positive radii. There is no differentiation of the choice of Sf in r. -/
theorem FittedFamily.equilibrium_jets (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hn : normalized G) (B : ℝ) :
    FamilyJet 10 (fun i : CriticalSample G F φ X R B => i.z)
      (fun i => equilibriumQuotient i.J (φ i.J) (X.Sf i.J i.r i.w) i.r) := by
  let I := CriticalSample G F φ X R B
  let x := fun i : I => i.z
  let S := fun i : I => X.Sf i.J i.r i.w
  let f := fun i : I => radialRate i.J (φ i.J) (S i)
  let q := fun i : I => i.r^2
  have qp (i : I) : 0 < q i := sq_pos_of_pos i.rad.1
  have raw := fit.rate_jets hn B
  have second := FamilyJet.quadratic (m:=10) (f:=f) (x:=x) (h:=q) qp raw
  have first := FamilyJet.parameter (m:=10) (f:=f) (x:=x) (h:=q) qp (raw.lower (by decide))
  have sj : FamilyJet (10+1) x S := by
    apply family_jet (C:=X.B)
    intro i
    have a : boundedJointJet 11 X.B (S i) :=
      smaller_joint (fit.ref _ i.mem _ i.rad i.w).high (by decide) le_rfl
    exact ⟨a.1.contDiffAt,a.2 _⟩
  have dS := sj.derivative.eval (FamilyJet.fixed x 10 ((1,0):Plane))
  have sign := FamilyJet.of_bound x 10 (y:=fun i => i.w.sign) (C:=1)
    (fun i => by cases i.w <;> simp [Wing.sign])
  obtain ⟨sl,inv⟩ := fit.slope_jets hn B
  apply ((sign.mul (((dS.mul first.fst).add (sl.mul second.fst)).sub first.snd)).mul inv).germ
  intro i
  have op : IsOpen (normalBase X.base i.w) := isOpen_ball.prod isOpen_ball
  filter_upwards [op.mem_nhds i.pos] with y hy
  exact (fit.equilibrium_formula hn i.mem i.rad i.sol hy).symm

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
