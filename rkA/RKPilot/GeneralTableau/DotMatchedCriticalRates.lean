module
public import RKPilot.GeneralTableau.DotMatchedCriticalFace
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

abbrev RadialSample (G : Set (Data ρ)) (F : Family) (φ : Data ρ → ℝ → ℝ)
    (X : FittedData ρ) (R B : ℝ) :=
  (i : CriticalSample G F φ X R B) × Icc (0:ℝ) (i.r^2)

set_option maxHeartbeats 1200000 in
theorem FittedFamily.rate_jets (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hn : normalized G) (B : ℝ) :
    FamilyJet 12 (fun a : RadialSample G F φ X R B => (a.1.z,a.2.1))
      (fun a => radialRate a.1.J (φ a.1.J) (X.Sf a.1.J a.1.r a.1.w)) := by
  obtain ⟨Ω,hΩ,R₀,H₀,K,η,Bt,W,rr,_,geo⟩ := fit.chart
  obtain ⟨P,p1,D,d1,curve,field⟩ := uniform_critical_rate_jets hΩ hn geo 12
  obtain ⟨M,m1,mb⟩ := rectangle_bound X.base
  let I := RadialSample G F φ X R B
  let x := fun a : I => (a.1.z,a.2.1)
  have rad (a : I) := geo.radii a.1.r ⟨a.1.rad.1,a.1.rad.2.trans rr⟩
  have inp := FamilyJet.input x 12 (C:=M) (fun a => norm_prod_le_iff.mpr
    ⟨mb _ (fit.critical_region a.1.pos).1,by
      change |a.2.1| ≤ _
      rw [abs_of_nonneg a.2.2.1]
      exact a.2.2.2.trans ((rad a).1.trans m1)⟩)
  have ph := inp.fst.fst.feed (fun a => φ a.1.J) ⟨P,p1,fun a => FiniteJetBound.of_jetBound
    (curve _ a.1.mem _ (fit.critical_region a.1.pos).2.2)⟩
  have S := inp.fst.on_graph (C:=X.B) (fun a => X.Sf a.1.J a.1.r a.1.w)
    (fun a => (fit.ref a.1.J a.1.mem a.1.r a.1.rad a.1.w).high)
  have q := (inp.fst.fst.prod (ph.add (inp.snd.mul S))).prod
    (inp.snd.prod (inp.snd.mul inp.fst.snd))
  apply q.feed (fun a => physicalRates a.1.J)
  refine ⟨D,d1,?_⟩
  intro a
  refine FiniteJetBound.of_jetBound (field _ a.1.mem _ ?_)
  have dp := geo.field.radius_pos
  have reg := fit.critical_region a.1.pos
  have u := a.2.2.1
  have sm := a.2.2.2
  have rd := (rad a).2
  have L := geo.detuning _ reg.1.2
  have va := (fit.ref _ a.1.mem _ a.1.rad a.1.w).band a.1.z
  have small := mul_le_mul_of_nonneg_left (show |X.Sf a.1.J a.1.r a.1.w a.1.z| ≤ X.A+2 by
    linarith only [va]) u
  have m := mul_le_mul_of_nonneg_right sm (show 0 ≤ X.A+2 by linarith only [fit.sizes.2.1])
  have n := mul_le_mul_of_nonneg_right sm (zero_le_one.trans geo.width)
  have b := (geo.graph a.1.J a.1.mem _ reg.2.2.le).1
  dsimp only [x]
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨reg.2.2.le.trans geo.room.le,?_⟩,
    norm_prod_le_iff.mpr ⟨?_,?_⟩⟩
  · apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg u]
    linarith only [small,m,rd.1,b,dp]
  · rw [Real.norm_eq_abs,abs_of_nonneg u]
    linarith only [le_mul_of_one_le_right u geo.width,n,rd.2,dp]
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg u]
    linarith only [mul_le_mul_of_nonneg_left L u,n,rd.2,dp]

theorem FittedFamily.slope_jets (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hn : normalized G) (B : ℝ) :
    let z := fun i : CriticalSample G F φ X R B => i.z
    FamilyJet 10 z (fun i p => deriv (φ i.J) p.1) ∧
    FamilyJet 10 z (fun i p => (reducedNormalSlope i.J (φ i.J) i.w p.1)⁻¹) := by
  obtain ⟨Ω,hΩ,R₀,H₀,K,η,Bt,W,rr,_,geo⟩ := fit.chart
  obtain ⟨P,p1,D,d1,curve,field⟩ := uniform_critical_rate_jets hΩ hn geo 11
  obtain ⟨M,m1,mb⟩ := rectangle_bound X.base
  let I := CriticalSample G F φ X R B
  let z := fun i : I => i.z
  have inp := FamilyJet.input z 10 (C:=M) (fun i => mb _ (fit.critical_region i.pos).1)
  have ph₁ : FamilyJet (10+1) (fun i : I => i.z.1) (fun i => φ i.J) :=
    ⟨P,p1,fun i => FiniteJetBound.of_jetBound (curve _ i.mem _ (fit.critical_region i.pos).2.2)⟩
  have ph := inp.fst.feed (fun i => φ i.J) (ph₁.lower (by decide))
  have sl : FamilyJet 10 z (fun i p => deriv (φ i.J) p.1) :=
    (inp.fst.feed _ ph₁.derivative).eval (FamilyJet.fixed z 10 (1:ℝ))
  have arg := (inp.fst.prod ph).prod (FamilyJet.fixed z 10 (0:Plane))
  have rates : FamilyJet (10+1) (fun i : I => criticalPoint (φ i.J) i.z.1)
      (fun i => physicalRates i.J) := by
    refine ⟨D,d1,?_⟩
    intro i
    have hx := (fit.critical_region i.pos).2.2
    have dp := geo.field.radius_pos
    refine FiniteJetBound.of_jetBound (field _ i.mem _ (norm_prod_le_iff.mpr
      ⟨norm_prod_le_iff.mpr ⟨hx.le.trans geo.room.le,?_⟩,?_⟩))
    · exact (geo.graph _ i.mem _ hx.le).1.trans (by linarith)
    · change ‖(0:Plane)‖ ≤ _
      rw [norm_zero]; positivity
  have vert := (arg.feed _ rates.derivative).eval (FamilyJet.fixed z 10 (((0,1),0):Plane × Plane))
  have sign := FamilyJet.of_bound z 10 (y:=fun i => i.w.sign) (C:=1)
    (fun i => by cases i.w <;> simp [Wing.sign])
  refine ⟨sl,?_⟩
  refine FamilyJet.reciprocal ?_ (half_pos fit.base.1) ?_
  · apply ((sign.mul sl).mul ((FamilyJet.fixed z 10 (0:ℝ)).sub vert.fst)).germ
    intro i
    filter_upwards [((show IsOpen (normalBase X.base i.w) from isOpen_ball.prod isOpen_ball).mem_nhds i.pos)]
      with y hy
    have reg := (fit.critical_rate hn i.mem hy).1
    dsimp only [reducedNormalSlope]
    rw [zero_sub,(critical_vertical (ψ:=φ i.J) (z:=y) reg).deriv]
    rfl
  · intro i
    exact (le_neg.mpr (fit.critical_rate hn i.mem i.pos).2.2).trans (neg_le_abs _)

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
