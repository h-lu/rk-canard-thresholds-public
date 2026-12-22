module
public import RKPilot.GeneralTableau.DotMatchedTrialRay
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

theorem FittedFamily.gamma_jets (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hn : normalized G) (B : ℝ) :
    FamilyJet 10 (fun i : CriticalSample G F φ X R B => i.z)
      (fun i => collarGamma i.J (φ i.J)) := by
  let I := CriticalSample G F φ X R B
  let x := fun i : I => i.z
  have sj : FamilyJet 10 x (fun i => X.Sf i.J i.r i.w) := by
    apply family_jet (C:=X.B)
    intro i
    have a := (fit.ref _ i.mem _ i.rad i.w).high
    exact ⟨a.1.contDiffAt.of_le (by decide),fun _ hk => a.2 _ _ (by omega)⟩
  have ν := FamilyJet.of_bound x 10 (y:=fun i => i.r^2) (C:=1)
    (fun i => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg i.r)]
                 exact pow_le_one₀ i.rad.1.le (by linarith only [i.half]))
  apply (sj.sub (ν.mul (fit.equilibrium_jets hn B))).germ
  intro i
  exact Eventually.of_forall fun y => by
    have h := i.rad.1
    unfold equilibriumQuotient
    field_simp
    ring

set_option maxHeartbeats 1500000 in
theorem FittedFamily.ray_jets (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hn : normalized G) (hp : 0<H) (B : ℝ) :
    FamilyJet 10 (fun a : RaySample G F φ X R H B => ((a.1.z,a.1.t),a.2.1)) (fun a => alongRay a.1) := by
  obtain ⟨Ω,hΩ,R₀,H₀,K,η,Bt,W,r₀,h₀,geo⟩ := fit.chart
  have cap := fit.sizes.2.2.2.2.2.2.trans h₀
  obtain ⟨C,c1,raw⟩ := uniform_raw_increment_jets hΩ hn geo fit.base fit.small fit.sizes.2.1.le
    (hp.trans_le cap) 10
  obtain ⟨M,m1,mb⟩ := rectangle_bound X.base
  let I := RaySample G F φ X R H B
  let x := fun a : I => ((a.1.z,a.1.t),a.2.1)
  let idx := fun a : I => a.1.toCriticalSample
  have inp := FamilyJet.input x 10 (C:=M) (fun a => norm_prod_le_iff.mpr
    ⟨norm_prod_le_iff.mpr ⟨mb _ (fit.critical_region a.1.pos).1,by
      change |a.1.t| ≤ _
      rw [abs_of_nonneg a.1.time.1]; exact a.1.cap.trans m1⟩,by
      change |a.2.1| ≤ _
      rw [abs_of_nonneg a.2.2.1]
      exact a.2.2.2.trans ((geo.radii a.1.r ⟨a.1.rad.1,a.1.rad.2.trans r₀⟩).1.trans m1)⟩)
  have S := inp.fst.fst.feed _ ((fit.gamma_jets hn B).reindex idx)
  have E := inp.fst.fst.feed _ ((fit.equilibrium_jets hn B).reindex idx)
  have Vj := inp.fst.fst.on_graph (C:=B) (fun a => a.1.V) (fun a => a.1.sol.high)
  have val : FamilyJet 10 x (fun a => trialRay a.1) :=
    S.add (inp.snd.mul (E.add (inp.fst.snd.square.mul Vj)))
  have sign := FamilyJet.of_bound x 10 (y:=fun a => a.1.w.sign) (C:=1)
    (fun a => by cases a.1.w <;> simp [Wing.sign])
  have arg := (inp.fst.fst.prod val).prod (inp.snd.prod (sign.mul inp.fst.snd))
  apply arg.feed (fun a => rawIncrement (oriented (F.atParam a.1.θ) a.1.w) a.1.J (φ a.1.J) X.d)
  refine ⟨C,c1,?_⟩
  rintro ⟨i,q,hq⟩
  exact FiniteJetBound.of_jetBound (raw i.J i.mem i.θ i.w i.r
    ⟨i.rad.1,i.rad.2.trans r₀⟩ i.half i.t ⟨i.time.1,i.time.2.trans (by linarith only [cap])⟩
    i.z (fit.critical_region i.pos).1 _ (trialRay_bound fit i q hq) q hq
    _ (abs_le.mp (by change |i.w.sign*i.t| ≤ i.t
                     rw [abs_mul,show |i.w.sign|=1 by cases i.w <;> simp [Wing.sign],
                       one_mul,abs_of_nonneg i.time.1])))

def normalQuotient (i : OpenSample G F φ X R H B) (p : Plane × ℝ) :=
  ((i.r^2)^2)⁻¹ • (alongRay i (p,i.r^2)).2

def baseQuotient (i : OpenSample G F φ X R H B) (p : Plane × ℝ) :=
  (i.r^2)⁻¹ • (alongRay i (p,i.r^2)).1

theorem FittedFamily.ray_quotients (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hn : normalized G) (hp : 0<H) (B : ℝ) :
    let x := fun i : OpenSample G F φ X R H B => (i.z,i.t)
    FamilyJet 8 x normalQuotient ∧ FamilyJet 9 x baseQuotient := by
  intro x
  have j := fit.ray_jets hn hp B
  have pos (i : OpenSample G F φ X R H B) : 0 < i.r^2 := sq_pos_of_pos i.rad.1
  constructor
  · refine FamilyJet.flat (n:=2) (m:=8) (x:=x) (f:=fun i p => (alongRay i p).2)
      pos j.snd ?_
    intro i k hk
    filter_upwards [fit.ray_flat hn hp i] with y hy
    interval_cases k
    · rw [iteratedDeriv_zero,hy.1]; rfl
    · rw [iteratedDeriv_one,hy.2.deriv]
  · have b := FamilyJet.flat (n:=1) (m:=9) (x:=x) (f:=fun i p => (alongRay i p).1)
      pos j.fst (by
        intro i k hk
        filter_upwards [fit.ray_flat hn hp i] with y hy
        rw [show k=0 by omega,iteratedDeriv_zero,hy.1]; rfl)
    simp only [pow_one] at b
    exact b

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
