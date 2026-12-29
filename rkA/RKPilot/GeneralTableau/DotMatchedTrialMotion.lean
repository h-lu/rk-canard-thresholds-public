module
public import RKPilot.GeneralTableau.DotMatchedTrialRayJets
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

theorem FittedFamily.timed_physical (fit : FittedFamily G F U φ R H Bf ℓf X)
    (J : Data ρ) (θ : F.Param) (rp : 0<r) (V : Plane → ℝ)
    {z : Plane} (hz : z ∈ normalBase X.base w) (t : ℝ) :
    timedTrial (F.atParam θ) J (φ J) w X.d r X.κ (X.χ w) (X.Sf J r w) V (z,t) =
      physicalTrialDefect (F.atParam θ) J (φ J) w X.d r t (dividedTrial (X.Sf J r w) V r t) z := by
  obtain ⟨_,_,c⟩ := fit.cut
  rw [timedTrial_eq _ _ _ _ _ _ _ _ _ _ rp]
  simp [blendedTrialDefect,completedGraphResidual,physicalTrialDefect,(c w).plateau z hz]

def rayHeight (i : OpenSample G F φ X R H B) (p : (Plane × ℝ) × ℝ) :=
  dividedTrial (X.Sf i.J i.r i.w) i.V i.r p.1.2
    (p.1.1.1+p.2*baseQuotient i p.1,p.1.1.2)

set_option maxHeartbeats 1200000 in
theorem FittedFamily.motion (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hn : normalized G) (hp : 0<H) (B : ℝ) :
    FamilyJet 8 (fun i : OpenSample G F φ X R H B => (i.z,i.t))
      (fun i y => (i.r^2)⁻¹ • timedTrial (F.atParam i.θ) i.J (φ i.J) i.w X.d i.r X.κ
        (X.χ i.w) (X.Sf i.J i.r i.w) i.V y) := by
  obtain ⟨nj,bj⟩ := fit.ray_quotients hn hp B
  obtain ⟨M,m1,mb⟩ := rectangle_bound X.base
  let I := RaySample G F φ X R H B
  let x := fun i : OpenSample G F φ X R H B => (i.z,i.t)
  let y := fun a : I => ((a.1.z,a.1.t),a.2.1)
  have sq (i : OpenSample G F φ X R H B) : i.r^2≤1 :=
    pow_le_one₀ i.rad.1.le (by linarith only [i.half])
  have inp := FamilyJet.input y 9 (C:=M) (fun a => norm_prod_le_iff.mpr
    ⟨norm_prod_le_iff.mpr ⟨mb _ (fit.critical_region a.1.pos).1,by
      change |a.1.t| ≤ _
      rw [abs_of_nonneg a.1.time.1]; exact a.1.cap.trans m1⟩,by
      change |a.2.1| ≤ _
      rw [abs_of_nonneg a.2.2.1]
      exact a.2.2.2.trans ((sq a.1).trans m1)⟩)
  have b := inp.fst.feed _ (bj.reindex (fun a : I => a.1))
  have dest := (inp.fst.fst.fst.add (inp.snd.mul b)).prod inp.fst.fst.snd
  have S := dest.on_graph (C:=X.B) (fun a => X.Sf a.1.J a.1.r a.1.w)
    (fun a => smaller_joint (fit.ref _ a.1.mem _ a.1.rad a.1.w).high (by decide) le_rfl)
  have Vj := dest.on_graph (C:=B) (fun a => a.1.V)
    (fun a => smaller_joint a.1.sol.high (by decide) le_rfl)
  have r2 := FamilyJet.of_bound y 9 (y:=fun a => a.1.r^2) (C:=1)
    (fun a => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg a.1.r)]; exact sq a.1)
  have dh := FamilyJet.parameter (m:=8) (x:=x) (f:=rayHeight) (h:=fun i=>i.r^2)
    (fun i => sq_pos_of_pos i.rad.1) (S.add ((inp.fst.snd.square.mul r2).mul Vj))
  apply (nj.sub dh).germ
  intro i
  have op : IsOpen (normalBase X.base i.w) := isOpen_ball.prod isOpen_ball
  filter_upwards [continuousAt_fst (p:=(i.z,i.t)) (op.mem_nhds i.pos)] with p h
  have hz : p.1 ∈ normalBase X.base i.w := h
  have rp := i.rad.1
  let W := dividedTrial (X.Sf i.J i.r i.w) i.V i.r p.2
  let D := chartOutput (oriented (F.atParam i.θ) i.w) i.J (φ i.J) X.d (i.r^2)
    (i.w.sign*p.2) (W p.1) p.1
  have hb : baseQuotient i p = (i.r^2)⁻¹*(D.1-p.1.1) := by
    unfold baseQuotient alongRay
    rw [trialRay_end]
    rfl
  have hnq : normalQuotient i p = ((i.r^2)^2)⁻¹*(D.2-φ i.J D.1-i.r^2*W p.1) := by
    unfold normalQuotient alongRay
    rw [trialRay_end]
    rfl
  have hd : p.1.1+i.r^2*baseQuotient i p = D.1 := by rw [hb]; field_simp; ring
  rw [fit.timed_physical i.J i.θ rp i.V hz p.2,hnq]
  unfold rayHeight
  simp only [hd,zero_mul,add_zero,smul_eq_mul]
  change _ - (i.r^2)⁻¹*(W (D.1,p.1.2)-W p.1) =
    (i.r^2)⁻¹*(dividedHeight (φ i.J) (i.r^2) D-W (D.1,p.1.2))
  unfold dividedHeight
  field_simp
  ring

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
