module
public import RKPilot.GeneralTableau.DotMatchedTrialFace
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

structure TrialSample (G : Set (Data ρ)) (F : Family) (φ : Data ρ → ℝ → ℝ)
    (X : FittedData ρ) (R H B : ℝ) where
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
  pos : z ∈ chartRectangle X.base
  t : ℝ
  time : t ∈ Icc 0 (H/2)
  cap : t ≤ 1
  cost : t^2*B ≤ 1/3

def timedTrial {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ)
    (φ : ℝ → ℝ) (w : Wing) (d r κ : ℝ) (χ S V : Plane → ℝ) (p : Plane × ℝ) :=
  liftedTrial T J φ w d r κ χ S V p.1 (p.2,p.2^2)

theorem trial_band {t r B v s A : ℝ} (hs : |s| ≤ A-1/3)
    (hv : |v| ≤ B) (hr : r ∈ Ioc 0 (1/2)) (cost : t^2*B ≤ 1/3) :
    |s+t^2*r^2*v| ≤ A := by
  have rb : r^2 ≤ 1 := pow_le_one₀ hr.1.le (by linarith only [hr.2])
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg r)),mul_assoc]
  have e := mul_le_of_le_one_left (abs_nonneg v) rb
  linarith only [hs,cost,mul_le_mul_of_nonneg_left (e.trans hv) (sq_nonneg t)]

set_option maxHeartbeats 1700000 in
/-- Uniform joint jets in x, detuning and time, before taking any
Taylor remainder. The correction is evaluated again at the moved base. -/
theorem FittedFamily.trial_jets (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hn : normalized G) (hp : 0<H) (B : ℝ) :
    FamilyJet 9 (fun i : TrialSample G F φ X R H B => (i.z,i.t))
      (fun i => timedTrial (F.atParam i.θ) i.J (φ i.J) i.w X.d i.r X.κ
        (X.χ i.w) (X.Sf i.J i.r i.w) i.V) := by
  let I := TrialSample G F φ X R H B
  let x := fun i : I => (i.z,i.t)
  let S := fun i : I => X.Sf i.J i.r i.w
  let V := fun i : I => i.V
  let χ := fun i : I => X.χ i.w
  let inc := fun i : I => scaledIncrement (oriented (F.atParam i.θ) i.w) i.J (φ i.J) X.d (i.r^2)
  have s (i : I) : boundedJointJet 9 X.B (S i) :=
    smaller_joint (fit.ref i.J i.mem i.r i.rad i.w).high (by decide) le_rfl
  have v (i : I) : boundedJointJet 9 B (V i) := smaller_joint i.sol.high (by decide) le_rfl
  obtain ⟨M,m1,mb⟩ := rectangle_bound X.base
  have inp := FamilyJet.input x 9 (C:=M) (fun i => norm_prod_le_iff.mpr
    ⟨mb _ i.pos,by change |i.t|≤M; rw [abs_of_nonneg i.time.1]; exact i.cap.trans m1⟩)
  have r2 := FamilyJet.of_bound x 9 (y:=fun i => i.r^2) (C:=1)
    (fun i => by simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg i.r)] using
      (pow_le_one₀ i.rad.1.le (by linarith only [i.half] : i.r≤1) (n:=2)))
  have sign := FamilyJet.of_bound x 9 (y:=fun i => i.w.sign) (C:=1)
    (fun i => by cases i.w <;> simp [Wing.sign])
  have ct : FamilyJet 9 (fun i : I => i.z) χ := by
    obtain ⟨_,_,c⟩ := fit.cut
    have kc : IsCompact (chartRectangle X.base) := isCompact_Icc.prod isCompact_Icc
    have each (w) := compact_finite_jet_bound kc (f:=X.χ w)
      (fun _ _ => (c w).smooth.contDiffAt) 9
    obtain ⟨a,_,ja⟩ := each .attracting
    obtain ⟨b,_,jb⟩ := each .repelling
    apply family_jet (C:=max a b)
    intro i
    unfold χ
    cases i.w
    · exact (ja _ i.pos).mono le_rfl (le_max_left ..)
    · exact (jb _ i.pos).mono le_rfl (le_max_right ..)
  have c := inp.fst.feed χ ct
  have tr := inp.snd.square.mul r2
  have val := (inp.fst.on_graph S s).add (tr.mul (inp.fst.on_graph V v))
  have arg := (inp.fst.prod val).prod (sign.mul inp.snd)
  obtain ⟨K,k1,hi⟩ := fit.timed_increments hn hp 9
  have shift := arg.feed inc (by
    refine ⟨K,k1,?_⟩
    intro i
    have vb : |i.V i.z| ≤ B := by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using i.sol.high.2 i.z 0 (by decide)
    have b := trial_band ((fit.ref i.J i.mem i.r i.rad i.w).room i.z).1 vb
      ⟨i.rad.1,i.half⟩ i.cost
    exact hi i.J i.mem i.θ i.w i.r i.rad i.half i.z i.pos _ (b.trans (by linarith))
      (i.w.sign*i.t) (by rw [abs_mul,abs_of_nonneg i.time.1]
                         have e : |i.w.sign|=1 := by cases i.w <;> simp [Wing.sign]
                         rw [e,one_mul]; exact i.time.2))
  have dst := (inp.fst.fst.add (c.mul (r2.mul shift.fst))).prod inp.fst.snd
  have one := FamilyJet.fixed x 9 (1:ℝ)
  have base := (one.sub c).mul (one.sub ((FamilyJet.fixed x 9 X.κ).mul inp.snd))
  exact ((c.mul (val.add shift.snd)).add (base.mul val)).sub
    ((dst.on_graph S s).add (tr.mul (dst.on_graph V v)))

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
