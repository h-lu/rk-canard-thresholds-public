module
public import RKPilot.GeneralTableau.DotMatchedRadialCancellation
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

theorem FamilyJet.flat {I E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : I → E} {f : I → E × ℝ → Y}
    {m n : ℕ} {h : I → ℝ} (hp : ∀ i, 0<h i)
    (a : FamilyJet (m+n) (fun p : (i : I) × Icc 0 (h i) => (x p.1,p.2.1))
      (fun p => f p.1))
    (zero : ∀ i, ∀ j < n, ∀ᶠ y in 𝓝 (x i), iteratedDeriv j (fun s => f i (y,s)) 0 = 0) :
    FamilyJet m x (fun i y => ((h i)^n)⁻¹ • f i (y,h i)) := by
  obtain ⟨C,c,a⟩ := a
  refine ⟨C,c,?_⟩
  intro i
  have b := finite_jet_parameter (f:=f i) n m (hp i).le (zero_le_one.trans c)
    (fun s hs => a ⟨i,s,hs⟩) (zero i)
  have e := b.smul ((h i)^n)⁻¹
  have p := pow_pos (hp i) n
  rw [abs_of_pos (inv_pos.mpr p),mul_left_comm,inv_mul_cancel₀ p.ne',mul_one] at e
  exact e

structure OpenSample (G : Set (Data ρ)) (F : Family) (φ : Data ρ → ℝ → ℝ)
    (X : FittedData ρ) (R H B : ℝ) extends CriticalSample G F φ X R B where
  t : ℝ
  time : t ∈ Icc 0 (H/2)
  cap : t ≤ 1
  cost : t^2*B ≤ 1/3
  room : |collarGamma J (φ J) z| ≤ X.A+1

abbrev RaySample (G : Set (Data ρ)) (F : Family) (φ : Data ρ → ℝ → ℝ)
    (X : FittedData ρ) (R H B : ℝ) :=
  (i : OpenSample G F φ X R H B) × Icc (0:ℝ) (i.r^2)

def trialRay (i : OpenSample G F φ X R H B) (p : (Plane × ℝ) × ℝ) :=
  let z := p.1.1
  let S := X.Sf i.J i.r i.w
  collarGamma i.J (φ i.J) z + p.2 *
    (equilibriumQuotient i.J (φ i.J) S i.r z + p.1.2^2*i.V z)

theorem trialRay_end (i : OpenSample G F φ X R H B) (y : Plane × ℝ) :
    trialRay i (y,i.r^2) = dividedTrial (X.Sf i.J i.r i.w) i.V i.r y.2 y.1 := by
  have h := i.rad.1
  unfold trialRay equilibriumQuotient dividedTrial
  dsimp only
  field_simp
  ring

theorem trialRay_bound (fit : FittedFamily G F U φ R H Bf ℓf X)
    (i : OpenSample G F φ X R H B) (q : ℝ) (hq : q ∈ Icc 0 (i.r^2)) :
    |trialRay i ((i.z,i.t),q)| ≤ X.A+1 := by
  let u := equilibriumQuotient i.J (φ i.J) (X.Sf i.J i.r i.w) i.r i.z+i.t^2*i.V i.z
  let a := collarGamma i.J (φ i.J) i.z
  have e : |a+i.r^2*u| ≤ X.A := by
    change |trialRay i ((i.z,i.t),i.r^2)| ≤ _
    rw [trialRay_end]
    exact trial_band ((fit.ref _ i.mem _ i.rad i.w).room i.z).1
      (by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using i.sol.high.2 i.z 0 (by decide))
      ⟨i.rad.1,i.half⟩ i.cost
  have l := abs_le.mp e
  have b : |a| ≤ X.A+1 := i.room
  have m := abs_le.mp b
  apply abs_le.mpr
  change -(X.A+1) ≤ a+q*u ∧ a+q*u ≤ X.A+1
  rcases le_total 0 u with hu|hu
  · constructor
    · linarith only [m.1,mul_nonneg hq.1 hu]
    · linarith only [l.2,mul_le_mul_of_nonneg_right hq.2 hu]
  · constructor
    · linarith only [l.1,mul_le_mul_of_nonpos_right hq.2 hu]
    · linarith only [m.2,mul_nonpos_of_nonneg_of_nonpos hq.1 hu]

def alongRay (i : OpenSample G F φ X R H B) (p : (Plane × ℝ) × ℝ) :=
  rawIncrement (oriented (F.atParam i.θ) i.w) i.J (φ i.J) X.d
    ((p.1.1,trialRay i p),(p.2,i.w.sign*p.1.2))

theorem FittedFamily.ray_flat (fit : FittedFamily G F U φ R H Bf ℓf X)
    (hn : normalized G) (hp : 0<H) (i : OpenSample G F φ X R H B) :
    ∀ᶠ y in 𝓝 (i.z,i.t), alongRay i (y,0)=0 ∧
      HasDerivAt (fun q => (alongRay i (y,q)).2) 0 0 := by
  obtain ⟨Ω,hΩ,R₀,H₀,K,η,Bt,W,_,h₀,geo⟩ := fit.chart
  have op : IsOpen (normalBase X.base i.w) := isOpen_ball.prod isOpen_ball
  have ht : |i.t|<H := by rw [abs_of_nonneg i.time.1]; linarith only [i.time.2,hp]
  have ot : IsOpen {t : ℝ | |t|<H} := isOpen_lt continuous_abs continuous_const
  filter_upwards [(op.prod ot).mem_nhds (show (i.z,i.t) ∈ normalBase X.base i.w ×ˢ
    {t : ℝ | |t|<H} from ⟨i.pos,ht⟩)] with y hy
  have st : |i.w.sign*y.2|≤H := by
    rw [abs_mul,show |i.w.sign|=1 by cases i.w <;> simp [Wing.sign],one_mul]
    exact (show |y.2|<H from hy.2).le
  have st₀ := st.trans (fit.sizes.2.2.2.2.2.2.trans h₀)
  refine ⟨?_,(fit.radial_flat hn i.mem i.θ hy.1 st
    (equilibriumQuotient i.J (φ i.J) (X.Sf i.J i.r i.w) i.r y.1+y.2^2*i.V y.1)).2⟩
  exact (zero_radius_germ hΩ hn geo i.mem fit.small (θ:=i.θ) (w:=i.w)
    (q:=(y.1,trialRay i (y,0))) st₀ (fit.critical_region hy.1).2.2).eq_of_nhds

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
