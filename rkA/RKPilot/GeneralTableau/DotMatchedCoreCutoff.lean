module
public import RKPilot.GeneralTableau.DotMatchedShiftedTrial
public import RKPilot.GeneralTableau.MatchedCollarQuadratic
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open CommonCompletion MatchedCollar AdmissionJets Filter GraphTangent OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

open EnhancedFlow

structure CoreCut (U : Uniform) (w : Wing) (K : ℝ) (ζ : Plane → ℝ) : Prop where
  jet : boundedJointJet 7 K ζ
  one : ∀ z ∈ collarCore U w, ζ z = 1
  off : ∀ z, z ∉ normalBase U w → ζ =ᶠ[𝓝 z] (fun _ => 0)

private theorem zero_jet {f : Plane → ℝ} {x : Plane} (zero : f =ᶠ[𝓝 x] (fun _ => 0))
    (k : ℕ) : ‖iteratedFDeriv ℝ k f x‖ = 0 := by
  rw [(zero.iteratedFDeriv ℝ k).eq_of_nhds]
  by_cases kn : k = 0
  · rw [kn,norm_iteratedFDeriv_zero,norm_zero]
  · rw [iteratedFDeriv_const_of_ne kn,Pi.zero_apply,norm_zero]

theorem core_cutoff {U : Uniform} (valid : U.valid) :
    ∃ K ≥ (1:ℝ), ∃ ζ : Wing → Plane → ℝ, ∀ w, CoreCut U w K (ζ w) := by
  have single (w : Wing) : ∃ K ≥ (1:ℝ), ∃ ζ, CoreCut U w K ζ := by
    have dp := valid.1
    have width := valid.2.1
    let c := -w.sign*(5*U.δ/4)
    let m := (U.Llo+U.Lhi)/2
    let a := (U.Lhi-U.Llo)/2
    let bx : ContDiffBump c := ⟨97*U.δ/128,195*U.δ/256,by positivity,by linarith⟩
    let bL : ContDiffBump m := ⟨a+1/8,a+3/16,by dsimp [a]; linarith,by linarith⟩
    let K := closedBall c bx.rOut ×ˢ closedBall m bL.rOut
    let ζ := fun z : Plane => bx z.1*bL z.2
    have smooth : ContDiff ℝ ∞ ζ :=
      (bx.contDiff.comp contDiff_fst).mul (bL.contDiff.comp contDiff_snd)
    have sub : K ⊆ normalBase U w := Set.prod_mono
      (closedBall_subset_ball (by dsimp [bx]; linarith only [dp]))
      (closedBall_subset_ball (by dsimp [bL,a]; linarith))
    have compact : IsCompact K := (isCompact_closedBall ..).prod (isCompact_closedBall ..)
    obtain ⟨B,b1,bd⟩ := compact_smooth_jet_bound compact smooth 7
    have off (z : Plane) (hz : z ∉ K) : ζ =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [compact.isClosed.isOpen_compl.mem_nhds hz] with q hq
      change bx q.1*bL q.2 = 0
      by_contra nz
      exact hq ⟨mem_closedBall.mpr (le_of_not_ge fun a =>
        (mul_ne_zero_iff.mp nz).1 (bx.zero_of_le_dist a)),
        mem_closedBall.mpr (le_of_not_ge fun a =>
        (mul_ne_zero_iff.mp nz).2 (bL.zero_of_le_dist a))⟩
    refine ⟨B,b1,ζ,⟨smooth.of_le (by simp),?_⟩,?_,fun z hz => off z (fun h => hz (sub h))⟩
    · intro z k hk
      by_cases h : z ∈ K
      · exact bd z h k hk
      rw [zero_jet (off z h) k]
      exact zero_le_one.trans b1
    intro z hz
    change bx z.1*bL z.2=1
    change z ∈ (ball c bx.rIn) ×ˢ (ball m bL.rIn) at hz
    rw [bx.one_of_mem_closedBall (ball_subset_closedBall hz.1),
      bL.one_of_mem_closedBall (ball_subset_closedBall hz.2),one_mul]
  choose K k1 ζ cut using single
  refine ⟨max (K .attracting) (K .repelling),(k1 _).trans (le_max_left ..),ζ,?_⟩
  intro w
  have le : K w ≤ max (K .attracting) (K .repelling) := by
    cases w <;> first | exact le_max_left .. | exact le_max_right ..
  exact ⟨smaller_joint (cut w).jet le_rfl le,(cut w).one,(cut w).off⟩

/-- Keep the defect where the actual step is required. Remove it
outside a slightly larger neighbourhood by a height translation. -/
def exteriorCorrection (ζ R : Plane → ℝ) (z : Plane) := (ζ z-1)*R z

theorem CoreCut.localize {U : Uniform} {w : Wing} {K M h r : ℝ} {ζ R : Plane → ℝ}
    (cut : CoreCut U w K ζ) (kp : 1 ≤ K) (mp : 0 ≤ M)
    (b : boundedJointJet 7 (M*h^2) R) (zero : ∀ z, z ∉ chartRectangle U → R z=0)
    (fine : ∀ z ∈ normalBase U w, ∀ k ≤ 4, ‖iteratedFDeriv ℝ k R z‖ ≤ M*h^4*r^2) :
    CollarShift U w (2^7*(K+1)*M) h (exteriorCorrection ζ R) ∧
      boundedJointJet 4 ((2^4*K*M)*h^4*r^2) (fun z => ζ z*R z) := by
  have k0 := zero_le_one.trans kp
  refine ⟨⟨⟨(cut.jet.1.sub contDiff_const).mul b.1,?_⟩,?_,?_⟩,
    ⟨(cut.jet.1.mul b.1).of_le (by decide),?_⟩⟩
  · intro z k k7
    have u : FiniteJetBound 7 K ζ z := ⟨cut.jet.1.contDiffAt,cut.jet.2 z⟩
    have v : FiniteJetBound 7 (M*h^2) R z := ⟨b.1.contDiffAt,b.2 z⟩
    have est := ((u.sub (FiniteJetBound.const (1:ℝ) (by simp : ‖(1:ℝ)‖ ≤ 1) 7 z)).mul v).bound k k7
    rw [max_eq_right (by positivity : 0 ≤ K+1),max_eq_right (by positivity : 0 ≤ M*h^2)] at est
    exact est.trans_eq (by ring)
  · intro z hz
    simp [exteriorCorrection,cut.one z hz]
  · intro z hz
    simp [exteriorCorrection,zero z hz]
  intro z k k4
  by_cases hz : z ∈ normalBase U w
  · have u := smaller_joint cut.jet (by decide : 4 ≤ 7) le_rfl
    have ju : FiniteJetBound 4 K ζ z := ⟨u.1.contDiffAt,u.2 z⟩
    have jv : FiniteJetBound 4 (M*h^4*r^2) R z := ⟨b.1.contDiffAt.of_le (by decide),fine z hz⟩
    have est := (ju.mul jv).bound k k4
    rw [max_eq_right k0,max_eq_right (by positivity : 0 ≤ M*h^4*r^2)] at est
    exact est.trans_eq (by ring)
  have eq : (fun y => ζ y*R y) =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [cut.off z hz] with y hy
    simp only [hy,zero_mul]
  rw [zero_jet eq k]
  positivity

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
