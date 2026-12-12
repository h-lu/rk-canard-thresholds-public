module
public import RKPilot.GeneralTableau.DotMatchedCollarResolvent
public import RKPilot.GeneralTableau.DotIntervalSpatialIntegral
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open MatchedCollar AdmissionJets CommonCompletion
open scoped Interval
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

private theorem joint_integral_regular (n : ℕ) :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Plane → ℝ → E},
    ContDiff ℝ (↑n) A.uncurry → IntervalSpatialReg n E A Set.univ 0 1 := by
  induction n with
  | zero => intro E _ _ A reg; trivial
  | succ n ih =>
    intro E _ _ A reg
    refine ⟨(reg.of_le (by simp)).contDiffOn,ih (Plane →L[ℝ] E) ?_⟩
    let F := fun y : Plane × ℝ => fun x : Plane => A x y.2
    have sm : ContDiff ℝ (↑(n+1)) F.uncurry :=
      reg.comp (contDiff_snd.prodMk contDiff_fst.snd)
    exact sm.fderiv (g := Prod.fst) contDiff_fst (by simp)

def collarAverage (A : Plane → ℝ → ℝ) (z : Plane) := ∫ t in (0:ℝ)..1, A z t

theorem average_bounds {A : Plane → ℝ → ℝ} {L γ h M : ℝ}
    (reg : ContDiff ℝ 4 A.uncurry) (l0 : 0 ≤ L)
    (gap : ∀ z, ∀ t ∈ Icc (0:ℝ) 1, ∀ n : ℕ, n ≤ 4 → |A z t| *L^n ≤ 1-γ*h)
    (jets : ∀ z, ∀ t ∈ Icc (0:ℝ) 1, ∀ n : ℕ, 1 ≤ n → n ≤ 4 →
      ‖iteratedFDeriv ℝ n (fun x => A x t) z‖ ≤ M*h) :
    ContDiff ℝ 4 (collarAverage A) ∧
    (∀ z, ∀ n : ℕ, n ≤ 4 → |collarAverage A z| *L^n ≤ 1-γ*h) ∧
    ∀ z n, 1 ≤ n → n ≤ 4 → ‖iteratedFDeriv ℝ n (collarAverage A) z‖ ≤ M*h := by
  refine ⟨?_,?_,?_⟩
  · exact ContDiff.parametric_intervalIntegral (μ := MeasureTheory.volume) (n := 4)
      (a := 0) (b := 1) (f := A.uncurry) reg
  · intro z n hn
    have e := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := 1) (f := fun t => A z t*L^n) (C := 1-γ*h) (by
        intro t ht
        have h := uIoc_subset_uIcc ht
        rw [uIcc_of_le zero_le_one] at h
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg l0 _)]
        exact gap z t h n hn)
    rw [intervalIntegral.integral_mul_const,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (pow_nonneg l0 _),sub_zero,abs_one,mul_one] at e
    exact e
  intro z n pos hn
  have r := joint_integral_regular n ℝ (reg.of_le (by exact_mod_cast hn))
  have e := interval_spatial_integral_jet_bound n ℝ (C := M*h) isOpen_univ (mem_univ z) r
    (fun t ht => jets z t (by rwa [uIcc_of_le zero_le_one] at ht) n pos hn)
  rw [sub_zero,abs_one,mul_one] at e
  exact e

abbrev CollarStep := Plane × ℝ → Plane × ℝ

/-- Difference from the trial height at the new base, in the divided
coordinates y=φ(x)+r² S(x,L). -/
def trialNormal (P : CollarStep) (W : Plane → ℝ) (z : Plane) (y : ℝ) :=
  (P (z,y)).2-W (P (z,y)).1

def verticalSample (P : CollarStep) (W S : Plane → ℝ) (z : Plane) (t : ℝ) :=
  deriv (trialNormal P W z) (W z+t*(S z-W z))

theorem trial_secant {P : CollarStep} {W S : Plane → ℝ}
    (reg : ContDiff ℝ 4 (verticalSample P W S).uncurry)
    (diff : ∀ z, ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ (trialNormal P W z) (W z+t*(S z-W z)))
    (z : Plane) :
    trialNormal P W z (S z)-trialNormal P W z (W z) =
      collarAverage (verticalSample P W S) z*(S z-W z) := by
  let d := S z-W z
  let V := verticalSample P W S
  let g := fun t => trialNormal P W z (W z+t*d)
  have der (t : ℝ) (ht : t ∈ [[(0:ℝ),1]]) : HasDerivAt g (V z t*d) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have line : HasDerivAt (fun t => W z+t*d) d t := by
      simpa only [one_mul] using (((hasDerivAt_id' t).mul_const d).const_add (W z))
    exact (diff z t ht).hasDerivAt.comp t line
  have cont : Continuous (fun t => V z t) := reg.continuous.comp (continuous_const.prodMk continuous_id)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt der ((cont.mul continuous_const).intervalIntegrable ..)
  rw [intervalIntegral.integral_mul_const] at e
  have eq : W z+1*d=S z := by unfold d; ring
  unfold g at e
  rw [eq,zero_mul,add_zero] at e
  exact e.symm

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
