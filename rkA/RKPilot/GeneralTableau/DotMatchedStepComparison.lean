module
public import RKPilot.GeneralTableau.DotGeneralAdmittedSection
public import RKPilot.GeneralTableau.DotUniformRootReduction
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

/-- The signed difference in physical height at a common detuning. -/
def ruleSection {ρ : Radii} {F : Family} (p : Rule ρ F) (J : Data ρ)
    (θ : F.Param) (r L h : ℝ) : ℝ :=
  detuningSplit (p.map J θ r h) r L-detuningSplit (p.flow J r) r L

/-- Comparing two actual steps permits a fixed polynomial loss in the radius.
There is no designated coefficient, root or limiting graph in this predicate. -/
def sectionStepComparison {ρ : Radii} {F : Family} (G : Set (Data ρ)) (p : Rule ρ F)
    (W R H : ℝ) : Prop :=
  ∃ A ∈ Ioc 0 H, ∃ D > (0:ℝ), ∃ N : ℕ,
    ∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ θ : F.Param, ∀ L, |L-center J| ≤ W*r →
      ∀ h ∈ Ioc 0 (A*r^N), ∀ s ∈ Ioc 0 (A*r^N),
        |ruleSection p J θ r L h/h^2-ruleSection p J θ r L s/s^2| ≤ (D/r^N)*(h+s)

/-- A single coefficient for all positive steps up to the upper face.
Completeness is used only on a bounded set of actual lower endpoints. -/
theorem coefficient_of_step_comparison {v : ℝ → ℝ} {H D : ℝ} (Hp : 0 < H)
    (cmp : ∀ h ∈ Ioc 0 H, ∀ s ∈ Ioc 0 H, |v h-v s| ≤ D*(h+s)) :
    ∃ q, ∀ h ∈ Ioc 0 H, |v h-q| ≤ D*h := by
  let S := (fun h => v h-D*h) '' Ioc 0 H
  have ne : S.Nonempty := ⟨_,H,⟨Hp,le_rfl⟩,rfl⟩
  have upper (h : ℝ) (hh : h ∈ Ioc 0 H) : v h+D*h ∈ upperBounds S := by
    rintro _ ⟨s,hs,rfl⟩
    linarith only [(abs_le.mp (cmp s hs h hh)).2]
  refine ⟨sSup S,fun h hh => abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [csSup_le ne (upper h hh)]
  · have bdd : BddAbove S := ⟨_,upper H ⟨Hp,le_rfl⟩⟩
    have l : v h-D*h ≤ sSup S := le_csSup bdd ⟨h,hh,rfl⟩
    linarith only [l]

/-- An arbitrary polynomial threshold in the step, on the independently
admitted rectangle. The exponential is paid for only above this threshold. -/
theorem section_above_power {A κ : ℝ} (Ap : 0 < A) (kp : 0 < κ) (N : ℕ) :
    ∃ C > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) 1, ∀ h, A*r^N ≤ h →
      Real.exp (-κ/r^2) ≤ C*h^2*r^6 := by
  let n := N+3
  let D := (n.factorial:ℝ)/κ^n
  have Dp : 0 < D := by unfold D; positivity
  refine ⟨D/A^2,by positivity,?_⟩
  rintro r ⟨rp,r1⟩ h hh
  have b := DotUniformRoot.gaussian_tail_le_power (M:=0) (k:=((2*N+6:ℕ):ℤ))
    (n:=n) kp rp r1 (by unfold n; omega)
  rw [tail,neg_zero,zpow_zero,one_mul,zpow_natCast] at b
  refine b.trans ?_
  calc
    D*r^(2*N+6) = D/A^2*(A*r^N)^2*r^6 := by
      rw [pow_add, Nat.mul_comm 2 N, pow_mul]
      field_simp [Ap.ne']
    _ ≤ D/A^2*h^2*r^6 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) (by positivity))
      (by positivity)

set_option maxHeartbeats 700000 in
/-- Evaluate at `s = A*r^(N+6)`. Here both the cubic error divided by
the square of the step and the Gaussian error divided by that square
are bounded by a constant times `r^6`. Below this scale compare with
the same coefficient. This keeps both upper faces independent. -/
theorem remove_independent_section_tail {A H P Q κ D : ℝ} {N : ℕ}
    (hA : A ∈ Ioc 0 H) (Pp : 0 < P) (Qp : 0 < Q) (kp : 0 < κ) (Dp : 0 < D) :
    ∃ C > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) 1, ∀ v : ℝ → ℝ,
      (∀ h ∈ Ioc 0 H, |v h| ≤ P*h^2*r^6+Q*Real.exp (-κ/r^2)) →
      (∀ h ∈ Ioc 0 (A*r^N), ∀ s ∈ Ioc 0 (A*r^N), |v h/h^2-v s/s^2| ≤ (D/r^N)*(h+s)) →
      (∀ h ∈ Ioc 0 H, |v h| ≤ C*h^2*r^6) ∧
      ∃ q, |q| ≤ C*r^6 ∧ ∀ h ∈ Ioc 0 (A*r^N), |v h-q*h^2| ≤ (D/r^N)*h^3 := by
  obtain ⟨B,Bp,gauss⟩ := section_above_power hA.1 kp (N+6)
  have Ap := hA.1
  let J := P+Q*B
  have Jp : 0 < J := by unfold J; positivity
  refine ⟨J+2*D*A,by positivity,?_⟩
  intro r hr v raw cmp
  have rp := hr.1
  let s := A*r^(N+6)
  have sp : 0 < s := by unfold s; positivity
  have sm : s ≤ A*r^N := by
    unfold s
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ rp.le hr.2)) Ap.le
  have face : A*r^N ≤ H := (mul_le_of_le_one_right Ap.le (pow_le_one₀ rp.le hr.2)).trans hA.2
  have high (h : ℝ) (hh : h ∈ Ioc 0 H) (lb : s ≤ h) : |v h/h^2| ≤ J*r^6 := by
    rw [abs_div,abs_of_nonneg (sq_nonneg h),div_le_iff₀ (sq_pos_of_pos hh.1)]
    exact (raw h hh).trans ((add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (gauss r hr h lb) Qp.le)).trans_eq (by unfold J; ring))
  obtain ⟨q,limit⟩ := coefficient_of_step_comparison (show 0 < A*r^N by positivity) cmp
  have cost : D/r^N*s = D*A*r^6 := by unfold s; rw [pow_add]; field_simp [rp.ne']
  have qbound : |q| ≤ (J+D*A)*r^6 := by
    have z := limit s ⟨sp,sm⟩
    rw [abs_sub_comm,cost] at z
    have t := abs_sub_le q (v s/s^2) 0
    rw [sub_zero,sub_zero] at t
    linarith only [z,t,high s ⟨sp,sm.trans face⟩ le_rfl]
  have extra : 0 ≤ D*A*r^6 := by positivity
  refine ⟨?_,q,by linarith only [qbound,extra],?_⟩
  · intro h hh
    have b : |v h/h^2| ≤ (J+2*D*A)*r^6 := by
      rcases le_total s h with lb|ub
      · linarith only [high h hh lb,extra]
      have l := (limit h ⟨hh.1,ub.trans sm⟩).trans
        ((mul_le_mul_of_nonneg_left ub (by positivity : 0 ≤ D/r^N)).trans_eq cost)
      have t := abs_sub_le (v h/h^2) q 0
      rw [sub_zero,sub_zero] at t
      linarith only [l,qbound,t]
    rw [abs_div,abs_of_nonneg (sq_nonneg h),div_le_iff₀ (sq_pos_of_pos hh.1)] at b
    exact b.trans_eq (by ring)
  intro h hh
  have b := mul_le_mul_of_nonneg_right (limit h hh) (sq_nonneg h)
  rw [show v h-q*h^2=(v h/h^2-q)*h^2 by rw [sub_mul,div_mul_cancel₀ _ (sq_pos_of_pos hh.1).ne'],
    abs_mul,abs_of_nonneg (sq_nonneg h)]
  exact b.trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
