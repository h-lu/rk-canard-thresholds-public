module
public import RKPilot.GeneralTableau.DotMatchedStatement
public import RKPilot.GeneralTableau.MatchedCollarResolvent
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open MatchedCollar AdmissionJets
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

/-- Inverse base σ, source multiplier a, and a source defect R.
The defect is divided by the *desired graph error*. Thus its input
size for this lemma is h, while its undivided order will be h⁴r². -/
structure CollarEquation (γ M h L : ℝ) (σ : Plane → Plane) (a d R : Plane → ℝ) : Prop where
  hp : 0 < h
  h1 : h ≤ 1
  l0 : 0 ≤ L
  l2 : L ≤ 2
  regular : ContDiff ℝ 4 σ
  base : ∀ x, ‖fderiv ℝ σ x‖ ≤ L
  higher : ∀ x k, 2 ≤ k → k ≤ 4 → ‖iteratedFDeriv ℝ k σ x‖ ≤ M*h
  coeff : ContDiff ℝ 4 a
  gap : ∀ x, ∀ k : ℕ, k ≤ 4 → |a x| *L^k ≤ 1-γ*h
  change : ∀ x k, 1 ≤ k → k ≤ 4 → ‖iteratedFDeriv ℝ k a x‖ ≤ M*h
  residual : boundedJointJet 4 (M*h) R
  finite : ∃ D, boundedJointJet 4 D d
  equation : d = (a*d+R) ∘ σ

variable {γ M h L D : ℝ} {σ : Plane → Plane} {a d R : Plane → ℝ}

theorem collar_absorb_sup {f : Plane → ℝ}
    (gp : 0 < γ) (hp : 0 < h) (q : 0 ≤ 1-γ*h)
    (bd : ∃ B, ∀ z, f z ≤ B)
    (rec : ∀ z, f z ≤ (1-γ*h)*f (σ z)+D*h) :
    ∀ z, f z ≤ D/γ := by
  have upper : BddAbove (Set.range f) := by
    obtain ⟨B,b⟩ := bd
    exact ⟨B,by rintro _ ⟨z,rfl⟩; exact b z⟩
  let S := sSup (Set.range f)
  have le (z) : f z ≤ S := le_csSup upper ⟨z,rfl⟩
  have e : S ≤ (1-γ*h)*S+D*h := by
    refine csSup_le (Set.range_nonempty f) ?_
    rintro _ ⟨z,rfl⟩
    exact (rec z).trans (add_le_add (mul_le_mul_of_nonneg_left (le _) q) le_rfl)
  intro z
  exact (le z).trans ((le_div_iff₀ gp).mpr (le_of_mul_le_mul_right (by linarith only [e]) hp))

def productCost (M B : ℝ) (j : ℕ) :=
  M+(∑ i ∈ Finset.range j, (j.choose (i+1):ℝ)*M*B)

theorem productCost_nonneg {M B : ℝ} (m : 0 ≤ M) (b : 0 ≤ B) (j : ℕ) :
    0 ≤ productCost M B j := by unfold productCost; positivity

theorem CollarEquation.product_bound (c : CollarEquation γ M h L σ a d R)
    (m : 0 ≤ M) {j : ℕ} (j4 : j ≤ 4) {B : ℝ}
    (small : ∀ x, ∀ i < j, ‖iteratedFDeriv ℝ i d x‖ ≤ B) (x : Plane) :
    ‖iteratedFDeriv ℝ j (a*d+R) x‖ ≤ |a x| *‖iteratedFDeriv ℝ j d x‖+productCost M B j*h := by
  obtain ⟨_,reg,_⟩ := c.finite
  have dr : ContDiff ℝ 4 d := reg
  have rr : ContDiff ℝ 4 R := c.residual.1
  have le : (j:ℕ∞ω) ≤ 4 := by exact_mod_cast j4
  have mul := norm_iteratedFDeriv_mul_le c.coeff dr x (n := j) le
  rw [Finset.sum_range_succ'] at mul
  simp only [Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,norm_iteratedFDeriv_zero,
    Real.norm_eq_abs] at mul
  have tail := Finset.sum_le_sum (s := Finset.range j) (fun i hi =>
    show (j.choose (i+1):ℝ)*‖iteratedFDeriv ℝ (i+1) a x‖*‖iteratedFDeriv ℝ (j-(i+1)) d x‖ ≤
      (j.choose (i+1):ℝ)*M*B*h from by
        have ij := Finset.mem_range.mp hi
        rw [show (j.choose (i+1):ℝ)*M*B*h=(j.choose (i+1):ℝ)*(M*h)*B by ring]
        have hp := c.hp
        exact mul_le_mul (mul_le_mul_of_nonneg_left (c.change x _ (by omega) (by omega)) (by positivity))
          (small x _ (by omega)) (norm_nonneg _) (by positivity))
  rw [← Finset.sum_mul] at tail
  rw [show a*d = (fun y => a y*d y) from rfl,iteratedFDeriv_add_apply ((c.coeff.mul dr).contDiffAt.of_le le) (rr.contDiffAt.of_le le)]
  refine (norm_add_le ..).trans (le_trans (add_le_add mul (c.residual.2 x j j4)) ?_)
  unfold productCost
  linarith only [tail]


def stepJetCost (M B : ℝ) (k : ℕ) :=
  2^k*productCost M B k+M*compTail k 2 M (fun _ => B)

theorem CollarEquation.step_jet (c : CollarEquation γ M h L σ a d R)
    (m : 0 ≤ M) {j : ℕ} (j4 : j ≤ 4) {B : ℝ} (bp : 0 ≤ B)
    (small : ∀ x, ∀ i < j, ‖iteratedFDeriv ℝ i d x‖ ≤ B ∧
      ‖iteratedFDeriv ℝ i (a*d+R) x‖ ≤ B) (x : Plane) :
    ‖iteratedFDeriv ℝ j d x‖ ≤
      (1-γ*h)*‖iteratedFDeriv ℝ j d (σ x)‖+stepJetCost M B j*h := by
  obtain ⟨_,reg,_⟩ := c.finite
  have dr : ContDiff ℝ 4 d := reg
  have rr : ContDiff ℝ 4 R := c.residual.1
  have fr : ContDiff ℝ 4 (a*d+R) := (c.coeff.mul dr).add rr
  have le : (j:ℕ∞ω) ≤ 4 := by exact_mod_cast j4
  have mh := mul_nonneg m c.hp.le
  have hM := mul_le_of_le_one_right m c.h1
  have sp := norm_iteratedFDeriv_comp_split j (B := fun _ => B)
    (fr.of_le le) (c.regular.of_le le) c.l0 mh (fun _ _ => bp)
    (fun y i hi => (small y i hi).2) c.base (fun y i lo hi => c.higher y i lo (hi.trans j4)) x
  have tail := compTail_mono (k := j) (B := fun _ => B) (B' := fun _ => B)
    c.l0 c.l2 mh hM (fun _ _ => bp) (fun _ _ => le_rfl)
  have block := c.product_bound m j4 (fun y i hi => (small y i hi).1) (σ x)
  have main := mul_le_mul_of_nonneg_right (c.gap (σ x) j j4)
    (norm_nonneg (iteratedFDeriv ℝ j d (σ x)))
  have top := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c.l0 c.l2 j)
    (mul_nonneg (productCost_nonneg m bp j) c.hp.le)
  rw [← c.equation] at sp
  refine sp.trans ((add_le_add (mul_le_mul_of_nonneg_left block (pow_nonneg c.l0 j))
    (mul_le_mul_of_nonneg_left tail mh)).trans ?_)
  unfold stepJetCost
  linarith only [main,top]

/-- The fourth order jet bound costs exactly one inverse step. A separate
finite bound on each graph suffices for absorption, with no uniformity
in that preliminary bound. -/
theorem collar_equation_uniform {γ M : ℝ} (gp : 0 < γ) (m : 0 ≤ M) (n : ℕ) (hn : n ≤ 4) :
    ∃ B > (0:ℝ), ∀ {h L σ a d R}, CollarEquation γ M h L σ a d R →
      ∀ x, ∀ i < n+1, ‖iteratedFDeriv ℝ i d x‖ ≤ B ∧ ‖iteratedFDeriv ℝ i (a*d+R) x‖ ≤ B := by
  suffices aux : ∀ j : ℕ, j ≤ 5 → ∃ B > (0:ℝ), ∀ {h L σ a d R},
      CollarEquation γ M h L σ a d R → ∀ x, ∀ i < j, ‖iteratedFDeriv ℝ i d x‖ ≤ B ∧
        ‖iteratedFDeriv ℝ i (a*d+R) x‖ ≤ B from aux (n+1) (by omega)
  intro j hj
  induction j with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro h L σ a d R c x i hi
    omega
  | succ j ih =>
    have le : j ≤ 4 := by omega
    obtain ⟨B,bp,old⟩ := ih (by omega)
    let X := stepJetCost M B j/γ
    let Z := max B (X+productCost M B j)
    have b0 := productCost_nonneg m bp.le j
    refine ⟨Z,lt_of_lt_of_le bp (le_max_left ..),?_⟩
    intro h L σ a d R c x i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
    · exact ⟨(old c x i lt).1.trans (le_max_left ..),(old c x i lt).2.trans (le_max_left ..)⟩
    subst i
    have coeff (z) : |a z| ≤ 1-γ*h := by simpa using c.gap z 0 (by decide)
    obtain ⟨W,_,b⟩ := c.finite
    have bound : ‖iteratedFDeriv ℝ j d x‖ ≤ X := collar_absorb_sup gp c.hp
      ((abs_nonneg _).trans (coeff x)) ⟨W,fun z => b z j le⟩ (c.step_jet m le bp.le (old c)) x
    have top : |a x| *‖iteratedFDeriv ℝ j d x‖ ≤ X :=
      (mul_le_of_le_one_left (norm_nonneg _) ((coeff x).trans (sub_le_self _ (mul_pos gp c.hp).le))).trans bound
    exact ⟨bound.trans ((le_add_of_nonneg_right b0).trans (le_max_right ..)),
      (c.product_bound m le (fun y i lt => (old c y i lt).1) x).trans
        ((add_le_add top (mul_le_of_le_one_right b0 c.h1)).trans (le_max_right ..))⟩


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
