module
public import RKPilot.GeneralTableau.DotMatchedCollarSecant
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open MatchedCollar AdmissionJets
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {γ M h L r B D : ℝ} {σ : Plane → Plane} {S W : Plane → ℝ} {P : CollarStep}

def trialResidual (P : CollarStep) (W : Plane → ℝ) (z : Plane) := trialNormal P W z (W z)

/-- Source estimates on the trial graph, the inverse base of the true graph,
and the vertical derivative on the segment between those two graphs.
No uniform bound on the corrected graph difference occurs here. -/
structure TrialStep (γ M h L r : ℝ) (P : CollarStep) (σ : Plane → Plane) (S W : Plane → ℝ) :
    Prop where
  l0 : 0 ≤ L
  l2 : L ≤ 2
  regular : ContDiff ℝ 4 σ
  base : ∀ x, ‖fderiv ℝ σ x‖ ≤ L
  higher : ∀ x k, 2 ≤ k → k ≤ 4 → ‖iteratedFDeriv ℝ k σ x‖ ≤ M*h
  finite : ∃ D, boundedJointJet 4 D S ∧ boundedJointJet 4 D W
  fixed : ∀ z, P (σ z,S (σ z)) = (z,S z)
  diff : ∀ z, ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ (trialNormal P W z) (W z+t*(S z-W z))
  sample : ContDiff ℝ 4 (verticalSample P W S).uncurry
  gap : ∀ z, ∀ t ∈ Icc (0:ℝ) 1, ∀ n : ℕ, n ≤ 4 →
    |verticalSample P W S z t| *L^n ≤ 1-γ*h
  change : ∀ z, ∀ t ∈ Icc (0:ℝ) 1, ∀ n : ℕ, 1 ≤ n → n ≤ 4 →
    ‖iteratedFDeriv ℝ n (fun x => verticalSample P W S x t) z‖ ≤ M*h
  residual : boundedJointJet 4 (M*h^4*r^2) (trialResidual P W)

theorem scale_joint {n : ℕ} {f : Plane → ℝ} (jet : boundedJointJet n B f) (a : ℝ) :
    boundedJointJet n (|a| * B) (fun x => a*f x) := by
  refine ⟨contDiff_const.mul jet.1,?_⟩
  intro x k hk
  change ‖iteratedFDeriv ℝ k (fun x => a • f x) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (jet.1.contDiffAt.of_le (by exact_mod_cast hk)),norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (jet.2 x k hk) (abs_nonneg _)

theorem sub_joint {n : ℕ} {f g : Plane → ℝ} (a : boundedJointJet n B f) (b : boundedJointJet n D g) :
    boundedJointJet n (B+D) (f-g) := by
  refine ⟨a.1.sub b.1,?_⟩
  intro x k hk
  have le : (k:ℕ∞ω) ≤ (n:ℕ∞ω) := by exact_mod_cast hk
  rw [iteratedFDeriv_sub_apply (a.1.contDiffAt.of_le le) (b.1.contDiffAt.of_le le)]
  exact (norm_sub_le ..).trans (add_le_add (a.2 x k hk) (b.2 x k hk))

theorem TrialStep.equation (c : TrialStep γ M h L r P σ S W)
    (rp : 0 < r) (hp : 0 < h) (h1 : h ≤ 1) :
    let d := fun z => (h^3*r^2)⁻¹*(S z-W z)
    let R := fun z => (h^3*r^2)⁻¹*trialResidual P W z
    CollarEquation γ M h L σ (collarAverage (verticalSample P W S)) d R := by
  obtain ⟨reg,gap,change⟩ := average_bounds c.sample c.l0 c.gap c.change
  obtain ⟨D,s,w⟩ := c.finite
  have res := scale_joint c.residual (h^3*r^2)⁻¹
  rw [abs_of_pos (by positivity : 0 < (h^3*r^2)⁻¹),
    show (h^3*r^2)⁻¹*(M*h^4*r^2)=M*h by field_simp] at res
  refine ⟨hp,h1,c.l0,c.l2,c.regular,c.base,c.higher,reg,gap,change,res,
    ⟨_,scale_joint (sub_joint s w) (h^3*r^2)⁻¹⟩,?_⟩
  funext z
  have eq := trial_secant c.sample c.diff (σ z)
  have fixed : trialNormal P W (σ z) (S (σ z))=S z-W z := by rw [trialNormal,c.fixed]
  rw [fixed] at eq
  dsimp only [Function.comp_apply,Pi.add_apply,Pi.mul_apply,trialResidual]
  linear_combination (h^3*r^2)⁻¹*eq

/-- Uniform C⁴ control in divided height. It retains both powers of r
through the inverse normal step. -/
theorem trial_error_uniform {γ M : ℝ} (gp : 0 < γ) (m : 0 ≤ M) :
    ∃ C > (0:ℝ), ∀ {h L r P σ S W}, TrialStep γ M h L r P σ S W →
      0 < r → 0 < h → h ≤ 1 → boundedJointJet 4 (C*h^3*r^2) (S-W) := by
  obtain ⟨C,cp,bound⟩ := collar_equation_uniform gp m 4 le_rfl
  refine ⟨C,cp,?_⟩
  intro h L r P σ S W tr rp hp h1
  have e := tr.equation rp hp h1
  let d := fun z => (h^3*r^2)⁻¹*(S z-W z)
  have b : boundedJointJet 4 C d := ⟨e.finite.choose_spec.1,
    fun x k hk => (bound e x k (by omega)).1⟩
  have j := scale_joint b (h^3*r^2)
  have eq : (fun x => h^3*r^2*d x) = S-W := by
    funext x
    unfold d
    rw [mul_inv_cancel_left₀ (by positivity : h^3*r^2 ≠ 0)]; rfl
  rw [eq,abs_of_pos (by positivity : 0 < h^3*r^2),show h^3*r^2*C=C*h^3*r^2 by ring] at j
  exact j

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
