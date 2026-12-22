module
public import RKPilot.GeneralTableau.DotMatchedJetTaylor
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical AdmissionJets MatchedCollar EnhancedFlow
open scoped ContDiff Topology
noncomputable section


/-- Uniform finite jets indexed by a family of evaluation points. -/
def FamilyJet {I E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : ℕ) (x : I → E) (f : I → E → Y) : Prop :=
  ∃ C ≥ (1:ℝ), ∀ i, FiniteJetBound m C (f i) (x i)

variable {I E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : I → E} {f g : I → E → Y} {m k : ℕ} {C : ℝ}

theorem family_jet (a : ∀ i, FiniteJetBound m C (f i) (x i)) : FamilyJet m x f :=
  ⟨max 1 C,le_max_left ..,fun i => (a i).mono le_rfl (le_max_right ..)⟩

theorem FamilyJet.lower (j : FamilyJet m x f) (le : k≤m) : FamilyJet k x f := by
  obtain ⟨C,c,r⟩ := j
  exact ⟨C,c,fun i => (r i).mono le le_rfl⟩

theorem FamilyJet.add (a : FamilyJet m x f) (b : FamilyJet m x g) :
    FamilyJet m x (fun i t => f i t + g i t) := by
  obtain ⟨_,_,a⟩ := a
  obtain ⟨_,_,b⟩ := b
  exact family_jet (fun i => (a i).add (b i))

theorem FamilyJet.sub (a : FamilyJet m x f) (b : FamilyJet m x g) :
    FamilyJet m x (fun i t => f i t - g i t) := by
  obtain ⟨_,_,a⟩ := a
  obtain ⟨_,_,b⟩ := b
  exact family_jet (fun i => (a i).sub (b i))

theorem FamilyJet.mul {f g : I → E → ℝ} (a : FamilyJet m x f) (b : FamilyJet m x g) :
    FamilyJet m x (fun i t => f i t * g i t) := by
  obtain ⟨_,_,a⟩ := a
  obtain ⟨_,_,b⟩ := b
  exact family_jet (fun i => (a i).mul (b i))

theorem FamilyJet.prod {g : I → E → Z} (a : FamilyJet m x f) (b : FamilyJet m x g) :
    FamilyJet m x (fun i t => (f i t,g i t)) := by
  obtain ⟨_,_,a⟩ := a
  obtain ⟨_,_,b⟩ := b
  exact family_jet (fun i => ((a i).mono le_rfl (le_max_left ..)).prodMk
    ((b i).mono le_rfl (le_max_right ..)))

theorem FamilyJet.lin (j : FamilyJet m x f) (L : Y →L[ℝ] Z) :
    FamilyJet m x (fun i t => L (f i t)) := by
  obtain ⟨_,_,a⟩ := j
  exact family_jet (fun i => (a i).clm_comp_left L le_rfl (norm_nonneg _))

theorem FamilyJet.fst {f : I → E → Y × Z} (j : FamilyJet m x f) :
    FamilyJet m x (fun i t => (f i t).1) := j.lin (ContinuousLinearMap.fst ℝ Y Z)

theorem FamilyJet.snd {f : I → E → Y × Z} (j : FamilyJet m x f) :
    FamilyJet m x (fun i t => (f i t).2) := j.lin (ContinuousLinearMap.snd ℝ Y Z)

theorem FamilyJet.of_bound (x : I → E) (m : ℕ) {y : I → Y} (b : ∀ i, ‖y i‖≤C) :
    FamilyJet m x (fun i _ => y i) := family_jet (fun i => FiniteJetBound.const _ (b i) m _)

theorem FamilyJet.fixed (x : I → E) (m : ℕ) (y : Y) :
    FamilyJet m x (fun _ _ => y) := FamilyJet.of_bound x m (fun _ => le_refl ‖y‖)

theorem FamilyJet.input (x : I → E) (m : ℕ) (b : ∀ i, ‖x i‖≤C) :
    FamilyJet m x (fun _ t => t) :=
  family_jet (fun i => FiniteJetBound.linear (ContinuousLinearMap.id ℝ E)
    (le_max_left ..) ((b i).trans (le_max_right ..)) m)

theorem FamilyJet.feed (a : FamilyJet m x f) (g : I → Y → Z)
    (b : FamilyJet m (fun i => f i (x i)) g) : FamilyJet m x (fun i t => g i (f i t)) := by
  obtain ⟨_,c,a⟩ := a
  obtain ⟨_,_,b⟩ := b
  exact family_jet (fun i => (b i).comp (a i) c)

theorem FamilyJet.on_graph (a : FamilyJet m x f) (g : I → Y → Z)
    (b : ∀ i, ContDiff ℝ (m:ℕ∞ω) (g i) ∧
      ∀ y k, k ≤ m → ‖iteratedFDeriv ℝ k (g i) y‖ ≤ C) :
    FamilyJet m x (fun i t => g i (f i t)) :=
  a.feed g (family_jet (fun i => ⟨(b i).1.contDiffAt,(b i).2 _⟩))

theorem FamilyJet.square {f : I → E → ℝ} (a : FamilyJet m x f) :
    FamilyJet m x (fun i t => (f i t)^2) := by simpa only [sq] using a.mul a

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
