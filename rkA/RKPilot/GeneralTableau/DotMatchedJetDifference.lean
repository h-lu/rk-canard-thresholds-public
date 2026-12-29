module
public import RKPilot.GeneralTableau.DotMatchedJetFamilies
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical AdmissionJets MatchedCollar EnhancedFlow
open scoped ContDiff Topology
noncomputable section


variable {I E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : I → E} {f g : I → E → Y} {m : ℕ} {C : ℝ}

theorem FamilyJet.derivative (a : FamilyJet (m+1) x f) :
    FamilyJet m x (fun i => fderiv ℝ (f i)) := by
  obtain ⟨_,_,a⟩ := a
  exact family_jet (fun i => (a i).fderiv_jet)

theorem FamilyJet.eval [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]
    {u : I → E → (Y →L[ℝ] Z)} (a : FamilyJet m x u) (b : FamilyJet m x f) :
    FamilyJet m x (fun i q => u i q (f i q)) := by
  obtain ⟨_,_,a⟩ := a
  obtain ⟨_,_,b⟩ := b
  exact family_jet (fun i => (a i).clm_apply (b i))

theorem FamilyJet.germ (a : FamilyJet m x f) (id : ∀ i, f i =ᶠ[𝓝 (x i)] g i) :
    FamilyJet m x g := by
  obtain ⟨C,c,a⟩ := a
  exact ⟨C,c,fun i => (a i).congr_eventuallyEq (id i)⟩

theorem FamilyJet.reciprocal {f : I → E → ℝ} (a : FamilyJet m x f) {b : ℝ}
    (bp : 0<b) (lo : ∀ i, b ≤ |f i (x i)|) :
    FamilyJet m x (fun i y => (f i y)⁻¹) := by
  obtain ⟨C,c,j⟩ := a
  have kc := (isCompact_closedBall (0:ℝ) C).inter_right
    (isClosed_le continuous_const continuous_abs : IsClosed {u : ℝ | b ≤ |u|})
  obtain ⟨K,k1,r⟩ := compact_finite_jet_bound kc (f:=fun u : ℝ => u⁻¹)
    (fun u hu => contDiffAt_id.inv (abs_pos.mp (bp.trans_le hu.2))) m
  exact family_jet (fun i => (r _ ⟨mem_closedBall_zero_iff.mpr (j i).value,lo i⟩).comp
    (f:=f i) (j i) c)

theorem FamilyJet.reindex {I' : Type} (a : FamilyJet m x f) (g : I' → I) :
    FamilyJet m (fun i => x (g i)) (fun i => f (g i)) := by
  obtain ⟨C,c,b⟩ := a
  exact ⟨C,c,fun i => b _⟩

theorem FamilyJet.parameter {f : I → E × ℝ → Y} {h : I → ℝ} (hp : ∀ i, 0<h i)
    (a : FamilyJet (m+1) (fun p : (i : I) × Icc 0 (h i) => (x p.1,p.2.1))
      (fun p => f p.1)) :
    FamilyJet m x (fun i y => (h i)⁻¹ • (f i (y,h i) - f i (y,0))) := by
  obtain ⟨C,c,a⟩ := a
  refine ⟨C,c,?_⟩
  intro i
  have r (s) (hs : s ∈ Icc 0 (h i)) : FiniteJetBound (m+1) C (f i) (x i,s) :=
    a ⟨i,s,hs⟩
  have est : FiniteJetBound m (C*h i) (fun y => f i (y,h i) - f i (y,0)) (x i) := by
    refine ⟨((finite_slice (r _ ⟨(hp i).le,le_rfl⟩)).mono (by omega : m≤m+1) le_rfl).regular.sub
      ((finite_slice (r _ ⟨le_rfl,(hp i).le⟩)).mono (by omega : m≤m+1) le_rfl).regular,?_⟩
    intro k hk
    have d (s) (hs : s ∈ Icc 0 (h i)) :=
      hasDerivAt_state_jet k ((r s hs).regular.of_le (by exact_mod_cast Nat.add_le_add_right hk 1))
    have b := (convex_Icc (0:ℝ) (h i)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (d s hs).hasDerivWithinAt)
      (fun s hs => (finite_slice (timeColumn_bound (r s hs))).bound k hk)
      ⟨le_rfl,(hp i).le⟩ ⟨(hp i).le,le_rfl⟩
    rw [sub_zero,Real.norm_eq_abs,abs_of_pos (hp i)] at b
    rw [fun_iteratedFDeriv_sub_apply
      ((finite_slice (r _ ⟨(hp i).le,le_rfl⟩)).regular.of_le
        (by exact_mod_cast (show k ≤ m+1 by omega)))
      ((finite_slice (r _ ⟨le_rfl,(hp i).le⟩)).regular.of_le
        (by exact_mod_cast (show k ≤ m+1 by omega)))]
    exact b
  have e := est.smul (h i)⁻¹
  rw [abs_of_pos (inv_pos.mpr (hp i)),mul_left_comm,inv_mul_cancel₀ (hp i).ne',mul_one] at e
  exact e

def quadraticQuotient (f : E × ℝ → Y) (h : ℝ) (y : E) :=
  (h^2)⁻¹ • (f (y,h)-f (y,0)-h • timeColumn f (y,0))

theorem FamilyJet.quadratic {f : I → E × ℝ → Y} {h : I → ℝ} (hp : ∀ i, 0<h i)
    (a : FamilyJet (m+2) (fun p : (i : I) × Icc 0 (h i) => (x p.1,p.2.1))
      (fun p => f p.1)) :
    FamilyJet m x (fun i => quadraticQuotient (f i) (h i)) := by
  obtain ⟨C,c,a⟩ := a
  refine ⟨C,c,?_⟩
  intro i
  have r (s) (hs : s ∈ Icc 0 (h i)) : FiniteJetBound (m+2) C (f i) (x i,s) :=
    a ⟨i,s,hs⟩
  have z : (0:ℝ) ∈ Icc 0 (h i) := ⟨le_rfl,(hp i).le⟩
  have top : h i ∈ Icc 0 (h i) := ⟨(hp i).le,le_rfl⟩
  have u := (finite_slice (r _ top)).mono (by omega : m≤m+2) le_rfl
  have v := (finite_slice (r _ z)).mono (by omega : m≤m+2) le_rfl
  have w := (finite_slice (timeColumn_bound (r _ z))).mono (by omega : m≤m+1) le_rfl
  have est : FiniteJetBound m (C*(h i)^2)
      (fun y => f i (y,h i) - f i (y,0) - h i • timeColumn (f i) (y,0)) (x i) := by
    refine ⟨((u.sub v).sub (w.smul (h i))).regular,?_⟩
    intro k hk
    let g := fun t => iteratedFDeriv ℝ k (fun y => f i (y,t)) (x i)
    let d := fun t => iteratedFDeriv ℝ k (fun y => timeColumn (f i) (y,t)) (x i)
    have der (s) (hs : s ∈ Icc 0 (h i)) : HasDerivAt (fun t => g t-t • d 0) (d s-d 0) s := by
      have e : HasDerivAt g (d s) s := hasDerivAt_state_jet k
        ((r s hs).regular.of_le (by exact_mod_cast (show k+1≤m+2 by omega)))
      simpa only [one_smul,Pi.sub_def] using e.sub ((hasDerivAt_id' s).smul_const (d 0))
    have bound (s) (hs : s ∈ Icc 0 (h i)) : ‖d s-d 0‖ ≤ C*h i := by
      have e (t) (ht : t ∈ Icc 0 (h i)) := hasDerivAt_state_jet k
        ((timeColumn_bound (r t ht)).regular.of_le (by exact_mod_cast Nat.add_le_add_right hk 1))
      have b := (convex_Icc (0:ℝ) (h i)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht => (e t ht).hasDerivWithinAt)
        (fun t ht => (finite_slice (timeColumn_bound (timeColumn_bound (r t ht)))).bound k hk) z hs
      rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hs.1] at b
      exact b.trans (mul_le_mul_of_nonneg_left hs.2 (zero_le_one.trans c))
    have b := (convex_Icc (0:ℝ) (h i)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (der t ht).hasDerivWithinAt) bound z top
    rw [sub_zero,Real.norm_eq_abs,abs_of_pos (hp i),zero_smul,sub_zero,sub_right_comm,mul_assoc,← sq] at b
    have j : (k:ℕ∞ω) ≤ m := by exact_mod_cast hk
    rw [fun_iteratedFDeriv_sub_apply ((u.sub v).regular.of_le j) ((w.smul (h i)).regular.of_le j),
      fun_iteratedFDeriv_sub_apply (u.regular.of_le j) (v.regular.of_le j),
      iteratedFDeriv_const_smul_apply' (w.regular.of_le j)]
    exact b
  have e := est.smul ((h i)^2)⁻¹
  have p := sq_pos_of_pos (hp i)
  rw [abs_of_pos (inv_pos.mpr p),mul_left_comm,inv_mul_cancel₀ p.ne',mul_one] at e
  exact e

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
