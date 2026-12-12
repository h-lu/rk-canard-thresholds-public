module
public import RKPilot.GeneralTableau.DotMatchedStripComposition
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open CommonCompletion MatchedCollar AdmissionJets Filter GraphTangent OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ν h A κ C ℓ Q B : ℝ} {U : Uniform}
  {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ}
  {S : Plane → ℝ} {e : Plane ≃ₜ Plane}

theorem StripMap.increment_four (c : StripMap U E P ν h A κ C)
    (jets : stripHigher (fun s => E s.2 s.1) (fun s => P s.1 s.2) A ν h Q 7)
    (cp : 0 ≤ C) (qp : 0 ≤ Q) (hp : 0 < h) (v : ν ∈ Icc 0 1)
    {p : Plane × ℝ} (hv : |p.2| ≤ A) :
    positiveFour (fun s : Plane × ℝ => E s.2 s.1-s.1) p ((2*C+Q)*h) := by
  intro k kp k4
  have v0 := v.1
  have kh : C*h*ν ≤ C*h := mul_le_of_le_one_right (by positivity) v.2
  by_cases one : k = 1
  · subst k
    rw [norm_iteratedFDeriv_one]
    apply norm_fderiv_le_of_lip' ℝ (by positivity)
    apply Eventually.of_forall
    intro t
    have a := c.blocks.height t.1 t.2 p.2
    have b := c.blocks.base p.2 t.1 p.1
    apply (norm_sub_le_norm_sub_add_norm_sub _ (E p.2 t.1-t.1) _).trans
    rw [sub_sub_sub_cancel_right]
    have j : C*h*ν*|t.2-p.2| ≤ C*h*‖t-p‖ :=
      mul_le_mul kh (norm_snd_le (t-p)) (abs_nonneg _) (by positivity)
    have i : C*h*ν*‖t.1-p.1‖ ≤ C*h*‖t-p‖ :=
      mul_le_mul kh (norm_fst_le (t-p)) (norm_nonneg _) (by positivity)
    exact (add_le_add (a.trans j) (b.trans i)).trans
      (by linarith only [mul_nonneg (mul_nonneg qp hp.le) (norm_nonneg (t-p))])
  let pr := ContinuousLinearMap.fst ℝ Plane ℝ
  change ‖iteratedFDeriv ℝ k ((fun s : Plane × ℝ => E s.2 s.1) - (pr : Plane × ℝ → Plane)) p‖ ≤ _
  have ord : (↑k : ℕ∞ω) ≤ 7 := by exact_mod_cast (show k ≤ 7 by omega)
  rw [iteratedFDeriv_sub_apply (c.reg.fst.contDiffAt.of_le ord) pr.contDiff.contDiffAt,
    linear_high_zero _ _ (by omega : 1 < k),sub_zero]
  exact (jets p.1 p.2 hv k (by omega) (by omega)).1.trans
    ((mul_le_of_le_one_right (mul_nonneg qp hp.le) v.2).trans
      (by linarith only [mul_nonneg cp hp.le]))

/-- The inverse of a base with bounded displacement derivatives of
positive order has higher derivatives of size O(h). The top inverse
jet appears linearly with the Lipschitz loss of the base increment. -/
theorem inverse_four_uniform {M : ℝ} (mp : 0 ≤ M) (j : ℕ) (j4 : j ≤ 4) :
    ∃ D ≥ (2:ℝ), ∀ (e : Plane ≃ₜ Plane) (h : ℝ), 0 < h → h ≤ 1 →
      ContDiff ℝ 4 (e : Plane → Plane) → ContDiff ℝ 4 (e.symm : Plane → Plane) →
      (∀ y, ‖fderiv ℝ (e.symm : Plane → Plane) y‖ ≤ 2) →
      (∀ x, ‖fderiv ℝ (fun z => e z-z) x‖ ≤ 1/2) →
      (∀ x, positiveFour (fun z => e z-z) x (M*h)) →
      ∀ y k, 2 ≤ k → k ≤ j → ‖iteratedFDeriv ℝ k (e.symm : Plane → Plane) y‖ ≤ D*h := by
  induction j with
  | zero => exact ⟨2,le_rfl,fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by omega⟩
  | succ j ih =>
    obtain ⟨D,d2,prev⟩ := ih (by omega)
    have d1 : 1 ≤ D := by linarith only [d2]
    let F := (Fintype.card (OrderedFinpartition (j+1)) : ℝ)*M*D^(j+1)
    refine ⟨max D (2*F),d2.trans (le_max_left ..),?_⟩
    intro e h hp h1 reg inv base half inc y k k2 kj
    have old := prev e h hp h1 reg inv base half inc y
    by_cases small : k ≤ j
    · exact (old k k2 small).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp.le)
    have eq : k=j+1 := by omega
    subst k
    let I := fun z => e z-z
    let σ := (e.symm : Plane → Plane)
    have ord : (↑(j+1) : ℕ∞ω) ≤ 4 := by exact_mod_cast j4
    have aux (i : ℕ) (ip : 1 ≤ i) (ij : i < j+1) : ‖iteratedFDeriv ℝ i σ y‖ ≤ D := by
      by_cases i1 : i=1
      · subst i
        rw [norm_iteratedFDeriv_one]
        exact (base y).trans d2
      exact (old i (by omega) (by omega)).trans (mul_le_of_le_one_right (by linarith only [d2]) h1)
    have tail := composition_tail (g:=I) k2 (inv.contDiffAt.of_le ord)
      ((reg.sub contDiff_id).contDiffAt.of_le ord) (mul_nonneg mp hp.le) d1
      (fun i i2 ij => inc _ i (by omega) (by omega)) aux
    let J := iteratedFDeriv ℝ (j+1) σ y
    let L := fderiv ℝ I (σ y)
    have iden : I ∘ σ = id-σ := funext fun z => by simp [I,σ]
    rw [iden,iteratedFDeriv_sub_apply contDiffAt_id (inv.contDiffAt.of_le ord),
      show (id : Plane → Plane) = ContinuousLinearMap.id ℝ Plane from rfl,
      linear_high_zero _ _ k2,zero_sub] at tail
    have a : ‖-J-L.compContinuousMultilinearMap J‖ ≤ F*h := tail.trans_eq (by dsimp [F]; ring)
    have b : ‖L.compContinuousMultilinearMap J‖ ≤ 1/2*‖J‖ :=
      (ContinuousLinearMap.norm_compContinuousMultilinearMap_le ..).trans
        (mul_le_mul_of_nonneg_right (half _) (norm_nonneg _))
    have z := norm_le_norm_sub_add (-J) (L.compContinuousMultilinearMap J)
    rw [norm_neg] at z
    exact (show ‖J‖ ≤ 2*F*h by linarith only [a,b,z]).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hp.le)

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
