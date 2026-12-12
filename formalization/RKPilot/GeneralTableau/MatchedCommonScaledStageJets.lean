module
public import RKPilot.GeneralTableau.MatchedCommonAmbientReference
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.BaseStage

/-! Uniform first state jets of the *actual* simultaneous scaled
stage selector, retaining its equations on a neighborhood rather
than just a value or a formal variation. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

set_option maxHeartbeats 1200000 in
theorem scaled_stage_selector_first_jet {n : ℕ} {T : Table n} {ν τ P K Bt : ℝ}
    (_P1 : 1≤P) (K1 : 1≤K) (Bt1 : 1≤Bt) (small : |τ| *Bt*K≤1/4)
    (row : A06.RowBound T.1 Bt) (_weight : ∑ i, |T.2.1 i|≤Bt)
    (bound : ∀ p : State, ‖p‖≤P+1 → ∀ u : Plane, ‖u‖≤1 → ‖scaledStageRate ν p u‖≤K)
    (lip : ∀ p q : State, ‖p‖≤P+1 → ‖q‖≤P+1 → ∀ u v : Plane, ‖u‖≤1 → ‖v‖≤1 →
      ‖scaledStageRate ν p u-scaledStageRate ν q v‖≤K*max ‖p-q‖ ‖u-v‖)
    (reg : ContDiff ℝ ω (fun a : State×Plane=>scaledStageRate ν a.1 a.2)) :
    let S := fun p=>boxStages T (scaledStageRate ν p) 1 τ 0
    ∀ p : State, ‖p‖≤P →
      (∀ᶠ q in 𝓝 p, Stages T.1 (scaledStageRate ν q) τ 0 (S q)) ∧
      FiniteJetBound 1 (2*|τ| *Bt*K) S p := by
  have K0 := zero_le_one.trans K1
  have Bt0 := zero_le_one.trans Bt1
  let S := fun p => boxStages T (scaledStageRate ν p) 1 τ 0
  dsimp only
  have stages (p : State) (hp : ‖p‖≤P+1) :
      ‖S p‖<1 ∧ Stages T.1 (scaledStageRate ν p) τ 0 (S p) := by
    obtain ⟨s⟩ := stage_path T (scaledStageRate ν p) (d:=1) (H:=|τ|) (by norm_num) (abs_nonneg _)
      Bt1 K1 row (small.trans (by norm_num)) (by simpa using small)
      (bound p hp) (fun u v hu hv=>by
        have e := lip p p hp hp u v hu hv
        simpa using e) 0 (by norm_num)
    have e := boxStages_path s (le_rfl : |τ|≤|τ|)
    rw [show S p=s.stages τ from e]
    exact ⟨s.inside _ le_rfl,s.rows _ le_rfl⟩
  have Sreg (p : State) (hp : ‖p‖≤P) : ContDiffAt ℝ ω S p := by
    have near : ∀ᶠ q in 𝓝 p, ‖q‖≤P+1 :=
      (continuous_norm.continuousAt.eventually_lt continuousAt_const (show ‖p‖<P+1 by linarith)).mono fun _ h=>h.le
    obtain ⟨inside,rows⟩ := stages p (by linarith)
    have h := parameter_stage_germ (T:=T) (V:=fun a : State×Plane=>scaledStageRate ν a.1 a.2) (q:=fun _=>0)
      inside rows contDiffAt_const (fun _=>reg.contDiffAt) K0 row (small.trans (by norm_num))
      (near.mono fun q hq u v hu hv=>by simpa using lip q q hq hq u v hu hv)
    exact h.1
  have Sl (p q : State) (hp : ‖p‖≤P+1) (hq : ‖q‖≤P+1) :
      ‖S p-S q‖≤2*|τ| *Bt*K*‖p-q‖ := by
    let e := ‖S p-S q‖
    have tr (i : Fin n) :
        ‖scaledStageRate ν p (S p i)-scaledStageRate ν q (S q i)‖≤K*(‖p-q‖+e) := by
      have b := lip p q hp hq _ _ ((norm_le_pi_norm _ i).trans (stages p hp).1.le)
        ((norm_le_pi_norm _ i).trans (stages q hq).1.le)
      refine b.trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) K0)
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact (norm_le_pi_norm (S p-S q) i).trans (le_add_of_nonneg_left (norm_nonneg _))
    have d : e≤|τ| *Bt*K*(‖p-q‖+e) := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      change ‖S p i-S q i‖≤_
      rw [(stages p hp).2 i,(stages q hq).2 i,zero_add,zero_add,←smul_sub,norm_smul,Real.norm_eq_abs,
        ←Finset.sum_sub_distrib]
      simp_rw [←smul_sub]
      exact (mul_le_mul_of_nonneg_left
        (weighted_sum _ _ (row i) (by positivity : 0≤K*(‖p-q‖+e)) tr) (abs_nonneg _)).trans_eq (by ring)
    nlinarith only [d,mul_le_mul_of_nonneg_right (small.trans (by norm_num : (1:ℝ)/4≤1/2)) (norm_nonneg (S p-S q))]
  intro p hp
  have near : ∀ᶠ q in 𝓝 p, ‖q‖≤P+1 :=
    (continuous_norm.continuousAt.eventually_lt continuousAt_const (show ‖p‖<P+1 by linarith)).mono fun _ h=>h.le
  have rowlaw : ∀ᶠ q in 𝓝 p, Stages T.1 (scaledStageRate ν q) τ 0 (S q) :=
    near.mono fun q hq=>(stages q hq).2
  have val : ‖S p‖≤|τ| *Bt*K := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [(stages p (by linarith)).2 i,zero_add,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (weighted_sum _ _ (row i) K0
      (fun j=>bound p (by linarith) _ ((norm_le_pi_norm _ j).trans (stages p (by linarith)).1.le))) (abs_nonneg τ)).trans_eq (by ring)
  let C : NNReal := ⟨2*|τ| *Bt*K,by positivity⟩
  have nh : closedBall (0:State) (P+1)∈𝓝 p := by
    have h : p∈ball (0:State) (P+1) := by rw [mem_ball,dist_zero_right]; linarith
    exact mem_of_superset (isOpen_ball.mem_nhds h) ball_subset_closedBall
  have l : LipschitzOnWith C S (closedBall 0 (P+1)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact Sl x y (by simpa using hx) (by simpa using hy)
  have fd := norm_fderiv_le_of_lipschitzOn ℝ nh l
  refine ⟨rowlaw,⟨(Sreg p hp).of_le (by decide),?_⟩⟩
  intro k hk
  rcases k with _|k
  · rw [norm_iteratedFDeriv_zero]
    exact val.trans (by
      have e : 0≤|τ| *Bt*K := by positivity
      linarith only [e])
  · have k0 : k=0 := by omega
    subst k
    rw [norm_iteratedFDeriv_one]
    exact fd

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
