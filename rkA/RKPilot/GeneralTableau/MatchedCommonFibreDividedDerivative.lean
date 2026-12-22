module
public import RKPilot.GeneralTableau.MatchedCommonFibreStageDerivative
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap

/-! Transfer the second state jet of the actual affine increment
to the retained divided chart, retaining h in its derivative
variation. The quadratic height term is a product of increments. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

theorem scaled_stage_output_second_jet {n : ℕ} {T : Table n} {ν τ P K Bt : ℝ}
    (P1 : 1≤P) (K1 : 1≤K) (Bt1 : 1≤Bt) (small : |τ| *Bt*K≤1/4)
    (row : A06.RowBound T.1 Bt) (wt : ∑ i, |T.2.1 i|≤Bt)
    (bound : ∀ p : State, ‖p‖≤P+1 → ∀ u : Plane, ‖u‖≤1 → ‖scaledStageRate ν p u‖≤K)
    (lip : ∀ p q : State, ‖p‖≤P+1 → ‖q‖≤P+1 → ∀ u v : Plane, ‖u‖≤1 → ‖v‖≤1 →
      ‖scaledStageRate ν p u-scaledStageRate ν q v‖≤K*max ‖p-q‖ ‖u-v‖)
    (reg : ContDiff ℝ ω (fun a : State×Plane=>scaledStageRate ν a.1 a.2))
    (fd : ∀ p : State, ‖p‖≤P+1 → ∀ u : Plane, ‖u‖≤1 →
      ‖fderiv ℝ (fun a : State×Plane=>scaledStageRate ν a.1 a.2) (p,u)‖≤K)
    (fdlip : ∀ p q : State, ‖p‖≤P+1 → ‖q‖≤P+1 → ∀ u v : Plane, ‖u‖≤1 → ‖v‖≤1 →
      ‖fderiv ℝ (fun a : State×Plane=>scaledStageRate ν a.1 a.2) (p,u)-
        fderiv ℝ (fun a : State×Plane=>scaledStageRate ν a.1 a.2) (q,v)‖≤K*max ‖p-q‖ ‖u-v‖) :
    ∀ p : State, ‖p‖<P → FiniteJetBound 2 (2*|τ| *Bt*K) (scaledStageOutput T ν τ) p := by
  let U := scaledStageOutput T ν τ
  let J := 2*|τ| *Bt*K
  have J0 : 0≤J := by positivity
  have dl := scaled_stage_output_derivative_lip P1 K1 Bt1 small row wt bound lip reg fd fdlip
  have hl : LipschitzOnWith ⟨J,J0⟩ (fderiv ℝ U) (closedBall 0 P) :=
    LipschitzOnWith.of_dist_le_mul fun p hp q hq=>by
      rw [dist_eq_norm,dist_eq_norm]
      exact dl p q (by simpa using hp) (by simpa using hq)
  intro p hp
  obtain ⟨r,b,d⟩ := scaled_stage_output_regular P1 K1 Bt1 small row wt bound lip reg p hp.le
  have nh : closedBall (0:State) P∈𝓝 p :=
    mem_of_superset (isOpen_ball.mem_nhds (show p∈ball 0 P by simpa using hp)) ball_subset_closedBall
  refine ⟨r.of_le (by decide),fun k hk=>?_⟩
  interval_cases k
  · rw [norm_iteratedFDeriv_zero]
    exact b.trans (by nlinarith only [show 0≤|τ| *Bt*K by positivity])
  · rw [norm_iteratedFDeriv_one]; exact d
  · rw [←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]
    exact norm_fderiv_le_of_lipschitzOn ℝ nh hl

/-- The chart readback has a second jet of order h, not order one.
The divided height quadratic term is bounded with the existing
small increment jet; the base retains a separate ν factor. -/
theorem scaled_divided_increment_second_jet {n : ℕ} {T : Table n} {ν τ P J : ℝ}
    {p : State} (ν0 : 0≤ν) (ν1 : ν≤1) (P1 : 1≤P) (hp : ‖p‖≤P)
    (J1 : J≤1) (j : FiniteJetBound 2 J (scaledStageOutput T ν τ) p) :
    FiniteJetBound 2 ((8*P+5)*J) (fun q=>scaledDividedMap T ν τ q-q) p ∧
      FiniteJetBound 2 (ν*J) (fun q=>(scaledDividedMap T ν τ q).1-q.1) p := by
  let U := scaledStageOutput T ν τ
  have J0 := (norm_nonneg _).trans j.value
  have P0 := zero_le_one.trans P1
  let X := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)
  have xnorm : ‖X‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q=>by
    rw [one_mul]; exact (norm_fst_le q.1).trans (norm_fst_le q)
  have x : FiniteJetBound 2 P (fun q : State=>q.1.1) p :=
    FiniteJetBound.linear X (xnorm.trans P1) (((norm_fst_le p.1).trans (norm_fst_le p)).trans hp) 2
  have u : FiniteJetBound 2 J (fun q=>(U q).1) p :=
    unit_image_jet j (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q=>by rw [one_mul]; exact norm_fst_le q))
  have v : FiniteJetBound 2 J (fun q=>(U q).2) p :=
    unit_image_jet j (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q=>by rw [one_mul]; exact norm_snd_le q))
  have b := u.smul ν
  rw [abs_of_nonneg ν0] at b
  have zero : FiniteJetBound 2 (ν*J) (fun _ : State=>(0:ℝ)) p :=
    FiniteJetBound.const _ (by simp; positivity) 2 p
  have base := b.prodMk zero
  have a := (x.mul u).smul (2:ℝ)
  rw [abs_of_nonneg zero_le_two,max_eq_right P0,max_eq_right J0,show (2:ℝ)^2=4 by norm_num] at a
  have c := (u.mul u).smul ν
  rw [abs_of_nonneg ν0,max_eq_right J0,show (2:ℝ)^2=4 by norm_num] at c
  have c' := c.mono le_rfl (show ν*(4*J*J)≤4*J by
    have l := mul_le_mul ν1 J1 J0 zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_right l (show 0≤4*J by positivity)])
  have height := ((v.sub a).sub c').mono le_rfl (show J+2*(4*P*J)+4*J≤(8*P+5)*J by ring_nf; rfl)
  have le : ν*J≤(8*P+5)*J := by
    nlinarith only [mul_le_mul_of_nonneg_right ν1 J0,mul_nonneg (show 0≤8*P by positivity) J0,J0]
  refine ⟨((base.mono le_rfl le).prodMk height).congr_eventuallyEq (Eventually.of_forall fun q=>?_),
    base.congr_eventuallyEq (Eventually.of_forall fun q=>?_)⟩
  · apply Prod.ext
    · apply Prod.ext <;> dsimp [scaledDividedMap,U] <;> ring
    · dsimp [scaledDividedMap,U]
      ring
  · apply Prod.ext <;> dsimp [scaledDividedMap,U] <;> ring

/-- A second-jet bound on the open common input box yields the
full ambient derivative variation, including both base columns. -/
theorem second_jet_derivative_lip_on_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E→F} {P C : ℝ}
    (jet : ∀ p, ‖p‖<P → FiniteJetBound 2 C f p) :
    ∀ p q, ‖p‖<P → ‖q‖<P → ‖fderiv ℝ f p-fderiv ℝ f q‖≤C*‖p-q‖ := by
  intro p q hp hq
  have e := (convex_ball (0:E) P).norm_image_sub_le_of_norm_fderiv_le (f:=fderiv ℝ f)
    (fun x hx=>((jet x (by simpa using hx)).regular.fderiv_right (m:=1) (by decide)).differentiableAt (by decide))
    (fun x hx=>by rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]; exact (jet x (by simpa using hx)).bound 2 le_rfl)
    (show q∈ball 0 P by simpa using hq) (show p∈ball 0 P by simpa using hp)
  exact e

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
