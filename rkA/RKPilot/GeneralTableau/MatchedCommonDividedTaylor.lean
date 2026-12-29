module
public import RKPilot.GeneralTableau.MatchedCommonScaledTaylor

/-! Second-order polynomial in the *same* divided-height chart as
the ambient completion. In each remainder the base has a separate ν
factor, including its first state derivative. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

def localDividedRate (ν : ℝ) (p : State) : State :=
  ((-ν*p.2,0),p.1.1-ν*p.1.2+2*p.1.1*p.2)

def localDividedLinear (ν : ℝ) (p u : State) : State :=
  ((-ν*u.2,0),u.1.1-ν*u.1.2+2*p.1.1*u.2+2*p.2*u.1.1)

def localDividedQuadratic (u : State) : State :=
  ((0,0),2*u.1.1*u.2)

def localDividedAcceleration (ν : ℝ) (p : State) : State :=
  localDividedLinear ν p (localDividedRate ν p)

def dividedIncrementLinear (ν : ℝ) (p : State) (u : Plane) : State :=
  ((ν*u.1,0),u.2-2*p.1.1*u.1)

def dividedIncrementQuadratic (ν : ℝ) (u : Plane) : State :=
  ((0,0),-ν*u.1^2)

theorem divided_increment_split {n : ℕ} (T : Table n) (ν τ : ℝ) (p : State) :
    scaledDividedMap T ν τ p-p=
      dividedIncrementLinear ν p (scaledStageOutput T ν τ p)+
      dividedIncrementQuadratic ν (scaledStageOutput T ν τ p) := by
  apply Prod.ext
  · apply Prod.ext <;> dsimp [scaledDividedMap,dividedIncrementLinear,dividedIncrementQuadratic] <;> ring
  · dsimp [scaledDividedMap,dividedIncrementLinear,dividedIncrementQuadratic]
    ring

theorem divided_rate_identity (ν : ℝ) (p : State) :
    localDividedRate ν p=dividedIncrementLinear ν p (scaledRateConstant ν p) := by
  apply Prod.ext
  · apply Prod.ext
    · dsimp [localDividedRate,dividedIncrementLinear,scaledRateConstant]; ring
    · rfl
  · dsimp [localDividedRate,dividedIncrementLinear,scaledRateConstant]
    ring

theorem divided_acceleration_identity (ν : ℝ) (p : State) :
    localDividedAcceleration ν p=
      dividedIncrementLinear ν p (scaledRateLinear ν p (scaledRateConstant ν p))+
      (2:ℝ) • dividedIncrementQuadratic ν (scaledRateConstant ν p) := by
  apply Prod.ext
  · apply Prod.ext <;> dsimp [localDividedAcceleration,localDividedLinear,localDividedRate,
      dividedIncrementLinear,dividedIncrementQuadratic,scaledRateLinear,scaledRateConstant] <;> ring
  · dsimp [localDividedAcceleration,localDividedLinear,localDividedRate,dividedIncrementLinear,
      dividedIncrementQuadratic,scaledRateLinear,scaledRateConstant]
    ring

theorem divided_increment_linear_jets {ν P J : ℝ} {p : State} {f : State→Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (P1 : 1≤P) (hp : ‖p‖≤P)
    (j : FiniteJetBound 1 J f p) :
    FiniteJetBound 1 ((4*P+1)*J) (fun q=>dividedIncrementLinear ν q (f q)) p ∧
      FiniteJetBound 1 (ν*J) (fun q=>(dividedIncrementLinear ν q (f q)).1) p := by
  have P0 := zero_le_one.trans P1
  have J0 := (norm_nonneg _).trans j.value
  have x := firstJet_fst (firstJet_fst (firstJet_id P1 hp))
  have u := firstJet_fst j
  have v := firstJet_snd j
  have a := (x.mul u).smul (2:ℝ)
  rw [abs_of_nonneg zero_le_two,max_eq_right P0,max_eq_right J0,pow_one] at a
  have b := u.smul ν
  rw [abs_of_nonneg ν0] at b
  have z : FiniteJetBound 1 (ν*J) (fun _ : State=>(0:ℝ)) p :=
    FiniteJetBound.const _ (by simp; positivity) 1 p
  have base : FiniteJetBound 1 (ν*J) (fun q=>(dividedIncrementLinear ν q (f q)).1) p :=
    b.prodMk z
  have height := (v.sub a).mono le_rfl (show J+2*(2*P*J)≤(4*P+1)*J by
    apply le_of_eq; ring)
  have e : ν*J≤(4*P+1)*J := by
    nlinarith only [mul_le_mul_of_nonneg_right ν1 J0,mul_nonneg P0 J0]
  have full : FiniteJetBound 1 ((4*P+1)*J) (fun q=>dividedIncrementLinear ν q (f q)) p := by
    refine ((base.mono le_rfl e).prodMk height).congr_eventuallyEq (Eventually.of_forall fun q=>?_)
    apply Prod.ext
    · rfl
    · change (f q).2-2*(q.1.1*(f q).1)=(f q).2-2*q.1.1*(f q).1
      ring
  exact ⟨full,base⟩

theorem divided_square_difference_jet {ν J M C : ℝ} {p : State} {f g : State→Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1)
    (fj : FiniteJetBound 1 J f p) (gj : FiniteJetBound 1 M g p)
    (dj : FiniteJetBound 1 C (fun q=>f q-g q) p) :
    FiniteJetBound 1 (2*C*(J+M))
      (fun q=>dividedIncrementQuadratic ν (f q)-dividedIncrementQuadratic ν (g q)) p := by
  have C0 := (norm_nonneg _).trans dj.value
  have J0 := (norm_nonneg _).trans fj.value
  have M0 := (norm_nonneg _).trans gj.value
  have d := firstJet_fst dj
  have a := (firstJet_fst fj).add (firstJet_fst gj)
  have h := (d.mul a).smul (-ν)
  rw [abs_neg,abs_of_nonneg ν0,pow_one,max_eq_right C0,max_eq_right (add_nonneg J0 M0)] at h
  have b : ν*(2*C*(J+M))≤2*C*(J+M) := mul_le_of_le_one_left (by positivity) ν1
  have z : FiniteJetBound 1 (2*C*(J+M)) (fun _ : State=>(0:Plane)) p :=
    FiniteJetBound.const _ (by simp; positivity) 1 p
  refine (z.prodMk (h.mono le_rfl b)).congr_eventuallyEq (Eventually.of_forall fun q=>?_)
  apply Prod.ext
  · apply Prod.ext <;> simp [dividedIncrementQuadratic]
  · dsimp [dividedIncrementQuadratic]
    ring

def dividedTaylorBudget (P Bt K : ℝ) : ℝ :=
  (4*P+1)*scaledSecondRemainderBudget P Bt K+
    2*scaledFirstRemainderBudget P Bt K*(2*Bt*K+2*P)

def localSecondPolynomial (ν τ : ℝ) (p : State) : State :=
  p+τ • localDividedRate ν p+(τ^2/2) • localDividedAcceleration ν p

theorem divided_second_residual_identity {n : ℕ} (T : Table n) (ν τ : ℝ) (p : State) :
    scaledDividedMap T ν τ p-localSecondPolynomial ν τ p=
      dividedIncrementLinear ν p (scaledStageOutput T ν τ p-τ • scaledRateConstant ν p-
        (τ^2/2) • scaledRateLinear ν p (scaledRateConstant ν p))+
      (dividedIncrementQuadratic ν (scaledStageOutput T ν τ p)-
        dividedIncrementQuadratic ν (τ • scaledRateConstant ν p)) := by
  unfold localSecondPolynomial
  rw [divided_rate_identity,divided_acceleration_identity]
  apply Prod.ext
  · apply Prod.ext <;> dsimp [scaledDividedMap,dividedIncrementLinear,dividedIncrementQuadratic] <;> ring
  · dsimp [scaledDividedMap,dividedIncrementLinear,dividedIncrementQuadratic]
    ring

set_option maxHeartbeats 2000000 in
/-- C¹ remainder of the actual scaled RK map, separately for the
full divided chart and the ν-small base. -/
theorem scaled_divided_second_taylor {n : ℕ} {T : Table n} {ν τ P Bt K : ℝ}
    (ν0 : 0≤ν) (ν1 : ν≤1) (P1 : 1≤P) (Bt1 : 1≤Bt) (K1 : 1≤K)
    (t1 : |τ|≤1) (small : |τ| *Bt*K≤1/4)
    (ord : orderTwo T) (row : A06.RowBound T.1 Bt) (wt : ∑ i, |T.2.1 i|≤Bt)
    (bound : ∀ p : State, ‖p‖≤P+1 → ∀ u : Plane, ‖u‖≤1 → ‖scaledStageRate ν p u‖≤K)
    (lip : ∀ p q : State, ‖p‖≤P+1 → ‖q‖≤P+1 → ∀ u v : Plane, ‖u‖≤1 → ‖v‖≤1 →
      ‖scaledStageRate ν p u-scaledStageRate ν q v‖≤K*max ‖p-q‖ ‖u-v‖)
    (reg : ContDiff ℝ ω (fun a : State×Plane=>scaledStageRate ν a.1 a.2))
    {p : State} (hp : ‖p‖≤P) :
    FiniteJetBound 1 (dividedTaylorBudget P Bt K* |τ|^3)
      (fun q=>scaledDividedMap T ν τ q-localSecondPolynomial ν τ q) p ∧
    FiniteJetBound 1 (ν*dividedTaylorBudget P Bt K* |τ|^3)
      (fun q=>(scaledDividedMap T ν τ q-localSecondPolynomial ν τ q).1) p := by
  let U := scaledStageOutput T ν τ
  let F := scaledRateConstant ν
  let R := fun q=>U q-τ • F q-(τ^2/2) • scaledRateLinear ν q (F q)
  let t := |τ|
  let C := scaledFirstRemainderBudget P Bt K
  let D := scaledSecondRemainderBudget P Bt K
  let A := dividedTaylorBudget P Bt K
  obtain ⟨ju,j1,j2⟩ := scaled_output_second_taylor ν0 ν1 P1 Bt1 K1 t1 small ord row wt bound lip reg hp
  have J0 : 0≤2*Bt*K := by positivity
  have C0 : 0≤C := by unfold C scaledFirstRemainderBudget; positivity
  have D0 : 0≤D := by unfold D scaledSecondRemainderBudget scaledFirstRemainderBudget; positivity
  have A0 : 0≤A := by unfold A dividedTaylorBudget scaledSecondRemainderBudget scaledFirstRemainderBudget; positivity
  have jconst := (scaled_constant_first_jet ν0 ν1 P1 hp).smul τ
  have sq := divided_square_difference_jet ν0 ν1 ju jconst j1
  have lin := divided_increment_linear_jets ν0 ν1 P1 hp j2
  have b : (4*P+1)*(D*t^3)+2*(C*t^2)*(2*Bt*K*t+t*(2*P))≤A*t^3 := by
    unfold A dividedTaylorBudget
    change _≤((4*P+1)*D+2*C*(2*Bt*K+2*P))*t^3
    apply le_of_eq
    ring
  have e : ν*(D*t^3)≤ν*A*t^3 := by
    have a : D≤A := by
      unfold A dividedTaylorBudget
      change D≤(4*P+1)*D+2*C*(2*Bt*K+2*P)
      nlinarith only [mul_nonneg (show 0≤4*P by positivity) D0,
        mul_nonneg (show 0≤2*C by positivity) (show 0≤2*Bt*K+2*P by positivity)]
    have a' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a ν0) (pow_nonneg (abs_nonneg τ) 3)
    exact (le_of_eq (by ring : ν*(D*t^3)=ν*D*t^3)).trans a'
  refine ⟨((lin.1.add sq).mono le_rfl b).congr_eventuallyEq
    (Eventually.of_forall fun q=>(divided_second_residual_identity T ν τ q).symm),
    (lin.2.mono le_rfl e).congr_eventuallyEq (Eventually.of_forall fun q=>?_)⟩
  dsimp only
  rw [divided_second_residual_identity]
  simp [dividedIncrementQuadratic]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
