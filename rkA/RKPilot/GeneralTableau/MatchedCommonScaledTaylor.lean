module
public import RKPilot.GeneralTableau.MatchedCommonScaledStageJets
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap

/-! Retain the second order state Taylor polynomial of the actual
affine-scaled RK stages. The error estimates are first joint state
jets, uniform in the row/weight budgets and in 0 ≤ ν ≤ 1. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

theorem firstJet_of {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E→F} {p : E} {C : ℝ}
    (reg : ContDiffAt ℝ 1 f p) (val : ‖f p‖≤C) (fd : ‖fderiv ℝ f p‖≤C) :
    FiniteJetBound 1 C f p := by
  refine ⟨reg,fun k hk=>?_⟩
  rcases k with _|k
  · rwa [norm_iteratedFDeriv_zero]
  · have k0 : k=0 := by omega
    subst k
    rwa [norm_iteratedFDeriv_one]

theorem firstJet_fst {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E→F×G} {p : E} {C : ℝ} (j : FiniteJetBound 1 C f p) :
    FiniteJetBound 1 C (fun q=>(f q).1) p :=
  unit_image_jet j (ContinuousLinearMap.fst ℝ F G)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q=>by rw [one_mul]; exact norm_fst_le q))

theorem firstJet_snd {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E→F×G} {p : E} {C : ℝ} (j : FiniteJetBound 1 C f p) :
    FiniteJetBound 1 C (fun q=>(f q).2) p :=
  unit_image_jet j (ContinuousLinearMap.snd ℝ F G)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q=>by rw [one_mul]; exact norm_snd_le q))

theorem firstJet_id {p : State} {P : ℝ} (P1 : 1≤P) (hp : ‖p‖≤P) :
    FiniteJetBound 1 P (id : State→State) p :=
  FiniteJetBound.linear (ContinuousLinearMap.id ℝ State)
    (ContinuousLinearMap.norm_id_le.trans P1) hp 1

theorem weighted_first_jet {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : E} {f : Fin n→E→F}
    {b : Fin n→ℝ} {B J : ℝ} (J0 : 0≤J) (wt : ∑ i, |b i|≤B)
    (jet : ∀ i, FiniteJetBound 1 J (f i) p) :
    FiniteJetBound 1 (B*J) (fun q=>∑ i, b i • f i q) p := by
  have j (i : Fin n) := (jet i).smul (b i)
  have reg : ContDiffAt ℝ 1 (fun q=>∑ i, b i • f i q) p :=
    ContDiffAt.sum (fun i _=>(j i).regular)
  apply firstJet_of reg
  · calc _≤∑ i, ‖b i • f i p‖ := norm_sum_le ..
      _≤∑ i, |b i| *J := Finset.sum_le_sum fun i _ => (j i).value
      _≤B*J := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right wt J0
  · rw [fderiv_fun_sum (fun i _=>(j i).regular.differentiableAt (by decide))]
    calc _≤∑ i, ‖fderiv ℝ (fun q=>b i • f i q) p‖ := norm_sum_le ..
      _≤∑ i, |b i| *J := Finset.sum_le_sum fun i _=>by
        rw [←norm_iteratedFDeriv_one]
        exact (j i).bound 1 le_rfl
      _≤B*J := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right wt J0

def scaledRateConstant (ν : ℝ) (p : State) : Plane :=
  (-p.2,p.1.1-ν*p.1.2)

def scaledRateLinear (ν : ℝ) (p : State) (u : Plane) : Plane :=
  (2*p.1.1*u.1-u.2,ν*u.1)

def scaledRateQuadratic (ν : ℝ) (u : Plane) : Plane :=
  (ν*u.1^2,0)

theorem scaled_rate_split (ν : ℝ) (p : State) (u : Plane) :
    scaledStageRate ν p u=scaledRateConstant ν p+(scaledRateLinear ν p u+scaledRateQuadratic ν u) := by
  apply Prod.ext <;> dsimp [scaledStageRate,scaledRateConstant,scaledRateLinear,scaledRateQuadratic] <;> ring

theorem scaled_rate_linear_sub (ν : ℝ) (p : State) (u v : Plane) :
    scaledRateLinear ν p (u-v)=scaledRateLinear ν p u-scaledRateLinear ν p v := by
  apply Prod.ext <;> dsimp [scaledRateLinear] <;> ring

theorem scaled_rate_linear_smul (ν : ℝ) (p : State) (u : Plane) (a : ℝ) :
    scaledRateLinear ν p (a • u)=a • scaledRateLinear ν p u := by
  apply Prod.ext <;> simp [scaledRateLinear,smul_eq_mul] <;> ring

theorem scaled_constant_first_jet {ν P : ℝ} {p : State} (ν0 : 0≤ν) (ν1 : ν≤1)
    (P1 : 1≤P) (hp : ‖p‖≤P) :
    FiniteJetBound 1 (2*P) (scaledRateConstant ν) p := by
  have P0 := zero_le_one.trans P1
  have idj := firstJet_id P1 hp
  have x := firstJet_fst (firstJet_fst idj)
  have l := firstJet_snd (firstJet_fst idj)
  have v := firstJet_snd idj
  have l' := l.smul ν
  rw [abs_of_nonneg ν0] at l'
  have z := x.sub l'
  have j := (v.neg.mono le_rfl (by linarith only [P0] : P≤2*P)).prodMk
    (z.mono le_rfl (by nlinarith only [mul_le_mul_of_nonneg_right ν1 P0] : P+ν*P≤2*P))
  change FiniteJetBound 1 (2*P) (fun q=>(-q.2,q.1.1-ν*q.1.2)) p
  exact j

theorem scaled_linear_first_jet {ν P J : ℝ} {p : State} {f : State→Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (P1 : 1≤P) (hp : ‖p‖≤P)
    (j : FiniteJetBound 1 J f p) :
    FiniteJetBound 1 ((4*P+1)*J) (fun q=>scaledRateLinear ν q (f q)) p := by
  have J0 := (norm_nonneg _).trans j.value
  have P0 := zero_le_one.trans P1
  have x := firstJet_fst (firstJet_fst (firstJet_id P1 hp))
  have u := firstJet_fst j
  have v := firstJet_snd j
  have a := (x.mul u).smul (2:ℝ)
  rw [abs_of_nonneg zero_le_two,max_eq_right P0,max_eq_right J0,pow_one] at a
  have b := u.smul ν
  rw [abs_of_nonneg ν0] at b
  have h := (a.sub v).mono le_rfl (by ring_nf; rfl : 2*(2*P*J)+J≤(4*P+1)*J)
  have k := b.mono le_rfl (by nlinarith only [mul_le_mul_of_nonneg_right ν1 J0,mul_nonneg P0 J0] :
    ν*J≤(4*P+1)*J)
  have e : (fun q=>scaledRateLinear ν q (f q)) =
      (fun q=>((2:ℝ) • (q.1.1*(f q).1)-(f q).2,ν • (f q).1)) := by
    funext q; apply Prod.ext <;> simp [scaledRateLinear,smul_eq_mul]; ring
  rw [e]
  exact h.prodMk k

theorem scaled_quadratic_first_jet {ν J : ℝ} {p : State} {f : State→Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (j : FiniteJetBound 1 J f p) :
    FiniteJetBound 1 (2*J^2) (fun q=>scaledRateQuadratic ν (f q)) p := by
  have J0 := (norm_nonneg _).trans j.value
  have x := firstJet_fst j
  have h := (x.mul x).smul ν
  rw [abs_of_nonneg ν0,max_eq_right J0,pow_one] at h
  have le : ν*(2*J*J)≤2*J^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ν1 (by positivity : 0≤2*J*J)]
  have z : FiniteJetBound 1 (2*J^2) (fun _ : State=>(0:ℝ)) p :=
    FiniteJetBound.const _ (by simp; positivity) 1 p
  have e : (fun q=>scaledRateQuadratic ν (f q)) =
      (fun q=>(ν • ((f q).1*(f q).1),0)) := by
    funext q; apply Prod.ext
    · change ν*(f q).1^2=ν*((f q).1*(f q).1); ring
    · rfl
  rw [e]
  exact (h.mono le_rfl le).prodMk z

theorem scaled_weighted_split {n : ℕ} (ν : ℝ) (p : State) (b : Fin n→ℝ) (s : Fin n→Plane) :
    ∑ i, b i • scaledStageRate ν p (s i)=
      (∑ i, b i) • scaledRateConstant ν p+
        ∑ i, b i • (scaledRateLinear ν p (s i)+scaledRateQuadratic ν (s i)) := by
  simp_rw [scaled_rate_split,smul_add]
  rw [Finset.sum_add_distrib,←Finset.sum_smul,Finset.sum_add_distrib]

def scaledFirstRemainderBudget (P Bt K : ℝ) : ℝ :=
  Bt*((4*P+1)*(2*Bt*K)+2*(2*Bt*K)^2)

def scaledSecondRemainderBudget (P Bt K : ℝ) : ℝ :=
  Bt*((4*P+1)*scaledFirstRemainderBudget P Bt K+2*(2*Bt*K)^2)

set_option maxHeartbeats 1800000 in
/-- Uniform C¹ second-order expansion of the actual scaled output,
including the first-order residual used to square its x increment. -/
theorem scaled_output_second_taylor {n : ℕ} {T : Table n} {ν τ P Bt K : ℝ}
    (ν0 : 0≤ν) (ν1 : ν≤1) (P1 : 1≤P) (Bt1 : 1≤Bt) (K1 : 1≤K)
    (t1 : |τ|≤1) (small : |τ| *Bt*K≤1/4)
    (ord : orderTwo T) (row : A06.RowBound T.1 Bt) (wt : ∑ i, |T.2.1 i|≤Bt)
    (bound : ∀ p : State, ‖p‖≤P+1 → ∀ u : Plane, ‖u‖≤1 → ‖scaledStageRate ν p u‖≤K)
    (lip : ∀ p q : State, ‖p‖≤P+1 → ‖q‖≤P+1 → ∀ u v : Plane, ‖u‖≤1 → ‖v‖≤1 →
      ‖scaledStageRate ν p u-scaledStageRate ν q v‖≤K*max ‖p-q‖ ‖u-v‖)
    (reg : ContDiff ℝ ω (fun a : State×Plane=>scaledStageRate ν a.1 a.2))
    {p : State} (hp : ‖p‖≤P) :
    FiniteJetBound 1 (2*Bt*K* |τ|) (scaledStageOutput T ν τ) p ∧
    FiniteJetBound 1 (scaledFirstRemainderBudget P Bt K* |τ|^2)
      (fun q=>scaledStageOutput T ν τ q-τ • scaledRateConstant ν q) p ∧
    FiniteJetBound 1 (scaledSecondRemainderBudget P Bt K* |τ|^3)
      (fun q=>scaledStageOutput T ν τ q-τ • scaledRateConstant ν q-
        (τ^2/2) • scaledRateLinear ν q (scaledRateConstant ν q)) p := by
  let t := |τ|
  let J := 2*Bt*K
  let L := 4*P+1
  let C := scaledFirstRemainderBudget P Bt K
  let D := scaledSecondRemainderBudget P Bt K
  let S := fun q=>boxStages T (scaledStageRate ν q) 1 τ 0
  let U := scaledStageOutput T ν τ
  let F := scaledRateConstant ν
  let E := fun (i : Fin n) q=>S q i-(τ*T.2.2 i) • F q
  have J0 : 0≤J := by positivity
  have L0 : 0≤L := by positivity
  have C0 : 0≤C := by unfold C scaledFirstRemainderBudget; positivity
  have t0 : 0≤t := abs_nonneg _
  have Bt0 := zero_le_one.trans Bt1
  obtain ⟨rows,jS⟩ := scaled_stage_selector_first_jet (T:=T) P1 K1 Bt1 small row wt bound lip reg p hp
  have sj (i : Fin n) : FiniteJetBound 1 (J*t) (fun q=>S q i) p := by
    have a : ‖ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n=>Plane) i‖≤1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun s=>by
        rw [one_mul]; exact norm_le_pi_norm s i)
    have j := unit_image_jet jS (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n=>Plane) i) a
    exact j.mono le_rfl (by dsimp [J,t]; ring_nf; rfl)
  have part (i : Fin n) : FiniteJetBound 1 (L*(J*t)+2*(J*t)^2)
      (fun q=>scaledRateLinear ν q (S q i)+scaledRateQuadratic ν (S q i)) p :=
    (scaled_linear_first_jet ν0 ν1 P1 hp (sj i)).add (scaled_quadratic_first_jet ν0 ν1 (sj i))
  have bpart : 0≤L*(J*t)+2*(J*t)^2 := by positivity
  have firstBudget : t*(Bt*(L*(J*t)+2*(J*t)^2))≤C*t^2 := by
    have e := mul_le_mul_of_nonneg_right t1 (show 0≤2*Bt*J^2*t^2 by positivity)
    change t≤1 at t1
    unfold C scaledFirstRemainderBudget
    change t*(Bt*(L*(J*t)+2*(J*t)^2))≤Bt*(L*J+2*J^2)*t^2
    nlinarith only [e]
  have ej (i : Fin n) : FiniteJetBound 1 (C*t^2) (E i) p := by
    have j := (weighted_first_jet bpart (row i) part).smul τ
    refine (j.mono le_rfl firstBudget).congr_eventuallyEq (rows.mono fun q hq=>?_ )
    change τ • (∑ j,T.1 i j • (scaledRateLinear ν q (S q j)+scaledRateQuadratic ν (S q j)))=E i q
    dsimp [E,F]
    have hr := hq i
    change S q i = 0 + τ • (∑ j,T.1 i j • scaledStageRate ν q (S q j)) at hr
    rw [hr,zero_add,scaled_weighted_split,ord.1 i,smul_add,smul_smul]
    abel
  have Ufirst : FiniteJetBound 1 (C*t^2) (fun q=>U q-τ • F q) p := by
    have j := (weighted_first_jet bpart wt part).smul τ
    refine (j.mono le_rfl firstBudget).congr_eventuallyEq (Eventually.of_forall fun q=>?_ )
    change τ • (∑ j,T.2.1 j • (scaledRateLinear ν q (S q j)+scaledRateQuadratic ν (S q j)))=U q-τ • F q
    unfold U scaledStageOutput stepOutput
    change _=(0+τ • (∑ j,T.2.1 j • scaledStageRate ν q (S q j)))-τ • F q
    rw [zero_add,scaled_weighted_split,ord.2.1,one_smul,smul_add]
    abel
  have part2 (i : Fin n) : FiniteJetBound 1 (L*(C*t^2)+2*(J*t)^2)
      (fun q=>scaledRateLinear ν q (E i q)+scaledRateQuadratic ν (S q i)) p :=
    (scaled_linear_first_jet ν0 ν1 P1 hp (ej i)).add (scaled_quadratic_first_jet ν0 ν1 (sj i))
  have secondBudget : t*(Bt*(L*(C*t^2)+2*(J*t)^2))≤D*t^3 := by
    unfold D scaledSecondRemainderBudget
    change _≤Bt*(L*C+2*J^2)*t^3
    ring_nf
    rfl
  have Usecond : FiniteJetBound 1 (D*t^3) (fun q=>U q-τ • F q-(τ^2/2) • scaledRateLinear ν q (F q)) p := by
    have j := (weighted_first_jet (by positivity : 0≤L*(C*t^2)+2*(J*t)^2) wt part2).smul τ
    refine (j.mono le_rfl secondBudget).congr_eventuallyEq (Eventually.of_forall fun q=>?_ )
    let a := scaledRateLinear ν q (F q)
    have lin (i : Fin n) : scaledRateLinear ν q (S q i)=scaledRateLinear ν q (E i q)+(τ*T.2.2 i) • a := by
      dsimp [E]
      rw [scaled_rate_linear_sub,scaled_rate_linear_smul]
      abel
    have sumEq : ∑ i,T.2.1 i • (scaledRateLinear ν q (S q i)+scaledRateQuadratic ν (S q i))=
        (∑ i,T.2.1 i • (scaledRateLinear ν q (E i q)+scaledRateQuadratic ν (S q i)))+(τ/2) • a := by
      have e : ∑ i,T.2.1 i*(τ*T.2.2 i)=τ/2 := by
        simp_rw [show ∀ i : Fin n,T.2.1 i*(τ*T.2.2 i)=τ*(T.2.1 i*T.2.2 i) by intro; ring]
        rw [←Finset.mul_sum,ord.2.2]
        ring
      calc
        _=(∑ i,T.2.1 i • ((scaledRateLinear ν q (E i q)+scaledRateQuadratic ν (S q i))+
            (τ*T.2.2 i) • a)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [lin i]
          congr 1
          abel
        _=_ := by simp_rw [smul_add,smul_smul]; rw [Finset.sum_add_distrib,←Finset.sum_smul,e]
    change τ • (∑ i,T.2.1 i • (scaledRateLinear ν q (E i q)+scaledRateQuadratic ν (S q i)))=
      U q-τ • F q-(τ^2/2) • a
    unfold U scaledStageOutput stepOutput
    change _=(0+τ • (∑ i,T.2.1 i • scaledStageRate ν q (S q i)))-τ • F q-(τ^2/2) • a
    rw [zero_add,scaled_weighted_split,ord.2.1,one_smul,sumEq,smul_add,smul_add,smul_smul,
      show τ*(τ/2)=τ^2/2 by ring]
    abel
  obtain ⟨uReg,uVal,uDer⟩ := scaled_stage_output_regular (T:=T) P1 K1 Bt1 small row wt bound lip reg p hp
  have uj : FiniteJetBound 1 (J*t) U p := by
    apply firstJet_of (uReg.of_le (by decide))
    · have eq : J*t=2* |τ| *Bt*K := by dsimp [J,t]; ring
      rw [eq]
      exact uVal.trans (by
        have h : 0≤|τ| *Bt*K := by positivity
        linarith only [h])
    · exact uDer.trans_eq (by dsimp [J,t]; ring)
  exact ⟨uj,Ufirst,Usecond⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
