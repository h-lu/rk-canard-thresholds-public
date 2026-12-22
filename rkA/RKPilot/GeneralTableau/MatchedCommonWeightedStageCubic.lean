module
public import RKPilot.GeneralTableau.MatchedCommonWeightedAffineJets
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap

/-! Refined cubic Taylor jet of the actual simultaneous scaled RK
stages along a graph. The small A F jet closes the stage remainder
by a finite maximum absorption, so the fourth-order error keeps ν,
even when h tends to zero much faster than ν. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def affineThirdPolynomial (ν τ a b : ℝ) (S : Plane→ℝ) (z : Plane) : Plane :=
  let F := affineGraphConstant ν S z
  let A := affineGraphLinear ν z
  τ • F+(τ^2/2) • A F+τ^3 • (b • A (A F)+a • affineGraphQuadratic ν F)

def weightedStageFirstBudget (Bt Af J : ℝ) : ℝ :=
  2*Bt*(Bt*Af+2*J^2)

def weightedStageSecondBudget (P Bt Af J : ℝ) : ℝ :=
  Bt*((4*P+1)*weightedStageFirstBudget Bt Af J+2*J^2)

def weightedStageThirdBudget (P Bt Af J Jf : ℝ) : ℝ :=
  Bt*((4*P+1)*weightedStageSecondBudget P Bt Af J+
    2*weightedStageFirstBudget Bt Af J*(J+Bt*Jf))

set_option maxHeartbeats 5000000 in
/-- The literal affine-scaled RK output, with the actual rows of
the local stage selector on a neighborhood of the graph input.
The fourth time order holds in the joint first base jet. -/
theorem weighted_affine_scaled_stage_cubic {n : ℕ} {T : Table n} {ν τ P Bt K L Jf Af : ℝ}
    {S : Plane→ℝ} {z : Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (P1 : 1≤P) (Bt1 : 1≤Bt) (K1 : 1≤K) (L1 : 1≤L)
    (Jf0 : 0≤Jf) (Af0 : 0≤Af)
    (t1 : |τ|≤1) (small : |τ| *Bt*K≤1/4) (smallA : |τ| *Bt*(4*P+1)≤1/2)
    (ord : orderTwo T) (row : A06.RowBound T.1 Bt) (wt : ∑ i, |T.2.1 i|≤Bt)
    (bound : ∀ p : State, ‖p‖≤P+1 → ∀ u : Plane, ‖u‖≤1 → ‖scaledStageRate ν p u‖≤K)
    (lip : ∀ p q : State, ‖p‖≤P+1 → ‖q‖≤P+1 → ∀ u v : Plane, ‖u‖≤1 → ‖v‖≤1 →
      ‖scaledStageRate ν p u-scaledStageRate ν q v‖≤K*max ‖p-q‖ ‖u-v‖)
    (reg : ContDiff ℝ ω (fun a : State×Plane=>scaledStageRate ν a.1 a.2))
    (sr : ContDiff ℝ 1 S) (sl : ∀ z u, |S z-S u|≤L*‖z-u‖)
    (hp : ‖((z,S z):State)‖≤P)
    (fj : FiniteJetBound 1 Jf (affineGraphConstant ν S) z)
    (aj : FiniteJetBound 1 (ν*Af) (fun u=>affineGraphLinear ν u (affineGraphConstant ν S u)) z) :
    let J := 2*Bt*K*L
    FiniteJetBound 1 (J* |τ|) (fun u=>scaledStageOutput T ν τ (u,S u)) z ∧
    FiniteJetBound 1 (ν*weightedStageThirdBudget P Bt Af J Jf* |τ|^4)
      (fun u=>scaledStageOutput T ν τ (u,S u)-
        affineThirdPolynomial ν τ (2*Cubic.alpha T+1/3) (Cubic.beta T+1/6) S u) z := by
  let t := |τ|
  let J := 2*Bt*K*L
  let A0 := 4*P+1
  let B1 := weightedStageFirstBudget Bt Af J
  let B2 := weightedStageSecondBudget P Bt Af J
  let B3 := weightedStageThirdBudget P Bt Af J Jf
  let lift := fun u : Plane=>(u,S u)
  let st := fun u=>boxStages T (scaledStageRate ν (lift u)) 1 τ 0
  let F := affineGraphConstant ν S
  let A := affineGraphLinear ν
  let Q := affineGraphQuadratic ν
  let G := fun u=>A u (F u)
  let G2 := fun u=>A u (G u)
  let d := fun i : Fin n=>∑ j,T.1 i j*T.2.2 j
  let E := fun (i : Fin n) u=>st u i-(τ*T.2.2 i) • F u
  let E2 := fun (i : Fin n) u=>E i u-(τ^2*d i) • G u
  have t0 : 0≤t := abs_nonneg _
  have Bt0 := zero_le_one.trans Bt1
  have P0 := zero_le_one.trans P1
  have J0 : 0≤J := by positivity
  have A00 : 0≤A0 := by positivity
  have B10 : 0≤B1 := by unfold B1 weightedStageFirstBudget; positivity
  have B20 : 0≤B2 := by unfold B2 weightedStageSecondBudget weightedStageFirstBudget; positivity
  have xbd : |z.1|≤P := (norm_fst_le z).trans ((norm_fst_le (lift z)).trans hp)
  have lr : ContDiff ℝ 1 lift := contDiff_id.prodMk sr
  obtain ⟨rows,Jstage⟩ := scaled_stage_selector_first_jet (T:=T) P1 K1 Bt1 small row wt bound lip reg (lift z) hp
  have rlaw : ∀ᶠ u in 𝓝 z, Stages T.1 (scaledStageRate ν (lift u)) τ 0 (st u) :=
    lr.continuous.continuousAt.eventually rows
  have sj (i : Fin n) : FiniteJetBound 1 (J*t) (fun u=>st u i) z := by
    let Lp := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n=>Plane) i
    have l1 : ‖Lp‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun s=>by
      rw [one_mul]; exact norm_le_pi_norm s i)
    have a := graph_restricted_first_jet L1 sr sl (unit_image_jet Jstage Lp l1)
    exact a.mono le_rfl (by dsimp [J,t]; ring_nf; rfl)
  have ca (i : Fin n) : |T.2.2 i|≤Bt := by
    rw [←ord.1 i]
    exact (Finset.abs_sum_le_sum_abs ..).trans (row i)
  have ce (i : Fin n) : |τ*T.2.2 i|≤t*Bt := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ca i) t0
  have EjReg (i : Fin n) : ContDiffAt ℝ 1 (E i) z :=
    (sj i).regular.sub (fj.regular.const_smul _)
  let size := fun i : Fin n=>max ‖E i z‖ ‖fderiv ℝ (E i) z‖
  let sizes := insert (0:ℝ) (range size)
  let m := sSup sizes
  have sizesBound : BddAbove sizes := ((Set.finite_range size).insert 0).bddAbove
  have sizesNe : sizes.Nonempty := ⟨0,mem_insert ..⟩
  have m0 : 0≤m := le_csSup sizesBound (mem_insert ..)
  have ej0 (i : Fin n) : FiniteJetBound 1 m (E i) z := by
    have a : size i≤m := le_csSup sizesBound (mem_insert_of_mem _ (mem_range_self i))
    exact firstJet_of (EjReg i) ((le_max_left ..).trans a) ((le_max_right ..).trans a)
  have rowRem (u : Plane) (hu : Stages T.1 (scaledStageRate ν (lift u)) τ 0 (st u)) (i : Fin n) :
      E i u=τ • (∑ j,T.1 i j • (A u (st u j)+Q (st u j))) := by
    have r := hu i
    change st u i=0+τ • (∑ j,T.1 i j • scaledStageRate ν (lift u) (st u j)) at r
    dsimp only [E]
    rw [r,zero_add,scaled_weighted_split,ord.1 i,smul_add,smul_smul]
    change (τ*T.2.2 i) • F u+τ • (∑ j,T.1 i j • (A u (st u j)+Q (st u j)))-
      (τ*T.2.2 i) • F u=_
    abel
  have linSplit (i : Fin n) (u : Plane) :
      A u (st u i)=A u (E i u)+(τ*T.2.2 i) • G u := by
    dsimp [E,G,A]
    rw [affine_graph_linear_sub,affine_graph_linear_smul]
    abel
  have ej (i : Fin n) : FiniteJetBound 1 (ν*B1*t^2) (E i) z := by
    let C := A0*m+ν*t*(Bt*Af+2*J^2)
    have C0 : 0≤C := by unfold C; positivity
    have part (i : Fin n) : FiniteJetBound 1 C
        (fun u=>A u (E i u)+(τ*T.2.2 i) • G u+Q (st u i)) z := by
      have a := affine_graph_linear_first_jet ν0 ν1 P1 xbd (ej0 i)
      have b := (aj.smul (τ*T.2.2 i)).mono le_rfl
        (mul_le_mul_of_nonneg_right (ce i) (show 0≤ν*Af by positivity))
      have c := affine_graph_quadratic_first_jet ν0 (sj i)
      refine ((a.add b).add c).mono le_rfl ?_
      unfold C A0
      have a := mul_le_mul_of_nonneg_right t1 (show 0≤2*ν*J^2*t by positivity)
      nlinarith only [a]
    have each (i : Fin n) : FiniteJetBound 1 (t*(Bt*C)) (E i) z := by
      have j := (weighted_first_jet C0 (row i) part).smul τ
      refine j.congr_eventuallyEq (rlaw.mono fun u hu=>?_ )
      rw [rowRem u hu i]
      change τ • (∑ j,T.1 i j • (A u (E j u)+(τ*T.2.2 j) • G u+Q (st u j)))=_
      simp_rw [←linSplit]
    have supbd : m≤t*(Bt*C) := by
      apply csSup_le sizesNe
      intro x hx
      rcases hx with h|h
      · have x0 : x=0 := h
        rw [x0]; positivity
      · obtain ⟨i,rfl⟩ := h
        have a := each i
        have b : ‖fderiv ℝ (E i) z‖≤t*(Bt*C) := by rw [←norm_iteratedFDeriv_one]; exact a.bound 1 le_rfl
        exact max_le a.value b
    have mbd : m≤ν*B1*t^2 := by
      have e := mul_le_mul_of_nonneg_right smallA m0
      unfold C A0 B1 weightedStageFirstBudget at *
      nlinarith only [supbd,e]
    exact (ej0 i).mono le_rfl mbd
  have E2jet (i : Fin n) : FiniteJetBound 1 (ν*B2*t^3) (E2 i) z := by
    have part (j : Fin n) : FiniteJetBound 1 (A0*(ν*B1*t^2)+2*ν*(J*t)^2)
        (fun u=>A u (E j u)+Q (st u j)) z :=
      (affine_graph_linear_first_jet ν0 ν1 P1 xbd (ej j)).add (affine_graph_quadratic_first_jet ν0 (sj j))
    have j := (weighted_first_jet (by positivity : 0≤A0*(ν*B1*t^2)+2*ν*(J*t)^2) (row i) part).smul τ
    refine (j.mono le_rfl (by unfold B2 weightedStageSecondBudget B1 A0 t; ring_nf; rfl)).congr_eventuallyEq
      (rlaw.mono fun u hu=>?_)
    have sumEq : ∑ j,T.1 i j • (A u (st u j)+Q (st u j))=
        (∑ j,T.1 i j • (A u (E j u)+Q (st u j)))+(τ*d i) • G u := by
      calc
        _=∑ j,T.1 i j • ((A u (E j u)+Q (st u j))+(τ*T.2.2 j) • G u) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [linSplit]
          congr 1
          abel
        _=_ := by
          simp_rw [smul_add,smul_smul]
          rw [Finset.sum_add_distrib,←Finset.sum_smul]
          have eq : ∑ j,T.1 i j*(τ*T.2.2 j)=τ*d i := by
            simp_rw [show ∀ j : Fin n,T.1 i j*(τ*T.2.2 j)=τ*(T.1 i j*T.2.2 j) by intro; ring]
            rw [←Finset.mul_sum]
          rw [eq]
    change _=E i u-(τ^2*d i) • G u
    rw [rowRem u hu i,sumEq,smul_add,smul_smul,show τ*(τ*d i)=τ^2*d i by ring]
    abel
  have lin2 (i : Fin n) (u : Plane) :
      A u (st u i)=A u (E2 i u)+(τ*T.2.2 i) • G u+(τ^2*d i) • G2 u := by
    dsimp [E2,E,G2,A]
    rw [affine_graph_linear_sub,affine_graph_linear_sub,affine_graph_linear_smul,affine_graph_linear_smul]
    abel
  have remainder (i : Fin n) : FiniteJetBound 1
      (ν*(A0*B2+2*B1*(J+Bt*Jf))*t^3)
      (fun u=>A u (E2 i u)+(Q (st u i)-Q ((τ*T.2.2 i) • F u))) z := by
    have a := affine_graph_linear_first_jet ν0 ν1 P1 xbd (E2jet i)
    have b := (fj.smul (τ*T.2.2 i)).mono le_rfl
      ((mul_le_mul_of_nonneg_right (ce i) Jf0).trans_eq (by ring : t*Bt*Jf=Bt*Jf*t))
    have c := affine_graph_quadratic_difference_jet ν0 (sj i) b (ej i)
    refine (a.add c).mono le_rfl ?_
    have e := mul_le_mul_of_nonneg_right ν1 (show 0≤2*ν*B1*(J+Bt*Jf)*t^3 by positivity)
    nlinarith only [e]
  have sumC (u : Plane) : ∑ i,T.2.1 i • (A u (st u i)+Q (st u i))=
      (∑ i,T.2.1 i • (A u (E2 i u)+(Q (st u i)-Q ((τ*T.2.2 i) • F u))))+
        (τ/2) • G u+τ^2 • ((Cubic.beta T+1/6) • G2 u+(2*Cubic.alpha T+1/3) • Q (F u)) := by
    have s1 : ∑ i,T.2.1 i*(τ*T.2.2 i)=τ/2 := by
      simp_rw [show ∀ i : Fin n,T.2.1 i*(τ*T.2.2 i)=τ*(T.2.1 i*T.2.2 i) by intro; ring]
      rw [←Finset.mul_sum,ord.2.2]; ring
    have s2 : ∑ i,T.2.1 i*(τ^2*d i)=τ^2*(Cubic.beta T+1/6) := by
      simp_rw [show ∀ i : Fin n,T.2.1 i*(τ^2*d i)=τ^2*(T.2.1 i*d i) by intro; ring]
      rw [←Finset.mul_sum]
      unfold Cubic.beta d
      ring
    have s3 : ∑ i,T.2.1 i*(τ*T.2.2 i)^2=τ^2*(2*Cubic.alpha T+1/3) := by
      simp_rw [show ∀ i : Fin n,T.2.1 i*(τ*T.2.2 i)^2=τ^2*(T.2.1 i*T.2.2 i^2) by intro; ring]
      rw [←Finset.mul_sum]
      unfold Cubic.alpha
      ring
    calc
      _=∑ i,T.2.1 i •
          ((A u (E2 i u)+(Q (st u i)-Q ((τ*T.2.2 i) • F u)))+
           (τ*T.2.2 i) • G u+((τ^2*d i) • G2 u+(τ*T.2.2 i)^2 • Q (F u))) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [lin2]
        congr 1
        rw [show Q ((τ*T.2.2 i) • F u)=(τ*T.2.2 i)^2 • Q (F u) from affine_graph_quadratic_smul ..]
        abel
      _=_ := by
        simp_rw [smul_add,smul_smul]
        simp only [Finset.sum_add_distrib]
        rw [←Finset.sum_smul,←Finset.sum_smul,←Finset.sum_smul,s1,s2,s3]
  have j := (weighted_first_jet (show 0≤ν*(A0*B2+2*B1*(J+Bt*Jf))*t^3 by positivity) wt remainder).smul τ
  have result : FiniteJetBound 1 (ν*B3*t^4)
      (fun u=>scaledStageOutput T ν τ (lift u)-
        affineThirdPolynomial ν τ (2*Cubic.alpha T+1/3) (Cubic.beta T+1/6) S u) z := by
    refine (j.mono le_rfl (by unfold B3 weightedStageThirdBudget B2 B1 A0 t; ring_nf; rfl)).congr_eventuallyEq
      (Eventually.of_forall fun u=>?_ )
    unfold scaledStageOutput stepOutput
    change _=(0+τ • (∑ i,T.2.1 i • scaledStageRate ν (lift u) (st u i)))-_
    rw [zero_add,scaled_weighted_split,ord.2.1,one_smul]
    change _=τ • (F u+∑ i,T.2.1 i • (A u (st u i)+Q (st u i)))-_
    rw [sumC]
    unfold affineThirdPolynomial
    simp only [smul_add,smul_smul]
    rw [show τ*(τ/2)=τ^2/2 by ring,
      show τ*(τ^2*(Cubic.beta T+1/6))=τ^3*(Cubic.beta T+1/6) by ring,
      show τ*(τ^2*(2*Cubic.alpha T+1/3))=τ^3*(2*Cubic.alpha T+1/3) by ring]
    dsimp [F,G,G2,A,Q]
    abel
  obtain ⟨uReg,uVal,uDer⟩ := scaled_stage_output_regular (T:=T) P1 K1 Bt1 small row wt bound lip reg (lift z) hp
  have uj : FiniteJetBound 1 (2*t*Bt*K) (scaledStageOutput T ν τ) (lift z) :=
    firstJet_of (uReg.of_le (by decide)) (uVal.trans (by nlinarith only [mul_nonneg (mul_nonneg t0 Bt0) (zero_le_one.trans K1)])) uDer
  exact ⟨(graph_restricted_first_jet L1 sr sl uj).mono le_rfl (by change (2*t*Bt*K)*L≤(2*Bt*K*L)*t; apply le_of_eq; ring),result⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
