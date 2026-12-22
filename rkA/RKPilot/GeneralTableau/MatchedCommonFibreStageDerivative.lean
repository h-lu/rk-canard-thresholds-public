module
public import RKPilot.GeneralTableau.MatchedCommonDifferentiatedCubicDefect
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! Compare the actual simultaneous affine stage derivatives at
two ambient inputs. Absorbing the derivative row difference
retains the time factor, uniformly in the oriented tableau and ν. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

/-- The second derivative bound of the physical affine rate also
controls the change of its partial state derivative. The parameter
ν is held fixed, not differentiated by the stage selector. -/
theorem uniform_scaled_rate_derivative_bounds (P : ℝ) (P1 : 1≤P) :
    ∃ K≥(1:ℝ), ∀ ν∈Icc (0:ℝ) 1,
      let G := fun a : State×Plane=>scaledStageRate ν a.1 a.2
      (∀ p : State, ‖p‖≤P+1 → ∀ u : Plane, ‖u‖≤1 → ‖G (p,u)‖≤K) ∧
      (∀ p q : State, ‖p‖≤P+1 → ‖q‖≤P+1 → ∀ u v : Plane, ‖u‖≤1 → ‖v‖≤1 →
        ‖G (p,u)-G (q,v)‖≤K*max ‖p-q‖ ‖u-v‖) ∧
      ContDiff ℝ ω G ∧
      (∀ p : State, ‖p‖≤P+1 → ∀ u : Plane, ‖u‖≤1 → ‖fderiv ℝ G (p,u)‖≤K) ∧
      ∀ p q : State, ‖p‖≤P+1 → ‖q‖≤P+1 → ∀ u v : Plane, ‖u‖≤1 → ‖v‖≤1 →
        ‖fderiv ℝ G (p,u)-fderiv ℝ G (q,v)‖≤K*max ‖p-q‖ ‖u-v‖ := by
  let F := fun a : ℝ×State×Plane=>scaledStageRate a.1 a.2.1 a.2.2
  have reg : ContDiff ℝ ω F := by unfold F scaledStageRate; fun_prop
  obtain ⟨K,K1,jet⟩ := compact_finite_jet_bound (f:=F) (isCompact_closedBall (0:ℝ×State×Plane) (P+1))
    (fun _ _=>(reg.of_le (by simp)).contDiffAt) 2
  have K0 := zero_le_one.trans K1
  refine ⟨K,K1,fun ν hn=>?_⟩
  let G := fun a : State×Plane=>scaledStageRate ν a.1 a.2
  let L : (State×Plane)→L[ℝ] (ℝ×State×Plane) := (0 : (State×Plane)→L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
  have L1 : ‖L‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u=>by
    change max ‖(0:ℝ)‖ ‖u‖≤1*‖u‖
    simp
  have partialDeriv (a : State×Plane) : fderiv ℝ G a=(fderiv ℝ F (ν,a)).comp L := by
    have da : HasFDerivAt (fun a : State×Plane=>(ν,a)) L a :=
      (hasFDerivAt_const ν a).prodMk (hasFDerivAt_id a)
    exact ((reg.differentiable (by simp) (ν,a)).hasFDerivAt.comp a da).fderiv
  have inside (p : State) (hp : ‖p‖≤P+1) (u : Plane) (hu : ‖u‖≤1) :
      (ν,p,u)∈closedBall (0:ℝ×State×Plane) (P+1) := by
    rw [mem_closedBall,dist_zero_right,norm_prod_le_iff,norm_prod_le_iff,Real.norm_eq_abs,abs_of_nonneg hn.1]
    exact ⟨hn.2.trans (by linarith),hp,hu.trans (by linarith)⟩
  have distEq (p q : State) (u v : Plane) : ‖((ν,p,u):ℝ×State×Plane)-(ν,q,v)‖=max ‖p-q‖ ‖u-v‖ := by
    rw [show ((ν,p,u):ℝ×State×Plane)-(ν,q,v)=(0,p-q,u-v) by apply Prod.ext <;> simp]
    simp [Prod.norm_def]
  refine ⟨fun p hp u hu=>(jet _ (inside p hp u hu)).value,?_,?_,?_,?_⟩
  · intro p q hp hq u v hu hv
    have e := (convex_closedBall (0:ℝ×State×Plane) (P+1)).norm_image_sub_le_of_norm_fderiv_le
      (fun a _=>reg.differentiable (by decide) a)
      (fun a ha=>by rw [←norm_iteratedFDeriv_one]; exact (jet a ha).bound 1 (by decide))
      (inside q hq v hv) (inside p hp u hu)
    rw [distEq] at e
    exact e
  · unfold scaledStageRate
    fun_prop
  · intro p hp u hu
    have j := (jet _ (inside p hp u hu)).bound 1 (by decide)
    rw [norm_iteratedFDeriv_one] at j
    change ‖fderiv ℝ G (p,u)‖≤K
    rw [partialDeriv]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans ((mul_le_mul j L1 (norm_nonneg _) K0).trans_eq (mul_one _))
  · intro p q hp hq u v hu hv
    have e := (convex_closedBall (0:ℝ×State×Plane) (P+1)).norm_image_sub_le_of_norm_fderiv_le
      (f:=fderiv ℝ F)
      (fun a _=>(reg.fderiv_right (m:=ω) (by simp)).differentiable (by decide) a)
      (fun a ha=>by rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]; exact (jet a ha).bound 2 le_rfl)
      (inside q hq v hv) (inside p hp u hu)
    rw [distEq] at e
    change ‖fderiv ℝ G (p,u)-fderiv ℝ G (q,v)‖≤_
    rw [partialDeriv,partialDeriv,←ContinuousLinearMap.sub_comp]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans
      ((mul_le_mul e L1 (norm_nonneg _) (by positivity)).trans_eq (mul_one _))

private theorem weighted_derivative_sum_bound {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Fin n→ℝ) (v : Fin n→E) {B M : ℝ}
    (hb : ∑ i, |b i|≤B) (M0 : 0≤M) (hv : ∀ i, ‖v i‖≤M) :
    ‖∑ i,b i • v i‖≤B*M := by
  calc _≤∑ i, ‖b i • v i‖ := norm_sum_le ..
    _≤∑ i, |b i| *M := Finset.sum_le_sum fun i _=>by rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
    _≤_ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hb M0

set_option maxHeartbeats 5000000 in
/-- The derivative of the actual scaled step increment is
Lipschitz on the common input box with constant O(|τ|).
The finite supremum of the differentiated row differences is
absorbed using exactly the same small step as the stage germ. -/
theorem scaled_stage_output_derivative_lip {n : ℕ} {T : Table n} {ν τ P K Bt : ℝ}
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
    ∀ p q : State, ‖p‖≤P → ‖q‖≤P →
      ‖fderiv ℝ (scaledStageOutput T ν τ) p-fderiv ℝ (scaledStageOutput T ν τ) q‖≤
        2*|τ| *Bt*K*‖p-q‖ := by
  let S := fun p=>boxStages T (scaledStageRate ν p) 1 τ 0
  let G := fun a : State×Plane=>scaledStageRate ν a.1 a.2
  let U := scaledStageOutput T ν τ
  let J := 2*|τ| *Bt*K
  let a := fun (i : Fin n) (p : State)=>(p,S p i)
  let D := fun (i : Fin n) (p : State)=>fderiv ℝ (fun q=>S q i) p
  let L := fun (i : Fin n) (p : State)=>(ContinuousLinearMap.id ℝ State).prod (D i p)
  let A := fun (i : Fin n) (p : State)=>(fderiv ℝ G (a i p)).comp (L i p)
  have K0 := zero_le_one.trans K1
  have Bt0 := zero_le_one.trans Bt1
  have J0 : 0≤J := by positivity
  have J1 : J≤1 := by dsimp [J]; linarith
  have stages := scaled_stage_selector_first_jet (T:=T) P1 K1 Bt1 small row wt bound lip reg
  have sj (p : State) (hp : ‖p‖≤P) (i : Fin n) :
      FiniteJetBound 1 J (fun q=>S q i) p :=
    unit_image_jet (stages p hp).2 (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n=>Plane) i)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun s=>by rw [one_mul]; exact norm_le_pi_norm s i))
  have sb (p : State) (hp : ‖p‖≤P) (i : Fin n) : ‖S p i‖≤1 := ((sj p hp i).value).trans J1
  have sl (p q : State) (hp : ‖p‖≤P) (hq : ‖q‖≤P) (i : Fin n) :
      ‖S p i-S q i‖≤‖p-q‖ := by
    have e := (convex_closedBall (0:State) P).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(sj x (by simpa using hx) i).regular.differentiableAt (by decide))
      (fun x hx=>by rw [←norm_iteratedFDeriv_one]; exact (sj x (by simpa using hx) i).bound 1 le_rfl)
      (show q∈closedBall 0 P by simpa using hq) (show p∈closedBall 0 P by simpa using hp)
    exact e.trans ((mul_le_mul_of_nonneg_right J1 (norm_nonneg _)).trans_eq (one_mul _))
  have dnorm (p : State) (hp : ‖p‖≤P) (i : Fin n) : ‖D i p‖≤1 := by
    apply le_trans _ J1
    change ‖fderiv ℝ (fun q=>S q i) p‖≤J
    rw [←norm_iteratedFDeriv_one]
    exact (sj p hp i).bound 1 le_rfl
  have lnorm (p : State) (hp : ‖p‖≤P) (i : Fin n) : ‖L i p‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change max ‖v‖ ‖D i p v‖≤1*‖v‖
    rw [one_mul]
    exact max_le le_rfl ((ContinuousLinearMap.le_opNorm (D i p) v).trans
      ((mul_le_mul_of_nonneg_right (dnorm p hp i) (norm_nonneg _)).trans_eq (one_mul _)))
  have hd (p : State) (hp : ‖p‖≤P) (i : Fin n) :
      HasFDerivAt (fun q=>G (a i q)) (A i p) p :=
    (reg.differentiable (by simp) (a i p)).hasFDerivAt.comp p
      ((hasFDerivAt_id p).prodMk ((sj p hp i).regular.differentiableAt (by decide)).hasFDerivAt)
  have rowD (p : State) (hp : ‖p‖≤P) (i : Fin n) :
      D i p=τ • ∑ j,T.1 i j • A j p := by
    have e := (HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _=>(hd p hp j).const_smul (T.1 i j))).const_smul τ
    refine (e.congr_of_eventuallyEq ?_).fderiv
    exact (stages p hp).1.mono fun q hq=>by
      have e := hq i
      change S q i=τ • (∑ j,T.1 i j • G (a j q))
      simpa only [zero_add] using e
  have outputD (p : State) (hp : ‖p‖≤P) :
      fderiv ℝ U p=τ • ∑ i,T.2.1 i • A i p := by
    have e := (HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _=>(hd p hp i).const_smul (T.2.1 i))).const_smul τ
    refine (e.congr_of_eventuallyEq (Eventually.of_forall fun q=>?_)).fderiv
    unfold U scaledStageOutput stepOutput
    rw [zero_add]
    rfl
  intro p q hp hq
  let d := ‖p-q‖
  let sizes := insert (0:ℝ) (range fun i : Fin n=>‖D i p-D i q‖)
  let M := sSup sizes
  have sizesBd : BddAbove sizes := ((Set.finite_range _).insert 0).bddAbove
  have sizesNe : sizes.Nonempty := ⟨0,mem_insert ..⟩
  have M0 : 0≤M := le_csSup sizesBd (mem_insert ..)
  have di (i : Fin n) : ‖D i p-D i q‖≤M := le_csSup sizesBd (mem_insert_of_mem _ (mem_range_self i))
  have ld (i : Fin n) : ‖L i p-L i q‖≤M := by
    apply ContinuousLinearMap.opNorm_le_bound _ M0
    intro v
    change ‖(v,D i p v)-(v,D i q v)‖≤_
    rw [Prod.norm_def]
    change max ‖v-v‖ ‖(D i p-D i q) v‖≤_
    rw [sub_self,norm_zero,max_eq_right (norm_nonneg _)]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (di i) (norm_nonneg _))
  have ad (i : Fin n) : ‖A i p-A i q‖≤K*(d+M) := by
    have eq : A i p-A i q=(fderiv ℝ G (a i p)-fderiv ℝ G (a i q)).comp (L i p)+
        (fderiv ℝ G (a i q)).comp (L i p-L i q) := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [A,ContinuousLinearMap.comp_apply,sub_apply,add_apply,map_sub]
      abel
    rw [eq]
    have j := fdlip p q (by linarith) (by linarith) (S p i) (S q i) (sb p hp i) (sb q hq i)
    have j' : ‖fderiv ℝ G (a i p)-fderiv ℝ G (a i q)‖≤K*d :=
      j.trans (mul_le_mul_of_nonneg_left (max_le le_rfl (sl p q hp hq i)) K0)
    have k := fd q (by linarith) (S q i) (sb q hq i)
    calc _≤‖(fderiv ℝ G (a i p)-fderiv ℝ G (a i q)).comp (L i p)‖+
          ‖(fderiv ℝ G (a i q)).comp (L i p-L i q)‖ := norm_add_le ..
      _≤K*d*1+K*M := add_le_add
        ((ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul j' (lnorm p hp i) (norm_nonneg _) (by positivity)))
        ((ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul k (ld i) (norm_nonneg _) K0))
      _=_ := by ring
  have weighted (b : Fin n→ℝ) (hb : ∑ i, |b i|≤Bt) :
      ‖(τ • (∑ i,b i • A i p))-(τ • (∑ i,b i • A i q))‖≤|τ| *Bt*K*(d+M) := by
    have eq : (τ • (∑ i,b i • A i p))-(τ • (∑ i,b i • A i q))=
        τ • (∑ i,b i • (A i p-A i q)) := by
      simp only [smul_sub,Finset.sum_sub_distrib]
    rw [eq,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left
      (weighted_derivative_sum_bound b (fun i=>A i p-A i q) hb (by positivity) ad) (abs_nonneg τ)).trans_eq (by ring)
  have supbd : M≤|τ| *Bt*K*(d+M) := by
    apply csSup_le sizesNe
    intro x hx
    rcases hx with hx|hx
    · rw [show x=0 from hx]; positivity
    · obtain ⟨i,rfl⟩ := hx
      change ‖D i p-D i q‖≤_
      rw [rowD p hp i,rowD q hq i]
      exact weighted _ (row i)
  have mbd : M≤d := by
    have h := mul_le_mul_of_nonneg_right small (show 0≤d+M by positivity)
    linarith only [supbd,h,norm_nonneg (p-q),M0]
  change ‖fderiv ℝ U p-fderiv ℝ U q‖≤_
  rw [outputD p hp,outputD q hq]
  exact (weighted _ wt).trans (by
    have e := mul_le_mul_of_nonneg_left mbd (show 0≤|τ| *Bt*K by positivity)
    dsimp [d] at *
    nlinarith only [e])

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
