module
public import RKPilot.GeneralTableau.MatchedCommonResolvedReference

/-! Short time ambient flow with state derivatives. The variational
equation is solved on the same interval as the actual trajectories;
a uniform quadratic remainder proves that its solution is the
derivative with respect to the ambient initial state. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

private theorem short_path_absorb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f F : ℝ→E} {T A B : ℝ} (Tp : 0<T) (A0 : 0≤A) (B0 : 0≤B)
    (small : T*B≤1/2)
    (der : ∀ t∈Icc (-T) T, HasDerivWithinAt f (F t) (Icc (-T) T) t)
    (bd : ∀ t∈Icc (-T) T, ‖F t‖≤A+B*‖f t‖) :
    ∀ t∈Icc (-T) T, ‖f t‖≤2*(‖f 0‖+T*A) := by
  have zero : (0:ℝ)∈Icc (-T) T := ⟨by linarith, Tp.le⟩
  have cont : ContinuousOn f (Icc (-T) T) :=
    fun t ht=>(der t ht).continuousWithinAt
  obtain ⟨s,hs,top⟩ := isCompact_Icc.exists_isMaxOn ⟨0,zero⟩ cont.norm
  let M := ‖f s‖
  have M0 : 0≤M := norm_nonneg _
  have eq := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le der
    (fun u hu=>(bd u hu).trans (add_le_add (le_rfl : A≤A) (mul_le_mul_of_nonneg_left (top hu) B0))) zero hs
  rw [sub_zero,Real.norm_eq_abs] at eq
  have e : M≤‖f 0‖+(A+B*M)*T := by
    have d := eq.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hs) (by positivity : 0≤A+B*M))
    dsimp only [M] at *
    linarith only [d,norm_le_norm_sub_add (f s) (f 0)]
  have m : M≤2*(‖f 0‖+T*A) := by
    nlinarith only [e,mul_le_mul_of_nonneg_right small M0]
  exact fun t ht=>(top ht).trans m

private theorem short_quadratic_hasFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E→F} {p : E} {D : E→L[ℝ] F} {C : ℝ}
    (bd : ∀ q, ‖f q-f p-D (q-p)‖≤C*‖q-p‖^2) : HasFDerivAt f D p := by
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro c cp
  have t : Tendsto (fun q : E=>C*‖q-p‖) (𝓝 p) (𝓝 0) := by
    simpa using (show Continuous (fun q : E=>C*‖q-p‖) by fun_prop).continuousAt (x:=p) |>.tendsto
  filter_upwards [t.eventually (gt_mem_nhds cp)] with q hq
  calc _≤C*‖q-p‖^2 := bd q
    _=(C*‖q-p‖)*‖q-p‖ := by ring
    _≤c*‖q-p‖ := mul_le_mul_of_nonneg_right hq.le (norm_nonneg _)

/-- Actual short ambient time paths with uniform initial-state
regularity, including quantitative closeness to the identity. -/
structure ShortAmbientFlow (G : State→State) (H K : ℝ)
    (g : State→ℝ→State) : Prop where
  initial : ∀ p, g p 0=p
  ode : ∀ p t, t∈Icc (-(2*H)) (2*H) → HasDerivAt (g p) (G (g p t)) t
  travel : ∀ p t, t∈Icc (-(2*H)) (2*H) → ‖g p t-p‖≤K*|t|
  lip : ∀ p q t, t∈Icc (-(2*H)) (2*H) → ‖g p t-g q t‖≤2*‖p-q‖
  regular : ∀ t∈Icc (-(2*H)) (2*H), ContDiff ℝ 1 (fun p=>g p t)
  derivative : ∀ p t, t∈Icc (-(2*H)) (2*H) →
    ‖fderiv ℝ (fun q=>g q t) p-ContinuousLinearMap.id ℝ State‖≤2*K*|t|
  linearized : ∀ p t, t∈Icc (-(2*H)) (2*H) →
    ‖fderiv ℝ (fun q=>g q t) p-ContinuousLinearMap.id ℝ State-t • fderiv ℝ G p‖≤3*K^2*|t|^2
  valueEuler : ∀ p t, t∈Icc (-(2*H)) (2*H) →
    ‖g p t-p-t • G p‖≤K^2*|t|^2

set_option maxHeartbeats 1800000 in
/-- Solve the ambient ODE and its state-variational equation. The
uniform Taylor remainder identifies the latter with the actual
Fréchet derivative, not just a separate formal linear equation. -/
theorem exists_short_ambient_flow {G : State→State} {H K : ℝ}
    (Hp : 0<H) (K1 : 1≤K) (small : 8*H*K≤1)
    (reg : ContDiff ℝ 2 G)
    (bd : ∀ p, ‖G p‖≤K) (fd : ∀ p, ‖fderiv ℝ G p‖≤K)
    (lip : ∀ p q, ‖G p-G q‖≤K*‖p-q‖)
    (fdlip : ∀ p q, ‖fderiv ℝ G p-fderiv ℝ G q‖≤K*‖p-q‖) :
    ∃ g : State→ℝ→State, ShortAmbientFlow G H K g := by
  let I := Icc (-(2*H)) (2*H)
  let J := Icc (-(3*H)) (3*H)
  let k : NNReal := ⟨K,zero_le_one.trans K1⟩
  have K0 : 0≤K := zero_le_one.trans K1
  have zero : (0:ℝ)∈I := ⟨by linarith,by linarith⟩
  have zeroJ : (0:ℝ)∈J := ⟨by linarith,by linarith⟩
  have Hs : (2*H)*K≤1/2 := by nlinarith only [small]
  have Hg : 0<2*H := by positivity
  have PL (p : State) : IsPicardLindelof (fun _ q=>G q) (⟨0,zeroJ⟩:J) p 1 0 k k := by
    refine ⟨?_,fun _ _=>continuousOn_const,fun _ _ q _=>bd q,?_⟩
    · intro t ht
      exact LipschitzOnWith.of_dist_le_mul (fun a _ b _=>by rw [dist_eq_norm,dist_eq_norm]; exact lip a b)
    · change K*max (3*H-0) (0-(-(3*H)))≤1-0
      rw [sub_zero,zero_sub,neg_neg,max_self,sub_zero]
      nlinarith only [small,mul_nonneg Hp.le K0]
  have paths (p : State) : ∃ a : ℝ→State, a 0=p ∧
      ∀ t∈I, HasDerivAt a (G (a t)) t := by
    obtain ⟨a,a0,ad⟩ := (PL p).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨a,a0,fun t ht=>?_⟩
    have ht' : t∈Ioo (-(3*H)) (3*H) := ⟨by linarith only [ht.1,Hp],by linarith only [ht.2,Hp]⟩
    exact (ad t ⟨ht'.1.le,ht'.2.le⟩).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
  choose g g0 gd using paths
  have tr (p : State) (t : ℝ) (ht : t∈I) : ‖g p t-p‖≤K*|t| := by
    have e := (convex_Icc (-(2*H)) (2*H)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs=>(gd p s hs).hasDerivWithinAt) (fun s _=>bd _) zero ht
    rw [g0,sub_zero,Real.norm_eq_abs] at e
    exact e
  have glip (p q : State) (t : ℝ) (ht : t∈I) : ‖g p t-g q t‖≤2*‖p-q‖ := by
    have e := short_path_absorb (f:=fun s=>g p s-g q s) (F:=fun s=>G (g p s)-G (g q s))
      Hg (show (0:ℝ)≤0 from le_rfl) K0 Hs
      (fun s hs=>((gd p s hs).sub (gd q s hs)).hasDerivWithinAt)
      (fun s hs=>by simpa using lip (g p s) (g q s)) t ht
    simpa [g0] using e
  let E := State→L[ℝ] State
  let Id : E := ContinuousLinearMap.id ℝ State
  have idbd : ‖Id‖≤1 := ContinuousLinearMap.norm_id_le
  let D := fderiv ℝ G
  have dc : Continuous D := reg.continuous_fderiv (by decide)
  have linPaths (p : State) : ∃ a : ℝ→E, a 0=Id ∧
      ∀ t∈I, HasDerivWithinAt a ((D (g p t)).comp (a t)) I t := by
    let k2 : NNReal := ⟨2*K,by positivity⟩
    have pl : IsPicardLindelof (fun t a=>(D (g p t)).comp a) (⟨0,zero⟩:I) Id 1 0 k2 k := by
      refine ⟨?_,?_,?_,?_⟩
      · intro t ht
        apply LipschitzOnWith.of_dist_le_mul
        intro a ha b hb
        rw [dist_eq_norm,dist_eq_norm,←ContinuousLinearMap.comp_sub]
        exact (ContinuousLinearMap.opNorm_comp_le ..).trans
          (mul_le_mul_of_nonneg_right (fd _) (norm_nonneg _))
      · intro a ha
        have gc : ContinuousOn (g p) I := fun t ht=>(gd p t ht).continuousAt.continuousWithinAt
        exact ((ContinuousLinearMap.compL ℝ State State State).continuous.comp_continuousOn (dc.comp_continuousOn gc)).clm_apply continuousOn_const
      · intro t ht a ha
        have na : ‖a‖≤2 := by
          have e := (norm_le_norm_sub_add a Id)
          rw [mem_closedBall,dist_eq_norm] at ha
          change ‖a-Id‖≤1 at ha
          linarith only [e,ha,idbd]
        exact (ContinuousLinearMap.opNorm_comp_le ..).trans
          (mul_le_mul (fd _) na (norm_nonneg _) K0 |>.trans_eq (by change K*2=2*K; ring))
      · change (2*K)*max (2*H-0) (0-(-(2*H)))≤1-0
        rw [sub_zero,zero_sub,neg_neg,max_self,sub_zero]
        nlinarith only [small,mul_nonneg Hp.le K0]
    exact pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose var var0 vard using linPaths
  have varbd (p : State) (t : ℝ) (ht : t∈I) : ‖var p t‖≤2 := by
    have e := short_path_absorb (f:=var p) (F:=fun s=>(D (g p s)).comp (var p s)) Hg
      (show (0:ℝ)≤0 from le_rfl) K0 Hs (vard p)
      (fun s _=>by
        rw [zero_add]
        exact (ContinuousLinearMap.opNorm_comp_le ..).trans
          (mul_le_mul_of_nonneg_right (fd _) (norm_nonneg _))) t ht
    rw [var0,mul_zero,add_zero] at e
    linarith only [e,idbd]
  have varTr (p : State) (t : ℝ) (ht : t∈I) : ‖var p t-Id‖≤2*K*|t| := by
    have e := (convex_Icc (-(2*H)) (2*H)).norm_image_sub_le_of_norm_hasDerivWithin_le (C:=2*K)
      (vard p) (fun s hs=>(ContinuousLinearMap.opNorm_comp_le ..).trans
        ((mul_le_mul (fd _) (varbd p s hs) (norm_nonneg _) K0).trans_eq (by ring))) zero ht
    rw [var0,sub_zero,Real.norm_eq_abs] at e
    exact e
  have varLip (p q : State) (t : ℝ) (ht : t∈I) :
      ‖var p t-var q t‖≤16*H*K*‖p-q‖ := by
    have e := short_path_absorb (f:=fun s=>var p s-var q s)
      (F:=fun s=>(D (g p s)).comp (var p s)-(D (g q s)).comp (var q s))
      Hg (show 0≤4*K*‖p-q‖ by positivity) K0 Hs
      (fun s hs=>(vard p s hs).sub (vard q s hs)) (fun s hs=>?_) t ht
    · rw [var0,var0,sub_self,norm_zero,zero_add] at e
      exact e.trans_eq (by ring)
    · have de : (D (g p s)).comp (var p s)-(D (g q s)).comp (var q s)=
          (D (g p s)).comp (var p s-var q s)+(D (g p s)-D (g q s)).comp (var q s) := by
        apply ContinuousLinearMap.ext; intro e; simp only [ContinuousLinearMap.comp_apply,sub_apply,add_apply,map_sub]; abel
      rw [de]
      have term1 := (ContinuousLinearMap.opNorm_comp_le (D (g p s)) (var p s-var q s)).trans
        (mul_le_mul_of_nonneg_right (fd _) (norm_nonneg _))
      have term2 := (ContinuousLinearMap.opNorm_comp_le (D (g p s)-D (g q s)) (var q s)).trans
        (mul_le_mul ((fdlip _ _).trans (mul_le_mul_of_nonneg_left (glip p q s hs) K0))
          (varbd q s hs) (norm_nonneg _) (by positivity))
      exact (norm_add_le ..).trans ((add_le_add term1 term2).trans_eq (by ring))
  have isDer (p : State) (t : ℝ) (ht : t∈I) :
      HasFDerivAt (fun q=>g q t) (var p t) p := by
    apply short_quadratic_hasFDerivAt (C:=16*H*K)
    intro q
    let e := q-p
    let f := fun s=>g q s-g p s-var p s e
    have der (s : ℝ) (hs : s∈I) :
        HasDerivWithinAt f (G (g q s)-G (g p s)-(D (g p s)) (var p s e)) I s := by
      have d := (vard p s hs).clm_apply (hasDerivWithinAt_const s I e)
      simp only [ContinuousLinearMap.comp_apply,map_zero,add_zero] at d
      exact (((gd q s hs).sub (gd p s hs)).hasDerivWithinAt).sub d
    have eq := short_path_absorb (f:=f) Hg (show 0≤4*K*‖e‖^2 by positivity) K0 Hs der
      (fun s hs=>?_) t ht
    · have f0 : f 0=0 := by
        dsimp only [f]
        rw [g0,g0,var0]
        change e-e=0
        exact sub_self _
      rw [f0,norm_zero,zero_add] at eq
      exact eq.trans_eq (by ring)
    · let rem := G (g q s)-G (g p s)-(D (g p s)) (g q s-g p s)
      have rw' : G (g q s)-G (g p s)-(D (g p s)) (var p s e)=rem+D (g p s) (f s) := by
        simp only [rem,f,map_sub]; abel
      rw [rw']
      have re := NumericRoot.vector_quadratic_remainder (V:=G) (convex_univ : Convex ℝ univ) K0
        (fun p _=>(reg.differentiable (by decide) p).hasFDerivAt.hasFDerivWithinAt)
        (fun a _ b _=>fdlip b a) (mem_univ (g p s)) (mem_univ (g q s))
      have rbd : ‖rem‖≤4*K*‖e‖^2 := by
        calc _≤K*‖g q s-g p s‖^2 := re
          _≤K*(2*‖q-p‖)^2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (glip q p s hs) 2) K0
          _=_ := by dsimp [e]; ring
      have cb := (ContinuousLinearMap.le_opNorm (D (g p s)) (f s)).trans
        (mul_le_mul_of_nonneg_right (fd _) (norm_nonneg _))
      exact (norm_add_le ..).trans (add_le_add rbd cb)
  have creg (t : ℝ) (ht : t∈I) : ContDiff ℝ 1 (fun p=>g p t) := by
    refine contDiff_one_iff_fderiv.mpr ⟨fun p=>(isDer p t ht).differentiableAt,?_⟩
    have eq : fderiv ℝ (fun p=>g p t) = fun p=>var p t := funext fun p=>(isDer p t ht).fderiv
    rw [eq]
    exact (LipschitzWith.of_dist_le_mul (K:=⟨16*H*K,by positivity⟩)
      (fun p q=>by rw [dist_eq_norm,dist_eq_norm]; exact varLip p q t ht)).continuous
  refine ⟨g,⟨g0,gd,tr,glip,creg,fun p t ht=>by rw [(isDer p t ht).fderiv]; exact varTr p t ht,?_,?_⟩⟩
  · intro p t ht
    rw [(isDer p t ht).fderiv]
    let S := uIcc 0 t
    have sI : S⊆I := uIcc_subset_Icc zero ht
    let f := fun s=>var p s-Id-s • D p
    have dd (s : ℝ) (hs : s∈S) :
        HasDerivWithinAt f ((D (g p s)).comp (var p s)-D p) S s := by
      have d := ((hasDerivAt_id s).smul_const (D p)).hasDerivWithinAt (s:=S)
      have v := (vard p s (sI hs)).mono sI
      have e := (v.sub (hasDerivWithinAt_const s S Id)).sub d
      rw [sub_zero,one_smul] at e
      change HasDerivWithinAt f ((D (g p s)).comp (var p s)-D p) S s at e
      exact e
    have bb (s : ℝ) (hs : s∈S) :
        ‖(D (g p s)).comp (var p s)-D p‖≤3*K^2*|t| := by
      have es : |s|≤|t| := by
        change s∈uIcc 0 t at hs
        rcases le_total 0 t with a|a
        · rw [uIcc_of_le a] at hs
          rw [abs_of_nonneg hs.1,abs_of_nonneg a]; exact hs.2
        · rw [uIcc_of_ge a] at hs
          rw [abs_of_nonpos hs.2,abs_of_nonpos a]; linarith only [hs.1]
      have eq : (D (g p s)).comp (var p s)-D p=
          (D (g p s)).comp (var p s-Id)+(D (g p s)-D p) := by
        apply ContinuousLinearMap.ext; intro e; simp only [ContinuousLinearMap.comp_apply,sub_apply,add_apply,map_sub,Id,ContinuousLinearMap.id_apply]; abel
      rw [eq]
      have a := (ContinuousLinearMap.opNorm_comp_le ..).trans
        (mul_le_mul (fd (g p s)) (varTr p s (sI hs)) (norm_nonneg _) K0)
      have b := (fdlip (g p s) p).trans (mul_le_mul_of_nonneg_left (tr p s (sI hs)) K0)
      calc _≤K*(2*K*|s|)+K*(K*|s|) := (norm_add_le ..).trans (add_le_add a b)
        _=3*K^2*|s| := by ring
        _≤_ := mul_le_mul_of_nonneg_left es (by positivity)
    have b := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le dd bb
      (left_mem_uIcc : (0:ℝ)∈S) (right_mem_uIcc : t∈S)
    have f0 : f 0=0 := by simp [f,var0]
    rw [f0,sub_zero,sub_zero,Real.norm_eq_abs] at b
    exact b.trans_eq (by ring)
  · intro p t ht
    let S := uIcc 0 t
    have sI : S⊆I := uIcc_subset_Icc zero ht
    let f := fun s=>g p s-p-s • G p
    have dd (s : ℝ) (hs : s∈S) : HasDerivWithinAt f (G (g p s)-G p) S s := by
      have d := ((hasDerivAt_id s).smul_const (G p)).hasDerivWithinAt (s:=S)
      have e := (((gd p s (sI hs)).sub (hasDerivAt_const s p)).hasDerivWithinAt).sub d
      rw [sub_zero,one_smul] at e
      change HasDerivWithinAt f (G (g p s)-G p) S s at e
      exact e
    have bb (s : ℝ) (hs : s∈S) : ‖G (g p s)-G p‖≤K^2*|t| := by
      have es : |s|≤|t| := by
        change s∈uIcc 0 t at hs
        rcases le_total 0 t with a|a
        · rw [uIcc_of_le a] at hs
          rw [abs_of_nonneg hs.1,abs_of_nonneg a]; exact hs.2
        · rw [uIcc_of_ge a] at hs
          rw [abs_of_nonpos hs.2,abs_of_nonpos a]; linarith only [hs.1]
      calc _≤K*(K*|s|) := (lip _ _).trans (mul_le_mul_of_nonneg_left (tr p s (sI hs)) K0)
        _=K^2*|s| := by ring
        _≤_ := mul_le_mul_of_nonneg_left es (by positivity)
    have b := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le dd bb
      (left_mem_uIcc : (0:ℝ)∈S) (right_mem_uIcc : t∈S)
    have f0 : f 0=0 := by simp [f,g0]
    rw [f0,sub_zero,sub_zero,Real.norm_eq_abs] at b
    exact b.trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
