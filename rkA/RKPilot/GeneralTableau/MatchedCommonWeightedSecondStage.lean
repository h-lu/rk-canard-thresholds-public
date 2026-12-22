module
public import RKPilot.GeneralTableau.MatchedCommonWeightedSecondJets
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.BaseStage
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! Weighted second base jets of the actual simultaneous affine rows.
The finite Hessian maximum is absorbed in the same row contraction,
and the ν-small first two Taylor errors are then estimated in the full
second jet norm of the corrected graph. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

set_option maxHeartbeats 5000000 in
theorem uniform_scaled_rate_second_jets (P : ℝ) (P1 : 1≤P) :
    ∃ K≥(1:ℝ), ∀ ν∈Icc 0 1,
      let G := fun a : State×Plane=>scaledStageRate ν a.1 a.2
      ContDiff ℝ ω G ∧
      (∀ p : State, ‖p‖≤P+1 → ∀ u : Plane, ‖u‖≤1 → FiniteJetBound 2 K G (p,u)) ∧
      ∀ p q : State, ‖p‖≤P+1 → ‖q‖≤P+1 → ∀ u v : Plane, ‖u‖≤1 → ‖v‖≤1 →
        ‖scaledStageRate ν p u-scaledStageRate ν q v‖≤K*max ‖p-q‖ ‖u-v‖ := by
  let F := fun a : ℝ×State×Plane=>scaledStageRate a.1 a.2.1 a.2.2
  have fr : ContDiff ℝ ω F := by unfold F scaledStageRate; fun_prop
  obtain ⟨C,C1,j⟩ := compact_finite_jet_bound (f:=F) (isCompact_closedBall (0:ℝ×State×Plane) (P+1))
    (fun _ _=>(fr.of_le (by simp)).contDiffAt) 2
  let K := 2*C*(P+1)^2
  have K1 : 1≤K := by
    unfold K
    have l : 1≤(P+1)^2 := by nlinarith
    nlinarith only [mul_le_mul C1 l (by norm_num : (0:ℝ)≤1) (by linarith : 0≤C)]
  refine ⟨K,K1,fun ν hn=>?_⟩
  let G := fun a : State×Plane=>scaledStageRate ν a.1 a.2
  have greg : ContDiff ℝ ω G := by unfold G scaledStageRate; fun_prop
  have gj (p : State) (hp : ‖p‖≤P+1) (u : Plane) (hu : ‖u‖≤1) :
      FiniteJetBound 2 K G (p,u) := by
    let a := fun q : State×Plane=>(ν,q)
    have ca : a (p,u)∈closedBall (0:ℝ×State×Plane) (P+1) := by
      rw [mem_closedBall,dist_zero_right,norm_prod_le_iff,norm_prod_le_iff,Real.norm_eq_abs,abs_of_nonneg hn.1]
      exact ⟨hn.2.trans (by linarith),hp,hu.trans (by linarith)⟩
    have one : 1≤P+1 := by linarith
    have v : FiniteJetBound 2 (P+1) (fun _ : State×Plane=>ν) (p,u) :=
      FiniteJetBound.const _ (by rw [Real.norm_eq_abs,abs_of_nonneg hn.1]; linarith only [hn.2,P1]) 2 _
    have i : FiniteJetBound 2 (P+1) (id : State×Plane→State×Plane) (p,u) :=
      FiniteJetBound.linear (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.norm_id_le.trans one)
        (norm_prod_le_iff.mpr ⟨hp,hu.trans one⟩) 2
    have ja : FiniteJetBound 2 (P+1) a (p,u) := v.prodMk i
    have h := (j _ ca).comp ja one
    change FiniteJetBound 2 K (F ∘ a) (p,u)
    exact h.mono le_rfl (by unfold K; norm_num)
  refine ⟨greg,gj,?_⟩
  intro p q hp hq u v hu hv
  let B : Set (State×Plane) := closedBall 0 (P+1) ×ˢ closedBall 0 1
  have cb : Convex ℝ B := (convex_closedBall ..).prod (convex_closedBall ..)
  have pi : (p,u)∈B := ⟨by simpa using hp,by simpa using hu⟩
  have qi : (q,v)∈B := ⟨by simpa using hq,by simpa using hv⟩
  exact cb.norm_image_sub_le_of_norm_fderiv_le (f:=G)
    (fun x _=>greg.differentiable (by decide) x)
    (fun x hx=>by rw [←norm_iteratedFDeriv_one]; exact (gj x.1 (by simpa using hx.1) x.2 (by simpa using hx.2)).bound 1 (by decide))
    qi pi

set_option maxHeartbeats 4800000 in
/-- The actual stage germ has a second jet of order |τ|. Its
Hessian row absorbs the full tangent pair forcing, including
detuning and height, rather than differentiating the first bound. -/
theorem scaled_stage_selector_second_jet {n : ℕ} {T : Table n} {ν τ P K Bt : ℝ}
    (P1 : 1≤P) (K1 : 1≤K) (Bt1 : 1≤Bt) (small : |τ| *Bt*K≤1/4)
    (row : A06.RowBound T.1 Bt) (wt : ∑ i, |T.2.1 i|≤Bt)
    (reg : ContDiff ℝ ω (fun a : State×Plane=>scaledStageRate ν a.1 a.2))
    (jet : ∀ p : State, ‖p‖≤P+1 → ∀ u : Plane, ‖u‖≤1 →
      FiniteJetBound 2 K (fun a : State×Plane=>scaledStageRate ν a.1 a.2) (p,u))
    (lip : ∀ p q : State, ‖p‖≤P+1 → ‖q‖≤P+1 → ∀ u v : Plane, ‖u‖≤1 → ‖v‖≤1 →
      ‖scaledStageRate ν p u-scaledStageRate ν q v‖≤K*max ‖p-q‖ ‖u-v‖) :
    let S := fun p=>boxStages T (scaledStageRate ν p) 1 τ 0
    ∀ p : State, ‖p‖≤P →
      (∀ᶠ q in 𝓝 p, Stages T.1 (scaledStageRate ν q) τ 0 (S q)) ∧
      (∀ i, FiniteJetBound 2 (2*|τ| *Bt*K) (fun q=>S q i) p) ∧
      FiniteJetBound 2 (2*|τ| *Bt*K) (scaledStageOutput T ν τ) p := by
  let S := fun p=>boxStages T (scaledStageRate ν p) 1 τ 0
  let G := fun a : State×Plane=>scaledStageRate ν a.1 a.2
  let J := 2*|τ| *Bt*K
  have K0 := zero_le_one.trans K1
  have Bt0 := zero_le_one.trans Bt1
  have J0 : 0≤J := by positivity
  have J1 : J≤1 := by unfold J; linarith only [small]
  have bound (p : State) (hp : ‖p‖≤P+1) (u : Plane) (hu : ‖u‖≤1) : ‖scaledStageRate ν p u‖≤K :=
    (jet p hp u hu).value
  dsimp only
  intro p hp
  obtain ⟨rows,j1⟩ := scaled_stage_selector_first_jet (T:=T) P1 K1 Bt1 small row wt bound lip reg p hp
  have near : ∀ᶠ q : State in 𝓝 p, ‖q‖≤P+1 :=
    (continuous_norm.continuousAt.eventually_lt continuousAt_const (show ‖p‖<P+1 by linarith)).mono fun _ h=>h.le
  obtain ⟨sp⟩ := stage_path T (scaledStageRate ν p) (d:=1) (H:=|τ|) (by norm_num) (abs_nonneg _)
    Bt1 K1 row (small.trans (by norm_num)) (by simpa using small)
    (bound p (by linarith)) (fun u v hu hv=>by simpa using lip p p (by linarith) (by linarith) u v hu hv) 0 (by norm_num)
  have eq : S p=sp.stages τ := boxStages_path sp le_rfl
  have int : ‖S p‖<1 := eq ▸ sp.inside _ le_rfl
  have germ := parameter_stage_germ (T:=T) (V:=G) (q:=fun _=>0)
    int (rows.self_of_nhds) contDiffAt_const (fun _=>reg.contDiffAt) K0 row (small.trans (by norm_num))
    (near.mono fun q hq u v hu hv=>by simpa using lip q q hq hq u v hu hv)
  have sr : ContDiffAt ℝ 2 S p := germ.1.of_le (by simp)
  have si (i : Fin n) : ContDiffAt ℝ 2 (fun q=>S q i) p := (contDiffAt_pi.mp sr) i
  have sj1 (i : Fin n) : FiniteJetBound 1 J (fun q=>S q i) p :=
    unit_image_jet j1 (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n=>Plane) i)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q=>by rw [one_mul]; exact norm_le_pi_norm q i)
  let mset := insert (0:ℝ) (range fun i : Fin n=>‖iteratedFDeriv ℝ 2 (fun q=>S q i) p‖)
  let m := sSup mset
  have mb : BddAbove mset := ((Set.finite_range _).insert 0).bddAbove
  have mn : mset.Nonempty := ⟨0,mem_insert ..⟩
  have m0 : 0≤m := le_csSup mb (mem_insert ..)
  have hd (i : Fin n) : ‖iteratedFDeriv ℝ 2 (fun q=>S q i) p‖≤m := le_csSup mb (mem_insert_of_mem _ (mem_range_self i))
  let a := fun (i : Fin n) (q : State)=>(q,S q i)
  have ar (i : Fin n) : ContDiffAt ℝ 2 (a i) p := contDiffAt_id.prodMk (si i)
  have ad (i : Fin n) : ‖fderiv ℝ (a i) p‖≤1 := by
    have d : HasFDerivAt (a i) _ p := (hasFDerivAt_id (𝕜:=ℝ) p).prodMk ((si i).differentiableAt (by decide)).hasFDerivAt
    rw [d.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change max ‖v‖ ‖fderiv ℝ (fun q=>S q i) p v‖≤1*‖v‖
    rw [one_mul]
    have b := (sj1 i).bound 1 le_rfl
    rw [norm_iteratedFDeriv_one] at b
    exact max_le le_rfl (((fderiv ℝ (fun q=>S q i) p).le_of_opNorm_le (b.trans J1) v).trans_eq (one_mul _))
  have ah (i : Fin n) : ‖iteratedFDeriv ℝ 2 (a i) p‖≤m := by
    apply SecondVariation.norm_of_unit m0
    intro u v hu hv
    change ‖secondVariation (fun q : State=>(id q,S q i)) p u v‖≤m
    rw [SecondVariation.prod contDiffAt_id (si i),show secondVariation (id:State→State) p u v=0 from
      SecondVariation.linear (ContinuousLinearMap.id ℝ State) p u v,norm_prod_le_iff,norm_zero]
    exact ⟨m0,(SecondVariation.norm_bound (hd i) u v).trans
      ((mul_le_of_le_one_right (show 0≤m*‖u‖ by positivity) hv).trans (mul_le_of_le_one_right m0 hu))⟩
  have part (i : Fin n) : FiniteJetBound 2 (K*(1+m)) (fun q=>G (a i q)) p := by
    have j := second_jet_comp_derivatives (g:=a i) (f:=G) (z:=p)
      (jet p (by linarith) (S p i) ((norm_le_pi_norm _ i).trans int.le)) (ar i) (by norm_num : (1:ℝ)≤1) m0 (ad i) (ah i)
    exact j.mono le_rfl (by norm_num)
  have each (i : Fin n) : FiniteJetBound 2 (|τ| *(Bt*(K*(1+m)))) (fun q=>S q i) p := by
    have j := (weighted_second_jet (f:=fun i q=>G (a i q)) (by positivity : 0≤K*(1+m)) (row i) part).smul τ
    exact j.congr_eventuallyEq (rows.mono fun q rq=>by
      have e := rq i
      simpa [G,a] using e.symm)
  have supbd : m≤|τ| *(Bt*(K*(1+m))) := by
    apply csSup_le mn
    intro x hx
    rcases hx with hx|hx
    · rw [show x=0 from hx]; positivity
    · obtain ⟨i,rfl⟩ := hx
      exact (each i).bound 2 le_rfl
  have smallm : m≤J := by
    have e := mul_le_mul_of_nonneg_right (small.trans (by norm_num : (1:ℝ)/4≤1/2)) m0
    unfold J
    nlinarith only [supbd,e]
  have j2 (i : Fin n) : FiniteJetBound 2 J (fun q=>S q i) p := secondJet_of (si i) (sj1 i).value
    (by rw [←norm_iteratedFDeriv_one]; exact (sj1 i).bound 1 le_rfl) ((hd i).trans smallm)
  have out := (weighted_second_jet (f:=fun i q=>G (a i q)) (by positivity : 0≤K*(1+m)) wt part).smul τ
  refine ⟨rows,j2,(out.mono le_rfl ?_).congr_eventuallyEq (Eventually.of_forall fun q=>?_)⟩
  · have a := mul_le_mul_of_nonneg_left (smallm.trans J1) (show 0≤|τ| *Bt*K by positivity)
    nlinarith only [a]
  · unfold scaledStageOutput stepOutput
    rw [zero_add]

theorem affine_graph_x_second_jet {P : ℝ} {z : Plane} (P1 : 1≤P) (hz : |z.1|≤P) :
    FiniteJetBound 2 P (Prod.fst : Plane→ℝ) z :=
  FiniteJetBound.linear (ContinuousLinearMap.fst ℝ ℝ ℝ)
    ((ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u=>by rw [one_mul]; exact norm_fst_le u)).trans P1) hz 2

/-- A applies to a graph-parametrized increment, so the base
derivative of the coefficient 2x is included. -/
theorem affine_graph_linear_second_jet {ν P J : ℝ} {z : Plane} {f : Plane→Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (P1 : 1≤P) (hz : |z.1|≤P)
    (j : FiniteJetBound 2 J f z) :
    FiniteJetBound 2 ((8*P+1)*J) (fun u=>affineGraphLinear ν u (f u)) z := by
  have P0 := zero_le_one.trans P1
  have J0 := (norm_nonneg _).trans j.value
  have x := affine_graph_x_second_jet P1 hz
  have u := secondJet_fst j
  have v := secondJet_snd j
  have a := (scalar_product_second_jet x u).smul (2:ℝ)
  rw [abs_of_nonneg zero_le_two] at a
  have b := u.smul ν
  rw [abs_of_nonneg ν0] at b
  have h := (a.sub v).mono le_rfl (by ring_nf; rfl : 2*(4*P*J)+J≤(8*P+1)*J)
  have k := b.mono le_rfl (by nlinarith only [mul_le_mul_of_nonneg_right ν1 J0,mul_nonneg P0 J0] :
    ν*J≤(8*P+1)*J)
  refine (h.prodMk k).congr_eventuallyEq (Eventually.of_forall fun u=>?_)
  apply Prod.ext
  · change (2:ℝ)*(u.1*(f u).1)-(f u).2=2*u.1*(f u).1-(f u).2
    ring
  · rfl

/-- Keep exactly the small quadratic coefficient instead of
discarding ν≤1 in the quadratic second-jet product rule. -/
theorem affine_graph_quadratic_second_jet {ν J : ℝ} {z : Plane} {f : Plane→Plane}
    (ν0 : 0≤ν) (j : FiniteJetBound 2 J f z) :
    FiniteJetBound 2 (4*ν*J^2) (fun u=>affineGraphQuadratic ν (f u)) z := by
  have J0 := (norm_nonneg _).trans j.value
  have a := (scalar_product_second_jet (secondJet_fst j) (secondJet_fst j)).smul ν
  rw [abs_of_nonneg ν0] at a
  have b : FiniteJetBound 2 (4*ν*J^2) (fun _ : Plane=>(0:ℝ)) z :=
    FiniteJetBound.const _ (by simp; positivity) 2 z
  refine ((a.mono le_rfl (by ring_nf; rfl)).prodMk b).congr_eventuallyEq (Eventually.of_forall fun u=>?_)
  apply Prod.ext
  · change ν*((f u).1*(f u).1)=ν*(f u).1^2
    ring
  · rfl

theorem affine_graph_quadratic_difference_second_jet {ν J M C : ℝ} {z : Plane} {f g : Plane→Plane}
    (ν0 : 0≤ν) (fj : FiniteJetBound 2 J f z) (gj : FiniteJetBound 2 M g z)
    (dj : FiniteJetBound 2 C (fun u=>f u-g u) z) :
    FiniteJetBound 2 (4*ν*C*(J+M)) (fun u=>affineGraphQuadratic ν (f u)-affineGraphQuadratic ν (g u)) z := by
  have J0 := (norm_nonneg _).trans fj.value
  have M0 := (norm_nonneg _).trans gj.value
  have C0 := (norm_nonneg _).trans dj.value
  have a := (scalar_product_second_jet (secondJet_fst dj) ((secondJet_fst fj).add (secondJet_fst gj))).smul ν
  rw [abs_of_nonneg ν0] at a
  have b : FiniteJetBound 2 (4*ν*C*(J+M)) (fun _ : Plane=>(0:ℝ)) z :=
    FiniteJetBound.const _ (by simp; positivity) 2 z
  refine ((a.mono le_rfl (by ring_nf; rfl)).prodMk b).congr_eventuallyEq (Eventually.of_forall fun u=>?_)
  apply Prod.ext
  · dsimp [affineGraphQuadratic,scaledRateQuadratic]
    ring
  · change (0:ℝ)=0-0
    ring

def affineSecondTangencyBudget (P B M : ℝ) : ℝ :=
  4*B^2+B+(8*P+1)*M

/-- Tangency is retained on an open neighborhood of the actual
agreement point. The small second jet of A F on the corrected
graph uses the derivative of that exact tangency equation and
the C² bound of the actual h-independent correction. -/
theorem corrected_affine_tangent_second_jet {ν h P B M : ℝ} {Sf V : Plane→ℝ} {z : Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (h1 : h^2≤1) (P1 : 1≤P) (hz : |z.1|≤P)
    (B0 : 0≤B) (M0 : 0≤M) (ref : boundedJointJet 6 B Sf) (vj : boundedJointJet 4 M V)
    (tang : ∀ᶠ u in 𝓝 z, u.1-ν*u.2+2*u.1*Sf u+ν*Sf u*axisPartial (1,0) Sf u=0) :
    FiniteJetBound 2 (ν*affineSecondTangencyBudget P B M)
      (fun u=>affineGraphLinear ν u (affineGraphConstant ν (correctedReferenceGraph Sf V ν h) u)) z := by
  let sx := axisPartial (1,0) Sf
  let e := ν*h^2
  let A := affineGraphLinear ν
  let F := affineGraphConstant ν (correctedReferenceGraph Sf V ν h)
  have e0 : 0≤e := by positivity
  have sp := jet_point (jet_mono' ref (by decide : 2≤6) le_rfl) z
  have xp := jet_point (jet_mono' (axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) ref)
    (by decide : 2≤5) le_rfl) z
  have prod := scalar_product_second_jet sp xp
  have qj := (prod.mono le_rfl (show 4*B*B≤4*B^2+B by nlinarith only [B0])).prodMk
    (sp.neg.mono le_rfl (show B≤4*B^2+B by nlinarith only [sq_nonneg B]))
  have v := jet_point (jet_mono' vj (by decide : 2≤4) le_rfl) z
  have v0 : FiniteJetBound 2 M (fun _ : Plane=>(0:ℝ)) z :=
    FiniteJetBound.const _ (by simp; exact M0) 2 z
  have j := affine_graph_linear_second_jet ν0 ν1 P1 hz (v.neg.prodMk v0)
  have a := qj.smul ν
  have b := j.smul e
  rw [abs_of_nonneg ν0] at a
  rw [abs_of_nonneg e0] at b
  have le : ν*(4*B^2+B)+e*((8*P+1)*M)≤ν*affineSecondTangencyBudget P B M := by
    have s := mul_le_mul_of_nonneg_right h1 (show 0≤ν*((8*P+1)*M) by positivity)
    unfold affineSecondTangencyBudget
    dsimp [e]
    nlinarith only [s]
  refine ((a.add b).mono le_rfl le).congr_eventuallyEq (tang.mono fun u hu=>?_)
  change ν • (Sf u*sx u,-Sf u)+e • A u (-V u,0)=A u (F u)
  apply Prod.ext
  · dsimp [A,F,sx,e,affineGraphLinear,affineGraphConstant,scaledRateLinear,scaledRateConstant,correctedReferenceGraph]
    linear_combination hu
  · dsimp [A,F,e,affineGraphLinear,affineGraphConstant,scaledRateLinear,scaledRateConstant,correctedReferenceGraph]
    ring

def weightedStageFirstSecondBudget (Bt Af J : ℝ) : ℝ :=
  2*Bt*(Bt*Af+4*J^2)

def weightedStageSecondSecondBudget (P Bt Af J : ℝ) : ℝ :=
  Bt*((8*P+1)*weightedStageFirstSecondBudget Bt Af J+4*J^2)

def weightedStageThirdSecondBudget (P Bt Af J Jf : ℝ) : ℝ :=
  Bt*((8*P+1)*weightedStageSecondSecondBudget P Bt Af J+
    4*weightedStageFirstSecondBudget Bt Af J*(J+Bt*Jf))

set_option maxHeartbeats 5000000 in
/-- The literal affine-scaled RK output, with the actual rows of
the local stage selector on a neighborhood of the graph input.
The fourth time order holds in the joint second base jet. -/
theorem weighted_affine_scaled_stage_cubic_second {n : ℕ} {T : Table n} {ν τ P Bt K L Jf Af : ℝ}
    {S : Plane→ℝ} {z : Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (P1 : 1≤P) (Bt1 : 1≤Bt) (K1 : 1≤K) (L1 : 1≤L)
    (Jf0 : 0≤Jf) (Af0 : 0≤Af)
    (t1 : |τ|≤1) (small : |τ| *Bt*K≤1/4) (smallA : |τ| *Bt*(8*P+1)≤1/2)
    (ord : orderTwo T) (row : A06.RowBound T.1 Bt) (wt : ∑ i, |T.2.1 i|≤Bt)
    (rateJet : ∀ p : State, ‖p‖≤P+1 → ∀ u : Plane, ‖u‖≤1 →
      FiniteJetBound 2 K (fun a : State×Plane=>scaledStageRate ν a.1 a.2) (p,u))
    (lip : ∀ p q : State, ‖p‖≤P+1 → ‖q‖≤P+1 → ∀ u v : Plane, ‖u‖≤1 → ‖v‖≤1 →
      ‖scaledStageRate ν p u-scaledStageRate ν q v‖≤K*max ‖p-q‖ ‖u-v‖)
    (reg : ContDiff ℝ ω (fun a : State×Plane=>scaledStageRate ν a.1 a.2))
    (sr : ContDiffAt ℝ 2 S z) (sd : ‖fderiv ℝ S z‖≤L) (sh : ‖iteratedFDeriv ℝ 2 S z‖≤L)
    (hp : ‖((z,S z):State)‖≤P)
    (fj : FiniteJetBound 2 Jf (affineGraphConstant ν S) z)
    (aj : FiniteJetBound 2 (ν*Af) (fun u=>affineGraphLinear ν u (affineGraphConstant ν S u)) z) :
    let J := 2*Bt*K*(L^2+L)
    FiniteJetBound 2 (J* |τ|) (fun u=>scaledStageOutput T ν τ (u,S u)) z ∧
    FiniteJetBound 2 (ν*weightedStageThirdSecondBudget P Bt Af J Jf* |τ|^4)
      (fun u=>scaledStageOutput T ν τ (u,S u)-
        affineThirdPolynomial ν τ (2*Cubic.alpha T+1/3) (Cubic.beta T+1/6) S u) z := by
  let t := |τ|
  let J := 2*Bt*K*(L^2+L)
  let A0 := 8*P+1
  let B1 := weightedStageFirstSecondBudget Bt Af J
  let B2 := weightedStageSecondSecondBudget P Bt Af J
  let B3 := weightedStageThirdSecondBudget P Bt Af J Jf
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
  have B10 : 0≤B1 := by unfold B1 weightedStageFirstSecondBudget; positivity
  have B20 : 0≤B2 := by unfold B2 weightedStageSecondSecondBudget weightedStageFirstSecondBudget; positivity
  have xbd : |z.1|≤P := (norm_fst_le z).trans ((norm_fst_le (lift z)).trans hp)
  obtain ⟨lr,ld,lh⟩ := graph_lift_second_bounds L1 (zero_le_one.trans L1) sr sd sh
  obtain ⟨rows,Jstage,Jout⟩ := scaled_stage_selector_second_jet (T:=T) P1 K1 Bt1 small row wt reg rateJet lip (lift z) hp
  have rlaw : ∀ᶠ u in 𝓝 z, Stages T.1 (scaledStageRate ν (lift u)) τ 0 (st u) :=
    lr.continuousAt.eventually rows
  have sj (i : Fin n) : FiniteJetBound 2 (J*t) (fun u=>st u i) z :=
    (second_jet_comp_derivatives (Jstage i) lr L1 (zero_le_one.trans L1) ld lh).mono le_rfl
      (le_of_eq (by unfold J t; ring))
  have ca (i : Fin n) : |T.2.2 i|≤Bt := by
    rw [←ord.1 i]
    exact (Finset.abs_sum_le_sum_abs ..).trans (row i)
  have ce (i : Fin n) : |τ*T.2.2 i|≤t*Bt := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ca i) t0
  have EjReg (i : Fin n) : ContDiffAt ℝ 2 (E i) z :=
    (sj i).regular.sub (fj.regular.const_smul _)
  let size := fun i : Fin n=>max ‖E i z‖ (max ‖fderiv ℝ (E i) z‖ ‖iteratedFDeriv ℝ 2 (E i) z‖)
  let sizes := insert (0:ℝ) (range size)
  let m := sSup sizes
  have sizesBound : BddAbove sizes := ((Set.finite_range size).insert 0).bddAbove
  have sizesNe : sizes.Nonempty := ⟨0,mem_insert ..⟩
  have m0 : 0≤m := le_csSup sizesBound (mem_insert ..)
  have ej0 (i : Fin n) : FiniteJetBound 2 m (E i) z := by
    have a : size i≤m := le_csSup sizesBound (mem_insert_of_mem _ (mem_range_self i))
    exact secondJet_of (EjReg i) ((le_max_left ..).trans a)
      ((le_max_left ..).trans ((le_max_right ..).trans a)) ((le_max_right ..).trans ((le_max_right ..).trans a))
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
  have ej (i : Fin n) : FiniteJetBound 2 (ν*B1*t^2) (E i) z := by
    let C := A0*m+ν*t*(Bt*Af+4*J^2)
    have C0 : 0≤C := by unfold C; positivity
    have part (i : Fin n) : FiniteJetBound 2 C
        (fun u=>A u (E i u)+(τ*T.2.2 i) • G u+Q (st u i)) z := by
      have a := affine_graph_linear_second_jet ν0 ν1 P1 xbd (ej0 i)
      have b := (aj.smul (τ*T.2.2 i)).mono le_rfl
        (mul_le_mul_of_nonneg_right (ce i) (show 0≤ν*Af by positivity))
      have c := affine_graph_quadratic_second_jet ν0 (sj i)
      refine ((a.add b).add c).mono le_rfl ?_
      unfold C A0
      have a := mul_le_mul_of_nonneg_right t1 (show 0≤4*ν*J^2*t by positivity)
      nlinarith only [a]
    have each (i : Fin n) : FiniteJetBound 2 (t*(Bt*C)) (E i) z := by
      have j := (weighted_second_jet C0 (row i) part).smul τ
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
        have b : ‖fderiv ℝ (E i) z‖≤t*(Bt*C) := by rw [←norm_iteratedFDeriv_one]; exact a.bound 1 (by decide)
        exact max_le a.value (max_le b (a.bound 2 le_rfl))
    have mbd : m≤ν*B1*t^2 := by
      have e := mul_le_mul_of_nonneg_right smallA m0
      unfold C A0 B1 weightedStageFirstSecondBudget at *
      nlinarith only [supbd,e]
    exact (ej0 i).mono le_rfl mbd
  have E2jet (i : Fin n) : FiniteJetBound 2 (ν*B2*t^3) (E2 i) z := by
    have part (j : Fin n) : FiniteJetBound 2 (A0*(ν*B1*t^2)+4*ν*(J*t)^2)
        (fun u=>A u (E j u)+Q (st u j)) z :=
      (affine_graph_linear_second_jet ν0 ν1 P1 xbd (ej j)).add (affine_graph_quadratic_second_jet ν0 (sj j))
    have j := (weighted_second_jet (by positivity : 0≤A0*(ν*B1*t^2)+4*ν*(J*t)^2) (row i) part).smul τ
    refine (j.mono le_rfl (by unfold B2 weightedStageSecondSecondBudget B1 A0 t; ring_nf; rfl)).congr_eventuallyEq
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
  have remainder (i : Fin n) : FiniteJetBound 2
      (ν*(A0*B2+4*B1*(J+Bt*Jf))*t^3)
      (fun u=>A u (E2 i u)+(Q (st u i)-Q ((τ*T.2.2 i) • F u))) z := by
    have a := affine_graph_linear_second_jet ν0 ν1 P1 xbd (E2jet i)
    have b := (fj.smul (τ*T.2.2 i)).mono le_rfl
      ((mul_le_mul_of_nonneg_right (ce i) Jf0).trans_eq (by ring : t*Bt*Jf=Bt*Jf*t))
    have c := affine_graph_quadratic_difference_second_jet ν0 (sj i) b (ej i)
    refine (a.add c).mono le_rfl ?_
    have e := mul_le_mul_of_nonneg_right ν1 (show 0≤4*ν*B1*(J+Bt*Jf)*t^3 by positivity)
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
  have j := (weighted_second_jet (show 0≤ν*(A0*B2+4*B1*(J+Bt*Jf))*t^3 by positivity) wt remainder).smul τ
  have result : FiniteJetBound 2 (ν*B3*t^4)
      (fun u=>scaledStageOutput T ν τ (lift u)-
        affineThirdPolynomial ν τ (2*Cubic.alpha T+1/3) (Cubic.beta T+1/6) S u) z := by
    refine (j.mono le_rfl (by unfold B3 weightedStageThirdSecondBudget B2 B1 A0 t; ring_nf; rfl)).congr_eventuallyEq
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
  exact ⟨(second_jet_comp_derivatives Jout lr L1 (zero_le_one.trans L1) ld lh).mono le_rfl
    (le_of_eq (by ring)),result⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
