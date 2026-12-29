module
public import RKPilot.GeneralTableau.MatchedCommonFixedSecondSecant
import all RKPilot.GeneralTableau.MatchedCommonAmbientFlow

/-! Differentiate the actual variational trajectory. The second
application of the short-path argument is on the augmented
state (physical divided state, first variational matrix).
Only the bound of the first derivative along the existing paths
enters the step restriction; higher local bounds prove regularity. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

private theorem second_variation_hasFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E→F} {p : E} {D : E→L[ℝ] F} {C : ℝ}
    (bd : ∀ᶠ q in 𝓝 p, ‖f q-f p-D (q-p)‖≤C*‖q-p‖^2) :
    HasFDerivAt f D p := by
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro c cp
  have t : Tendsto (fun q : E=>C*‖q-p‖) (𝓝 p) (𝓝 0) := by
    simpa using (show Continuous (fun q : E=>C*‖q-p‖) by fun_prop).continuousAt (x:=p) |>.tendsto
  filter_upwards [bd,t.eventually (gt_mem_nhds cp)] with q hq hc
  calc _≤C*‖q-p‖^2 := hq
    _=(C*‖q-p‖)*‖q-p‖ := by ring
    _≤c*‖q-p‖ := mul_le_mul_of_nonneg_right hc.le (norm_nonneg _)


set_option maxHeartbeats 5500000 in
private theorem short_actual_variations {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ProperSpace X] {G : X→X} {g : X→ℝ→X} {O : Set X} {h K : ℝ}
    (hp : 0<h) (K1 : 1≤K) (small : 2*h*K≤1)
    (op : IsOpen O) (reg : ContDiff ℝ 2 G)
    (initial : ∀ p∈O,g p 0=p)
    (rate : ∀ p∈O, ∀ t∈Icc (-h) h, HasDerivWithinAt (g p) (G (g p t)) (Icc (-h) h) t)
    (fd : ∀ p∈O, ∀ t∈Icc (-h) h, ‖fderiv ℝ G (g p t)‖≤K)
    (lip : ∀ p∈O, ∃ L≥0, ∀ᶠ q in 𝓝 p,
      ∀ t∈Icc (-h) h, ‖g q t-g p t‖≤L*‖q-p‖) :
    ∃ var : X→ℝ→X→L[ℝ] X,
      (∀ p∈O, var p 0=ContinuousLinearMap.id ℝ X) ∧
      (∀ p∈O, ∀ t∈Icc (-h) h,
        HasDerivWithinAt (var p) ((fderiv ℝ G (g p t)).comp (var p t)) (Icc (-h) h) t) ∧
      (∀ p∈O, ∀ t∈Icc (-h) h, ‖var p t‖≤2) ∧
      (∀ p∈O, ∀ t∈Icc (-h) h, HasFDerivAt (fun q=>g q t) (var p t) p) ∧
      (∀ p∈O, ∃ C≥0, ∀ᶠ q in 𝓝 p, ∀ t∈Icc (-h) h, ‖var q t-var p t‖≤C*‖q-p‖) := by
  classical
  let I := Icc (-h) h
  let E := X→L[ℝ] X
  let Id : E := ContinuousLinearMap.id ℝ X
  let D := fderiv ℝ G
  have K0 := zero_le_one.trans K1
  have hsmall : h*K≤1/2 := by linarith
  have zero : (0:ℝ)∈I := ⟨by linarith,hp.le⟩
  have idbd : ‖Id‖≤1 := ContinuousLinearMap.norm_id_le
  have dc : Continuous D := reg.continuous_fderiv (by decide)
  have linPaths (p : O) : ∃ a : ℝ→E, a 0=Id ∧
      ∀ t∈I, HasDerivWithinAt a ((D (g p t)).comp (a t)) I t := by
    let k2 : NNReal := ⟨2*K,by positivity⟩
    let k : NNReal := ⟨K,K0⟩
    have pl : IsPicardLindelof (fun t a=>(D (g p t)).comp a) (⟨0,zero⟩:I) Id 1 0 k2 k := by
      refine ⟨?_,?_,?_,?_⟩
      · intro t ht
        apply LipschitzOnWith.of_dist_le_mul
        intro a ha b hb
        rw [dist_eq_norm,dist_eq_norm,←ContinuousLinearMap.comp_sub]
        exact (ContinuousLinearMap.opNorm_comp_le ..).trans
          (mul_le_mul_of_nonneg_right (fd p p.property _ ht) (norm_nonneg _))
      · intro a ha
        have gc : ContinuousOn (g p) I := fun t ht=>(rate p p.property t ht).continuousWithinAt
        exact ((ContinuousLinearMap.compL ℝ X X X).continuous.comp_continuousOn (dc.comp_continuousOn gc)).clm_apply continuousOn_const
      · intro t ht a ha
        have na : ‖a‖≤2 := by
          have e := norm_le_norm_sub_add a Id
          rw [mem_closedBall,dist_eq_norm] at ha
          change ‖a-Id‖≤1 at ha
          linarith only [e,ha,idbd]
        exact (ContinuousLinearMap.opNorm_comp_le ..).trans
          ((mul_le_mul (fd p p.property _ ht) na (norm_nonneg _) K0).trans_eq (by change K*2=2*K; ring))
      · change (2*K)*max (h-0) (0-(-h))≤1-0
        rw [sub_zero,zero_sub,neg_neg,max_self,sub_zero]
        nlinarith only [small]
    exact pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose V V0 Vd using linPaths
  let var := fun (p : X) => if hp : p∈O then V ⟨p,hp⟩ else fun _=>0
  have var0 (p : X) (ps : p∈O) : var p 0=Id := by simp [var,ps,V0]
  have vard (p : X) (ps : p∈O) (t : ℝ) (ht : t∈I) :
      HasDerivWithinAt (var p) ((D (g p t)).comp (var p t)) I t := by
    simpa only [var,dite_eq_left ps] using Vd ⟨p,ps⟩ t ht
  have varbd (p : X) (ps : p∈O) (t : ℝ) (ht : t∈I) : ‖var p t‖≤2 := by
    have e := short_path_absorb (f:=var p) (F:=fun s=>(D (g p s)).comp (var p s)) hp
      (show (0:ℝ)≤0 from le_rfl) K0 hsmall (vard p ps)
      (fun s hs=>by
        rw [zero_add]
        exact (ContinuousLinearMap.opNorm_comp_le ..).trans
          (mul_le_mul_of_nonneg_right (fd p ps s hs) (norm_nonneg _))) t ht
    rw [var0 p ps,mul_zero,add_zero] at e
    linarith only [e,idbd]

  -- One compact ball is enough for all times on this trajectory
  -- and for all sufficiently close initial states.
  have localData (p : X) (ps : p∈O) :
      ∃ L≥0, ∃ C≥0, ∃ R, (∀ t∈I, g p t∈closedBall 0 R) ∧
       (∀ a b : X, a∈closedBall 0 R → b∈closedBall 0 R →
         ‖D a-D b‖≤C*‖a-b‖) ∧
       ∀ᶠ q in 𝓝 p, q∈O ∧ ∀ t∈I,
         g q t∈closedBall 0 R ∧ ‖g q t-g p t‖≤L*‖q-p‖ := by
    obtain ⟨L,L0,near⟩ := lip p ps
    have gc : ContinuousOn (g p) I := fun t ht=>(rate p ps t ht).continuousWithinAt
    obtain ⟨b,bI,top⟩ := isCompact_Icc.exists_isMaxOn ⟨0,zero⟩ gc.norm
    let R := ‖g p b‖+L+1
    have bnd (t : ℝ) (ht : t∈I) : g p t∈closedBall 0 R := by
      rw [mem_closedBall,dist_zero_right]
      exact (top ht).trans (by unfold R; linarith)
    have Dreg : ContDiff ℝ 1 D := reg.fderiv_right (by decide)
    obtain ⟨C,cb⟩ := (isCompact_closedBall (0:X) R).bddAbove_image
        (f:=fun a=>‖fderiv ℝ D a‖) ((Dreg.continuous_fderiv (by decide)).norm.continuousOn)
    let M := max 0 C
    refine ⟨L,L0,M,le_max_left ..,R,bnd,?_,?_⟩
    · intro a b ha hb
      exact (convex_closedBall (0:X) R).norm_image_sub_le_of_norm_fderiv_le
        (fun x _=>Dreg.differentiable (by decide) x)
        (fun x hx=>(cb (mem_image_of_mem _ hx)).trans (le_max_right ..)) hb ha
    · filter_upwards [near,op.mem_nhds ps,Metric.ball_mem_nhds p zero_lt_one] with q hq qs qd
      have e : ‖q-p‖<1 := by rwa [mem_ball,dist_eq_norm] at qd
      refine ⟨qs,fun t ht=>⟨?_,hq t ht⟩⟩
      rw [mem_closedBall,dist_zero_right]
      have a := norm_le_norm_sub_add (g q t) (g p t)
      have k := (hq t ht).trans (mul_le_of_le_one_right L0 e.le)
      unfold R
      have c : ‖g p t‖≤‖g p b‖ := top ht
      linarith only [a,k,c]
  have isDer (p : X) (ps : p∈O) (t : ℝ) (ht : t∈I) :
      HasFDerivAt (fun q=>g q t) (var p t) p := by
    obtain ⟨L,L0,C,C0,R,gp,fdlip,near⟩ := localData p ps
    apply second_variation_hasFDerivAt (C:=2*h*C*L^2)
    filter_upwards [near] with q hq
    let e := q-p
    let f := fun s=>g q s-g p s-var p s e
    have der (s : ℝ) (hs : s∈I) :
        HasDerivWithinAt f (G (g q s)-G (g p s)-(D (g p s)) (var p s e)) I s := by
      have d := (vard p ps s hs).clm_apply (hasDerivWithinAt_const s I e)
      simp only [ContinuousLinearMap.comp_apply,map_zero,add_zero] at d
      exact (((rate q hq.1 s hs).sub (rate p ps s hs))).sub d
    have eq := short_path_absorb (f:=f) hp (show 0≤C*L^2*‖e‖^2 by positivity) K0 hsmall der
      (fun s hs=>?_) t ht
    · have f0 : f 0=0 := by
        dsimp only [f]
        rw [initial q hq.1,initial p ps,var0 p ps]
        change e-e=0
        exact sub_self _
      rw [f0,norm_zero,zero_add] at eq
      exact eq.trans_eq (by ring)
    · let rem := G (g q s)-G (g p s)-(D (g p s)) (g q s-g p s)
      have eq : G (g q s)-G (g p s)-(D (g p s)) (var p s e)=rem+D (g p s) (f s) := by
        simp only [rem,f,map_sub]; abel
      rw [eq]
      have re := NumericRoot.vector_quadratic_remainder (V:=G) (convex_closedBall (0:X) R) C0
        (fun p _=>(reg.differentiable (by decide) p).hasFDerivAt.hasFDerivWithinAt)
        (fun a ah b bh=>fdlip b a bh ah) (gp s hs) (hq.2 s hs).1
      have rbd : ‖rem‖≤C*L^2*‖e‖^2 := by
        calc _≤C*‖g q s-g p s‖^2 := re
          _≤C*(L*‖q-p‖)^2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hq.2 s hs).2 2) C0
          _=_ := by dsimp [e]; ring
      have cb := (ContinuousLinearMap.le_opNorm (D (g p s)) (f s)).trans
        (mul_le_mul_of_nonneg_right (fd p ps s hs) (norm_nonneg _))
      exact (norm_add_le ..).trans (add_le_add rbd cb)
  refine ⟨var,var0,vard,varbd,isDer,?_⟩
  intro p ps
  obtain ⟨L,L0,C,C0,R,gp,fdlip,near⟩ := localData p ps
  refine ⟨4*h*C*L,by positivity,?_⟩
  filter_upwards [near] with q hq
  intro t ht
  have e := short_path_absorb (f:=fun s=>var q s-var p s)
    (F:=fun s=>(D (g q s)).comp (var q s)-(D (g p s)).comp (var p s))
    hp (show 0≤2*C*L*‖q-p‖ by positivity) K0 hsmall
    (fun s hs=>(vard q hq.1 s hs).sub (vard p ps s hs)) (fun s hs=>?_) t ht
  · rw [var0 q hq.1,var0 p ps,sub_self,norm_zero,zero_add] at e
    exact e.trans_eq (by ring)
  · have de : (D (g q s)).comp (var q s)-(D (g p s)).comp (var p s)=
        (D (g q s)).comp (var q s-var p s)+(D (g q s)-D (g p s)).comp (var p s) := by
      apply ContinuousLinearMap.ext; intro e; simp only [ContinuousLinearMap.comp_apply,sub_apply,add_apply,map_sub]; abel
    rw [de]
    have term1 := (ContinuousLinearMap.opNorm_comp_le (D (g q s)) (var q s-var p s)).trans
      (mul_le_mul_of_nonneg_right (fd q hq.1 s hs) (norm_nonneg _))
    have term2 := (ContinuousLinearMap.opNorm_comp_le (D (g q s)-D (g p s)) (var p s)).trans
      (mul_le_mul ((fdlip _ _ (hq.2 s hs).1 (gp s hs)).trans (mul_le_mul_of_nonneg_left (hq.2 s hs).2 C0))
        (varbd p ps s hs) (norm_nonneg _) (by positivity))
    exact (norm_add_le ..).trans ((add_le_add term1 term2).trans_eq (by ring))

set_option maxHeartbeats 5000000 in
/-- Classical second state derivative of the existing time map.
The augmented trajectory is its actual first variational path;
no new time-step selector is substituted into the completion. -/
theorem actual_short_time_c2 {G : State→State} {g : State→ℝ→State}
    {O : Set State} {h K : ℝ} (hp : 0<h) (K1 : 1≤K) (small : 10*h*K≤1)
    (op : IsOpen O) (reg : ContDiff ℝ 3 G)
    (initial : ∀ p∈O,g p 0=p)
    (rate : ∀ p∈O, ∀ t∈Icc (-h) h, HasDerivAt (g p) (G (g p t)) t)
    (fd : ∀ p∈O, ∀ t∈Icc (-h) h, ‖fderiv ℝ G (g p t)‖≤K)
    (dd : ∀ p∈O, ∀ t∈Icc (-h) h, ‖fderiv ℝ (fderiv ℝ G) (g p t)‖≤K)
    (lip : ∀ p∈O, ∀ q∈O, ∀ t∈Icc (-h) h, ‖g p t-g q t‖≤2*‖p-q‖) :
    ∀ p∈O, ContDiffAt ℝ 2 (fun q=>g q h) p := by
  let E := State→L[ℝ] State
  let X := State×E
  let I := Icc (-h) h
  let O' := O ×ˢ ball (0:E) 2
  let D := fderiv ℝ G
  let Id := ContinuousLinearMap.id ℝ State
  let G' := fun q : X=>(G q.1,(D q.1).comp q.2)
  have dr : ContDiff ℝ 2 D := reg.fderiv_right (by decide)
  have gr : ContDiff ℝ 2 G' := ((reg.of_le (by decide : (2:ℕ∞ω)≤3)).comp contDiff_fst).prodMk
    ((dr.comp contDiff_fst).clm_comp contDiff_snd)
  have K0 := zero_le_one.trans K1
  have small' : 2*h*K≤1 := by linarith only [small,mul_nonneg hp.le K0]
  obtain ⟨v,v0,vd,vbd,vread,vlip⟩ := short_actual_variations hp K1 small' op (reg.of_le (by decide))
    initial (fun p ps t ht=>(rate p ps t ht).hasDerivWithinAt) fd
    (fun p ps=>⟨2,zero_le_two,(show ∀ᶠ q in 𝓝 p, q∈O from op.mem_nhds ps).mono fun q qs t ht=>lip q qs p ps t ht⟩)
  let g' := fun q : X=>fun t=>(g q.1 t,(v q.1 t).comp q.2)
  have op' : IsOpen O' := op.prod isOpen_ball
  have init' (q : X) (qs : q∈O') : g' q 0=q := by
    change (g q.1 0,(v q.1 0).comp q.2)=q
    rw [initial q.1 qs.1,v0 q.1 qs.1,ContinuousLinearMap.id_comp]
  have rate' (q : X) (qs : q∈O') (t : ℝ) (ht : t∈I) :
      HasDerivWithinAt (g' q) (G' (g' q t)) I t := by
    have a := (vd q.1 qs.1 t ht).clm_comp (hasDerivWithinAt_const t I q.2)
    rw [ContinuousLinearMap.comp_assoc,ContinuousLinearMap.comp_zero,add_zero] at a
    exact (rate q.1 qs.1 t ht).hasDerivWithinAt.prodMk a
  have afd (q : X) (qs : q∈O') (t : ℝ) (ht : t∈I) :
      ‖fderiv ℝ G' (g' q t)‖≤5*K := by
    let y := g' q t
    have yna : ‖y.2‖≤4 := (ContinuousLinearMap.opNorm_comp_le ..).trans
      ((mul_le_mul (vbd q.1 qs.1 t ht) (mem_ball_zero_iff.mp qs.2).le
        (norm_nonneg _) zero_le_two).trans_eq (by norm_num))
    have d1 := (reg.differentiable (by decide) y.1).hasFDerivAt.comp y
      (ContinuousLinearMap.fst ℝ State E).hasFDerivAt
    have d2 := ((dr.differentiable (by decide) y.1).hasFDerivAt.comp y
      (ContinuousLinearMap.fst ℝ State E).hasFDerivAt).clm_comp
      (ContinuousLinearMap.snd ℝ State E).hasFDerivAt
    have row (u : X) : fderiv ℝ G' y u=(D y.1 u.1,
        (D y.1).comp u.2+(fderiv ℝ D y.1 u.1).comp y.2) := by
      have df : HasFDerivAt G' _ y := d1.prodMk d2
      rw [df.fderiv]
      rfl
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    change ‖fderiv ℝ G' y u‖≤_
    rw [row,norm_prod_le_iff]
    have b1 := ((D y.1).le_of_opNorm_le (fd q.1 qs.1 t ht) u.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le u) K0)
    refine ⟨b1.trans (by nlinarith only [mul_nonneg K0 (norm_nonneg u)]),?_⟩
    have b2 := ((fderiv ℝ D y.1).le_of_opNorm_le (dd q.1 qs.1 t ht) u.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le u) K0)
    have b3 := (ContinuousLinearMap.opNorm_comp_le (D y.1) u.2).trans
      (mul_le_mul (fd q.1 qs.1 t ht) (norm_snd_le u) (norm_nonneg _) K0)
    have b4 := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ D y.1 u.1) y.2).trans
      (mul_le_mul b2 yna (norm_nonneg _) (by positivity))
    exact (norm_add_le ..).trans ((add_le_add b3 b4).trans_eq (by ring))
  have alip (q : X) (qs : q∈O') :
      ∃ C≥0, ∀ᶠ p in 𝓝 q, ∀ t∈I, ‖g' p t-g' q t‖≤C*‖p-q‖ := by
    obtain ⟨C,C0,near⟩ := vlip q.1 qs.1
    refine ⟨2*C+2,by positivity,?_⟩
    filter_upwards [op'.mem_nhds qs,(continuous_fst.continuousAt (x:=q)).tendsto.eventually near] with p ps d
    intro t ht
    change ‖(g p.1 t-g q.1 t,(v p.1 t).comp p.2-(v q.1 t).comp q.2)‖≤_
    rw [norm_prod_le_iff]
    have horiz := (lip p.1 ps.1 q.1 qs.1 t ht).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (p-q)) zero_le_two)
    refine ⟨horiz.trans (by nlinarith only [mul_nonneg C0 (norm_nonneg (p-q))]),?_⟩
    have eq : (v p.1 t).comp p.2-(v q.1 t).comp q.2=
        (v p.1 t-v q.1 t).comp q.2+(v p.1 t).comp (p.2-q.2) := by
      rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub]
      abel
    rw [eq]
    have b := (ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul ((d t ht).trans (mul_le_mul_of_nonneg_left (norm_fst_le (p-q)) C0))
        (mem_ball_zero_iff.mp qs.2).le (norm_nonneg _) (by positivity))
    have e := (ContinuousLinearMap.opNorm_comp_le (v p.1 t) (p.2-q.2)).trans
      (mul_le_mul (vbd p.1 ps.1 t ht) (norm_snd_le (p-q)) (norm_nonneg _) zero_le_two)
    exact (norm_add_le ..).trans ((add_le_add b e).trans_eq (by ring))
  obtain ⟨a,_,_,_,ader,alocal⟩ := short_actual_variations (G:=G') (g:=g') (O:=O') (K:=5*K)
    hp (by linarith) (by linarith only [small]) op' gr init' rate' afd alip
  let tmap := fun p : X=>g' p h
  have ht : h∈I := ⟨by linarith,le_rfl⟩
  have ad (p : X) (ps : p∈O') : fderiv ℝ tmap p=a p h := (ader p ps h ht).fderiv
  have ar : ContDiffOn ℝ 1 tmap O' := by
    have eq : (1:ℕ∞ω)=0+1 := by decide
    rw [eq,contDiffOn_succ_iff_fderiv_of_isOpen op']
    refine ⟨fun p ps=>(ader p ps h ht).differentiableAt.differentiableWithinAt,by simp,?_⟩
    rw [contDiffOn_zero]
    intro p ps
    apply ContinuousAt.continuousWithinAt
    apply Metric.continuousAt_iff'.mpr
    intro ε ep
    obtain ⟨C,C0,near⟩ := alocal p ps
    have c : ContinuousAt (fun q : X=>C*‖q-p‖) p := by fun_prop
    have nv := c.eventually_lt (continuousAt_const (y:=ε)) (show C*‖p-p‖<ε by simpa using ep)
    filter_upwards [near,nv,op'.mem_nhds ps] with q hq n qO
    rw [dist_eq_norm,ad q qO,ad p ps]
    exact (hq h ht).trans_lt n
  have inId : Id∈ball (0:E) 2 :=
    mem_ball_zero_iff.mpr (ContinuousLinearMap.norm_id_le.trans_lt (by norm_num))
  have f1 : ContDiffOn ℝ 1 (fderiv ℝ (fun q=>g q h)) O := by
    have l : ContDiff ℝ 1 (fun p : State=>(p,Id)) := contDiff_id.prodMk contDiff_const
    have rr := ar.snd.comp l.contDiffOn (show MapsTo (fun p : State=>(p,Id)) O O' from fun p ps=>⟨ps,inId⟩)
    apply rr.congr
    intro p ps
    change fderiv ℝ (fun q=>g q h) p=(v p h).comp Id
    rw [(vread p ps h ht).fderiv,ContinuousLinearMap.comp_id]
  have rf : ContDiffOn ℝ 2 (fun q=>g q h) O := by
    have eq : (2:ℕ∞ω)=1+1 := by decide
    rw [eq,contDiffOn_succ_iff_fderiv_of_isOpen op]
    exact ⟨fun p ps=>(vread p ps h ht).differentiableAt.differentiableWithinAt,by simp,f1⟩
  exact fun p ps=>rf.contDiffAt (op.mem_nhds ps)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
