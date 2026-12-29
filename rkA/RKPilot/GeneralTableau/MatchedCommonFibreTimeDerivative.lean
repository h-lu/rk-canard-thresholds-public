module
public import RKPilot.GeneralTableau.MatchedCommonFibreDividedDerivative
import all RKPilot.GeneralTableau.MatchedCommonAmbientFlow

/-! Variation of the actual ambient time derivative, at the
actual step h (not at the fixed upper time face H). An auxiliary
bounded rate may agree on the actual paths; no alternative time
map is selected. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

private theorem local_quadratic_hasFDerivAt {f : State→State} {p : State}
    {D : State→L[ℝ] State} {C : ℝ}
    (bd : ∀ᶠ q in 𝓝 p, ‖f q-f p-D (q-p)‖≤C*‖q-p‖^2) :
    HasFDerivAt f D p := by
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro c cp
  have t : Tendsto (fun q : State=>C*‖q-p‖) (𝓝 p) (𝓝 0) := by
    simpa using (show Continuous (fun q : State=>C*‖q-p‖) by fun_prop).continuousAt (x:=p) |>.tendsto
  filter_upwards [bd,t.eventually (gt_mem_nhds cp)] with q hq hc
  calc _≤C*‖q-p‖^2 := hq
    _=(C*‖q-p‖)*‖q-p‖ := by ring
    _≤c*‖q-p‖ := mul_le_mul_of_nonneg_right hc.le (norm_nonneg _)

set_option maxHeartbeats 4500000 in
/-- Solve only the variational equation along the already given
paths, over the actual step interval. Its identification uses a
local quadratic remainder in the initial state inside O. The
difference of two actual derivatives is bounded by 8 h K times
the initial-state difference. -/
theorem actual_time_derivative_lip_on_open {G : State→State} {g : State→ℝ→State}
    {O : Set State} {h K : ℝ} (hp : 0<h) (K1 : 1≤K) (small : 2*h*K≤1)
    (op : IsOpen O) (jet : ∀ p, FiniteJetBound 2 K G p)
    (initial : ∀ p,g p 0=p)
    (rate : ∀ p∈O, ∀ t∈Icc (-h) h, HasDerivAt (g p) (G (g p t)) t)
    (lip : ∀ p∈O, ∀ q∈O, ∀ t∈Icc (-h) h, ‖g p t-g q t‖≤2*‖p-q‖) :
    ∀ p∈O, ∀ q∈O, ‖fderiv ℝ (fun u=>g u h) p-fderiv ℝ (fun u=>g u h) q‖≤
      8*h*K*‖p-q‖ := by
  let I := Icc (-h) h
  let E := State→L[ℝ] State
  let Id : E := ContinuousLinearMap.id ℝ State
  let D := fderiv ℝ G
  have K0 := zero_le_one.trans K1
  have hsmall : h*K≤1/2 := by linarith
  have zero : (0:ℝ)∈I := ⟨by linarith,hp.le⟩
  have reg : ContDiff ℝ 2 G := contDiff_iff_contDiffAt.mpr fun p=>(jet p).regular
  have fd (p : State) : ‖D p‖≤K := by
    rw [show D p=fderiv ℝ G p from rfl,←norm_iteratedFDeriv_one]; exact (jet p).bound 1 (by decide)
  have fdlip (p q : State) : ‖D p-D q‖≤K*‖p-q‖ :=
    (convex_univ : Convex ℝ (univ:Set State)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _=>(reg.fderiv_right (m:=1) (by decide)).differentiable (by decide) x)
      (fun x _=>by rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]; exact (jet x).bound 2 le_rfl)
      (mem_univ q) (mem_univ p)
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
          (mul_le_mul_of_nonneg_right (fd _) (norm_nonneg _))
      · intro a ha
        have gc : ContinuousOn (g p) I := fun t ht=>(rate p p.property t ht).continuousAt.continuousWithinAt
        exact ((ContinuousLinearMap.compL ℝ State State State).continuous.comp_continuousOn (dc.comp_continuousOn gc)).clm_apply continuousOn_const
      · intro t ht a ha
        have na : ‖a‖≤2 := by
          have e := norm_le_norm_sub_add a Id
          rw [mem_closedBall,dist_eq_norm] at ha
          change ‖a-Id‖≤1 at ha
          linarith only [e,ha,idbd]
        exact (ContinuousLinearMap.opNorm_comp_le ..).trans
          ((mul_le_mul (fd _) na (norm_nonneg _) K0).trans_eq (by change K*2=2*K; ring))
      · change (2*K)*max (h-0) (0-(-h))≤1-0
        rw [sub_zero,zero_sub,neg_neg,max_self,sub_zero]
        nlinarith only [small]
    exact pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose var var0 vard using linPaths
  have varbd (p : O) (t : ℝ) (ht : t∈I) : ‖var p t‖≤2 := by
    have e := short_path_absorb (f:=var p) (F:=fun s=>(D (g p s)).comp (var p s)) hp
      (show (0:ℝ)≤0 from le_rfl) K0 hsmall (vard p)
      (fun s _=>by
        rw [zero_add]
        exact (ContinuousLinearMap.opNorm_comp_le ..).trans
          (mul_le_mul_of_nonneg_right (fd _) (norm_nonneg _))) t ht
    rw [var0,mul_zero,add_zero] at e
    linarith only [e,idbd]
  have varLip (p q : O) (t : ℝ) (ht : t∈I) : ‖var p t-var q t‖≤8*h*K*‖(p:State)-q‖ := by
    have e := short_path_absorb (f:=fun s=>var p s-var q s)
      (F:=fun s=>(D (g p s)).comp (var p s)-(D (g q s)).comp (var q s))
      hp (show 0≤4*K*‖(p:State)-q‖ by positivity) K0 hsmall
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
        (mul_le_mul ((fdlip _ _).trans (mul_le_mul_of_nonneg_left (lip p p.property q q.property s hs) K0))
          (varbd q s hs) (norm_nonneg _) (by positivity))
      exact (norm_add_le ..).trans ((add_le_add term1 term2).trans_eq (by ring))
  have isDer (p : O) (t : ℝ) (ht : t∈I) :
      HasFDerivAt (fun q=>g q t) (var p t) (p:State) := by
    apply local_quadratic_hasFDerivAt (C:=8*h*K)
    filter_upwards [op.mem_nhds p.property] with q hq
    let e := q-(p:State)
    let f := fun s=>g q s-g p s-var p s e
    have der (s : ℝ) (hs : s∈I) :
        HasDerivWithinAt f (G (g q s)-G (g p s)-(D (g p s)) (var p s e)) I s := by
      have d := (vard p s hs).clm_apply (hasDerivWithinAt_const s I e)
      simp only [ContinuousLinearMap.comp_apply,map_zero,add_zero] at d
      exact (((rate q hq s hs).sub (rate p p.property s hs)).hasDerivWithinAt).sub d
    have eq := short_path_absorb (f:=f) hp (show 0≤4*K*‖e‖^2 by positivity) K0 hsmall der
      (fun s hs=>?_) t ht
    · have f0 : f 0=0 := by
        dsimp only [f]
        rw [initial,initial,var0]
        change e-e=0
        exact sub_self _
      rw [f0,norm_zero,zero_add] at eq
      exact eq.trans_eq (by ring)
    · let rem := G (g q s)-G (g p s)-(D (g p s)) (g q s-g p s)
      have eq : G (g q s)-G (g p s)-(D (g p s)) (var p s e)=rem+D (g p s) (f s) := by
        simp only [rem,f,map_sub]; abel
      rw [eq]
      have re := NumericRoot.vector_quadratic_remainder (V:=G) (convex_univ : Convex ℝ univ) K0
        (fun p _=>(reg.differentiable (by decide) p).hasFDerivAt.hasFDerivWithinAt)
        (fun a _ b _=>fdlip b a) (mem_univ (g p s)) (mem_univ (g q s))
      have rbd : ‖rem‖≤4*K*‖e‖^2 := by
        calc _≤K*‖g q s-g p s‖^2 := re
          _≤K*(2*‖q-(p:State)‖)^2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (lip q hq p p.property s hs) 2) K0
          _=_ := by dsimp [e]; ring
      have cb := (ContinuousLinearMap.le_opNorm (D (g p s)) (f s)).trans
        (mul_le_mul_of_nonneg_right (fd _) (norm_nonneg _))
      exact (norm_add_le ..).trans (add_le_add rbd cb)
  intro p ps q qs
  have hm : h∈I := ⟨by linarith,le_rfl⟩
  rw [(isDer ⟨p,ps⟩ h hm).fderiv,(isDer ⟨q,qs⟩ h hm).fderiv]
  exact varLip ⟨p,ps⟩ ⟨q,qs⟩ h hm

/-- The bounded auxiliary rate is required only on the actual
paths starting on the normal strip. Its saturation agrees there;
neither the original saturation nor the actual path is replaced. -/
theorem ambient_actual_time_derivative_lip {w : Wing} {ν κ H K γ h A M : ℝ}
    {χ Sf : Plane→ℝ} {sat sat' : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    (hp : 0<h) (Hh : h≤H) (K0 : 0≤K) (M1 : 1≤M) (small : 2*h*M≤1)
    (move : h*K≤1)
    (sr : ContDiff ℝ 1 Sf) (strip : ∀ z, |Sf z|≤A)
    (same : ∀ v, |v|≤A+2 → sat' v=v)
    (tang : ∀ z, χ z≠0 → z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0)
    (jet : ∀ p, FiniteJetBound 2 M (ambientCompletedRate w ν κ χ Sf sat') p)
    (flow : AmbientTimeData w ν κ H K γ χ Sf sat g refg) :
    ∀ p∈normalOpenStrip Sf, ∀ q∈normalOpenStrip Sf,
      ‖fderiv ℝ (fun u=>g u h) p-fderiv ℝ (fun u=>g u h) q‖≤8*h*M*‖p-q‖ := by
  have op : IsOpen (normalOpenStrip Sf) := isOpen_lt
    ((continuous_snd.sub (sr.continuous.comp continuous_fst)).abs) continuous_const
  have sub (t : ℝ) (ht : t∈Icc (-h) h) : t∈Icc (-(2*H)) (2*H) :=
    ⟨by linarith only [ht.1,Hh,hp],by linarith only [ht.2,Hh,hp]⟩
  apply actual_time_derivative_lip_on_open hp M1 small op jet flow.short.initial
    (fun p ps t ht=>?_) (fun p _ q _ t ht=>flow.short.lip p q t (sub t ht))
  have ps' : p∈normalStrip Sf := (show |p.2-Sf p.1|<1 from ps).le
  have cap : |p.2|≤A+1 := by
    have a := abs_add_le (p.2-Sf p.1) (Sf p.1)
    rw [sub_add_cancel] at a
    have b : |p.2-Sf p.1|≤1 := ps'
    linarith only [a,b,strip p.1]
  have trav : ‖g p t-p‖≤1 := (flow.short.travel p t (sub t ht)).trans
    ((mul_le_mul_of_nonneg_left (abs_le.mpr ht) K0).trans (by linarith only [move]))
  have height : |(g p t).2|≤A+2 := by
    have a := abs_add_le ((g p t).2-p.2) p.2
    rw [sub_add_cancel] at a
    have b := (norm_snd_le (g p t-p)).trans trav
    change |(g p t).2-p.2|≤1 at b
    linarith only [a,b,cap]
  rw [ambient_rate_agreement tang (same _ height)]
  exact flow.exactRate p ps' t (sub t ht)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
