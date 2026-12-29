module
public import RKPilot.GeneralTableau.MatchedCommonFibreMapDerivative
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap

/-! Full joint derivative variation of the actual common map on
its open normal strip. The cutoff, including its derivative,
must now vary with both base coordinates. The RK derivative
is used only on the certified closed support; outside it the
actual time map is the exact germ. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def completedJointMapBudget (Cr Cf K Q : ℝ) : ℝ :=
  Cr+2*Cf+3*Q*(Cr+2*K)

set_option maxHeartbeats 5000000 in
/-- The derivative of the literal completed map changes by
O(h) times the joint input distance, including at cutoff boundary zeros.
The RK germ is needed only inside the closed defect support. -/
theorem actual_completed_joint_map_derivative_lip {n : ℕ} {T : Table n} {U : Uniform} {w : Wing}
    {m ν h A P₀ Cr Cf K Q : ℝ} {Sf : Plane→ℝ} {RK time : State→State}
    (buf : CompletionBuffer U w m) (valid : U.valid) (ms : m≤U.δ/512)
    (h0 : 0≤h) (Cr0 : 0≤Cr) (Cf0 : 0≤Cf) (K0 : 0≤K) (Q0 : 0≤Q)
    (sr : ContDiff ℝ 1 Sf) (strip : ∀ z, |Sf z|≤A)
    (sample : ∀ p∈ambientSample U A, ‖p‖<P₀)
    (cut : boundedJointJet 2 Q buf.χ₀)
    (tr : ContDiff ℝ 1 time)
    (tinc : ∀ p, FiniteJetBound 1 (2*K*h) (fun q=>time q-q) p)
    (tdiff : ∀ p∈normalOpenStrip Sf, ∀ q∈normalOpenStrip Sf,
      ‖fderiv ℝ time p-fderiv ℝ time q‖≤Cf*h*‖p-q‖)
    (rinc : ∀ p, ‖p‖<P₀ → FiniteJetBound 2 (Cr*h) (fun q=>scaledDividedMap T ν (w.sign*h) q-q) p)
    (anchor : ∀ p : State, |p.2|<A+2 →
      anchoredDifference buf.χ₀ Sf (localDifference RK time) p=
        maskedDifference buf.χ₀ (localDifference RK time) p)
    (actual : ∀ p∈normalStrip Sf, buf.χ₀ p.1≠0 → RK p=scaledDividedMap T ν (w.sign*h) p) :
    let P := ambientCommonMap buf.χ₀ Sf RK time
    ∀ p∈normalOpenStrip Sf, ∀ q∈normalOpenStrip Sf,
      ‖fderiv ℝ P p-fderiv ℝ P q‖≤completedJointMapBudget Cr Cf K Q*h*‖p-q‖ := by
  let P := ambientCommonMap buf.χ₀ Sf RK time
  let R := scaledDividedMap T ν (w.sign*h)
  let χ := fun p : State=>buf.χ₀ p.1
  let J := ContinuousLinearMap.fst ℝ Plane ℝ
  have J1 : ‖J‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u=>by
    rw [one_mul]; exact norm_fst_le u
  have cr : ContDiff ℝ 2 χ := cut.1.comp contDiff_fst
  have cder (p : State) : fderiv ℝ χ p=(fderiv ℝ buf.χ₀ p.1).comp J :=
    (((cut.1.differentiable (by decide) p.1).hasFDerivAt).comp p J.hasFDerivAt).fderiv
  have cb (p : State) : ‖fderiv ℝ χ p‖≤Q := by
    rw [cder]
    have a := (jet_point cut p.1).bound 1 (by decide)
    rw [norm_iteratedFDeriv_one] at a
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans ((mul_le_mul a J1 (norm_nonneg _) Q0).trans_eq (mul_one _))
  have op : IsOpen (normalOpenStrip Sf) :=
    isOpen_lt (continuous_snd.sub (sr.continuous.comp continuous_fst)).abs continuous_const
  have closed (p : State) (ps : p∈normalOpenStrip Sf) : p∈normalStrip Sf :=
    (show |p.2-Sf p.1|<1 from ps).le
  have cap (p : State) (ps : p∈normalOpenStrip Sf) : |p.2|<A+2 := by
    have a := abs_add_le (p.2-Sf p.1) (Sf p.1)
    rw [sub_add_cancel] at a
    have b : |p.2-Sf p.1|≤1 := closed p ps
    linarith only [a,b,strip p.1]
  have agreement (p : State) (ps : p∈normalOpenStrip Sf) :
      P p=time p+χ p • (R p-time p) := by
    unfold P ambientCommonMap commonMap
    rw [anchor p (cap p ps)]
    change time p+χ p • (RK p-time p)=_
    by_cases hz : buf.χ₀ p.1=0
    · have z : χ p=0 := hz
      simp [z]
    · rw [actual p (closed p ps) hz]
  have eqGerm (p : State) (ps : p∈normalOpenStrip Sf) :
      P=ᶠ[𝓝 p] fun u=>time u+χ u • (R u-time u) :=
    (show ∀ᶠ u in 𝓝 p,u∈normalOpenStrip Sf from op.mem_nhds ps).mono agreement
  have rr (p : State) (hp : ‖p‖<P₀) : DifferentiableAt ℝ R p := by
    have r := ((rinc p hp).regular.of_le (by decide : (1:ℕ∞ω)≤2)).add (contDiffAt_id (x:=p))
    exact (r.congr_of_eventuallyEq (Eventually.of_forall fun u=>show R u=R u-u+u by abel)).differentiableAt (by decide)
  have rd (p q : State) (hp : ‖p‖<P₀) (hq : ‖q‖<P₀) : ‖fderiv ℝ R p-fderiv ℝ R q‖≤Cr*h*‖p-q‖ := by
    have b := second_jet_derivative_lip_on_ball rinc p q hp hq
    have eq (p : State) (hp : ‖p‖<P₀) : fderiv ℝ (fun u=>R u-u) p=
        fderiv ℝ R p-ContinuousLinearMap.id ℝ State :=
      ((rr p hp).hasFDerivAt.sub (hasFDerivAt_id p)).fderiv
    rw [eq p hp,eq q hq,show (fderiv ℝ R p-ContinuousLinearMap.id ℝ State)-
        (fderiv ℝ R q-ContinuousLinearMap.id ℝ State)=fderiv ℝ R p-fderiv ℝ R q by abel] at b
    exact b
  have rl (p q : State) (hp : ‖p‖<P₀) (hq : ‖q‖<P₀) :
      ‖(R p-p)-(R q-q)‖≤Cr*h*‖p-q‖ :=
    (convex_ball (0:State) P₀).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(rinc x (by simpa using hx)).regular.differentiableAt (by decide))
      (fun x hx=>by rw [←norm_iteratedFDeriv_one]; exact (rinc x (by simpa using hx)).bound 1 (by decide))
      (show q∈ball 0 P₀ by simpa using hq) (show p∈ball 0 P₀ by simpa using hp)
  have tl (p q : State) : ‖(time p-p)-(time q-q)‖≤2*K*h*‖p-q‖ :=
    (convex_univ : Convex ℝ (univ:Set State)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _=>(tinc x).regular.differentiableAt (by decide))
      (fun x _=>by rw [←norm_iteratedFDeriv_one]; exact (tinc x).bound 1 le_rfl)
      (mem_univ q) (mem_univ p)

  have χval (p : State) : |χ p|≤1 := by
    rw [abs_of_nonneg (buf.range₀ p.1).1]
    exact (buf.range₀ p.1).2
  have χlip (p q : State) : |χ p-χ q|≤Q*‖p-q‖ := by
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (univ : Set State)).norm_image_sub_le_of_norm_fderiv_le
        (fun x _=>cr.differentiable (by decide) x) (fun x _=>cb x) (mem_univ q) (mem_univ p)
  have χdlip (p q : State) : ‖fderiv ℝ χ p-fderiv ℝ χ q‖≤Q*‖p-q‖ := by
    have d := (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (f:=fderiv ℝ buf.χ₀)
      (fun x _=>(cut.1.fderiv_right (m:=1) (by decide)).differentiable (by decide) x)
      (fun x _=>by
        rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
        exact (jet_point cut x).bound 2 le_rfl)
      (mem_univ q.1) (mem_univ p.1)
    rw [cder,cder,←ContinuousLinearMap.sub_comp]
    calc _≤‖fderiv ℝ buf.χ₀ p.1-fderiv ℝ buf.χ₀ q.1‖*‖J‖ := ContinuousLinearMap.opNorm_comp_le ..
      _≤Q*‖p.1-q.1‖*1 := mul_le_mul d J1 (norm_nonneg _) (by positivity)
      _≤_ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (norm_fst_le (p-q)) Q0
  have d (u : State) (us : u∈normalOpenStrip Sf) (ub : ‖u‖<P₀) :
      fderiv ℝ P u=fderiv ℝ time u+χ u • (fderiv ℝ R u-fderiv ℝ time u)+
        (fderiv ℝ χ u).smulRight (R u-time u) := by
    have j := ((cr.differentiable (by decide) u).hasFDerivAt.smul
      ((rr u ub).hasFDerivAt.sub (tr.differentiable (by decide) u).hasFDerivAt))
    have e := ((tr.differentiable (by decide) u).hasFDerivAt.add j).congr_of_eventuallyEq (eqGerm u us)
    rw [e.fderiv]
    abel
  have outside (u : State) (us : u∈normalOpenStrip Sf) (hs : u.1∉tsupport buf.χ₀) :
      fderiv ℝ P u=fderiv ℝ time u ∧ χ u=0 ∧ fderiv ℝ χ u=0 := by
    have z : buf.χ₀=ᶠ[𝓝 u.1] (0:Plane→ℝ) := notMem_tsupport_iff_eventuallyEq.mp hs
    have ze : χ=ᶠ[𝓝 u] (0:State→ℝ) :=
      (continuous_fst.continuousAt (x:=u)).eventually z
    have eq : P=ᶠ[𝓝 u] time := by
      filter_upwards [eqGerm u us,ze] with v hv hz
      change χ v=0 at hz
      change P v=time v+χ v • (R v-time v) at hv
      rwa [hz,zero_smul,add_zero] at hv
    exact ⟨eq.fderiv_eq,ze.eq_of_nhds,ze.fderiv_eq.trans (show fderiv ℝ (fun _ : State => (0:ℝ)) u=0 by simp)⟩
  have rb (u : State) (ub : ‖u‖<P₀) : ‖fderiv ℝ R u-fderiv ℝ time u‖≤(Cr+2*K)*h := by
    have e := (rinc u ub).bound 1 (by decide)
    have f := (tinc u).bound 1 le_rfl
    rw [norm_iteratedFDeriv_one] at e
    change ‖fderiv ℝ (R-id) u‖≤Cr*h at e
    rw [((rr u ub).hasFDerivAt.sub (hasFDerivAt_id u)).fderiv] at e
    rw [norm_iteratedFDeriv_one] at f
    change ‖fderiv ℝ (time-id) u‖≤2*K*h at f
    rw [((tr.differentiable (by decide) u).hasFDerivAt.sub (hasFDerivAt_id u)).fderiv] at f
    rw [show fderiv ℝ R u-fderiv ℝ time u=
        (fderiv ℝ R u-ContinuousLinearMap.id ℝ State)-(fderiv ℝ time u-ContinuousLinearMap.id ℝ State) by abel]
    exact (norm_sub_le ..).trans ((add_le_add e f).trans_eq (by ring))
  have vb (u : State) (ub : ‖u‖<P₀) : ‖R u-time u‖≤(Cr+2*K)*h := by
    rw [show R u-time u=(R u-u)-(time u-u) by abel]
    exact (norm_sub_le ..).trans ((add_le_add (rinc u ub).value (tinc u).value).trans_eq (by ring))
  have partialSupport (p : State) (ps : p∈normalOpenStrip Sf) (hs : p.1∈tsupport buf.χ₀)
      (q : State) (qs : q∈normalOpenStrip Sf) (hq : q.1∉tsupport buf.χ₀) :
      ‖fderiv ℝ P p-fderiv ℝ P q‖≤completedJointMapBudget Cr Cf K Q*h*‖p-q‖ := by
    have pb := sample p (defect_base_in_sample valid ms (defect_tsupport_subset buf hs) (cap p ps))
    obtain ⟨oq,cq,dq⟩ := outside q qs hq
    have c := χlip p q
    have e := χdlip p q
    rw [cq,sub_zero] at c
    rw [dq,sub_zero] at e
    rw [d p ps pb,oq,show fderiv ℝ time p+χ p • (fderiv ℝ R p-fderiv ℝ time p)+
      (fderiv ℝ χ p).smulRight (R p-time p)-fderiv ℝ time q=
      (fderiv ℝ time p-fderiv ℝ time q)+χ p • (fderiv ℝ R p-fderiv ℝ time p)+
      (fderiv ℝ χ p).smulRight (R p-time p) by abel]
    have j : ‖χ p • (fderiv ℝ R p-fderiv ℝ time p)‖≤(Q*‖p-q‖)*((Cr+2*K)*h) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul c (rb p pb) (norm_nonneg _) (by positivity)
    have k : ‖(fderiv ℝ χ p).smulRight (R p-time p)‖≤(Q*‖p-q‖)*((Cr+2*K)*h) := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul e (vb p pb) (norm_nonneg _) (by positivity)
    calc _≤‖fderiv ℝ time p-fderiv ℝ time q‖+
          ‖χ p • (fderiv ℝ R p-fderiv ℝ time p)‖+‖(fderiv ℝ χ p).smulRight (R p-time p)‖ :=
            (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
      _≤Cf*h*‖p-q‖+(Q*‖p-q‖)*((Cr+2*K)*h)+(Q*‖p-q‖)*((Cr+2*K)*h) :=
        add_le_add (add_le_add (tdiff p ps q qs) j) k
      _≤_ := by
        unfold completedJointMapBudget
        nlinarith only [mul_nonneg (show 0≤Cr+Cf+Q*(Cr+2*K) by positivity) (show 0≤h*‖p-q‖ by positivity)]
  dsimp only
  intro p ps q qs
  have dtime := tdiff p ps q qs
  by_cases hs : p.1∈tsupport buf.χ₀
  · by_cases hq : q.1∈tsupport buf.χ₀
    · have pb := sample p (defect_base_in_sample valid ms (defect_tsupport_subset buf hs) (cap p ps))
      have qb := sample q (defect_base_in_sample valid ms (defect_tsupport_subset buf hq) (cap q qs))
      let A := fun u=>fderiv ℝ R u-fderiv ℝ time u
      let B := fun u=>R u-time u
      have a : ‖A p-A q‖≤(Cr+Cf)*h*‖p-q‖ := by
        rw [show A p-A q=(fderiv ℝ R p-fderiv ℝ R q)-(fderiv ℝ time p-fderiv ℝ time q) by unfold A; abel]
        exact (norm_sub_le ..).trans ((add_le_add (rd p q pb qb) dtime).trans_eq (by ring))
      have b : ‖B p-B q‖≤(Cr+2*K)*h*‖p-q‖ := by
        rw [show B p-B q=((R p-p)-(R q-q))-((time p-p)-(time q-q)) by unfold B; abel]
        exact (norm_sub_le ..).trans ((add_le_add (rl p q pb qb) (tl p q)).trans_eq (by ring))
      have eq₁ : χ p • A p-χ q • A q=χ p • (A p-A q)+(χ p-χ q) • A q := by
        apply ContinuousLinearMap.ext
        intro v
        simp only [sub_apply, add_apply, smul_apply]
        module
      have eq₂ : (fderiv ℝ χ p).smulRight (B p)-(fderiv ℝ χ q).smulRight (B q)=
          (fderiv ℝ χ p).smulRight (B p-B q)+(fderiv ℝ χ p-fderiv ℝ χ q).smulRight (B q) := by
        apply ContinuousLinearMap.ext
        intro v
        simp only [sub_apply,add_apply,ContinuousLinearMap.smulRight_apply,smul_sub,sub_smul]
        abel
      have j : ‖χ p • A p-χ q • A q‖≤(Cr+Cf+Q*(Cr+2*K))*h*‖p-q‖ := by
        rw [eq₁]
        refine (norm_add_le ..).trans ?_
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
        calc
          _≤1*((Cr+Cf)*h*‖p-q‖)+(Q*‖p-q‖)*((Cr+2*K)*h) :=
            add_le_add (mul_le_mul (χval p) a (norm_nonneg _) zero_le_one)
              (mul_le_mul (χlip p q) (rb q qb) (norm_nonneg _) (by positivity))
          _=_ := by ring
      have k : ‖(fderiv ℝ χ p).smulRight (B p)-(fderiv ℝ χ q).smulRight (B q)‖≤2*Q*(Cr+2*K)*h*‖p-q‖ := by
        rw [eq₂]
        refine (norm_add_le ..).trans ?_
        rw [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_smulRight_apply]
        calc
          _≤Q*((Cr+2*K)*h*‖p-q‖)+(Q*‖p-q‖)*((Cr+2*K)*h) :=
            add_le_add (mul_le_mul (cb p) b (norm_nonneg _) Q0)
              (mul_le_mul (χdlip p q) (vb q qb) (norm_nonneg _) (by positivity))
          _=_ := by ring
      have eq : fderiv ℝ P p-fderiv ℝ P q=
          (fderiv ℝ time p-fderiv ℝ time q)+(χ p • A p-χ q • A q)+
            ((fderiv ℝ χ p).smulRight (B p)-(fderiv ℝ χ q).smulRight (B q)) := by
        rw [d p ps pb,d q qs qb]; unfold A B; abel
      change ‖fderiv ℝ P p-fderiv ℝ P q‖≤_
      rw [eq]
      exact ((norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)).trans
        ((add_le_add (add_le_add dtime j) k).trans_eq (by unfold completedJointMapBudget; ring))
    · exact partialSupport p ps hs q qs hq
  · by_cases hq : q.1∈tsupport buf.χ₀
    · change ‖fderiv ℝ P p-fderiv ℝ P q‖≤_
      rw [norm_sub_rev (fderiv ℝ P p),norm_sub_rev p]
      exact partialSupport q qs hq p ps hs
    · change ‖fderiv ℝ P p-fderiv ℝ P q‖≤_
      rw [(outside p ps hs).1,(outside q qs hq).1]
      exact dtime.trans (by
        unfold completedJointMapBudget
        nlinarith only [mul_nonneg (show 0≤Cr+Cf+3*Q*(Cr+2*K) by positivity) (show 0≤h*‖p-q‖ by positivity)])

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
