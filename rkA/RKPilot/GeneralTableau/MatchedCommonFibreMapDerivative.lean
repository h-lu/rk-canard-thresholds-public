module
public import RKPilot.GeneralTableau.MatchedCommonFibreTimeDerivative
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap

/-! Glue the actual RK and ambient-time derivative variations
on the retained fibre. All derivative columns are compared
at the two normal inputs, including the derivative of the
defect cutoff. Then project to the corrected graph height. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def completedFibreMapBudget (Cr Cf K Q : ℝ) : ℝ :=
  Cr+2*Cf+Q*(Cr+2*K)

set_option maxHeartbeats 5000000 in
/-- The derivative of the literal completed map changes by
O(h) times the fibre distance, including at cutoff boundary zeros.
The RK germ is needed only inside the closed defect support. -/
theorem actual_completed_fibre_map_derivative_lip {n : ℕ} {T : Table n} {U : Uniform} {w : Wing}
    {m ν h A P₀ Cr Cf K Q : ℝ} {Sf : Plane→ℝ} {RK time : State→State}
    (buf : CompletionBuffer U w m) (valid : U.valid) (ms : m≤U.δ/512)
    (h0 : 0≤h) (Cr0 : 0≤Cr) (Cf0 : 0≤Cf) (K0 : 0≤K) (Q0 : 0≤Q)
    (sr : ContDiff ℝ 1 Sf) (strip : ∀ z, |Sf z|≤A)
    (sample : ∀ p∈ambientSample U A, ‖p‖<P₀)
    (cut : boundedJointJet 1 Q buf.χ₀)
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
    ∀ p∈normalOpenStrip Sf, ∀ q∈normalOpenStrip Sf, p.1=q.1 →
      ‖fderiv ℝ P p-fderiv ℝ P q‖≤completedFibreMapBudget Cr Cf K Q*h*‖p-q‖ := by
  let P := ambientCommonMap buf.χ₀ Sf RK time
  let R := scaledDividedMap T ν (w.sign*h)
  let χ := fun p : State=>buf.χ₀ p.1
  let J := ContinuousLinearMap.fst ℝ Plane ℝ
  have J1 : ‖J‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u=>by
    rw [one_mul]; exact norm_fst_le u
  have cr : ContDiff ℝ 1 χ := cut.1.comp contDiff_fst
  have cder (p : State) : fderiv ℝ χ p=(fderiv ℝ buf.χ₀ p.1).comp J :=
    (((cut.1.differentiable (by decide) p.1).hasFDerivAt).comp p J.hasFDerivAt).fderiv
  have cb (p : State) : ‖fderiv ℝ χ p‖≤Q := by
    rw [cder]
    have a := (jet_point cut p.1).bound 1 le_rfl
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
  dsimp only
  intro p ps q qs same
  have dtime := tdiff p ps q qs
  by_cases hs : p.1∈tsupport buf.χ₀
  · have hq : q.1∈tsupport buf.χ₀ := same ▸ hs
    have pb := sample p (defect_base_in_sample valid ms (defect_tsupport_subset buf hs) (cap p ps))
    have qb := sample q (defect_base_in_sample valid ms (defect_tsupport_subset buf hq) (cap q qs))
    have cc : χ p=χ q := congrArg buf.χ₀ same
    have cd : fderiv ℝ χ p=fderiv ℝ χ q := by rw [cder,cder,same]
    have χ1 : |χ p|≤1 := by rw [abs_of_nonneg (buf.range₀ p.1).1]; exact (buf.range₀ p.1).2
    have d (u : State) (us : u∈normalOpenStrip Sf) (ub : ‖u‖<P₀) :
        fderiv ℝ P u=fderiv ℝ time u+χ u • (fderiv ℝ R u-fderiv ℝ time u)+
          (fderiv ℝ χ u).smulRight (R u-time u) := by
      have j := ((cr.differentiable (by decide) u).hasFDerivAt.smul
        ((rr u ub).hasFDerivAt.sub (tr.differentiable (by decide) u).hasFDerivAt))
      have e := ((tr.differentiable (by decide) u).hasFDerivAt.add j).congr_of_eventuallyEq (eqGerm u us)
      change fderiv ℝ P u=_ 
      rw [e.fderiv]
      abel
    have eq :
        fderiv ℝ P p-fderiv ℝ P q=
          (fderiv ℝ time p-fderiv ℝ time q)+
          χ p • ((fderiv ℝ R p-fderiv ℝ R q)-(fderiv ℝ time p-fderiv ℝ time q))+
          (fderiv ℝ χ p).smulRight ((R p-time p)-(R q-time q)) := by
      rw [d p ps pb,d q qs qb,←cc,←cd]
      apply ContinuousLinearMap.ext
      intro u
      simp only [sub_apply,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_sub]
      abel
    have e := rd p q pb qb
    have v : ‖(R p-time p)-(R q-time q)‖≤(Cr+2*K)*h*‖p-q‖ := by
      rw [show (R p-time p)-(R q-time q)=((R p-p)-(R q-q))-((time p-p)-(time q-q)) by abel]
      exact (norm_sub_le ..).trans ((add_le_add (rl p q pb qb) (tl p q)).trans_eq (by ring))
    rw [eq]
    have a := (norm_sub_le (fderiv ℝ R p-fderiv ℝ R q) (fderiv ℝ time p-fderiv ℝ time q)).trans (add_le_add e dtime)
    have b : ‖χ p • ((fderiv ℝ R p-fderiv ℝ R q)-(fderiv ℝ time p-fderiv ℝ time q))‖≤Cr*h*‖p-q‖+Cf*h*‖p-q‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul χ1 a (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have c : ‖(fderiv ℝ χ p).smulRight ((R p-time p)-(R q-time q))‖≤Q*((Cr+2*K)*h*‖p-q‖) := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (cb p) v (norm_nonneg _) Q0
    exact ((norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)).trans
      ((add_le_add (add_le_add dtime b) c).trans_eq (by unfold completedFibreMapBudget; ring))
  · have hq : q.1∉tsupport buf.χ₀ := by rwa [←same]
    have eq (u : State) (us : u∈normalOpenStrip Sf) (hs : u.1∉tsupport buf.χ₀) :
        P=ᶠ[𝓝 u] time := by
      have z : buf.χ₀=ᶠ[𝓝 u.1] (0:Plane→ℝ) := notMem_tsupport_iff_eventuallyEq.mp hs
      have ze := (continuous_fst.continuousAt (x:=u)).eventually z
      filter_upwards [eqGerm u us,ze] with v hv hz
      have hzero : χ v=0 := hz
      change P v=time v+χ v • (R v-time v) at hv
      rw [hzero,zero_smul,add_zero] at hv
      exact hv
    rw [(eq p ps hs).fderiv_eq,(eq q qs hq).fderiv_eq]
    exact dtime.trans (by
      unfold completedFibreMapBudget
      have a := mul_nonneg (show 0≤Cr+Cf+Q*(Cr+2*K) by positivity) (show 0≤h*‖p-q‖ by positivity)
      nlinarith only [a])

/-- The base argument in the relative normal output is not fixed
under a vertical input displacement. Its change has size ν h. -/
theorem numerical_base_same_fibre_bound {P : State→State} {A k : ℝ}
    (jet : ∀ p : State, |p.2|<A+2 → FiniteJetBound 1 k (fun q=>(P q).1-q.1) p)
    {p q : State} (hp : |p.2|≤A+1) (hq : |q.2|≤A+1) (same : p.1=q.1) :
    ‖(P p).1-(P q).1‖≤k*‖p-q‖ := by
  let S : Set State := univ ×ˢ Icc (-(A+1)) (A+1)
  have cv : Convex ℝ S := (convex_univ : Convex ℝ (univ:Set Plane)).prod (convex_Icc ..)
  have sub (z : State) (hz : z∈S) : |z.2|<A+2 := (abs_le.mpr hz.2).trans_lt (by linarith)
  have e := cv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz=>(jet z (sub z hz)).regular.differentiableAt (by decide))
    (fun z hz=>by rw [←norm_iteratedFDeriv_one]; exact (jet z (sub z hz)).bound 1 le_rfl)
    (show q∈S from ⟨mem_univ _,abs_le.mp hq⟩) (show p∈S from ⟨mem_univ _,abs_le.mp hp⟩)
  change ‖((P p).1-p.1)-((P q).1-q.1)‖≤_ at e
  rw [same,show (P p).1-q.1-((P q).1-q.1)=(P p).1-(P q).1 by abel] at e
  exact e

def correctedNormalFibreBudget (C L M D : ℝ) : ℝ :=
  (1+L)*C+M*D*(1+D)

set_option maxHeartbeats 4500000 in
/-- Project the full ambient derivative variation onto the
corrected graph's normal output. The extra term from DSc at
the two *different numerical targets* costs order νh, not a
bare derivative-Lipschitz constant. -/
theorem actual_corrected_normal_fibre_derivative_lip {P : State→State} {Sc Sf : Plane→ℝ}
    {ν h A D C L M : ℝ} (ν0 : 0≤ν) (ν1 : ν≤1) (h0 : 0≤h) (h1 : h≤1)
    (D0 : 0≤D) (_C0 : 0≤C) (L0 : 0≤L) (M0 : 0≤M)
    (cr : ContDiff ℝ 1 Sc) (sl : ∀ z, ‖fderiv ℝ Sc z‖≤L)
    (scLip : ∀ z u, ‖fderiv ℝ Sc z-fderiv ℝ Sc u‖≤M*‖z-u‖)
    (strip : ∀ z, |Sf z|≤A)
    (mapjets : ∀ p : State, |p.2|<A+2 →
      FiniteJetBound 1 (D*h) (fun q=>P q-q) p ∧
      FiniteJetBound 1 (ν*D*h) (fun q=>(P q).1-q.1) p)
    (md : ∀ p∈normalOpenStrip Sf, ∀ q∈normalOpenStrip Sf, p.1=q.1 →
      ‖fderiv ℝ P p-fderiv ℝ P q‖≤C*h*‖p-q‖) :
    ∀ p∈normalOpenStrip Sf, ∀ q∈normalOpenStrip Sf, p.1=q.1 →
      ‖fderiv ℝ (relativeNormalOutput Sc P) p-fderiv ℝ (relativeNormalOutput Sc P) q‖≤
        correctedNormalFibreBudget C L M D*h*‖p-q‖ := by
  let f := relativeNormalOutput Sc P
  let B := fun p=>fderiv ℝ (fun q=>(P q).1) p
  let Y := fun p=>fderiv ℝ (fun q=>(P q).2) p
  let Jb := ContinuousLinearMap.fst ℝ Plane ℝ
  let Jy := ContinuousLinearMap.snd ℝ Plane ℝ
  have Jb1 : ‖Jb‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p=>by
    rw [one_mul]; exact norm_fst_le p
  have Jy1 : ‖Jy‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p=>by
    rw [one_mul]; exact norm_snd_le p
  have cap (p : State) (ps : p∈normalOpenStrip Sf) : |p.2|≤A+1 := by
    have a := abs_add_le (p.2-Sf p.1) (Sf p.1)
    rw [sub_add_cancel] at a
    have b : |p.2-Sf p.1|<1 := ps
    linarith only [a,b,strip p.1]
  have bj (p : State) (ps : p∈normalOpenStrip Sf) := (mapjets p ((cap p ps).trans_lt (by linarith))).2
  have pr (p : State) (ps : p∈normalOpenStrip Sf) : DifferentiableAt ℝ P p := by
    have r := ((mapjets p ((cap p ps).trans_lt (by linarith))).1.regular.add (contDiffAt_id (x:=p)))
    exact (r.congr_of_eventuallyEq (Eventually.of_forall fun u=>show P u=P u-u+u by abel)).differentiableAt (by decide)
  have baseD (p : State) (ps : p∈normalOpenStrip Sf) : B p=Jb.comp (fderiv ℝ P p) :=
    (pr p ps).hasFDerivAt.fst.fderiv
  have heightD (p : State) (ps : p∈normalOpenStrip Sf) : Y p=Jy.comp (fderiv ℝ P p) :=
    (pr p ps).hasFDerivAt.snd.fderiv
  have baseB (p : State) (ps : p∈normalOpenStrip Sf) : ‖B p‖≤1+ν*D*h := by
    have eq : fderiv ℝ (fun q=>(P q).1-q.1) p=B p-Jb := by
      rw [baseD p ps]
      exact ((pr p ps).hasFDerivAt.fst.sub Jb.hasFDerivAt).fderiv
    have b := (bj p ps).bound 1 le_rfl
    rw [norm_iteratedFDeriv_one,eq] at b
    exact (norm_le_norm_sub_add (B p) Jb).trans ((add_le_add b Jb1).trans_eq (add_comm _ _))
  have fd (p : State) (ps : p∈normalOpenStrip Sf) :
      fderiv ℝ f p=Y p-(fderiv ℝ Sc (P p).1).comp (B p) := by
    have d := ((cr.differentiable (by decide) (P p).1).hasFDerivAt.comp p (pr p ps).hasFDerivAt.fst)
    rw [baseD p ps,heightD p ps]
    exact ((pr p ps).hasFDerivAt.snd.sub d).fderiv
  intro p ps q qs same
  have dd := md p ps q qs same
  have b : ‖B p-B q‖≤C*h*‖p-q‖ := by
    rw [baseD p ps,baseD q qs,←ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans ((mul_le_mul Jb1 dd (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have y : ‖Y p-Y q‖≤C*h*‖p-q‖ := by
    rw [heightD p ps,heightD q qs,←ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans ((mul_le_mul Jy1 dd (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have bs := numerical_base_same_fibre_bound (fun u hu=>(mapjets u hu).2) (cap p ps) (cap q qs) same
  let a := fderiv ℝ Sc (P p).1
  let c := fderiv ℝ Sc (P q).1
  have ac : ‖a-c‖≤M*(ν*D*h*‖p-q‖) := (scLip (P p).1 (P q).1).trans (mul_le_mul_of_nonneg_left bs M0)
  have bb : ‖B p‖≤1+D := (baseB p ps).trans (by
    have e := mul_le_mul ν1 h1 h0 zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_right e D0])
  have eq : a.comp (B p)-c.comp (B q)=(a-c).comp (B p)+c.comp (B p-B q) := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [ContinuousLinearMap.comp_apply,sub_apply,add_apply,map_sub]; abel
  have prod : ‖a.comp (B p)-c.comp (B q)‖≤(M*D*(1+D)+L*C)*h*‖p-q‖ := by
    rw [eq]
    have e := mul_le_mul_of_nonneg_right ν1 (show 0≤M*D*h*‖p-q‖*(1+D) by positivity)
    calc _≤‖(a-c).comp (B p)‖+‖c.comp (B p-B q)‖ := norm_add_le ..
      _≤(M*(ν*D*h*‖p-q‖))*(1+D)+L*(C*h*‖p-q‖) :=
        add_le_add ((ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul ac bb (norm_nonneg _) (by positivity)))
          ((ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul (sl _) b (norm_nonneg _) L0))
      _≤_ := by nlinarith only [e]
  change ‖fderiv ℝ f p-fderiv ℝ f q‖≤_
  rw [fd p ps,fd q qs,show Y p-a.comp (B p)-(Y q-c.comp (B q))=
    (Y p-Y q)-(a.comp (B p)-c.comp (B q)) by abel]
  exact (norm_sub_le ..).trans ((add_le_add y prod).trans_eq (by unfold correctedNormalFibreBudget; ring))

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
