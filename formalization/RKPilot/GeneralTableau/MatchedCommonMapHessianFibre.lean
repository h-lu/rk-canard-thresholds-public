module
public import RKPilot.GeneralTableau.MatchedCommonTimeHessianVariation
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap
import all RKPilot.GeneralTableau.MatchedCommonAmbientField

/-! The Hessian difference of the actual completion, along its
retained fibre. Use normal translation of the two open-domain
germs, under which the input cutoff is exactly unchanged. This
accounts for all base and mixed terms when differentiating the
glued increment, including at zeros on the support boundary. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

private theorem translated_difference_fderiv {f : State→State} {p q : State}
    (fp : ContDiffAt ℝ 2 f p) (fq : ContDiffAt ℝ 2 f q) :
    fderiv ℝ (fun u=>f (p-q+u)-f u) q=fderiv ℝ f p-fderiv ℝ f q := by
  have v : p-q+q=p := sub_add_cancel p q
  have e := ((hasFDerivAt_id (𝕜:=ℝ) q).const_add (p-q))
  have fp' : HasFDerivAt f (fderiv ℝ f p) (p-q+q) := by rw [v]; exact (fp.differentiableAt (by decide)).hasFDerivAt
  have d := (fp'.comp q e).sub ((fq.differentiableAt (by decide)).hasFDerivAt)
  have dd : HasFDerivAt (fun u=>f (p-q+u)-f u) _ q := d
  rw [dd.fderiv,ContinuousLinearMap.comp_id]

private theorem translated_difference_hessian {f : State→State} {p q : State}
    (fp : ContDiffAt ℝ 2 f p) (fq : ContDiffAt ℝ 2 f q) :
    iteratedFDeriv ℝ 2 (fun u=>f (p-q+u)-f u) q=
      iteratedFDeriv ℝ 2 f p-iteratedFDeriv ℝ 2 f q := by
  let shift := fun u : State=>p-q+u
  have sr : ContDiffAt ℝ 2 shift q := by fun_prop
  have v : shift q=p := sub_add_cancel p q
  have fp' : ContDiffAt ℝ 2 f (shift q) := by rw [v]; exact fp
  apply ContinuousMultilinearMap.ext
  intro m
  have eq : ![m 0,m 1]=m := by funext i; fin_cases i <;> rfl
  have d := SecondVariation.sub (fp'.comp q sr) fq (m 0) (m 1)
  have c := SecondVariation.comp fp' sr (m 0) (m 1)
  have z : secondVariation shift q (m 0) (m 1)=0 :=
    SecondVariation.affine (ContinuousLinearMap.id ℝ State) (p-q) q (m 0) (m 1)
  have s : fderiv ℝ shift q=ContinuousLinearMap.id ℝ State := ((hasFDerivAt_id q).const_add (p-q)).fderiv
  rw [z,map_zero,zero_add,v,s,ContinuousLinearMap.id_apply,ContinuousLinearMap.id_apply] at c
  rw [show m= ![m 0,m 1] from eq.symm]
  change secondVariation (fun u=>f (shift u)-f u) q (m 0) (m 1)=_
  have d' : secondVariation (fun u=>f (shift u)-f u) q (m 0) (m 1)=
      secondVariation (fun u=>f (shift u)) q (m 0) (m 1)-secondVariation f q (m 0) (m 1) := d
  rw [d',c]
  rfl

private theorem translated_difference_jet {f : State→State} {p q : State} {C : ℝ}
    (fp : ContDiffAt ℝ 2 f p) (fq : ContDiffAt ℝ 2 f q)
    (val : ‖f p-f q‖≤C) (der : ‖fderiv ℝ f p-fderiv ℝ f q‖≤C)
    (hes : ‖iteratedFDeriv ℝ 2 f p-iteratedFDeriv ℝ 2 f q‖≤C) :
    FiniteJetBound 2 C (fun u=>f (p-q+u)-f u) q := by
  have sr : ContDiffAt ℝ 2 (fun u : State=>p-q+u) q := by fun_prop
  have fp' : ContDiffAt ℝ 2 f (p-q+q) := by rwa [sub_add_cancel]
  refine ⟨(fp'.comp q sr).sub fq,fun k hk=>?_⟩
  interval_cases k
  · rw [norm_iteratedFDeriv_zero,sub_add_cancel]; exact val
  · rw [norm_iteratedFDeriv_one,translated_difference_fderiv fp fq]; exact der
  · rw [translated_difference_hessian fp fq]; exact hes

private theorem mask_state_second_jet {χ : State→ℝ} {f : State→State}
    {p : State} {C D : ℝ} (cj : FiniteJetBound 2 C χ p) (fj : FiniteJetBound 2 D f p) :
    FiniteJetBound 2 (4*C*D) (fun p=>χ p • f p) p := by
  have C0 := (norm_nonneg _).trans cj.value
  have D0 := (norm_nonneg _).trans fj.value
  have base := unit_image_jet fj (ContinuousLinearMap.fst ℝ Plane ℝ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u=>by rw [one_mul]; exact norm_fst_le u)
  have x := unit_image_jet base (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u=>by rw [one_mul]; exact norm_fst_le u)
  have l := unit_image_jet base (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u=>by rw [one_mul]; exact norm_snd_le u)
  have v := unit_image_jet fj (ContinuousLinearMap.snd ℝ Plane ℝ)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u=>by rw [one_mul]; exact norm_snd_le u)
  have jx := cj.mul x
  have jl := cj.mul l
  have jv := cj.mul v
  rw [max_eq_right C0,max_eq_right D0,show (2:ℝ)^2=4 by norm_num] at jx jl jv
  exact (jx.prodMk jl).prodMk jv

set_option maxHeartbeats 5500000 in
/-- The full ambient Hessian, not only its normal-normal component,
varies by O(h) times the same-base input distance for the actual
completed map. The only RK evaluations used are inside its admitted
open input box; the zero-cutoff exterior uses the existing time map. -/
theorem actual_completed_map_hessian_fibre_lip {n : ℕ} {T : Table n} {U : Uniform} {w : Wing}
    {m ν h A P₀ Cr Ct K Q : ℝ} {Sf : Plane→ℝ} {RK time : State→State}
    (buf : CompletionBuffer U w m) (valid : U.valid) (ms : m≤U.δ/512)
    (h0 : 0≤h) (Cr0 : 0≤Cr) (Ct0 : 0≤Ct) (_K0 : 0≤K) (Q0 : 0≤Q)
    (CtK : 2*K≤Ct)
    (sr : ContDiff ℝ 1 Sf) (strip : ∀ z, |Sf z|≤A)
    (sample : ∀ p∈ambientSample U A, ‖p‖<P₀)
    (cut : boundedJointJet 2 Q buf.χ₀)
    (tc2 : ∀ p∈normalOpenStrip Sf, ContDiffAt ℝ 2 time p)
    (tinc : ∀ p, FiniteJetBound 1 (2*K*h) (fun q=>time q-q) p)
    (tdiff : ∀ p∈normalOpenStrip Sf, ∀ q∈normalOpenStrip Sf,
      ‖fderiv ℝ time p-fderiv ℝ time q‖≤Ct*h*‖p-q‖ ∧
      ‖iteratedFDeriv ℝ 2 time p-iteratedFDeriv ℝ 2 time q‖≤Ct*h*‖p-q‖)
    (rinc : ∀ p, ‖p‖<P₀ → FiniteJetBound 3 (Cr*h) (fun q=>scaledDividedMap T ν (w.sign*h) q-q) p)
    (anchor : ∀ p : State, |p.2|<A+2 →
      anchoredDifference buf.χ₀ Sf (localDifference RK time) p=
        maskedDifference buf.χ₀ (localDifference RK time) p)
    (actual : ∀ p∈normalStrip Sf, buf.χ₀ p.1≠0 → RK p=scaledDividedMap T ν (w.sign*h) p) :
    let P := ambientCommonMap buf.χ₀ Sf RK time
    ∀ p∈normalOpenStrip Sf, ∀ q∈normalOpenStrip Sf, p.1=q.1 →
      ‖iteratedFDeriv ℝ 2 P p-iteratedFDeriv ℝ 2 P q‖≤(Ct+4*Q*(Cr+Ct))*h*‖p-q‖ := by
  let P := ambientCommonMap buf.χ₀ Sf RK time
  let R := scaledDividedMap T ν (w.sign*h)
  let χ := fun p : State=>buf.χ₀ p.1
  let J := ContinuousLinearMap.fst ℝ Plane ℝ
  have J1 : ‖J‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u=>by
    rw [one_mul]; exact norm_fst_le u
  have cj : ∀ p, FiniteJetBound 2 Q χ p := precompose_unit_jet (jet_point cut) Q0 J J1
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
    (show ∀ᶠ u in 𝓝 p, u∈normalOpenStrip Sf from op.mem_nhds ps).mono agreement
  let I := fun u : State=>time u-u
  let B := fun u : State=>R u-u
  have ir (p : State) (ps : p∈normalOpenStrip Sf) : ContDiffAt ℝ 2 I p :=
    (tc2 p ps).sub contDiffAt_id
  have br (p : State) (pb : ‖p‖<P₀) : ContDiffAt ℝ 2 B p :=
    (rinc p pb).regular.of_le (by decide)
  have rr (p : State) (pb : ‖p‖<P₀) : ContDiffAt ℝ 2 R p :=
    ((br p pb).add contDiffAt_id).congr_of_eventuallyEq
      (Eventually.of_forall fun u=>show R u=R u-u+u by abel)
  have ider (p : State) (ps : p∈normalOpenStrip Sf) : fderiv ℝ I p=
      fderiv ℝ time p-ContinuousLinearMap.id ℝ State :=
    (((tc2 p ps).differentiableAt (by decide)).hasFDerivAt.sub (hasFDerivAt_id p)).fderiv
  have ihes (p : State) (ps : p∈normalOpenStrip Sf) : iteratedFDeriv ℝ 2 I p=iteratedFDeriv ℝ 2 time p := by
    apply ContinuousMultilinearMap.ext
    intro m
    have d := SecondVariation.sub (tc2 p ps) (contDiffAt_id (x:=p)) (m 0) (m 1)
    have z := SecondVariation.linear (ContinuousLinearMap.id ℝ State) p (m 0) (m 1)
    have eq : ![m 0,m 1]=m := by funext i; fin_cases i <;> rfl
    change iteratedFDeriv ℝ 2 I p m=_
    rw [show m= ![m 0,m 1] from eq.symm]
    change secondVariation I p (m 0) (m 1)=secondVariation time p (m 0) (m 1)
    have d' : secondVariation I p (m 0) (m 1)=secondVariation time p (m 0) (m 1)-secondVariation id p (m 0) (m 1) := d
    rw [d',show secondVariation (id : State→State) p (m 0) (m 1)=0 from z,sub_zero]
  have tl (p q : State) : ‖I p-I q‖≤2*K*h*‖p-q‖ :=
    (convex_univ : Convex ℝ (univ:Set State)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _=>(tinc x).regular.differentiableAt (by decide))
      (fun x _=>by rw [←norm_iteratedFDeriv_one]; exact (tinc x).bound 1 le_rfl)
      (mem_univ q) (mem_univ p)
  have bl (p q : State) (pb : ‖p‖<P₀) (qb : ‖q‖<P₀) : ‖B p-B q‖≤Cr*h*‖p-q‖ :=
    (convex_ball (0:State) P₀).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(br x (by simpa using hx)).differentiableAt (by decide))
      (fun x hx=>by rw [←norm_iteratedFDeriv_one]; exact (rinc x (by simpa using hx)).bound 1 (by decide))
      (show q∈ball 0 P₀ by simpa using qb) (show p∈ball 0 P₀ by simpa using pb)
  have bd := second_jet_derivative_lip_on_ball (fun p pb=>(rinc p pb).mono (by decide) le_rfl)
  have bh := third_jet_hessian_lip_on_ball rinc
  dsimp only
  intro p ps q qs same
  by_cases hs : p.1∈tsupport buf.χ₀
  · have hq : q.1∈tsupport buf.χ₀ := same ▸ hs
    have pb := sample p (defect_base_in_sample valid ms (defect_tsupport_subset buf hs) (cap p ps))
    have qb := sample q (defect_base_in_sample valid ms (defect_tsupport_subset buf hq) (cap q qs))
    have PReg (u : State) (us : u∈normalOpenStrip Sf) (ub : ‖u‖<P₀) : ContDiffAt ℝ 2 P u :=
      ((tc2 u us).add ((cj u).regular.smul ((rr u ub).sub (tc2 u us)))).congr_of_eventuallyEq (eqGerm u us)
    let d := p-q
    let dI := fun u=>I (d+u)-I u
    let dB := fun u=>B (d+u)-B u
    have tij : FiniteJetBound 2 (Ct*h*‖p-q‖) dI q := by
      apply translated_difference_jet (ir p ps) (ir q qs)
      · exact (tl p q).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right CtK h0) (norm_nonneg _))
      · rw [ider p ps,ider q qs,show (fderiv ℝ time p-ContinuousLinearMap.id ℝ State)-
          (fderiv ℝ time q-ContinuousLinearMap.id ℝ State)=fderiv ℝ time p-fderiv ℝ time q by abel]
        exact (tdiff p ps q qs).1
      · rw [ihes p ps,ihes q qs]; exact (tdiff p ps q qs).2
    have rij : FiniteJetBound 2 (Cr*h*‖p-q‖) dB q :=
      translated_difference_jet (br p pb) (br q qb) (bl p q pb qb) (bd p q pb qb) (bh p q pb qb)
    have j := mask_state_second_jet (cj q) (rij.sub tij)
    have dd := tij.add j
    have shift : ∀ u : State, χ (d+u)=χ u := by
      intro u
      change buf.χ₀ (p.1-q.1+u.1)=buf.χ₀ u.1
      rw [same,sub_self,zero_add]
    have dP : (fun u=>P (d+u)-P u)=ᶠ[𝓝 q] fun u=>d+(dI u+χ u • (dB u-dI u)) := by
      have sc : ContinuousAt (fun u : State=>d+u) q := by fun_prop
      have sp : d+q=p := sub_add_cancel p q
      have near := sc.tendsto.eventually (sp ▸ eqGerm p ps)
      filter_upwards [near,eqGerm q qs] with u hu hc
      rw [hu,hc,shift]
      simp only [I,B,dI,dB,smul_sub,smul_add]
      abel
    have eq : iteratedFDeriv ℝ 2 (fun u=>P (d+u)-P u) q=
        iteratedFDeriv ℝ 2 (fun u=>dI u+χ u • (dB u-dI u)) q := by
      rw [(dP.iteratedFDeriv (𝕜:=ℝ) 2).eq_of_nhds]
      apply ContinuousMultilinearMap.ext
      intro v
      have dv := SecondVariation.add (contDiffAt_const (c:=d)) dd.regular (v 0) (v 1)
      have hc : secondVariation (fun _ : State=>d) q (v 0) (v 1)=0 := by
        unfold secondVariation
        rw [iteratedFDeriv_const_of_ne (by decide : (2:ℕ)≠0)]
        rfl
      have ve : ![v 0,v 1]=v := by funext i; fin_cases i <;> rfl
      rw [show v= ![v 0,v 1] from ve.symm]
      change secondVariation (fun u=>d+(dI u+χ u • (dB u-dI u))) q (v 0) (v 1)=_
      rw [dv,hc,zero_add]
      rfl
    rw [←translated_difference_hessian (PReg p ps pb) (PReg q qs qb)]
    change ‖iteratedFDeriv ℝ 2 (fun u=>P (d+u)-P u) q‖≤_
    rw [eq]
    exact (dd.bound 2 le_rfl).trans_eq (by ring)
  · have hq : q.1∉tsupport buf.χ₀ := same ▸ hs
    have timeEq (u : State) (us : u∈normalOpenStrip Sf) (ub : u.1∉tsupport buf.χ₀) :
        P=ᶠ[𝓝 u] time := by
      have z : buf.χ₀=ᶠ[𝓝 u.1] (0:Plane→ℝ) := notMem_tsupport_iff_eventuallyEq.mp ub
      filter_upwards [eqGerm u us,(continuous_fst.continuousAt (x:=u)).eventually z] with v hv hz
      have z' : χ v=0 := hz
      rw [hv,z',zero_smul,add_zero]
    rw [((timeEq p ps hs).iteratedFDeriv (𝕜:=ℝ) 2).eq_of_nhds,((timeEq q qs hq).iteratedFDeriv (𝕜:=ℝ) 2).eq_of_nhds]
    have e : 0≤4*Q*(Cr+Ct)*h*‖p-q‖ := by positivity
    exact ((tdiff p ps q qs).2).trans (by nlinarith only [e])

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
