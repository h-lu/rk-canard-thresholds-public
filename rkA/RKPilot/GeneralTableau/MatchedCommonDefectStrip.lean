module
public import RKPilot.GeneralTableau.MatchedCommonFlowTaylor
import all RKPilot.GeneralTableau.MatchedCommonAmbientField
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap

/-! Use the *closed* support of the actual defect cutoff. Every
nearby input and its whole short trajectory stay in the agreement
buffer. This matters at zeros of the cutoff as well as where it
is nonzero. Outside the support the correction is locally zero. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

theorem defect_tsupport_subset {U : Uniform} {w : Wing} {m : ℝ}
    (buf : CompletionBuffer U w m) :
    tsupport buf.χ₀ ⊆ defectClosedBase U m :=
  closure_minimal (fun z hz=>defect_closed_support buf z hz) (isClosed_Icc.prod isClosed_Icc)

set_option maxHeartbeats 1500000 in
/-- The R10 ambient trajectory stays on the physical polynomial
field for a full state neighborhood at every point of the closed
defect support. The input and path radii are bounded independently
of ν, including arbitrarily near its zero face. -/
theorem ambient_buffer_flow_taylor {U : Uniform} {w : Wing} {m A ν κ H K h P : ℝ}
    {Sf : Plane→ℝ} {sat : ℝ→ℝ} {g : State→ℝ→State}
    (valid : U.valid) (mp : 0<m) (ms : m≤U.δ/512) (buf : CompletionBuffer U w m)
    (ν0 : 0≤ν) (ν1 : ν≤1) (K0 : 0≤K) (Hp : 0<H) (P1 : 1≤P)
    (hh : h∈Icc 0 H) (move : 4*h*K≤min m (1/32:ℝ)) (room : 4*h*K≤1)
    (flow : ShortAmbientFlow (ambientCompletedRate w ν κ buf.χ₁ Sf sat) H K g)
    (same : ∀ v, |v|≤A+2 → sat v=v)
    (tang : ∀ z, buf.χ₁ z≠0 → z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0)
    (sampleBound : ∀ p∈ambientSample U A, ‖p‖≤P)
    {p : State} (hv : |p.2|≤A+1) (hs : p.1∈tsupport buf.χ₀) :
    FiniteJetBound 1 (localFlowTaylorBudget P K*h^3)
      (fun q=>g q h-localSecondPolynomial ν (w.sign*h) q) p ∧
    FiniteJetBound 1 (ν*localFlowTaylorBudget P K*h^3)
      (fun q=>(g q h-localSecondPolynomial ν (w.sign*h) q).1) p := by
  let b := min m (1/32:ℝ)
  have bp : 0<b := lt_min mp (by norm_num)
  have mem := defect_base_in_sample valid ms (defect_tsupport_subset buf hs) (show |p.2|<A+2 by linarith)
  obtain ⟨e,ep,sub⟩ := Metric.isOpen_iff.mp (ambient_sample_open U A) p mem
  let ε := min e (min (b/4) (1/4))
  have εp : 0<ε := lt_min ep (lt_min (by positivity) (by norm_num))
  have εe : ε≤e := min_le_left ..
  have εb : ε≤b/4 := (min_le_right ..).trans (min_le_left ..)
  have εv : ε≤1/4 := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨z,hz,zd⟩ := Metric.mem_closure_iff.mp hs (b/4) (by positivity)
  have nz : buf.χ₀ z≠0 := hz
  have zdist : ‖p.1-z‖<b/4 := by rwa [dist_eq_norm] at zd
  apply local_flow_second_taylor (B:=ball p ε) ν0 ν1 K0 Hp P1 flow hh isOpen_ball
    (convex_ball p ε) (mem_ball_self εp)
  · intro q hq
    exact sampleBound q (sub (ball_subset_ball εe hq))
  · intro q hq t ht
    have tt : t∈Icc (-(2*H)) (2*H) := ⟨by linarith only [ht.1,Hp],by linarith only [ht.2,hh.2,Hp]⟩
    have tr := flow.travel q t tt
    rw [abs_of_nonneg ht.1] at tr
    have trb : ‖g q t-q‖≤h*K := tr.trans (by nlinarith only [mul_le_mul_of_nonneg_left ht.2 K0])
    have hb : h*K≤b/4 := by linarith only [move]
    have hquarter : h*K≤1/4 := by linarith only [room]
    have qd : ‖q-p‖<ε := by simpa only [mem_ball,dist_eq_norm] using hq
    have distp : ‖g q t-p‖≤h*K+ε := calc
      _=‖(g q t-q)+(q-p)‖ := by rw [sub_add_sub_cancel]
      _≤‖g q t-q‖+‖q-p‖ := norm_add_le ..
      _≤h*K+ε := add_le_add trb qd.le
    have base : ‖(g q t).1-z‖≤b := by
      calc
        _=‖((g q t).1-p.1)+(p.1-z)‖ := by rw [sub_add_sub_cancel]
        _≤‖(g q t).1-p.1‖+‖p.1-z‖ := norm_add_le ..
        _≤(h*K+ε)+b/4 := add_le_add ((norm_fst_le (g q t-p)).trans distp) zdist.le
        _≤b := by linarith only [hb,εb,bp]
    have height : |(g q t).2|≤A+2 := by
      have e := abs_add_le ((g q t).2-p.2) p.2
      rw [sub_add_cancel] at e
      have d : |(g q t).2-p.2|≤h*K+ε := (norm_snd_le (g q t-p)).trans distp
      linarith only [e,d,hv,hquarter,εv]
    have one := buf.buffer z nz (g q t).1 base
    rw [ambient_rate_agreement tang (same _ height)]
    unfold dividedAmbientRate canonicalCompletedField localDividedRate
    rw [one]
    apply Prod.ext
    · apply Prod.ext
      · dsimp; ring
      · simp
    · dsimp; ring

set_option maxHeartbeats 1200000 in
/-- Glue the local cubic jets to the actual anchored completion.
No differentiability is required of a fallback RK selector outside
the closed support of the defect cutoff. -/
theorem ambient_masked_second_defect {U : Uniform} {w : Wing} {m A ν h C Q : ℝ}
    (buf : CompletionBuffer U w m) {Sf : Plane→ℝ} {RK time : State→State}
    (ν0 : 0≤ν) (h0 : 0≤h) (C0 : 0≤C) (Q0 : 0≤Q)
    (anchor : ∀ p : State, |p.2|<A+2 →
      anchoredDifference buf.χ₀ Sf (localDifference RK time) p=maskedDifference buf.χ₀ (localDifference RK time) p)
    (loc : ∀ p : State, |p.2|≤A+1 → p.1∈tsupport buf.χ₀ →
      FiniteJetBound 1 (C*h^3) (fun q=>RK q-time q) p ∧
      FiniteJetBound 1 (ν*C*h^3) (fun q=>(RK q).1-(time q).1) p)
    (cj : ∀ p : State, FiniteJetBound 1 Q (fun q=>buf.χ₀ q.1) p)
    {p : State} (hv : |p.2|≤A+1) :
    FiniteJetBound 1 (2*Q*C*h^3) (fun q=>ambientCommonMap buf.χ₀ Sf RK time q-time q) p ∧
    FiniteJetBound 1 (ν*(2*Q*C)*h^3) (fun q=>(ambientCommonMap buf.χ₀ Sf RK time q).1-(time q).1) p := by
  have near : ∀ᶠ q : State in 𝓝 p, |q.2|<A+2 :=
    (continuous_abs.comp continuous_snd).continuousAt.eventually_lt continuousAt_const (show |p.2|<A+2 by linarith only [hv])
  have eq (q : State) (hq : |q.2|<A+2) :
      ambientCommonMap buf.χ₀ Sf RK time q=time q+buf.χ₀ q.1 • (RK q-time q) := by
    unfold ambientCommonMap commonMap
    rw [anchor q hq]
    rfl
  by_cases hs : p.1∈tsupport buf.χ₀
  · obtain ⟨j,b⟩ := loc p hv hs
    have m := mask_first_jet (cj p) j
    have n := mask_first_jet (cj p) b
    refine ⟨(m.mono le_rfl (by apply le_of_eq; ring)).congr_eventuallyEq (near.mono fun q hq=>?_),
      (n.mono le_rfl (by apply le_of_eq; ring)).congr_eventuallyEq (near.mono fun q hq=>?_)⟩
    · dsimp only
      rw [eq q hq,add_sub_cancel_left]
    · dsimp only
      rw [eq q hq]
      change buf.χ₀ q.1 • ((RK q).1-(time q).1)=
        (time q).1+buf.χ₀ q.1 • ((RK q).1-(time q).1)-(time q).1
      abel
  · have zero := (notMem_tsupport_iff_eventuallyEq.mp hs)
    have ev : ∀ᶠ q : State in 𝓝 p, buf.χ₀ q.1=0 :=
      (continuous_fst.continuousAt (x:=p)).eventually zero
    have E : ∀ᶠ q in 𝓝 p, ambientCommonMap buf.χ₀ Sf RK time q=time q :=
      (near.and ev).mono fun q ⟨hq,z⟩=>by rw [eq q hq,z,zero_smul,add_zero]
    have j : FiniteJetBound 1 (2*Q*C*h^3) (fun _ : State=>(0:State)) p :=
      FiniteJetBound.const _ (by simp; positivity) 1 p
    have b : FiniteJetBound 1 (ν*(2*Q*C)*h^3) (fun _ : State=>(0:Plane)) p :=
      FiniteJetBound.const _ (by simp; positivity) 1 p
    exact ⟨j.congr_eventuallyEq (E.mono fun q hq=>by dsimp only; rw [hq,sub_self]),
      b.congr_eventuallyEq (E.mono fun q hq=>by dsimp only; rw [hq,sub_self])⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
