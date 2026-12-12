module
public import RKPilot.GeneralTableau.MatchedCommonTimeSecondJet
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap

/-! Classical second jet of the literal ambient completion.
The unsaturated field is smooth; the previously certified
auxiliary jet bounds are valid on the actual short paths. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

set_option maxHeartbeats 3500000 in
theorem ambient_actual_time_c2 {w : Wing} {ν κ H K γ h A M B : ℝ}
    {χ Sf : Plane→ℝ} {sat sat' : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    (hp : 0<h) (Hh : h≤H) (K0 : 0≤K) (M1 : 1≤M) (small : 10*h*M≤1)
    (move : h*K≤1/2)
    (sr : boundedJointJet 6 B Sf) (cr : ContDiff ℝ ∞ χ) (strip : ∀ z, |Sf z|≤A)
    (same : ∀ v, |v|≤A+2 → sat' v=v)
    (tang : ∀ z, χ z≠0 → z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0)
    (jet : ∀ p, FiniteJetBound 2 M (ambientCompletedRate w ν κ χ Sf sat') p)
    (flow : AmbientTimeData w ν κ H K γ χ Sf sat g refg) :
    ∀ p∈normalOpenStrip Sf, ContDiffAt ℝ 2 (fun u=>g u h) p := by
  let G := dividedAmbientRate w ν κ χ Sf
  have op : IsOpen (normalOpenStrip Sf) := isOpen_lt
    ((continuous_snd.sub (sr.1.continuous.comp continuous_fst)).abs) continuous_const
  have sub (t : ℝ) (ht : t∈Icc (-h) h) : t∈Icc (-(2*H)) (2*H) :=
    ⟨by linarith only [ht.1,Hh,hp],by linarith only [ht.2,Hh,hp]⟩
  have gr : ContDiff ℝ 3 G := by
    have rc : ContDiff ℝ 3 χ := cr.of_le (by simp)
    have rf : ContDiff ℝ 3 Sf := sr.1.of_le (by decide)
    have sx := axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) sr
    have rx : ContDiff ℝ 3 (axisPartial (1,0) Sf) := sx.1.of_le (by decide)
    unfold G dividedAmbientRate canonicalCompletedField
    fun_prop
  have inside (p : State) (ps : p∈normalOpenStrip Sf) (t : ℝ) (ht : t∈Icc (-h) h) :
      |(g p t).2|<A+2 := by
    have b : |p.2-Sf p.1|<1 := ps
    have a := abs_add_le (p.2-Sf p.1) (Sf p.1)
    rw [sub_add_cancel] at a
    have trav : ‖g p t-p‖≤1/2 := (flow.short.travel p t (sub t ht)).trans
      ((mul_le_mul_of_nonneg_left (abs_le.mpr ht) K0).trans (by linarith only [move]))
    have c := abs_add_le ((g p t).2-p.2) p.2
    rw [sub_add_cancel] at c
    have e : |(g p t).2-p.2|≤1/2 := (norm_snd_le (g p t-p)).trans trav
    linarith only [a,b,strip p.1,c,e]
  have rate (p : State) (ps : p∈normalOpenStrip Sf) (t : ℝ) (ht : t∈Icc (-h) h) :
      HasDerivAt (g p) (G (g p t)) t :=
    flow.exactRate p (show |p.2-Sf p.1|<1 from ps).le t (sub t ht)
  have gj (p : State) (ps : |p.2|<A+2) : FiniteJetBound 2 M G p := by
    have ev : ∀ᶠ q : State in 𝓝 p, |q.2|<A+2 :=
      (continuous_abs.comp continuous_snd).continuousAt.eventually_lt continuousAt_const ps
    exact (jet p).congr_eventuallyEq (ev.mono fun q hq=>ambient_rate_agreement tang (same _ hq.le))
  apply actual_short_time_c2 hp M1 small op gr
    (fun p _=>flow.short.initial p) rate ?_ ?_
    (fun p _ q _ t ht=>flow.short.lip p q t (sub t ht))
  · intro p ps t ht
    rw [←norm_iteratedFDeriv_one]
    exact (gj (g p t) (inside p ps t ht)).bound 1 (by decide)
  · intro p ps t ht
    rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact (gj (g p t) (inside p ps t ht)).bound 2 le_rfl

/-- Local C² in the full normal strip, including the support
boundary. There is no assertion about the completion outside
its admitted height room. -/
theorem actual_completed_map_c2 {n : ℕ} {T : Table n} {U : Uniform} {w : Wing}
    {m ν h A P₀ Cr : ℝ} {Sf : Plane→ℝ} {RK time : State→State}
    (buf : CompletionBuffer U w m) (valid : U.valid) (ms : m≤U.δ/512)
    (sr : ContDiff ℝ 1 Sf) (strip : ∀ z, |Sf z|≤A)
    (sample : ∀ p∈ambientSample U A, ‖p‖<P₀)
    (tr : ∀ p∈normalOpenStrip Sf, ContDiffAt ℝ 2 time p)
    (rinc : ∀ p, ‖p‖<P₀ → FiniteJetBound 2 (Cr*h) (fun q=>scaledDividedMap T ν (w.sign*h) q-q) p)
    (anchor : ∀ p : State, |p.2|<A+2 →
      anchoredDifference buf.χ₀ Sf (localDifference RK time) p=
        maskedDifference buf.χ₀ (localDifference RK time) p)
    (actual : ∀ p∈normalStrip Sf, buf.χ₀ p.1≠0 → RK p=scaledDividedMap T ν (w.sign*h) p) :
    ∀ p∈normalOpenStrip Sf, ContDiffAt ℝ 2 (ambientCommonMap buf.χ₀ Sf RK time) p := by
  let P := ambientCommonMap buf.χ₀ Sf RK time
  let R := scaledDividedMap T ν (w.sign*h)
  let χ := fun p : State=>buf.χ₀ p.1
  have cr : ContDiff ℝ 2 χ := (buf.smooth₀.of_le (by simp)).comp contDiff_fst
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
  intro p ps
  have eqGerm : P=ᶠ[𝓝 p] fun u=>time u+χ u • (R u-time u) :=
    (show ∀ᶠ u in 𝓝 p,u∈normalOpenStrip Sf from op.mem_nhds ps).mono agreement
  by_cases hs : p.1∈tsupport buf.χ₀
  · have pb := sample p (defect_base_in_sample valid ms (defect_tsupport_subset buf hs) (cap p ps))
    have rr : ContDiffAt ℝ 2 R p := ((rinc p pb).regular.add (contDiffAt_id (x:=p))).congr_of_eventuallyEq
      (Eventually.of_forall fun u=>show R u=R u-u+u by abel)
    exact ((tr p ps).add (cr.contDiffAt.smul (rr.sub (tr p ps)))).congr_of_eventuallyEq eqGerm
  · have z : buf.χ₀=ᶠ[𝓝 p.1] (0:Plane→ℝ) := notMem_tsupport_iff_eventuallyEq.mp hs
    have ze := (continuous_fst.continuousAt (x:=p)).eventually z
    apply (tr p ps).congr_of_eventuallyEq
    filter_upwards [eqGerm,ze] with v hv hz
    have z' : χ v=0 := hz
    change P v=time v+χ v • (R v-time v) at hv
    rw [z',zero_smul,add_zero] at hv
    exact hv

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
