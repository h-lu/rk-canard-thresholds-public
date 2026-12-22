module
public import RKPilot.GeneralTableau.DotUniformPhysicalReadback
public import RKPilot.GeneralTableau.MatchedCommonExteriorRegularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit CoupledTransport.SelectedWing
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

set_option maxHeartbeats 3000000 in
/-- Transport arbitrary finite-order local smoothness of the *same* graph through a
finite actual inverse orbit. The derivative of its local base
inverse is invertible by the differentiated two-sided identities. -/
theorem numerical_fixed_graph_cn_from_exterior {P : State→State} {Sf S : Plane→ℝ} {σ : Plane→Plane}
    {w : Wing} {a : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (σr : ContDiff ℝ 1 σ) (sfr : ContDiff ℝ k Sf)
    (left : Function.LeftInverse σ (numericalGraphBase P S))
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (fixed : ∀ z, (P (z,S z)).2=S (P (z,S z)).1)
    (pr : ∀ z, ContDiffAt ℝ k P (z,S z))
    (exterior : ∀ z, a<outward w*z.1 → S z=Sf z)
    (reach : ∀ z, ∃ n : ℕ, a<outward w*((σ^[n]) z).1) :
    ContDiff ℝ k S := by
  let T := numericalGraphBase P S
  let V := fun z : Plane=>(P (z,S z)).2
  have forward (z : Plane) (r : ContDiffAt ℝ k S z) :
      ContDiffAt ℝ k S (T z) := by
    have lift : ContDiffAt ℝ k (fun b : Plane=>(b,S b)) z := contDiffAt_id.prodMk r
    have tr : ContDiffAt ℝ k T z := by
      change ContDiffAt ℝ k ((fun p : State=>(P p).1) ∘ (fun b : Plane=>(b,S b))) z
      exact (pr z).fst.comp z lift
    have vr : ContDiffAt ℝ k V z := by
      change ContDiffAt ℝ k ((fun p : State=>(P p).2) ∘ (fun b : Plane=>(b,S b))) z
      exact (pr z).snd.comp z lift
    let A := fderiv ℝ T z
    let B := fderiv ℝ σ (T z)
    have dT : HasFDerivAt T A z := (tr.differentiableAt (by exact_mod_cast (show k ≠ 0 by omega))).hasFDerivAt
    have dσ : HasFDerivAt σ B (T z) := (σr.differentiable (by decide) _).hasFDerivAt
    have d₁ : B.comp A=ContinuousLinearMap.id ℝ Plane :=
      (dσ.comp z dT).unique ((hasFDerivAt_id z).congr_of_eventuallyEq (Eventually.of_forall left))
    have d₂ : A.comp B=ContinuousLinearMap.id ℝ Plane := by
      have dT' : HasFDerivAt T A (σ (T z)) := by rw [left z]; exact dT
      exact (dT'.comp (T z) dσ).unique ((hasFDerivAt_id (T z)).congr_of_eventuallyEq (Eventually.of_forall right))
    let e : Plane ≃L[ℝ] Plane :=
      ⟨LinearEquiv.ofLinearMap A.toLinearMap B.toLinearMap
        (by exact congrArg ContinuousLinearMap.toLinearMap d₂)
        (by exact congrArg ContinuousLinearMap.toLinearMap d₁),A.continuous,B.continuous⟩
    have de : HasFDerivAt T (e : Plane→L[ℝ] Plane) z := dT
    have er : ContDiffAt ℝ k σ (T z) :=
      (tr.to_localInverse de (by exact_mod_cast (show k ≠ 0 by omega))).congr_of_eventuallyEq
        ((tr.hasStrictFDerivAt de (by exact_mod_cast (show k ≠ 0 by omega))).localInverse_unique (Eventually.of_forall left))
    have reg : ContDiffAt ℝ k (V ∘ σ) (T z) := by
      apply ContDiffAt.comp (T z) _ er
      rwa [left z]
    exact reg.congr_of_eventuallyEq (Eventually.of_forall fun u=>by
      change S u=(P (σ u,S (σ u))).2
      rw [fixed (σ u)]
      exact congrArg S (right u).symm)
  have outer (z : Plane) (hz : a<outward w*z.1) : ContDiffAt ℝ k S z := by
    have near : ∀ᶠ u : Plane in 𝓝 z,a<outward w*u.1 :=
      continuousAt_const.eventually_lt ((continuous_fst.const_mul _).continuousAt) hz
    exact sfr.contDiffAt.congr_of_eventuallyEq (near.mono exterior)
  have iter (n : ℕ) (z : Plane) (r : ContDiffAt ℝ k S ((σ^[n]) z)) :
      ContDiffAt ℝ k S z := by
    induction n with
    | zero => exact r
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at r
      have f := forward _ r
      rw [show T (σ ((σ^[n]) z))=(σ^[n]) z from right _] at f
      exact ih f
  exact contDiff_iff_contDiffAt.mpr fun z=>by
    obtain ⟨n,hn⟩ := reach z
    exact iter n z (outer _ hn)

/-- The anchored interpolation preserves any available finite local
regularity, including at the cutoff boundary. -/
theorem actual_completed_map_cn {n : ℕ} {T : Table n} {U : Uniform} {w : Wing}
    {m ν h A P₀ : ℝ} {k : ℕ} {Sf : Plane→ℝ} {RK time : State→State}
    (buf : CompletionBuffer U w m) (valid : U.valid) (ms : m≤U.δ/512)
    (sr : ContDiff ℝ 1 Sf) (strip : ∀ z, |Sf z|≤A)
    (sample : ∀ p∈ambientSample U A, ‖p‖<P₀)
    (tr : ∀ p∈normalOpenStrip Sf, ContDiffAt ℝ k time p)
    (rreg : ∀ p, ‖p‖<P₀ → ContDiffAt ℝ k (scaledDividedMap T ν (w.sign*h)) p)
    (anchor : ∀ p : State, |p.2|<A+2 →
      anchoredDifference buf.χ₀ Sf (localDifference RK time) p=
        maskedDifference buf.χ₀ (localDifference RK time) p)
    (actual : ∀ p∈normalStrip Sf, buf.χ₀ p.1≠0 → RK p=scaledDividedMap T ν (w.sign*h) p) :
    ∀ p∈normalOpenStrip Sf, ContDiffAt ℝ k (ambientCommonMap buf.χ₀ Sf RK time) p := by
  let P := ambientCommonMap buf.χ₀ Sf RK time
  let R := scaledDividedMap T ν (w.sign*h)
  let χ := fun p : State=>buf.χ₀ p.1
  have cr : ContDiff ℝ k χ := (buf.smooth₀.of_le (by simp)).comp contDiff_fst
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
    have rr : ContDiffAt ℝ k R p := rreg p pb
    exact ((tr p ps).add (cr.contDiffAt.smul (rr.sub (tr p ps)))).congr_of_eventuallyEq eqGerm
  · have z : buf.χ₀=ᶠ[𝓝 p.1] (0:Plane→ℝ) := notMem_tsupport_iff_eventuallyEq.mp hs
    have ze := (continuous_fst.continuousAt (x:=p)).eventually z
    apply (tr p ps).congr_of_eventuallyEq
    filter_upwards [eqGerm,ze] with v hv hz
    have z' : χ v=0 := hz
    change P v=time v+χ v • (R v-time v) at hv
    rw [z',zero_smul,add_zero] at hv
    exact hv
