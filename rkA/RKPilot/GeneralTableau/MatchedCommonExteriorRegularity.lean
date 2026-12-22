module
public import RKPilot.GeneralTableau.MatchedCommonMapSecondJet
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The completed exterior has nonzero base translation, not
a fixed base. Use this fact instead of importing the compact
invariant-domain hypothesis of an older numerical collar.
Actual inverse orbits reach the outward exterior, where the
bounded invariant height agrees exactly with the reference. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit CoupledTransport.SelectedWing
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

set_option maxHeartbeats 2500000 in
/-- Strict inward drift through the entire completion, including
its exterior. The normal flow estimate is the actual one; the
horizontal RK defect retains the factor ν. -/
theorem numerical_completed_global_drift {w : Wing} {ν κ H K γ h Cd : ℝ}
    {χ Sf S : Plane→ℝ} {sat : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    {P : State→State}
    (νp : 0<ν) (hp : 0<h) (hh : h≤H) (γ0 : 0≤γ)
    (range : ∀ z, χ z∈Icc 0 1)
    (center : ∀ z, χ z≠0 → Sf z≤ -(3/8))
    (close : ∀ z, |S z-Sf z|≤1/8)
    (small : Cd*h^2≤1/8)
    (flow : AmbientTimeData w ν κ H K γ χ Sf sat g refg)
    (defect : ∀ z, ‖(P (z,S z)).1-(g (z,S z) h).1‖≤ν*Cd*h^3) :
    ∀ z, outward w*z.1-outward w*(numericalGraphBase P S z).1≥h*ν/8 := by
  intro z
  let p : State := (z,S z)
  let f := fun t : ℝ=>w.sign*(g p t).1.1-ν/4*t
  have ps : p∈normalStrip Sf := (close z).trans (by norm_num)
  have sub (t : ℝ) (ht : t∈Icc 0 h) : t∈Icc (-(2*H)) (2*H) :=
    ⟨by linarith only [hp,hh,ht.1],by linarith only [hp,hh,ht.2]⟩
  have sg : w.sign*w.sign=1 := by cases w <;> norm_num [Wing.sign]
  have der (t : ℝ) (ht : t∈Icc 0 h) :
      HasDerivAt f (ν*(1-χ (g p t).1-χ (g p t).1*(g p t).2)-ν/4) t := by
    let X := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)
    have hd : HasDerivAt (fun t=> (g p t).1.1) (dividedAmbientRate w ν κ χ Sf (g p t)).1.1 t :=
      X.hasFDerivAt.comp_hasDerivAt t (flow.exactRate p ps t (sub t ht))
    have d := (hd.const_mul w.sign).sub ((hasDerivAt_id' t).const_mul (ν/4))
    have e : w.sign*(dividedAmbientRate w ν κ χ Sf (g p t)).1.1-ν/4*1=
        ν*(1-χ (g p t).1-χ (g p t).1*(g p t).2)-ν/4 := by
      unfold dividedAmbientRate canonicalCompletedField
      cases w <;> simp only [Wing.sign] <;> ring
    rwa [e] at d
  have nonneg (t : ℝ) (ht : t∈Icc 0 h) :
      0≤ν*(1-χ (g p t).1-χ (g p t).1*(g p t).2)-ν/4 := by
    let a := χ (g p t).1
    by_cases az : a=0
    · change 0≤ν*(1-a-a*(g p t).2)-ν/4
      rw [az]; linarith
    · have b := (flow.normal p ps t ⟨ht.1,ht.2.trans hh⟩).2
      have exp1 : Real.exp (-γ*t)≤1 :=
        Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg γ0 ht.1])
      have d : |(g p t).2-Sf (g p t).1|≤1/8 := b.trans
        ((mul_le_mul exp1 (close z) (abs_nonneg _) zero_le_one).trans_eq (by ring))
      have v : (g p t).2≤ -(1/4) := by linarith only [(abs_le.mp d).2,center _ az]
      have q := range (g p t).1
      change 0≤ν*(1-a-a*(g p t).2)-ν/4
      have r : 1/4≤1-a-a*(g p t).2 := by
        change 0≤a ∧ a≤1 at q
        nlinarith only [mul_le_mul_of_nonneg_left v q.1,q.2]
      nlinarith only [mul_le_mul_of_nonneg_left r νp.le]
  have mono : MonotoneOn f (Icc 0 h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun t ht=>(der t ht).continuousAt.continuousWithinAt)
      (fun t ht=>(der t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(der t (interior_subset ht)).deriv]
    exact nonneg t (interior_subset ht)
  have step := mono (show (0:ℝ)∈Icc 0 h from ⟨le_rfl,hp.le⟩)
    (show h∈Icc 0 h from ⟨hp.le,le_rfl⟩) hp.le
  dsimp only [f] at step
  rw [flow.short.initial] at step
  have time : h*ν/4≤w.sign*((g p h).1.1-z.1) := by
    change w.sign*z.1-ν/4*0≤w.sign*(g p h).1.1-ν/4*h at step
    linarith only [step]
  have err := (norm_fst_le ((P p).1-(g p h).1)).trans (defect z)
  change |(P p).1.1-(g p h).1.1|≤ν*Cd*h^3 at err
  have e : |w.sign*((P p).1.1-(g p h).1.1)|≤h*ν/8 := by
    rw [abs_mul,show |w.sign|=1 by cases w <;> norm_num [Wing.sign],one_mul]
    exact err.trans (by nlinarith only [mul_le_mul_of_nonneg_left small (show 0≤h*ν by positivity)])
  change h*ν/8≤outward w*z.1-outward w*(P p).1.1
  cases w <;> dsimp [Wing.sign,outward] at time e ⊢ <;>
    linarith only [time,(abs_le.mp e).1,(abs_le.mp e).2]

set_option maxHeartbeats 2500000 in
/-- A bounded same-selection invariant graph on a translating
completion is exactly the reference on its *outward* tail.
Backwards orbits strictly increase their outward coordinate. -/
theorem numerical_exterior_reference_germ {P : State→State} {Sf S : Plane→ℝ} {σ : Plane→Plane}
    {w : Wing} {a d q : ℝ} (dp : 0<d) (q0 : 0≤q) (q1 : q<1)
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (drift : ∀ z, outward w*z.1-outward w*(numericalGraphBase P S z).1≥d)
    (bound : ∀ z, |S z-Sf z|≤1)
    (normal : ∀ z, a<outward w*z.1 →
      |S (numericalGraphBase P S z)-Sf (numericalGraphBase P S z)|≤q*|S z-Sf z|) :
    (∀ z, a<outward w*z.1 → S z=Sf z) ∧
    (∀ z, ∃ n : ℕ, a<outward w*((σ^[n]) z).1) := by
  have prev (z : Plane) : outward w*z.1+d≤outward w*(σ z).1 := by
    have e := drift (σ z)
    rw [right z] at e
    linarith only [e]
  have back (n : ℕ) (z : Plane) : outward w*z.1+(n:ℝ)*d≤outward w*((σ^[n]) z).1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',Nat.cast_succ]
      linarith only [ih,prev ((σ^[n]) z)]
  refine ⟨?_,?_⟩
  · have iter (n : ℕ) : ∀ z, a<outward w*z.1 → |S z-Sf z|≤q^n := by
      induction n with
      | zero => simpa using fun z (_ : a<outward w*z.1)=>bound z
      | succ n ih =>
        intro z hz
        have hprev : a<outward w*(σ z).1 := by linarith only [prev z,hz,dp]
        have v := normal (σ z) hprev
        rw [right z] at v
        exact v.trans ((mul_le_mul_of_nonneg_left (ih (σ z) hprev) q0).trans_eq (by rw [pow_succ']))
    intro z hz
    by_contra ne
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr ne)) q1
    exact (not_lt_of_ge (iter n z hz)) hn
  · intro z
    obtain ⟨n,hn⟩ := exists_nat_gt ((a-outward w*z.1)/d)
    refine ⟨n,?_⟩
    linarith only [(div_lt_iff₀ dp).mp hn,back n z]

set_option maxHeartbeats 3000000 in
/-- Transport ordinary local C² of the *same* graph through a
finite actual inverse orbit. The derivative of its local base
inverse is invertible by the differentiated two-sided identities. -/
theorem numerical_fixed_graph_c2_from_exterior {P : State→State} {Sf S : Plane→ℝ} {σ : Plane→Plane}
    {w : Wing} {a : ℝ}
    (_sr : ContDiff ℝ 1 S) (σr : ContDiff ℝ 1 σ) (sfr : ContDiff ℝ 2 Sf)
    (left : Function.LeftInverse σ (numericalGraphBase P S))
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (fixed : ∀ z, (P (z,S z)).2=S (P (z,S z)).1)
    (pr : ∀ z, ContDiffAt ℝ 2 P (z,S z))
    (exterior : ∀ z, a<outward w*z.1 → S z=Sf z)
    (reach : ∀ z, ∃ n : ℕ, a<outward w*((σ^[n]) z).1) :
    ContDiff ℝ 2 S := by
  let T := numericalGraphBase P S
  let V := fun z : Plane=>(P (z,S z)).2
  have forward (z : Plane) (r : ContDiffAt ℝ 2 S z) :
      ContDiffAt ℝ 2 S (T z) := by
    have lift : ContDiffAt ℝ 2 (fun b : Plane=>(b,S b)) z := contDiffAt_id.prodMk r
    have tr : ContDiffAt ℝ 2 T z := by
      change ContDiffAt ℝ 2 ((fun p : State=>(P p).1) ∘ (fun b : Plane=>(b,S b))) z
      exact (pr z).fst.comp z lift
    have vr : ContDiffAt ℝ 2 V z := by
      change ContDiffAt ℝ 2 ((fun p : State=>(P p).2) ∘ (fun b : Plane=>(b,S b))) z
      exact (pr z).snd.comp z lift
    let A := fderiv ℝ T z
    let B := fderiv ℝ σ (T z)
    have dT : HasFDerivAt T A z := (tr.differentiableAt (by decide)).hasFDerivAt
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
    have er : ContDiffAt ℝ 2 σ (T z) :=
      (tr.to_localInverse de (by decide)).congr_of_eventuallyEq
        ((tr.hasStrictFDerivAt de (by decide)).localInverse_unique (Eventually.of_forall left))
    have reg : ContDiffAt ℝ 2 (V ∘ σ) (T z) := by
      apply ContDiffAt.comp (T z) _ er
      rwa [left z]
    exact reg.congr_of_eventuallyEq (Eventually.of_forall fun u=>by
      change S u=(P (σ u,S (σ u))).2
      rw [fixed (σ u)]
      exact congrArg S (right u).symm)
  have outer (z : Plane) (hz : a<outward w*z.1) : ContDiffAt ℝ 2 S z := by
    have near : ∀ᶠ u : Plane in 𝓝 z,a<outward w*u.1 :=
      continuousAt_const.eventually_lt ((continuous_fst.const_mul _).continuousAt) hz
    exact sfr.contDiffAt.congr_of_eventuallyEq (near.mono exterior)
  have iter (n : ℕ) (z : Plane) (r : ContDiffAt ℝ 2 S ((σ^[n]) z)) :
      ContDiffAt ℝ 2 S z := by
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

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
