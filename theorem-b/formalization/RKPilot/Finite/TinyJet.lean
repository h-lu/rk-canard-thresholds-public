module
public import RKPilot.Finite.TinyDisk

/-! Two derivatives of an analytic curve in the presence of a cubic perturbation. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

namespace Focus
open Pack (Book Key)
open Pack.Certificate

namespace Tiny
open Carry (central extended tip sharp origin)
open Trace (selected)

open Flight
attribute [local irreducible] Data.trial

section
variable {f g h : ℂ → ℂ} {x b : ℂ}

theorem analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {z : ℂ} (h : ∀ᶠ k in 𝓝 z, DifferentiableAt ℂ f k) : AnalyticAt ℂ f z := by
  obtain ⟨U,l,o,a⟩ := _root_.mem_nhds_iff.mp h
  exact DifferentiableOn.analyticAt (s := U) (fun k hk =>
    (show DifferentiableAt ℂ f k from l hk).differentiableWithinAt) (o.mem_nhds a)

theorem flat (v : h 0 = 0) (e : ∀ᶠ k in 𝓝 (0:ℂ), ‖h k‖ ≤ ‖k‖^2) : HasDerivAt h 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun k : ℂ => ‖k‖) (𝓝[≠] 0) (𝓝 0) by simpa using
      ((continuousAt_id (x := (0:ℂ))).continuousWithinAt (s := {(0:ℂ)}ᶜ)).tendsto.norm)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds e] with k hk i
  have a := norm_pos_iff.mpr (mem_compl_singleton_iff.mp hk)
  rw [zero_add,v,sub_zero,norm_smul,norm_inv,inv_mul_le_iff₀ a,← sq]
  exact i

theorem cubic (v : h 0 = 0) (e : ∀ᶠ k in 𝓝 (0:ℂ), ‖h k‖ ≤ ‖k‖^3) :
    dslope h 0 0 = 0 ∧ HasDerivAt (dslope h 0) 0 0 := by
  have i : HasDerivAt h 0 0 := by
    apply flat v
    filter_upwards [closedBall_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1),e] with k hk a
    exact a.trans (pow_le_pow_of_le_one (norm_nonneg _) (Cauchy.disk.mp hk) (by decide))
  have j : dslope h 0 0 = 0 := by rw [dslope_same,i.deriv]
  refine ⟨j,flat j (e.mono fun k hk => ?_)⟩
  by_cases a : k = 0
  · simp [a,i.deriv]
  rw [← Cauchy.one v,norm_mul,pow_succ' ‖k‖ 2] at hk
  exact le_of_mul_le_mul_left hk (norm_pos_iff.mpr a)

theorem times (x : ℂ) (a : AnalyticAt ℂ f 0) (i : HasDerivAt f b 0) :
    HasDerivAt (fun k => x+k*f k) (f 0) 0 ∧
    HasDerivAt (deriv (fun k => x+k*f k)) (2*b) 0 := by
  constructor
  · simpa using ((hasDerivAt_id' (0:ℂ)).fun_mul i).const_add x
  have e : deriv (fun k => x+k*f k) =ᶠ[𝓝 0] fun k => f k+k*deriv f k := by
    filter_upwards [a.eventually_analyticAt] with k hk
    simpa using (((hasDerivAt_id' k).fun_mul hk.differentiableAt.hasDerivAt).const_add x).deriv
  refine (i.add ((hasDerivAt_id' (0:ℂ)).fun_mul a.deriv.differentiableAt.hasDerivAt)
    |>.congr_deriv ?_).congr_of_eventuallyEq e
  rw [i.deriv]; ring

theorem expansion2 {z : ℂ → ℂ} (x : ℂ) (u : AnalyticAt ℂ f 0) (v : AnalyticAt ℂ g 0)
    (w : AnalyticAt ℂ h 0) (j : HasDerivAt f b 0) (l : h 0 = 0)
    (e : ∀ᶠ k in 𝓝 (0:ℂ), ‖h k‖ ≤ ‖k‖^3)
    (a : ∀ k, z k = x+k*f k+k^2*g k+h k) :
    HasDerivAt z (f 0) 0 ∧ HasDerivAt (deriv z) (2*b+2*g 0) 0 := by
  obtain ⟨m,n⟩ := cubic l e
  let F := fun k => f k+k*g k+dslope h 0 k
  have d : HasDerivAt F (b+g 0) 0 := by
    apply ((j.add ((hasDerivAt_id' _).fun_mul v.differentiableAt.hasDerivAt)).add n).congr_deriv
    ring
  have i : AnalyticAt ℂ F 0 := (u.add (analyticAt_id.mul v)).add (w.dslope 0)
  have r : z = fun k => x+k*F k := by
    ext k
    rw [a]
    unfold F
    rw [mul_add k _ (dslope h 0 k),Cauchy.one l]
    ring
  rw [r]
  have q := times x i d
  rwa [show F 0 = f 0 by simp only [F,m,zero_mul,add_zero],mul_add 2 b] at q

theorem dfst {g : ℂ → Pair} {v : Pair} (h : HasDerivAt g v x) :
    HasDerivAt (fun t => (g t).1) v.1 x :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x h

theorem dsnd {g : ℂ → Pair} {v : Pair} (h : HasDerivAt g v x) :
    HasDerivAt (fun t => (g t).2) v.2 x :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x h

end

end Tiny


end Focus

end Inner

end
end RKPilot.Physical.Finite
