module
public import RKPilot.Finite.TraceOffset

/-! Strict comparison between the chain contribution and the physical control column on the central interval. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Transfer
open Higher
variable {w : Wing} {η p x a b : ℝ}

def mix (A : Column w η p control) (C : Column w η p unitChain) (x : ℝ) :=
  -w.sign*(C.path x + acc w η p x) - η/32*(w.sign*A.path x)

def liftedT (A : Column w η p control) (C : Column w η p unitChain) (x : ℝ) :=
  K w η p x * mix A C x

def forcingT (w : Wing) (η p x : ℝ) :=
  width * η * chainScale η p (sourceU w x) (joined w η p x) -
      η/32 * (w.sign * pathQ w η p control x)

theorem mix_deriv (m : Match η p) (A : Column w η p control) (C : Column w η p unitChain)
    (h : x ∈ core) :
    HasDerivWithinAt (mix A C) (-pathD w η p x * mix A C x + forcingT w η p x) across x := by
  have hx := action_sub (core_pos h)
  have e := chain_eq m.slow (turn_positive w (turn_across hx)) p (joined w η p x)
  have j : pathQ w η p unitChain x + w.sign * Field.fan η p (sourceU w x) (joined w η p x) =
      w.sign * (-width*η*chainScale η p (sourceU w x) (joined w η p x)) := by
    simp only [pathQ,unitChain,sourceTerm,ramp_one (middle.trans h.1),mul_zero,zero_mul,
      add_zero,zero_add,one_mul,← mul_add,e]
  apply ((((C.sol x hx).add (acc_sol w m hx)).const_mul (-w.sign)).sub
    (((A.sol x hx).const_mul w.sign).const_mul (η/32))).congr_deriv
  simp only [mix,forcingT]
  rw [show pathQ w η p unitChain x = _ from eq_sub_of_add_eq j]
  rw [show w.sign * (-width*η*chainScale η p (sourceU w x) (joined w η p x)) =
    -(w.sign*(width*η*chainScale η p (sourceU w x) (joined w η p x))) by ring]
  linear_combination width*η*chainScale η p (sourceU w x) (joined w η p x) * sign_sq w

theorem chain_deriv (m : Match η p) (A : Column w η p control) (C : Column w η p unitChain)
    (h : x ∈ core) :
    HasDerivWithinAt (liftedT A C) (K w η p x * forcingT w η p x) across x :=
  transport w m (action_sub (core_pos h)) (mix_deriv m A C h)

theorem chain_entry (m : Match η p) (A : Column w η p control) (C : Column w η p unitChain) :
    -(1/10^60) ≤ liftedT A C Higher.inner := by
  have h := left_mem_Icc.mpr inner_lt.le
  have v := A.control_high m.slow m.param (core_sub h)
  have e := mul_le_mul_of_nonneg_left v (slow_pos m.slow).le
  have r := abs_le.mp (outer_bound m C)
  have n : -(2*η) ≤ acc w η p Higher.inner ∧ acc w η p Higher.inner ≤ -(η/128) :=
    accel_range w m (core_pos h)
  have d : -(10^23) ≤ mix A C Higher.inner := by
    unfold mix
    cases w <;> simp only [Wing.sign] at e ⊢ <;>
      ring_nf at e r n ⊢ <;> linarith only [e,r.1,r.2,n.1,n.2,m.slow.1,m.slow.2]
  have l := mul_le_mul_of_nonneg_left d (K_pos w η p Higher.inner).le
  refine le_trans ?_ l
  have k := (K_core w m).trans tiny
  have g : (1:ℝ)/10^140 ≤ 1/10^100 := by norm_num
  linarith only [k.trans g]

theorem chain_final (m : Match η p) (A : Column w η p control) (C : Column w η p unitChain) :
    0 < mix A C 0 := by
  have e := slow_pos m.slow
  have j : Higher.inner ≤ -(1/10^6) := by norm_num [Higher.inner]
  have v : -(1/10^6:ℝ) ≤ 0 := by norm_num
  have i : core ⊆ across := fun _ ht => action_sub (core_pos ht)
  have s := increase (f := liftedT A C) j (Icc_subset_Icc_right v |>.trans i)
    (fun t ht => by
      have h : t ∈ core := ⟨ht.1,ht.2.trans v⟩
      exact ⟨_,mul_nonneg (K_pos ..).le ((div_nonneg e.le (by norm_num)).trans
        (core_sign w m h)),chain_deriv m A C h⟩)
  have a : Icc (-(1/10^6)) 0 ⊆ core := Icc_subset_Icc_left j
  have d (t : ℝ) (_ : t ∈ Icc (-(1/10^6)) 0) :
      HasDerivWithinAt (fun t => t*(η/400)) (η/400) across t :=
    (((hasDerivAt_id' t).mul_const _).congr_deriv (one_mul _)).hasDerivWithinAt
  have t := integrate_bound v (a.trans i) d (fun _ h => chain_deriv m A C (a h))
    (fun _ h => le_trans (show η/400 ≤ 1/2*(η/200) by linarith only)
      (mul_le_mul (K_last w m h) (core_sign w m (a h)) (by positivity) (K_pos ..).le))
  have p := chain_entry m A C
  have g : 0 < liftedT A C 0 := by linarith only [m.slow.1,t,p,s]
  rwa [liftedT,K_zero,one_mul] at g

theorem T_bound {y : ℝ} (hy : y ∈ yRange) (S : Family (eta y) (selected y)) :
    (eta y)^2/32 < S.T := by
  have m := at_selected hy
  rw [Family.T,lt_div_iff₀ (S.denom_pos m.slow m.param)]
  have a := chain_final m (S.attack .attracting) (S.tree .attracting)
  have r := chain_final m (S.attack .repelling) (S.tree .repelling)
  simp only [mix,Wing.sign,same_acc hy] at a r
  have z : eta y/32 * S.denom < S.tiltGap := by
    unfold Family.denom Family.tiltGap
    linarith only [a,r]
  linarith only [mul_lt_mul_of_pos_left z (slow_pos m.slow)]

end Transfer

end Trace

end
end RKPilot.Physical.Finite
