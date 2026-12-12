module
public import RKPilot.Finite.TraceWeight

/-! A finite antiderivative in physical distance, with the error propagated to the logarithm of the exact transfer. -/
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

def term (w : Wing) (n : ℕ) (D : ℝ) :=
  80/9/baseSq^(n+1) *
    (u*(D^(2*n+2)/(2*(n:ℝ)+2)) + w.sign*(D^(2*n+3)/(2*(n:ℝ)+3)))

def termD (w : Wing) (n : ℕ) (D : ℝ) :=
  80/9/baseSq^(n+1) * (u*D^(2*n+1)+w.sign*D^(2*n+2))

def action (w : Wing) (D : ℝ) :=
  term w 0 D+term w 1 D+term w 2 D+term w 3 D+term w 4 D+term w 5 D

theorem monomial (n : ℕ) (D : ℝ) :
    HasDerivAt (fun t : ℝ => t^(n+1)/((n:ℝ)+1)) (D^n) D := by
  apply (((hasDerivAt_id' D).pow (n+1)).div_const ((n:ℝ)+1)).congr_deriv
  rw [mul_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_div_cancel_left₀ _ (by positivity)]

theorem term_deriv (w : Wing) (n : ℕ) (D : ℝ) : HasDerivAt (term w n) (termD w n D) D := by
  have a := monomial (2*n+1) D
  have b := monomial (2*n+2) D
  push_cast at a b
  rw [add_assoc (2*(n:ℝ)),show (1:ℝ)+1=2 by norm_num] at a
  rw [add_assoc (2*(n:ℝ)),show (2:ℝ)+1=3 by norm_num] at b
  exact ((a.const_mul u).add (b.const_mul w.sign)).const_mul (80/9/baseSq^(n+1))

theorem action_deriv (w : Wing) (D : ℝ) : HasDerivAt (action w) (partialRate w D) D := by
  have d (n : ℕ) := term_deriv w n D
  apply ((((((d 0).add (d 1)).add (d 2)).add (d 3)).add (d 4)).add (d 5)).congr_deriv
  unfold termD partialRate poly ratioD baseSq
  ring

theorem action_zero (w : Wing) : action w 0 = 0 := by norm_num [action,term]

def costError (w : Wing) (η p x : ℝ) :=
  η*logK w η p x + action w (distU x)

theorem cost_deriv (w : Wing) (m : Match η p) (h : x ∈ across) :
    HasDerivAt (costError w η p) (residualD w η p x) x := by
  have z : HasDerivAt distU (-width) x := by
    unfold distU
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul width).fun_neg
  apply (((logK_deriv w m h).const_mul η).add ((action_deriv w (distU x)).comp x z)).congr_deriv
  unfold residualD
  ring

theorem bounds (w : Wing) (m : Match η p) (hx : x ∈ actionArc) :
    -action w (distU x) + x/5000 ≤ η*logK w η p x ∧
    η*logK w η p x ≤ -action w (distU x) - x/5000 := by
  have i : Icc x 0 ⊆ actionArc := Icc_subset_Icc_left hx.1
  have d := fun t ht => cost_deriv w m (action_sub (i (show t ∈ Icc x 0 from ht)))
  have b := fun t ht => abs_le.mp (residualD_bound w m (i (show t ∈ Icc x 0 from ht)))
  have z : costError w η p 0 = 0 := by
    simp [costError,logK_zero,distU,action_zero]
  have a := increase (f := fun t => t/5000-costError w η p t) hx.2 i
    (fun t ht => ⟨_,sub_nonneg.mpr (b t ht).2,
      (((hasDerivAt_id' t).div_const _).sub (d t ht)).hasDerivWithinAt⟩)
  have c := increase (f := fun t => costError w η p t+t/5000) hx.2 i
    (fun t ht => ⟨_,neg_le_iff_add_nonneg.mp (b t ht).1,
      ((d t ht).add ((hasDerivAt_id' t).div_const _)).hasDerivWithinAt⟩)
  rw [z] at a c
  unfold costError at a c
  constructor <;> linarith only [a,c]

theorem K_le (w : Wing) (m : Match η p) (hx : x ∈ actionArc) {r : ℝ}
    (h : -action w (distU x)-x/5000 ≤ r) : K w η p x ≤ Real.exp (r/η) :=
  Real.exp_le_exp.mpr ((le_div_iff₀ (slow_pos m.slow)).mpr
    ((mul_comm _ _).trans_le ((bounds w m hx).2.trans h)))

theorem K_ge (w : Wing) (m : Match η p) (hx : x ∈ actionArc) {r : ℝ}
    (h : r ≤ -action w (distU x)+x/5000) : Real.exp (r/η) ≤ K w η p x :=
  Real.exp_le_exp.mpr ((div_le_iff₀ (slow_pos m.slow)).mpr
    ((h.trans (bounds w m hx).1).trans_eq (mul_comm _ _)))

end Transfer

end Trace

end
end RKPilot.Physical.Finite
