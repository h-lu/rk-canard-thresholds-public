module
public import RKPilot.Finite.InnerEstimates

/-! A comparison norm whose spatial constant column separates the attack error from the height error. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

variable {a : Knobs} {p q : P} {v w : Vector ℂ} {i : Stage} {r : ℝ}

def joint (v w : Vector ℂ) := (X+X)*(v.V-w.V)+(v.B-w.B)
def maximum (f : Stage → ℝ) := Finset.univ.sup' Finset.univ_nonempty f
def distance (v w : Vector ℂ) :=
  max (mass (joint v w))
    (max (maximum fun j => mass (v.F j-w.F j)/90) (maximum fun j => mass (v.U j-w.U j)/2))

theorem maximum_le {f : Stage → ℝ} : maximum f ≤ r ↔ ∀ i, f i ≤ r := by
  simp [maximum,Finset.sup'_le_iff]

theorem axis_mul (p : P) : axis (X*p) = 0 := by
  induction p using induction_linear with
  | zero => simp
  | add p q e f => rw [mul_add,axis_add,e,f,zero_add]
  | single i z => simp [X,single_mul_single,axis_single]

theorem tail_mul (p : P) : tail (X*p) = p := by
  induction p using induction_linear with
  | zero => simp
  | add p q e f => rw [mul_add,tail_add,e,f]
  | single i z =>
    simp [X,single_mul_single,tail_single,Nat.add_comm 1]

theorem axis_sub (p q : P) : axis (p-q) = axis p-axis q := by
  rw [eq_sub_iff_add_eq,← axis_add,sub_add_cancel]

theorem tail_sub (p q : P) : tail (p-q) = tail p-tail q := by
  rw [eq_sub_iff_add_eq,← tail_add,sub_add_cancel]

theorem mass_double (p : P) : mass (p+p) = 2*mass p := by
  have e : (p+p).coeff.support ⊆ p.coeff.support := by
    rw [coeff_add]
    exact Finsupp.support_add.trans (by simp)
  unfold mass
  rw [small.on_support _ e,small.on_support _ (Finset.Subset.refl _),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_add,Finsupp.add_apply,← two_mul,norm_mul,Complex.norm_ofNat,mul_assoc]

structure Gap (a : Knobs) (v w : Vector ℂ) (r : ℝ) : Prop where
  params : a.TableBounds
  left : Tidy a v
  right : Tidy a w
  col : mass (joint v w) ≤ r
  fast : ∀ i, mass (v.F i-w.F i) ≤ 90*r
  normal : ∀ i, mass (v.U i-w.U i) ≤ 2*r

namespace Gap
theorem choice (u : a.TableBounds) (l : Tidy a v) (h : Tidy a w) :
    Gap a v w (distance v w) := by
  refine ⟨u,l,h,le_max_left ..,?_,?_⟩
  · intro i
    rw [mul_comm,← div_le_iff₀ (by norm_num : (0:ℝ) < 90)]
    exact (maximum_le (f := fun j => mass (v.F j-w.F j)/90) (r := distance v w)).mp ((le_max_left _ _).trans (le_max_right _ _)) i
  intro i
  rw [mul_comm,← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (maximum_le (f := fun j => mass (v.U j-w.U j)/2) (r := distance v w)).mp ((le_max_right _ _).trans (le_max_right _ _)) i

variable (g : Gap a v w r)
include g

theorem nonneg : 0 ≤ r := (small.nn _).trans g.col

theorem attack : mass (v.B-w.B) ≤ r := by
  have k := (small.mass_axis _).trans g.col
  rw [joint,add_mul,axis_add,axis_add,axis_mul,zero_add,axis_sub,g.left.column.constant.1,
    g.right.column.constant.1,zero_add] at k
  exact k

theorem height : mass (v.V-w.V) ≤ 80*r := by
  have k := (small.mass_tail _).trans (div_le_div_of_nonneg_right g.col small.hx.le)
  rw [joint,add_mul,tail_add,tail_add,tail_mul,tail_sub,g.left.column.constant.2,
    g.right.column.constant.2,sub_zero,add_zero] at k
  change mass (_+_) ≤ r/(1/160) at k
  rw [mass_double] at k
  linarith

end Gap

end Inner

end
end RKPilot.Physical.Finite
