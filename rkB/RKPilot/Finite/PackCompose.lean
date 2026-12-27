module
public import RKPilot.Finite.PackWeights

/-! Substitution of a displaced spatial argument in the low polynomial. The spare spatial radius pays for the displacement. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

def bare (u : Slot) : Slot := (u.1,0,u.2.2)
def subMon (x : Form) : Multiplicative Slot →* Form where
  toFun u := single (bare u.toAdd) 1 * x^u.toAdd.2.1
  map_one' := by change single 0 1*x^0 = _; rw [pow_zero,mul_one]; rfl
  map_mul' := by
    intro u v
    change single (bare (u.toAdd+v.toAdd)) 1*x^(u.toAdd.2.1+v.toAdd.2.1) = _
    rw [show bare (u.toAdd+v.toAdd) = bare u.toAdd + bare v.toAdd from rfl,pow_add,mul_mul_mul_comm,
      single_mul_single,one_mul]

def substitute (x : Form) : Form →+* Form :=
  (AddMonoidAlgebra.lift ℤ Form Slot (subMon x)).toRingHom

@[simp] theorem substitute_single (x : Form) (i : Slot) (a : ℤ) :
    substitute x (single i a) = single (bare i) a*x^i.2.1 := by
  change ((AddMonoidAlgebra.lift ℤ Form Slot) (subMon x)) (single i a) = _
  rw [lift_single]
  change a • (single (bare i) 1*x^i.2.1) = _
  rw [← smul_mul_assoc,smul_single,smul_eq_mul,mul_one]

theorem substitute_monomial {x : Form} (h : Limit x (-1) (1/4)) (i : Slot) (a : ℤ)
    (u : i.2.2 ≤ level i) :
    Limit (substitute x (single i a)) 0 (|(a:ℝ)| * radius 4 i) := by
  rw [substitute_single]
  have b : Limit (single (bare i) a) i.2.1 (|(a:ℝ)| * radius 5 (bare i)) := by
    refine ⟨Span.atom _ ?_,(size_single ..).le⟩
    simp only [level,bare] at *; omega
  apply (b.mul (h.power i.2.1)).up (by simp)
  unfold radius weight bare
  simp only [pow_zero,mul_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by simp only [one_div,mul_inv,inv_pow]; ring)

theorem decompose (p : Form) : ∑ i ∈ p.coeff.support, single i (p.coeff i) = p := by
  apply AddMonoidAlgebra.ext
  simp only [coeff_sum,coeff_single]
  exact Finsupp.sum_single _

theorem substitute_bound {x p : Form} (e : Limit x (-1) (1/4)) (w : Span p 0) :
    Limit (substitute x p) 0 (size 4 p) := by
  conv => arg 1; rw [← decompose p,map_sum]
  exact Limit.sum fun i hi => substitute_monomial e _ _ (by have := w i hi; omega)

theorem size_substitution {x p : Form} (e : Limit x (-1) (1/4)) (w : Span p 0) :
    size 5 (substitute x p) ≤ size 4 p := (substitute_bound e w).size_le

theorem shifted_height {q : Input} (v : Book.valid q.w = true)
    (e : (Book.load q.w:ℝ) ≤ 4*Book.quota) (z : Limit q.nextX.f (-1) (1/4)) :
    Limit (substitute q.nextX.f q.height.f) 0 4 := by
  have k := Book.limits v e
  have m := (Book.mass v).trans ((div_le_iff₀ (by norm_num [Book.quota] :
    (0:ℝ)<Book.quota)).mpr e)
  exact (substitute_bound z k.span).up le_rfl m

end Pack

end
end RKPilot.Physical.Finite
