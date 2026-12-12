module
public import RKPilot.Finite.SeriesBounds

/-! Invariant coefficient bounds for every iterate, uniform up to the full step radius. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

variable {K : Type} [NormedCommRing K] [NormOneClass K] {a : Data K} {n : ℕ} {d : Disk} {b : Vector K}

namespace Size
variable (u : Size d n) (h : Params a) (v : Safe d n b)
include u h v

theorem rem (i : Stage) : d.mass ((a.rule n).rem b i) ≤ 7/1000 := by
  have q := u.J h v i
  have g := u.gain h v i
  have y := u.drift h v i
  have l := u.W h v
  have w := d.mul (d.mul (d.add (d.mass_one (K := K)).le (h.c d n)) (d.power u.x 3))
    (inverse (n := n) (u.x.trans (by norm_num)))
  have e := d.mul (d.mul u.x y) (u.line h)
  have f := d.mul (d.mul u.x q) v.v
  have j := d.mul (d.mul u.x2 g) (u.gap h v i)
  have m := d.mul y (d.sub d.mass_one.le (d.power u.x 2))
  have p := d.mul v.attack (d.sub ((d.mass_neg _).le.trans (d.mul (h.half d n) q))
    (d.mul g (d.power u.x 2)))
  have t := d.mul (d.mul u.s (d.sub q (d.mul v.attack g)))
    (d.sub l (h.mix (u.slow_mass (a := a) v) n i))
  exact (d.sub (d.add (d.sub (d.add (d.sub (d.sub ((d.mass_neg _).le.trans w) e) f) j) m) p) t).trans
    (by norm_num)

theorem normal (i : Stage) : d.mass ((a.rule n).normal b i) ≤ 18/1000 := by
  have k : d.mass ((X+X)*b.V+b.B) ≤ 11/1000 := by
    exact v.joint
  exact (d.add k (u.rem h v i)).trans (by norm_num)

omit u in
theorem advance : d.mass ((a.rule n).advance b) ≤ d.s*(71/100) := by
  exact d.mul d.mass_S.le ((d.mul (h.h_mass d n) (h.mean v.fastMass n)).trans (by norm_num))

theorem slope :
    d.s*d.mass (diff b.V ((a.rule n).advance b)) ≤ 51/10000 := by
  have l := d.hs
  have z := u.budget
  have g : ∀ i ∈ b.V.coeff.support, (i.1:ℝ) ≤ (n:ℝ)/10 := by
    intro i hi
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<10)]
    have b' := lt_of_not_ge (mt (v.graph i) (Finsupp.mem_support_iff.mp hi))
    unfold grade at b'
    exact_mod_cast (show i.1*10 ≤ n by omega)
  have m := advance h v
  have r : (107:ℝ)/100*(1-n/10*d.mass ((a.rule n).advance b)/d.x) ≥ 1 := by
    rw [u.space]
    linarith only [z,mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) n)]
  have t := d.mass_diff g (by norm_num : (0:ℝ)<107/100) r
  rw [u.space] at t
  refine (mul_le_mul_of_nonneg_left t l.le).trans ?_
  have s : (0:ℝ) ≤ n := by positivity
  linarith only [mul_le_mul z v.v (d.nn _) (by norm_num),s]

theorem descent : d.mass ((a.rule n).descent b) ≤ 38/10000 := by
  have x := u.slope h v
  have p := h.mean v.fastMass n
  have w := d.sub (d.add (d.add (h.half d n) (h.c d n)) (le_refl
    (d.mass (diff b.V ((a.rule n).advance b))))) (d.mul (h.h_mass d n) p)
  exact (d.mul (d.mul d.mass_S.le p) w).trans (by linarith only [x,u.slow])

theorem source : d.mass ((a.rule n).source b) ≤ 11/1000 :=
  (d.sub (u.descent h v) (h.mean (u.rem h v) n)).trans (by norm_num)

theorem push : Safe d n (a.push n b) := by
  have i := (d.mass_trim n _).trans (u.source h v)
  refine ⟨a.push_bound n b,?_,(d.mass_axis _).trans i,?_,fun j =>
    (d.mass_trim n _).trans (u.normal h v j),fun j => (d.mass_trim n _).trans (u.fast h v j)⟩
  · have f := (d.mass_tail _).trans (div_le_div_of_nonneg_right i d.hx.le)
    rw [u.space] at f
    exact (d.mul (d.mass_C _).le f).trans (by
      have l := (norm_add_le a.c a.c).trans (add_le_add h.quarter h.quarter)
      linarith)
  let p := trim n ((a.rule n).source b)
  change d.mass ((X+X)*(C (a.c+a.c)*tail p)+axis p) ≤ _
  have e : C (a.c+a.c)+C (a.c+a.c) = 1 := by rw [← C_add,h.unit,C_one]
  rw [← mul_assoc,add_mul,← mul_add,e,mul_one,split]
  exact i

omit v in
theorem solve (k : ℕ) : Safe d n (a.solve n k) := by
  induction k with
  | zero =>
    refine ⟨a.solve_bound n 0,?_,?_,?_,?_,?_⟩ <;> norm_num [Data.solve,init]
  | succ k i => exact u.push h i

omit v in
theorem trial : Safe d n (a.trial n) := u.solve h _

end Size

end Series

end
end RKPilot.Physical.Finite
