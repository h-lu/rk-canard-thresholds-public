module
public import RKPilot.Finite.SeriesScheme

/-! Strict triangularity of the normal equation. The low grades of the old stage rates can only affect higher grades of the new source. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

variable {K : Type} [CommRing K] {n m : ℕ} {p q : Poly K}

theorem Same.down (a : Same n p q) : Same (n-10) (Series.tail p) (Series.tail q) := by
  intro i h; simp only [tail_coeff]; exact a _ (by simp only [grade] at *; omega)

theorem Same.divided {u v : Poly K} (a : Same n p q)
    (b : Same (n-10) u v) (h : High 10 u) :
    Same (n-10) (Series.diff p u) (Series.diff q v) := by
  rcases le_total 10 n with e|e
  · apply Same.diff _ b h
    rwa [Nat.sub_add_cancel e]
  rw [Nat.sub_eq_zero_of_le e]
  exact zero _ _

namespace Data
variable (a : Data K) (m : ℕ) {b d : Vector K}

theorem mean_same {f g : Stage → Poly K} (h : ∀ i, Same n (f i) (g i)) :
    Same n ((a.rule m).mean f) ((a.rule m).mean g) :=
  ((((h 0).add (h 1)).add (h 1)).add (h 2)).mul_left _

theorem mix_same {f g : Stage → Poly K} (h : ∀ i, Same n (f i) (g i)) (i : Stage) :
    Same n ((a.rule m).mix f i) ((a.rule m).mix g i) :=
  (Same.sum (fun j _ => (h j).mul_left ((a.rule m).A i j))).mul_left _

theorem shift_high (b : Vector K) (i : Stage) : High 10 ((a.rule m).shift b i) :=
  high_add high_X ((high_left high_S _).weaken (by decide))

theorem J_high (b : Vector K) (i : Stage) : High 10 ((a.rule m).J b i) :=
  high_left (a.shift_high m b i) _

end Data

structure Near (n : ℕ) (b d : Vector K) : Prop where
  graph : Same (n-10) b.V d.V
  cost : Same n b.B d.B
  normal : ∀ i, Same n (b.U i) (d.U i)
  fast : ∀ i, Same (n-10) (b.F i) (d.F i)

namespace Near
variable {b d : Vector K} (e : Near n b d) (a : Data K) (m : ℕ)
include e


theorem slow (i : Stage) : Same n ((a.rule m).slow b i) ((a.rule m).slow d i) :=
  (((e.fast i).boost_left (high_add high_X high_X)).weaken (by omega)).sub (e.normal i)

theorem shift (i : Stage) : Same (n+11) ((a.rule m).shift b i) ((a.rule m).shift d i) :=
  (Same.rfl _ _).add (((a.mix_same m e.fast i).boost_left high_S).weaken (by omega))

theorem J (i : Stage) : Same (n+11) ((a.rule m).J b i) ((a.rule m).J d i) :=
  (e.shift a m i).mul ((e.shift a m i).inv m)

theorem gain (i : Stage) : Same (n+11) ((a.rule m).gain b i) ((a.rule m).gain d i) :=
  (Same.rfl _ _).sub ((e.J a m i).mul_left _)

theorem drift (i : Stage) : Same (n+11) ((a.rule m).drift b i) ((a.rule m).drift d i) :=
  ((((a.mix_same m e.fast i).boost_left high_S).weaken (by omega)).mul_right _).mul
    ((e.shift a m i).inv m)

theorem gap (i : Stage) : Same n ((a.rule m).gap b i) ((a.rule m).gap d i) :=
  (a.mix_same m e.normal i).add ((((a.mix_same m e.fast i).pow 2).boost_left high_S).weaken
    (by omega))

theorem W : Same (n-10) ((a.rule m).W b) ((a.rule m).W d) := (Same.rfl _ _).add e.graph

theorem rem (i : Stage) : Same (n+1) ((a.rule m).rem b i) ((a.rule m).rem d i) := by
  have v : Same (n+1) (X*(a.rule m).J b i*b.V) (X*(a.rule m).J d i*d.V) := by
    apply Same.trans (q := X*(a.rule m).J b i*d.V)
    · exact (e.graph.boost_left (high_mul high_X (a.J_high m b i))).weaken (by omega)
    exact (((e.J a m i).mul_left X).mul_right _).weaken (by omega)
  let f := fun t : Vector K => -((a.rule m).half*(a.rule m).J t i)-(a.rule m).gain t i*X^2
  have w : Same (n+1) (b.B*f b) (d.B*f d) := by
    have u : High 10 (f b) := by
      have c := high_right (a.rule m).half (a.J_high m b i)
      have k := high_right ((a.rule m).gain b i) (high_pow (high_X (K := K)) 2)
      apply high_sub _ (k.weaken (by decide))
      simpa only [zero_sub] using high_sub (Same.rfl 10 0) c
    apply Same.trans (q := d.B*f b)
    · exact (e.cost.boost u).weaken (by omega)
    apply Same.mul_left
    have l := (Same.rfl (n+11) 0).sub ((e.J a m i).mul_left (a.rule m).half)
    rw [zero_sub,zero_sub] at l
    exact (l.sub ((e.gain a m i).mul_right _)).weaken (by omega)
  have y := (e.J a m i).weaken (show n ≤ n+11 by omega)
  have z := (e.gain a m i).weaken (show n ≤ n+11 by omega)
  have u := y.sub (e.cost.mul z)
  have t := (e.W a m).sub ((a.mix_same m (e.slow a m) i).weaken (by omega))
  have k := (u.weaken (show n-10 ≤ n by omega)).mul t
  unfold Rule.rem
  apply Same.sub
  · apply Same.add _ w
    apply Same.sub _ (((e.drift a m i).mul_right _).weaken (by omega))
    apply Same.add
    · exact ((Same.rfl _ _).sub ((((e.drift a m i).mul_left _).mul_right _).weaken
        (by omega))).sub v
    rw [mul_assoc,mul_assoc]
    exact ((z.mul (e.gap a m i)).boost_left (high_add high_X high_X)).weaken (by omega)
  rw [mul_assoc,mul_assoc]
  exact (k.boost_left high_S).weaken (by omega)

theorem descent : Same (n+1) ((a.rule m).descent b) ((a.rule m).descent d) := by
  have w := a.mean_same m e.fast
  have x := ((w.mul_left (a.rule m).h).boost_left high_S).weaken (show n-10-10 ≤ n-10+21 by omega)
  have y := e.graph.divided x ((high_left high_S _).weaken (by decide))
  have z := (Same.rfl _ ((a.rule m).half+(a.rule m).c)).add y
  have u := z.sub ((w.mul_left (a.rule m).h).weaken (by omega))
  unfold Rule.descent
  rw [mul_assoc,mul_assoc]
  exact (((w.weaken (by omega)).mul u).boost_left high_S).weaken (by omega)

theorem source : Same (n+1) ((a.rule m).source b) ((a.rule m).source d) :=
  (e.descent a m).sub (a.mean_same m (e.rem a m))

end Near

end Series

end
end RKPilot.Physical.Finite
