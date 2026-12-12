module
public import RKPilot.Finite.SeriesSolution

/-! Recovery of the distinguished graph by one triangular update of any solution with the same spatial degree convention. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

variable {K : Type} [CommRing K] {p q d : Poly K} {a : Data K} {b : Vector K} {n m : ℕ}

theorem Same.chop (h : Same n p q) : Series.trim n p = Series.trim n q :=
  (h.trim n).eq (trim_low _ _) (trim_low _ _)

namespace Data
theorem unique (a : Data K) (n : ℕ) (h : a.push n b = b) : a.trial n = b := by
  have e (j : ℕ) : Near j (a.trial n) b := by
    induction j with
    | zero => exact ⟨Same.zero _ _,Same.zero _ _,fun _ => Same.zero _ _,fun _ => Same.zero _ _⟩
    | succ j ih =>
      have k := (ih.push a n).push a n
      rwa [a.fixed,h,a.fixed,h] at k
  apply (e (n+10)).eq (a.solve_bound ..)
  simpa only [h] using a.push_bound n b

theorem congr_push (a : Data K) (n : ℕ) {c : Vector K} (v : b.V = c.V) (k : b.B = c.B)
    (h : ∀ i, Same n (b.F i) (c.F i)) (u : ∀ i, Same n (b.U i) (c.U i)) :
    a.push n b = a.push n c := by
  have l : Near n b c := ⟨by rw [v]; exact Same.rfl _ _,by rw [k]; exact Same.rfl _ _,
    u,fun i => (h i).weaken (by omega)⟩
  have f (i) : Same n ((a.rule n).fast b i) ((a.rule n).fast c i) :=
    ((l.gain a n i).weaken (by omega)).mul
      (((Same.rfl _ _).add (show Same n b.V c.V by rw [v]; exact Same.rfl _ _)).add (l.gap a n i))
  have z (i) : Same n ((a.rule n).normal b i) ((a.rule n).normal c i) :=
    ((((l.graph.boost_left (high_add high_X high_X)).weaken (by omega)).add l.cost).add
      ((l.rem a n i).weaken (by omega)))
  have t := ((l.source a n).weaken (show n ≤ n+1 by omega)).chop
  have i := funext fun i => (f i).chop
  have j := funext fun i => (z i).chop
  unfold push; dsimp only
  rw [t,i,j]

end Data

namespace Equations
variable (u : Equations n a b)
include u

theorem recover {a₀ : Data K} (v : b.V = (a₀.trial n).V) (k : b.B = (a₀.trial n).B)
    (h : a.c = a₀.c) : (a.trial n).V = b.V ∧ (a.trial n).B = b.B := by
  have u₀ : Equations n a₀ (a₀.trial n) := by
    have j := u.unit
    rw [h] at j
    exact ⟨j,a₀.orderF _,fun i => a₀.orderG _ i j,a₀.orderW _ j⟩
  have e := u.source
  dsimp only at e
  rw [v,k,← u₀.source] at e
  have t := (down_iff.mp e).chop
  let p := a.push n b
  have q : p.V = b.V ∧ p.B = b.B := by
    rw [v,k]
    have f := congrArg (fun m => (m.V,m.B)) (a₀.fixed n)
    dsimp only [p,Data.push] at f ⊢
    rw [t,h]
    exact Prod.mk.inj f
  have g : a.push n p = p := by
    refine a.congr_push n q.1 q.2 (fun i => ?_) (fun i => ?_)
    · exact (trim_same _ _).trans (down_iff.mp (u.fast i)).symm
    exact (trim_same _ _).trans (down_iff.mp (u.normal i)).symm
  rw [a.unique n g]
  exact q

end Equations

end Series

end
end RKPilot.Physical.Finite
