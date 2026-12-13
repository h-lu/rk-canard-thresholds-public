module
public import RKPilot.Finite.ChordFields

/-! Propagation of first and centered second differences in a dissipative spatial equation. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Chord

open Trace

/-- A scalar equation with damping bounded below by d. -/
structure Arc (a b d : ℝ) where
  path : Site → ℝ → ℝ
  F : Site → ℝ → ℝ → ℝ
  A : Site → ℝ → ℝ → ℝ → ℝ
  sol : ∀ s, Solves a b (F s) (path s)
  maps : ∀ s, MapsTo (path s) (Icc a b) band
  chord : ∀ s x, x ∈ Icc a b → ∀ z ∈ band, ∀ Z ∈ band,
    F s x Z - F s x z = -A s x z Z * (Z-z)
  damp : ∀ s x, x ∈ Icc a b → ∀ z ∈ band, ∀ Z ∈ band, d ≤ A s x z Z
  test : ∀ {s t : Site} {r l u : ℝ} x, x ∈ Icc a b → Span r s t → l ∈ band → u ∈ band →
    |u-l| ≤ 2*r → Estimate r (F s x l) (F (s.mid t) x (avg l u)) (F t x u)

def Driven (a b d C : ℝ) (f : ℝ → ℝ) :=
  ∃ A B, LinSol a b A B f ∧ (∀ x ∈ Icc a b, d ≤ A x) ∧ (∀ x ∈ Icc a b, |B x| ≤ C)

variable {s t : Site} {a b d C r : ℝ} {f : ℝ → ℝ}

theorem Arc.first (g : Arc a b d) (h : Span r s t) :
    Driven a b d (2*10^12*r) (fun x => g.path t x-g.path s x) := by
  let A := fun x => g.A s x (g.path s x) (g.path t x)
  let B := fun x => g.F t x (g.path t x) - g.F s x (g.path t x)
  refine ⟨A,B,?_,fun x hx => g.damp s x hx _ (g.maps s hx) _ (g.maps t hx),?_⟩
  · intro x hx
    apply ((g.sol t x hx).sub (g.sol s x hx)).congr_deriv
    unfold A B
    linarith only [g.chord s x hx _ (g.maps s hx) _ (g.maps t hx)]
  intro x hx
  have i := g.test x hx h (g.maps t hx) (g.maps t hx) (by rw [sub_self,abs_zero]; linarith [h.pos])
  unfold B
  refine (abs_sub_le _ (g.F (s.mid t) x (avg (g.path t x) (g.path t x))) _).trans ?_
  rw [abs_sub_comm _ (g.F s x (g.path t x))]
  exact (add_le_add i.hi i.lo).trans_eq (by ring)

/-- Compare with the arithmetic mean height before taking a secant. This keeps the
    damping on the unknown second difference and puts only affine data in the forcing. -/
theorem Arc.second (g : Arc a b d) (h : Span r s t)
    (m : ∀ x ∈ Icc a b, |g.path t x-g.path s x| ≤ 2*r) :
    Driven a b d (10^14*r^2) (fun x => g.path s x+g.path t x-2*g.path (s.mid t) x) := by
  let z := fun x => avg (g.path s x) (g.path t x)
  let A := fun x => g.A (s.mid t) x (g.path (s.mid t) x) (z x)
  let B := fun x => g.F s x (g.path s x) + g.F t x (g.path t x) - 2*g.F (s.mid t) x (z x)
  have hz (x) (hx : x ∈ Icc a b) : z x ∈ band := avg_mem (g.maps s hx) (g.maps t hx)
  refine ⟨A,B,?_,fun x hx => g.damp _ x hx _ (g.maps (s.mid t) hx) _ (hz x hx),?_⟩
  · intro x hx
    apply (((g.sol s x hx).add (g.sol t x hx)).sub
      ((g.sol (s.mid t) x hx).const_mul 2)).congr_deriv
    have i := g.chord (s.mid t) x hx _ (g.maps (s.mid t) hx) _ (hz x hx)
    unfold A B
    unfold z avg at i ⊢
    linarith only [i]
  exact fun x hx => (g.test x hx h (g.maps s hx) (g.maps t hx) (m x hx)).diff

theorem Driven.loop (h : Driven (-1) 1 1 C f) (p : f (-1) = f 1) (hc : 0 ≤ C) :
    ∀ x ∈ fullTurn, |f x| ≤ C := by
  obtain ⟨A,B,g,e,b⟩ := h
  refine periodic_column_bound (by norm_num) g p (fun x hx => ?_)
  exact ⟨zero_lt_one.trans_le (e x hx), (b x hx).trans (le_mul_of_one_le_right hc (e x hx))⟩

private theorem upper {A B : ℝ → ℝ} (h : LinSol handoff 0 A B f)
    (e : ∀ x ∈ lastArc, -20 ≤ A x) (b : ∀ x ∈ lastArc, B x ≤ C)
    (v : f handoff ≤ C) (hc : 0 < C) : ∀ x ∈ lastArc, f x ≤ 32*C := by
  let g := fun t : ℝ => Real.exp (24*(t-handoff))*C
  have dg (t : ℝ) : HasDerivAt g (g t*24) t := by
    unfold g
    convert ((((hasDerivAt_id' t).sub_const handoff).const_mul 24).exp.mul_const C) using 1
    ring
  have k := Solves.upper h (g := g) (g' := fun t => g t*24)
    (fun t _ => (dg t).hasDerivWithinAt) (by simpa [g] using v)
    (fun t ht eq => by
      have u : C ≤ g t := le_mul_of_one_le_left hc.le
        (Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.1)))
      have q := mul_le_mul_of_nonneg_right (e t (Ico_subset_Icc_self ht)) (hc.le.trans u)
      rw [eq,neg_mul]
      linarith only [q,b t (Ico_subset_Icc_self ht),u,hc])
  intro x hx
  refine (k _ hx).trans (mul_le_mul_of_nonneg_right ?_ hc.le)
  have j : 24*(x-handoff) ≤ (5:ℕ)*Real.log 2 := by
    unfold handoff
    norm_num
    linarith only [hx.2,Real.log_two_gt_d9]
  have m := Real.exp_le_exp.mpr j
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num)] at m
  exact m.trans_eq (by norm_num)

theorem Driven.final (h : Driven handoff 0 (-20) C f) (v : |f handoff| ≤ C) (hc : 0 < C) :
    ∀ x ∈ lastArc, |f x| ≤ 32*C := by
  obtain ⟨A,B,g,e,b⟩ := h
  have n : LinSol handoff 0 A (fun t => -B t) (fun t => -f t) := by
    intro x hx
    apply (g x hx).neg.congr_deriv
    ring
  intro x hx
  exact abs_le.mpr ⟨neg_le.mp (upper n e (fun y hy => neg_le.mp (abs_le.mp (b y hy)).1)
    (neg_le.mp (abs_le.mp v).1) hc x hx), upper g e (fun y hy => (abs_le.mp (b y hy)).2)
    (abs_le.mp v).2 hc x hx⟩

end Chord


end
end RKPilot.Physical.Finite
