module
public import RKPilot.Finite.Variation

/-! Identify the actual divided difference, then specialize to the diagonal. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

variable {a b l r p : ℝ} {I : Set ℝ} {v : ℝ → ℝ → ℝ}

structure GraphArc (E : SecantODE a b l r I) (v : ℝ → ℝ → ℝ) : Prop where
  span : a < b
  sol : ∀ p ∈ I, Solves a b (E.F p) (v p)
  maps : ∀ p ∈ I, MapsTo (v p) (Icc a b) (Icc l r)
  joint : ContinuousOn (Function.uncurry v) (I ×ˢ Icc a b)

structure IsColumn (E : SecantODE a b l r I) (v : ℝ → ℝ → ℝ) (p : ℝ)
    (w : I → ℝ → ℝ) : Prop where
  cont : ∀ t, Continuous (fun q => w q t)
  secant : ∀ q : I, ∀ t ∈ Icc a b, v q t - v p t = w q t * (q.val - p)
  sol : ∀ q : I, Solves a b
    (fun t z => -E.A p t (v p t) (v q t) * z + E.B t (v q t)) (w q)

namespace GraphArc

variable {E : SecantODE a b l r I} (H : GraphArc E v)

private theorem data (hp : p ∈ I) (H : GraphArc E v) :
    ∃ A B : I → ℝ → ℝ, Continuous (Function.uncurry A) ∧ Continuous (Function.uncurry B) ∧
    ∀ q : I, ∀ t ∈ Icc a b, A q t = E.A p t (v p t) (v q t) ∧ B q t = E.B t (v q t) := by
  let x := clip H.span.le
  let A := fun (q : I) t => E.A p (x t) (v p (x t)) (v q (x t))
  let B := fun (q : I) t => E.B (x t) (v q (x t))
  have cx : Continuous (fun t : I × ℝ => x t.2) := (clip_cont _).comp continuous_snd
  have cm (t) : x t ∈ Icc a b := clip_mem _ _
  have cv : Continuous (fun t : I × ℝ => v t.1 (x t.2)) :=
    H.joint.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk cx)
      (fun t => ⟨t.1.2,cm _⟩)
  have cp : Continuous (fun t : I × ℝ => v p (x t.2)) :=
    (H.sol p hp).cont.comp_continuous cx fun _ => cm _
  refine ⟨A,B,(E.normal p hp).comp_continuous (cx.prodMk (cp.prodMk cv))
    (fun t => ⟨cm _,H.maps p hp (cm _),H.maps _ t.1.2 (cm _)⟩),
    E.source.comp_continuous (cx.prodMk cv) (fun t => ⟨cm _,H.maps _ t.1.2 (cm _)⟩),?_⟩
  intro q t ht
  simp only [A,B,x,clip_id H.span.le ht,and_self]

private theorem residual {A B : I → ℝ → ℝ} {w : I → ℝ → ℝ} (hp : p ∈ I)
    (H : GraphArc E v) (q : I)
    (eq : ∀ t ∈ Icc a b, A q t = E.A p t (v p t) (v q t) ∧ B q t = E.B t (v q t))
    (hw : ∀ t, HasDerivAt (w q) (-A q t * w q t + B q t) t) :
    Solves a b (fun t z => -A q t * z)
      (fun t => v q t - v p t - w q t * (q.val-p)) := by
  intro t ht
  have e := E.diff p hp _ q.2 _ ht _ (H.maps _ hp ht) _ (H.maps _ q.2 ht)
  convert ((H.sol _ q.2 t ht).sub (H.sol _ hp t ht)).sub
    ((hw t).hasDerivWithinAt.mul_const (q.val-p)) using 1
  dsimp only
  rw [e,(eq t ht).1,(eq t ht).2]
  ring

theorem column (hp : p ∈ I) {s : I → ℝ} (hs : Continuous s)
    (base : ∀ q : I, v q a - v p a = s q * (q.val-p)) (H : GraphArc E v) :
    ∃ w, IsColumn E v p w ∧ ∀ q, w q a = s q := by
  obtain ⟨A,B,ca,cb,eq⟩ := H.data hp
  obtain ⟨w,cw,hw⟩ := linear_columns ca cb a hs
  refine ⟨w,⟨cw,?_,?_⟩,fun q => (hw q).1⟩
  · intro q t ht
    exact sub_eq_zero.mp (zero_homogeneous ca (H.residual hp q (eq q) (hw q).2)
      (by rw [base q,(hw q).1,sub_self]) t ht)
  · intro q t ht
    dsimp only
    rw [← (eq q t ht).1,← (eq q t ht).2]
    exact ((hw q).2 t).hasDerivWithinAt

theorem periodic_column (hp : p ∈ I) (per : ∀ p ∈ I, v p a = v p b)
    (pos : ∀ x ∈ Icc a b, ∀ z ∈ Icc l r, ∀ t ∈ Icc l r, 0 < E.A p x z t)
    (H : GraphArc E v) :
    ∃ w, IsColumn E v p w ∧ ∀ q, w q a = w q b := by
  obtain ⟨A,B,ca,cb,eq⟩ := H.data hp
  have pa (q : I) (t) (ht : t ∈ Icc a b) : 0 < A q t := by
    rw [(eq q t ht).1]
    exact pos _ ht _ (H.maps _ hp ht) _ (H.maps _ q.2 ht)
  obtain ⟨w,cw,hw⟩ := linear_periodic ca cb H.span pa
  refine ⟨w,⟨cw,?_,?_⟩,fun q => (hw q).1⟩
  · intro q t ht
    let d := fun t => v q t - v p t - w q t * (q.val-p)
    have hd : Solves a b (fun t z => -A q t * z) d :=
      H.residual hp q (eq q) (hw q).2
    have nd : Solves a b (fun t z => -A q t * z) (fun t => -d t) := by
      intro t ht
      convert (hd t ht).neg using 1
      ring
    have pd : d a = d b := by unfold d; rw [per _ q.2,per _ hp,(hw q).1]
    have test (t) (ht : t ∈ Icc a b) (z : ℝ) (hz : 0 < z) : -A q t * z < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_of_pos (pa q t ht)) hz
    have le := periodic_max H.span hd pd (fun x hx => test x hx _) t ht
    have ge := periodic_max H.span nd (congrArg Neg.neg pd) (fun x hx => test x hx _) t ht
    exact sub_eq_zero.mp (show d t = 0 from le_antisymm le (neg_nonpos.mp ge))
  · intro q t ht
    dsimp only
    rw [← (eq q t ht).1,← (eq q t ht).2]
    exact ((hw q).2 t).hasDerivWithinAt
end GraphArc

theorem IsColumn.deriv {E : SecantODE a b l r I} {w : I → ℝ → ℝ}
    (h : IsColumn E v p w) (hp : p ∈ I) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun q => v q t) (w ⟨p,hp⟩ t) I p :=
  divided_deriv hp (h.cont t) (fun q => h.secant q _ ht)

theorem periodic_column_bound {w A B : ℝ → ℝ} {C : ℝ}
    (hab : a < b) (hw : Solves a b (fun t z => -A t * z + B t) w) (pw : w a = w b)
    (margin : ∀ t ∈ Icc a b, 0 < A t ∧ |B t| ≤ C * A t) :
    ∀ t ∈ Icc a b, |w t| ≤ C := by
  intro t ht
  rw [abs_le]
  constructor
  · have neg : Solves a b (fun x _ => -(-A x * w x + B x)) (fun x => -w x) :=
      fun x hx => (hw x hx).neg
    apply neg_le.mp
    refine periodic_max hab neg (congrArg Neg.neg pw) (fun x hx hx' => ?_) t ht
    linarith only [(abs_le.mp (margin x hx).2).1,mul_lt_mul_of_pos_right hx' (margin x hx).1]
  · refine periodic_max hab hw pw (fun x hx hx' => ?_) t ht
    linarith only [(abs_le.mp (margin x hx).2).2,mul_lt_mul_of_pos_right hx' (margin x hx).1]

end
end RKPilot.Physical.Finite
