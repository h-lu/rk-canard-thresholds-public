module
public import RKPilot.Finite.ScalarArc
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Finite secants of the spatial graph ODE, including the periodic initial value. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

variable {a b l r p q : ℝ} {I : Set ℝ}

/-- A scalar ODE admitting an exact two-point difference identity. The
coefficients extend continuously to coincident heights and attacks. -/
structure SecantODE (a b l r : ℝ) (I : Set ℝ) where
  F : ℝ → ℝ → ℝ → ℝ
  A : ℝ → ℝ → ℝ → ℝ → ℝ
  B : ℝ → ℝ → ℝ
  field : ∀ p ∈ I, ContinuousOn (Function.uncurry (F p)) (Icc a b ×ˢ Icc l r)
  normal : ∀ p ∈ I, ContinuousOn (fun t : ℝ × ℝ × ℝ => A p t.1 t.2.1 t.2.2)
    (Icc a b ×ˢ Icc l r ×ˢ Icc l r)
  source : ContinuousOn (Function.uncurry B) (Icc a b ×ˢ Icc l r)
  diff : ∀ p ∈ I, ∀ q ∈ I, ∀ x ∈ Icc a b, ∀ v ∈ Icc l r, ∀ w ∈ Icc l r,
    F q x w - F p x v = - A p x v w * (w-v) + B x w * (q-p)

namespace SecantODE

variable (E : SecantODE a b l r I)

theorem lipschitz (hp : p ∈ I) :
    ∃ K : ℝ≥0, ∀ x ∈ Icc a b, LipschitzOnWith K (E.F p x) (Icc l r) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    ).exists_bound_of_continuousOn (E.normal p hp)
  refine ⟨C.toNNReal,fun x hx => LipschitzOnWith.of_dist_le_mul fun v hv w hw => ?_⟩
  have ha : |E.A p x w v| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC (x,w,v) ⟨hx,hw,hv⟩
  rw [Real.dist_eq, Real.dist_eq, E.diff p hp p hp x hx w hw v hv, sub_self, mul_zero,
    add_zero, abs_mul,abs_neg]
  exact mul_le_mul_of_nonneg_right (ha.trans (Real.le_coe_toNNReal _)) (abs_nonneg _)

theorem periodic (hp : p ∈ I) (hab : a < b) (hlr : l ≤ r)
    (inward : ∀ x ∈ Icc a b, 0 < E.F p x l ∧ E.F p x r < 0) :
    ∃ f, Solves a b (E.F p) f ∧ MapsTo f (Icc a b) (Icc l r) ∧ f a = f b := by
  obtain ⟨_,hk⟩ := E.lipschitz hp
  exact periodic_strip hab.le hlr (E.field p hp) hk inward

theorem periodic_dist {v w : ℝ → ℝ} {C : ℝ}
    (hp : p ∈ I) (hq : q ∈ I) (hab : a < b)
    (hv : Solves a b (E.F p) v) (mv : MapsTo v (Icc a b) (Icc l r)) (pv : v a = v b)
    (hw : Solves a b (E.F q) w) (mw : MapsTo w (Icc a b) (Icc l r)) (pw : w a = w b)
    (margin : ∀ x ∈ Icc a b, ∀ z ∈ Icc l r, ∀ t ∈ Icc l r,
      0 < E.A p x z t ∧ |E.B x t| ≤ C * E.A p x z t) :
    ∀ x ∈ Icc a b, dist (w x) (v x) ≤ C * dist q p := by
  let D := fun x => E.F q x (w x) - E.F p x (v x)
  have hd : Solves a b (fun x _ => D x) (fun x => w x - v x) :=
    fun x hx => (hw x hx).sub (hv x hx)
  have hm (x) (hx : x ∈ Icc a b) :
      0 < E.A p x (v x) (w x) ∧
      |E.B x (w x) * (q-p)| ≤ C * |q-p| * E.A p x (v x) (w x) := by
    obtain ⟨pos,bnd⟩ := margin x hx _ (mv hx) _ (mw hx)
    rw [abs_mul,mul_right_comm C]
    exact ⟨pos,mul_le_mul_of_nonneg_right bnd (abs_nonneg _)⟩
  intro x hx
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  have he : w a - v a = w b - v b := by rw [pw,pv]
  have eq (t) (ht : t ∈ Icc a b) : D t =
      - E.A p t (v t) (w t) * (w t-v t) + E.B t (w t) * (q-p) :=
    E.diff p hp q hq _ ht _ (mv ht) _ (mw ht)
  constructor
  · have hn : Solves a b (fun t _ => - D t) (fun t => -(w t - v t)) :=
      fun t ht => (hd t ht).neg
    apply neg_le.mp
    refine periodic_max hab hn (congrArg Neg.neg he) (fun t ht ht' => ?_) x hx
    rw [eq t ht]
    linarith only [(abs_le.mp (hm t ht).2).1, mul_lt_mul_of_pos_right ht' (hm t ht).1]
  · refine periodic_max hab hd he (fun t ht ht' => ?_) x hx
    rw [eq t ht]
    linarith only [(abs_le.mp (hm t ht).2).2, mul_lt_mul_of_pos_right ht' (hm t ht).1]

/-- Joint continuity on a nonperiodic arc from the initial values. -/
theorem joint {v : ℝ → ℝ → ℝ} (hI : IsCompact I)
    (hv : ∀ p ∈ I, Solves a b (E.F p) (v p))
    (mv : ∀ p ∈ I, MapsTo (v p) (Icc a b) (Icc l r))
    {C : ℝ≥0} (init : LipschitzOnWith C (fun p => v p a) I)
    (hn : ContinuousOn (fun t : ℝ × ℝ × ℝ × ℝ => E.A t.1 t.2.1 t.2.2.1 t.2.2.2)
      (I ×ˢ Icc a b ×ˢ Icc l r ×ˢ Icc l r)) :
    ContinuousOn (Function.uncurry v) (I ×ˢ Icc a b) := by
  obtain ⟨K,hK⟩ := (hI.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    ).exists_bound_of_continuousOn hn
  obtain ⟨L,hL⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn E.source
  let k := |K|+1
  have kp : 0 < k := by unfold k; positivity
  have lp : 0 ≤ |L| := abs_nonneg _
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith _
    (gronwallBound C k |L| (b-a)).toNNReal (fun p hp => (hv p hp).cont)
    (fun t ht => LipschitzOnWith.of_dist_le_mul fun q hq p hp => ?_)
  let D := fun x => E.F q x (v q x) - E.F p x (v p x)
  have hd : Solves a b (fun x _ => D x) (fun x => v q x - v p x) :=
    fun x hx => (hv q hq x hx).sub (hv p hp x hx)
  have hb (x) (hx : x ∈ Ico a b) :
      ‖D x‖ ≤ k * ‖v q x - v p x‖ + |L| * dist q p := by
    have h := Ico_subset_Icc_self hx
    have e := E.diff p hp q hq x h _ (mv p hp h) _ (mv q hq h)
    unfold D
    rw [e]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_mul,norm_neg]
      have hh := hK (p,x,v p x,v q x) ⟨hp,h,mv p hp h,mv q hq h⟩
      exact mul_le_mul_of_nonneg_right (hh.trans ((le_abs_self K).trans
        (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _)
    · rw [norm_mul,dist_eq_norm]
      exact mul_le_mul_of_nonneg_right ((hL (x,v q x) ⟨h,mv q hq h⟩).trans
        (le_abs_self L)) (norm_nonneg _)
  have hi : ‖v q a - v p a‖ ≤ C * dist q p := by
    rw [← dist_eq_norm]
    exact init.dist_le_mul _ hq _ hp
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le hd.cont hd.right hi hb t ht
  rw [dist_eq_norm]
  refine hh.trans ((gronwallBound_mono (mul_nonneg C.coe_nonneg dist_nonneg)
    (mul_nonneg lp dist_nonneg) kp.le (sub_le_sub_right ht.2 a)).trans ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
    rw [gronwallBound_of_K_ne_0 kp.ne',gronwallBound_of_K_ne_0 kp.ne']
    exact le_of_eq (by ring)
end SecantODE

end
end RKPilot.Physical.Finite
