module
public import RKPilot.Finite.Volterra

/-! A smooth local solution of a parameter-dependent initial value problem near a given compact trajectory. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Operator
open scoped ContDiff
variable {E F P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

abbrev clock : Curve ℝ := ⟨Subtype.val,continuous_subtype_val⟩

def profile (v : P × Curve E) : Curve (P × ℝ × E) :=
  withParam (v.1,withParam ((0:ℝ),v.2) + clock.prodMk 0)

omit [CompleteSpace E] in
theorem profile_apply (v : P × Curve E) (t : Time) : profile v t = (v.1,t.val,v.2 t) := by
  change (v.1,(0:ℝ)+t.val,v.2 t+0) = _
  rw [zero_add,add_zero]

omit [CompleteSpace E] in
theorem profile_smooth (n : ℕ) : ContDiff ℝ n (profile (P := P) (E := E)) := by
  unfold profile
  have e : ContDiff ℝ n (fun v : P × Curve E => ((0:ℝ),v.2)) :=
    contDiff_const.prodMk contDiff_snd
  have h : ContDiff ℝ n (fun v : P × Curve E => withParam ((0:ℝ),v.2)) :=
    (withParam (P := ℝ) (K := Time) (E := E)).contDiff.comp e
  have g := h.add (contDiff_const (c := clock.prodMk (0 : Curve E)))
  exact (withParam (P := P) (K := Time) (E := ℝ × E)).contDiff.comp (contDiff_fst.prodMk g)

def equation (field : P × ℝ × E → E) (initial : P → E) (v : P × Curve E) :=
  v.2-constPath (initial v.1)-primitive (substPath field (profile v))

variable {field : P × ℝ × E → E} {initial : P → E} {p : P} {x : Curve E}

theorem eq_smooth (hi : ContDiffAt ℝ 2 initial p)
    (hf : ∀ t : Time, ContDiffAt ℝ 2 field (p,t.val,x t)) :
    ContDiffAt ℝ 2 (equation field initial) (p,x) := by
  have s : ContDiffAt ℝ 2 (substPath field) (profile (p,x)) :=
    subst_smooth 2 (fun t => by rw [profile_apply]; exact hf t)
  exact (contDiffAt_snd.sub (constPath.contDiff.contDiffAt.comp (p,x)
    (hi.comp (p,x) contDiffAt_fst))).sub
    (primitive.contDiff.contDiffAt.comp (p,x) (s.comp (p,x) (profile_smooth 2).contDiffAt))

def insertLast : Curve E →L[ℝ] Curve (P × ℝ × E) :=
  (withParam (P := P)).comp
    ((0 : Curve E →L[ℝ] P).prod
      ((withParam (P := ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ (Curve E))))

omit [CompleteSpace E] in
theorem profile_deriv (p : P) (x : Curve E) :
    HasFDerivAt (fun y => profile (p,y)) insertLast x := by
  have h : (fun y => profile (p,y)) = fun y => insertLast y + profile (p,(0:Curve E)) := by
    funext y; ext t
    · change p = (0:P)+p; simp
    · change (0:ℝ)+t.val = 0+(0+t.val); simp
    · change y t+(0:E) = y t+(0+0); simp
  rw [h]
  exact (insertLast (P := P) (E := E)).hasFDerivAt.add_const _

theorem eq_invert (hi : ContDiffAt ℝ 2 initial p)
    (hf : ∀ t : Time, ContDiffAt ℝ 2 field (p,t.val,x t)) :
    ((fderiv ℝ (equation field initial) (p,x)).comp
      (.inr ℝ P (Curve E))).IsInvertible := by
  let A := substPath (fderiv ℝ field) (profile (p,x))
  let B := (action A).comp insertLast
  have hB (f : Curve E) (t : Time) : ‖B f t‖ ≤ ‖A‖*‖f t‖ := by
    change ‖A t (0,0,f t)‖ ≤ _
    refine ((A t).le_opNorm _).trans ?_
    simpa [Prod.norm_def] using
      (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm t) (norm_nonneg (f t)))
  have hs := eq_smooth hi hf
  have ins : HasFDerivAt (fun y : Curve E => (p,y)) (.inr ℝ P (Curve E)) x :=
    (hasFDerivAt_const p x).prodMk (hasFDerivAt_id x)
  have d := (hs.differentiableAt (by decide)).hasFDerivAt.comp x ins
  have s : HasFDerivAt (substPath field) (action A) (profile (p,x)) :=
    subst_deriv (fun t => by rw [profile_apply]; exact (hf t).of_le (by decide))
  have u := s.comp x (profile_deriv p x)
  have v := (primitive (E := E)).hasFDerivAt.comp x u
  have t : HasFDerivAt (fun y => equation field initial (p,y)) (1-primitive*B) x :=
    ((hasFDerivAt_id x).sub_const (constPath (initial p))).sub v
  rw [d.unique t]
  exact volterra_invertible (norm_nonneg A) hB

theorem implicit_curve [CompleteSpace P] (hi : ContDiffAt ℝ 2 initial p)
    (hf : ∀ t : Time, ContDiffAt ℝ 2 field (p,t.val,x t))
    (he : equation field initial (p,x) = 0) :
    ∃ g : P → Curve E, g p = x ∧ ContDiffAt ℝ 2 g p ∧
      ∀ᶠ q in 𝓝 p, equation field initial (q,g q) = 0 ∧
        ∀ t : Time, ContDiffAt ℝ 2 field (q,t.val,g q t) := by
  have s := eq_smooth hi hf
  have a := eq_invert hi hf
  have b : (2:ℕ∞ω) ≠ 0 := by decide
  let g := s.implicitFunction b a
  have atp : g p = x := s.implicitFunction_apply_self b a
  have c : ContDiffAt ℝ 2 g p := s.contDiffAt_implicitFunction b a
  have v : ContinuousAt (fun q => profile (q,g q)) p :=
    (profile_smooth (P := P) (E := E) 2).continuous.continuousAt.comp (x := p) (f := fun q => (q,g q))
      (continuousAt_id.prodMk c.continuousAt)
  have w : ∀ᶠ q in 𝓝 p, ∀ t, ContDiffAt ℝ 2 field (profile (q,g q) t) :=
    v.eventually (subst_near (n := 2) (by intro t; rw [profile_apply,atp]; exact hf t))
  refine ⟨g,atp,c,?_⟩
  filter_upwards [s.eventually_apply_implicitFunction b a,w] with q hq h
  exact ⟨hq.trans he,fun t => by simpa only [profile_apply] using h t⟩

end Operator

end
end RKPilot.Physical.Finite
