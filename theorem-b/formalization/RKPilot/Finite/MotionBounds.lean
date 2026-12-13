module
public import RKPilot.Finite.MotionTotal

/-! Norm calculus for one-parameter curves. All bounds apply to the actual derivatives at the point. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {x u v : E} {f : E → F} {g : F → G} {h : ℝ → E}
variable {j : ℝ → E} {k : ℝ → F} {a b c d e p : ℝ}

structure Bound (j : ℝ → E) (a b c : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 j 0
  value : ‖j 0‖ ≤ a
  first : ‖deriv j 0‖ ≤ b
  second : ‖deriv (deriv j) 0‖ ≤ c

theorem Jet.bound (hj : Jet h x u v) (ha : ‖x‖ ≤ a) (hb : ‖u‖ ≤ b) (hc : ‖v‖ ≤ c) :
    Bound h a b c :=
  ⟨hj.smooth,hj.value.symm ▸ ha,by rw [hj.first.deriv]; exact hb,by rw [hj.second.deriv]; exact hc⟩

namespace Bound
variable (s : Bound j a b c)

theorem const (x : E) (p : ‖x‖ ≤ a) : Bound (fun _ => x) a 0 0 :=
  (Jet.const x).bound p norm_zero.le norm_zero.le

theorem real (x : ℝ) (p : |x| ≤ a) : Bound (fun _ => x) a 0 0 := const x p

theorem jet (s : Bound j a b c) : Jet j (j 0) (deriv j 0) (deriv (deriv j) 0) := Jet.of_smooth s.smooth

theorem widen (s : Bound j a b c) (ha : a ≤ d) (hb : b ≤ e) (hc : c ≤ p) :
    Bound j d e p := ⟨s.smooth,s.value.trans ha,s.first.trans hb,s.second.trans hc⟩

theorem revalue (s : Bound j a b c) (h : ‖j 0‖ ≤ d) : Bound j d b c :=
  ⟨s.smooth,h,s.first,s.second⟩

theorem pos (s : Bound j a b c) : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c :=
  ⟨(norm_nonneg _).trans s.value,(norm_nonneg _).trans s.first,(norm_nonneg _).trans s.second⟩

theorem pair (s : Bound j a b c) (t : Bound k a b c) :
    Bound (fun u => (j u,k u)) a b c :=
  (s.jet.pair t.jet).bound (max_le s.value t.value) (max_le s.first t.first) (max_le s.second t.second)

theorem add {k : ℝ → E} (s : Bound j a b c) (t : Bound k d e p) :
    Bound (fun u => j u+k u) (a+d) (b+e) (c+p) :=
  (s.jet.add t.jet).bound ((norm_add_le ..).trans (add_le_add s.value t.value))
    ((norm_add_le ..).trans (add_le_add s.first t.first))
    ((norm_add_le ..).trans (add_le_add s.second t.second))

theorem sub {k : ℝ → E} (s : Bound j a b c) (t : Bound k d e p) :
    Bound (fun u => j u-k u) (a+d) (b+e) (c+p) :=
  (s.jet.sub t.jet).bound ((norm_sub_le ..).trans (add_le_add s.value t.value))
    ((norm_sub_le ..).trans (add_le_add s.first t.first))
    ((norm_sub_le ..).trans (add_le_add s.second t.second))

theorem linear (s : Bound j a b c) (L : E →L[ℝ] F) (l : ∀ x, ‖L x‖ ≤ ‖x‖) :
    Bound (fun t => L (j t)) a b c := by
  have r : Jet (fun t => L (j t)) (L (j 0)) (L (deriv j 0)) (L (deriv (deriv j) 0)) := by
    have z := s.jet
    have c : ContDiffAt ℝ 2 (fun t => L (j t)) 0 := L.contDiff.contDiffAt.comp _ s.smooth
    refine ⟨rfl,L.hasFDerivAt.comp_hasDerivAt 0 z.first,?_,c⟩
    apply (L.hasFDerivAt.comp_hasDerivAt 0 z.second).congr_of_eventuallyEq
    filter_upwards [s.smooth.eventually (by decide)] with t ht
    exact (L.hasFDerivAt.comp_hasDerivAt t (ht.differentiableAt (by decide)).hasDerivAt).deriv
  exact r.bound ((l _).trans s.value) ((l _).trans s.first) ((l _).trans s.second)

theorem fst {f : ℝ → E × F} (s : Bound f a b c) : Bound (fun t => (f t).1) a b c :=
  s.linear (.fst ℝ E F) fun _ => le_max_left .. 
theorem snd {f : ℝ → E × F} (s : Bound f a b c) : Bound (fun t => (f t).2) a b c :=
  s.linear (.snd ℝ E F) fun _ => le_max_right ..

theorem mul {j k : ℝ → ℝ} (s : Bound j a b c) (t : Bound k d e p) :
    Bound (fun u => j u*k u) (a*d) (b*d+a*e) (c*d+2*b*e+a*p) := by
  apply (s.jet.mul t.jet).bound
  · rw [norm_mul]
    exact mul_le_mul s.value t.value (norm_nonneg _) s.pos.1
  · refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul s.first t.value (norm_nonneg _) s.pos.2.1)
      (mul_le_mul s.value t.first (norm_nonneg _) s.pos.1)
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans ?_) ?_)
  · rw [norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    exact add_le_add (mul_le_mul s.second t.value (norm_nonneg _) s.pos.2.2)
      (mul_le_mul (mul_le_mul_of_nonneg_left s.first (by norm_num)) t.first
        (norm_nonneg _) (mul_nonneg (by norm_num) s.pos.2.1))
  rw [norm_mul]
  exact mul_le_mul s.value t.second (norm_nonneg _) s.pos.1

theorem scale_by {j : ℝ → ℝ} (s : Bound j a b c) (x : ℝ) :
    Bound (fun t => x*j t) (|x| *a) (|x| *b) (|x| *c) := by
  simpa using (real x le_rfl).mul s

theorem divide {j : ℝ → ℝ} (s : Bound j a b c) (x : ℝ) :
    Bound (fun t => j t/x) (|x⁻¹| *a) (|x⁻¹| *b) (|x⁻¹| *c) := by
  simpa only [div_eq_mul_inv,mul_comm (x⁻¹)] using s.scale_by x⁻¹

end Bound

end Motion

end
end RKPilot.Physical.Finite
